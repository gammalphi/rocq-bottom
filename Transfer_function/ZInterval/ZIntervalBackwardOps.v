(* ZIntervalBackwardOps.v - Computational backward (refinement) transfer
   functions for the ZInterval single-value abstraction. The forward ones
   are in [ZIntervalOps.v]; like them, this is the executable core,
   destined to be extracted 1:1 to OCaml, and the proofs are in the
   matching [*Theory.v] files of this directory.

   STATUS: backward add, sub (AddBackwardTheory), backward mul
   (MulBackwardTheory), backward quot (QuotBackwardTheory), backward rem
   (RemBackwardTheory), backward land / lor / lxor (BitOpBackwardTheory,
   best), backward shiftl / shiftr (ShiftBackwardTheory, best, no fuel),
   backward leb (LeBackwardTheory, exact) and eqb (EqbBackwardTheory, best,
   not exact).

   The file is split for size: the low-level refinement interface every
   backward operation shares is in [BackwardInterface.v], and the mul, rem
   and shift transfer functions — the three largest backward operations — in
   [BackwardMulOps.v], [BackwardRemOps.v] and [BackwardShiftOps.v]. The
   sections below are add/sub, quot, the bitwise triple, and the two
   comparisons. *)

From Stdlib Require Import ZArith Lia.
Require Import
  base                       (* the [`x] notation for [proj1_sig] *)
  AbstractionCombination
  Quadrivalent               (* the result operand of backward [eqb] / [leb] *)
  ZInterval.
(* Qualified: [Backward.binary_result] and friends would otherwise shadow
   nothing in particular, but the qualifier is what says where to look. *)
Require Backward.
Require Import ZIntervalAPI.
Require Import Transfer_function.Quadrivalent.QuadrivalentOps. (* [nb_abs_negb], for ltb *)
Require Import Transfer_function.ZInterval.ZIntervalOps.
Require Import Transfer_function.ZInterval.BackwardInterface.
Require Import Transfer_function.ZInterval.BitOpBackwardOps.

Open Scope Z_scope.

Module Private.
(** * Backward [Z.add] and [Z.sub]. See [AddBackwardTheory.v].

    Both [Z.add] and [Z.sub] are invertible in each argument, so in
    every case the backward transfer function is "meet the incoming
    interval with the forward image of the inverse":

<<
      c2 + c1 = c0   <->   c0 - c1 = c2   <->   c0 - c2 = c1
      c2 - c1 = c0   <->   c0 + c1 = c2   <->   c2 - c0 = c1
>>

    Note the argument order of the [_right] case of [sub]: the inverse
    is [fun c0 c2 => c2 - c0], not [Z.sub]. *)

(** The solve sets, named apart from the meet that follows them: the
    interface takes these ([impl_backward_itv_solve]), while the
    [backward_interval_*] below are the meet applied to them and are what the
    [ternary_*] theorems in [AddBackwardTheory.v] are stated on. Two views of
    one function. *)

Definition solve_add_left (i2 i1 i0 : nb_interval) : interval :=
  ZIntervalOps.interval_sub (`i0) (`i1).
Definition solve_add_right (i2 i1 i0 : nb_interval) : interval :=
  ZIntervalOps.interval_sub (`i0) (`i2).
Definition solve_sub_left (i2 i1 i0 : nb_interval) : interval :=
  ZIntervalOps.interval_add (`i0) (`i1).
Definition solve_sub_right (i2 i1 i0 : nb_interval) : interval :=
  ZIntervalOps.interval_sub (`i2) (`i0).

Definition backward_interval_add_left (i2 i1 i0 : nb_interval) : interval :=
  refine_by i2 (solve_add_left i2 i1 i0).

Definition backward_interval_add_right (i2 i1 i0 : nb_interval) : interval :=
  refine_by i1 (solve_add_right i2 i1 i0).

Definition backward_interval_sub_left (i2 i1 i0 : nb_interval) : interval :=
  refine_by i2 (solve_sub_left i2 i1 i0).

Definition backward_interval_sub_right (i2 i1 i0 : nb_interval) : interval :=
  refine_by i1 (solve_sub_right i2 i1 i0).

Definition impl_backward_interval_add :=
  impl_backward_itv_solve solve_add_left solve_add_right.

Definition impl_backward_interval_sub :=
  impl_backward_itv_solve solve_sub_left solve_sub_right.
(** * Backward [Z.quot]. See [QuotBackwardTheory.v]. *)


(** ** Refining the dividend. *)

(** Bounds the remainder [Z.rem c2 c1] of the division being inverted by
    the largest magnitude a divisor drawn from [i1] can have. The bound
    is [Z.max (Z.abs l) (Z.abs h) - 1] when both bounds of [i1] are
    finite, and [⊤] otherwise — the interval is unbounded, so the
    remainder is too. The result is the symmetric interval [[-b, b]]. *)
Definition quot_remainder_window_sym (i1 : interval) : interval :=
  match i1 with
  | (WithTop.NotTop l, WithTop.NotTop h) =>
      let m := Z.max (Z.abs l) (Z.abs h) - 1 in
      (WithTop.NotTop (- m), WithTop.NotTop m)
  | _ => itv_top
  end.

(** The remainder carries the sign of the dividend, and when the
    quotient is non-zero the dividend carries the sign of [c0 * c1]
    (the remainder is too small to pull it across zero). So whenever
    [0 ∉ γ i0] and the product has a definite sign, the window is
    one-sided: [c2] lies strictly *away* from zero relative to
    [c0 * c1], never on the near side. This is what makes
    [x ÷ 3 = 5] give the exact [[15,17]] rather than [[13,17]].

    The clamp is worth applying even when [quot_remainder_window_sym] is [⊤]: an
    unbounded divisor still leaves the *sign* of the remainder known.

    [p] is the product [i0 * i1], taken as an argument because the
    caller has already computed it. *)
Definition quot_remainder_window (p i1 i0 : interval) : interval :=
  let s := quot_remainder_window_sym i1 in
  if itv_gammab i0 0 then s
  else match classify p with
       | Pos    => (WithTop.NotTop 0, snd s)
       | Neg    => (fst s, WithTop.NotTop 0)
       | Across => s
       end.

Definition interval_quot_solve_dividend (i1 i0 : interval) : interval :=
  let p := ZIntervalOps.interval_mul i0 i1 in
  ZIntervalOps.interval_add p (quot_remainder_window p i1 i0).

(** The divisor of a division being inverted is never [0], so only its sign
    halves matter — and taking them serves both of the things a raw
    [interval_quot_solve_dividend] gets wrong.

    A divisor *crossing* zero must be split: the largest product wants the
    divisor of one sign and the largest remainder the other, so no single
    application realises both and the answer is genuinely too wide —
    [i1 = [-3,2]], [i0 = [1,100]] gives [[-302,202]] where the hull of the
    solve set is [[-302,201]]. Splitting and joining is exact, for arbitrary
    operand sets ([interval_quot_solve_dividend_split_across_alpha_complete]).

    A divisor with [0] on a *bound* needs no split — [classify] already calls
    it [Pos] or [Neg] — but does need that bound moved off zero, which is the
    same clamp applied on one side only: [[0,h]] becomes [[1,h]]. That
    recovers bestness there ([interval_quot_solve_dividend_split_best]), though not
    α-completeness, because the clamp claims a divisor ∓1 that an arbitrary
    operand set need not contain.

    The sign halves are [itv_strictly_negative_part] /
    [itv_strictly_positive_part] from the carrier ([ZInterval.v]): the ∓1
    clamp is exactly the interval-specific weakening — an interval can only
    claim the extremal nonzero divisor ∓1, never the actual nearest divisor.
    The congruence product's [divisor_{neg,pos}_half]
    ([ZIntervalCongruenceOps.v]) is the same operation wrapped in [reduce],
    which snaps the inner bound to the extremal divisor that is really
    there.

    Nothing computes with this: the backward dividend below always solves
    against an already-clamped half, so it calls the unsplit form
    ([interval_quot_dividend_from_divisor_half]). The definition stays
    because it is what the bestness and α-completeness statements just
    described are about. *)
Definition interval_quot_solve_dividend_split (i1 i0 : interval) : interval :=
  match classify i1 with
  | Pos    => interval_quot_solve_dividend (ZInterval.itv_strictly_positive_part i1) i0
  | Neg    => interval_quot_solve_dividend (ZInterval.itv_strictly_negative_part i1) i0
  | Across => ZInterval.join
                 (interval_quot_solve_dividend (ZInterval.itv_strictly_negative_part i1) i0)
                 (interval_quot_solve_dividend (ZInterval.itv_strictly_positive_part i1) i0)
  end.

(** The dividend's refinement is *not* [refine_by i2] of the solve set above,
    and cannot be: the solve set is a union of blocks with gaps between them
    ([i1 = [2,3]], [i0 = [5,5]] gives [[10,11] ∪ [15,17]]), so meeting its hull
    with [i2] lets the gaps back in — [i2 = [12,16]] would give [[12,16]] where
    [[15,16]] is right. It is defined after the divisor, below, because the
    repair uses the divisor's own refinement. *)

(** ** Refining the divisor.

    Unlike the dividend, this side is exact, and the reason is that the
    divisor's solve set has no holes once its sign is fixed. For [b ≥ 1],

<<
      b is compatible  <->  some c2 ∈ γ i2 has  c2 ÷ b ∈ γ i0
                       <->  m(b) ≤ h2  /\  l2 ≤ M(b)
>>

    where [m(b)] and [M(b)] are the least and greatest dividend whose
    quotient by [b] stays within [γ i0] — that is, the two ends of
    [interval_quot_solve_dividend (b,b) i0], the dividend refinement of the
    previous section applied to a single divisor. Both are *affine* in
    [b], so each of the two conditions holds on a half-line and the
    compatible divisors form an interval. That is what the dividend side
    lacks: there the solve set is a union of blocks with gaps between
    them ([[10,11] ∪ [15,17]]), so meeting it with the incoming interval
    loses; here nothing is lost, provided the meet is taken *inside each
    sign half* — hence [interval_quot_solve_divisor_split] below takes the
    incoming divisor as an argument rather than meeting afterwards.

    Solving those two conditions for [b] is a division — the *same*
    division, so this section computes with [quot_bound], the forward
    transfer function's own bound operator ([ZIntervalOps.v]), and not with
    [Z.div]. Three things fall out of that choice:

    - the ∞ conventions are the forward ones and they are exactly right
      here. [quot_bound Top b = Top] says an unbounded dividend leaves the
      constraint vacuous, at either end; [quot_bound a Top = 0] turns an
      unbounded *quotient* bound into the vacuous divisor bound [b ≥ 1]
      after the [+1] below;
    - truncation rather than flooring costs nothing. The exact solutions are
      a floor and a ceiling, and they differ from the truncated forms only
      where the answer is below [1] — where the clamp to [b ≥ 1] erases the
      difference (checked exhaustively over [[-8,8]]);
    - it keeps the domain on one division primitive. Extraction realizes
      [quot_non_zero] only ([fast-extraction/ExtrOcamlZarith.v]);
      [Z.div] is deliberately left unrealized, so a floor here would be an
      unrealized primitive the day this function is extracted. *)

(** [quot_bound] at a finite, non-zero divisor bound. Every division below
    divides by a *shifted* bound of the quotient interval — shifted precisely
    because the unshifted one may be [0] — so the sign test that chooses the
    branch also supplies this argument, and no [Program] obligation arises. *)
Definition quot_bound_nz (a : WithTop.with_top Z) (z : Z) (H : z <> 0)
  : WithTop.with_top Z :=
  ZIntervalOps.quot_bound a (WithTop.NotTop z) ltac:(congruence).

(** The constraint the *low* end of the quotient puts on a positive divisor
    [b]: some dividend at most [h2] must reach a quotient of at least [l0],
    i.e. [m(b) ≤ h2] with [m(b) = l0*b - (b-1)*[l0 ≤ 0]].

    The sign of [l0] decides which way it points, and this is the antitony of
    division: a *positive* quotient bound caps the divisor ([l0*b ≤ h2], so
    [b ≤ h2 ÷ l0]), a non-positive one puts a floor under it
    ([(l0-1)*b + 1 ≤ h2], so [b ≥ h2 ÷ (l0-1) + 1], the divisor of that
    division being negative). Both are one [quot_bound] call. *)
Definition quot_divisor_pos_qlow (h2 l0 : WithTop.with_top Z) : interval :=
  match l0 with
  | WithTop.Top => itv_top
  | WithTop.NotTop z =>
      match Z_lt_le_dec 0 z with
      | left H  => (WithTop.Top, quot_bound_nz h2 z ltac:(lia))
      | right H => (bound_succ (quot_bound_nz h2 (z - 1) ltac:(lia)), WithTop.Top)
      end
  end.

(** The mirror constraint from the *high* end of the quotient: some dividend
    at least [l2] must stay under a quotient of [h0], i.e. [l2 ≤ M(b)] with
    [M(b) = h0*b + (b-1)*[0 ≤ h0]]. The sign of [h0] decides, the other way
    round.

    Note what a quotient containing [0] does: both constraints are then
    floors and the divisor is left unbounded above, which is right — any
    large enough divisor quotients to [0]. It is also the case the old
    magnitude bound gave up on entirely, returning ⊤. *)
Definition quot_divisor_pos_qhigh (l2 h0 : WithTop.with_top Z) : interval :=
  match h0 with
  | WithTop.Top => itv_top
  | WithTop.NotTop z =>
      match Z_lt_le_dec z 0 with
      | left H  => (WithTop.Top, quot_bound_nz l2 z ltac:(lia))
      | right H => (bound_succ (quot_bound_nz l2 (z + 1) ltac:(lia)), WithTop.Top)
      end
  end.

(** The positive divisors compatible with a dividend in [i2] and a quotient
    in [i0]: the two constraints above, and [1 ≤ b]. May be γ-empty, which
    is the transfer function reporting a contradiction. The [1 ≤ b] clamp
    is [itv_strictly_positive_part] applied to the two-constraint meet. *)
Definition interval_quot_solve_divisor_pos (i2 i0 : interval) : interval :=
  ZInterval.itv_strictly_positive_part
    (ZInterval.meet (quot_divisor_pos_qlow (snd i2) (fst i0))
                    (quot_divisor_pos_qhigh (fst i2) (snd i0))).

(** The negative divisors, by [c2 ÷ (-b) = -(c2 ÷ b)]: negate the quotient
    interval, solve for a positive divisor, negate back.

    This is the specification. The version that gets extracted is the one
    below, with the round trip pushed through the computation. *)
Definition interval_quot_solve_divisor_neg_unopt (i2 i0 : interval) : interval :=
  ZIntervalOps.interval_opp (interval_quot_solve_divisor_pos i2 (ZIntervalOps.interval_opp i0)).

(** The same solve set, computed directly. [interval_opp] distributes over
    [ZInterval.meet] and exchanges the two sign halves, and [Z.quot_opp_r]
    absorbs the surviving negation into each division, so nothing is left of
    the round trip but a mirror of the two constraints above — with the sign
    tests pointing the other way and the shifts going the other way.

    Which bounds each constraint reads is the antitony of division again, and
    it is what the negation of [i0] amounts to: dividing by a *negative* [b]
    is decreasing in the dividend, so the largest dividend is the one that
    reaches the smallest quotient. The high end of the quotient is therefore
    constrained by the high end of the dividend — [h2 ÷ b ≤ h0] — where the
    positive half paired [h2] with [l0]. Same two divisions, no
    [interval_opp]; provably equal to [_unopt]
    ([interval_quot_solve_divisor_neg_eq], [QuotBackwardTheory.v]), so the
    lemmas proved on that one carry over. *)
Definition quot_divisor_neg_qhigh (h2 h0 : WithTop.with_top Z) : interval :=
  match h0 with
  | WithTop.Top => itv_top
  | WithTop.NotTop z =>
      match Z_lt_le_dec z 0 with
      | left H  => (quot_bound_nz h2 z ltac:(lia), WithTop.Top)
      | right H => (WithTop.Top, bound_pred (quot_bound_nz h2 (z + 1) ltac:(lia)))
      end
  end.

Definition quot_divisor_neg_qlow (l2 l0 : WithTop.with_top Z) : interval :=
  match l0 with
  | WithTop.Top => itv_top
  | WithTop.NotTop z =>
      match Z_lt_le_dec 0 z with
      | left H  => (quot_bound_nz l2 z ltac:(lia), WithTop.Top)
      | right H => (WithTop.Top, bound_pred (quot_bound_nz l2 (z - 1) ltac:(lia)))
      end
  end.

Definition interval_quot_solve_divisor_neg (i2 i0 : interval) : interval :=
  ZInterval.itv_strictly_negative_part
    (ZInterval.meet (quot_divisor_neg_qhigh (snd i2) (snd i0))
                    (quot_divisor_neg_qlow  (fst i2) (fst i0))).

(** The divisor refinement: solve within each sign half, meet with the
    incoming divisor *there*, and join. The meet has to happen before the
    join — meeting afterwards would let the hull's inner points back in, and
    that alone loses on 99 007 of the 753 571 boxes over [[-6,6]].

    No [classify] dispatch: a half that cannot occur comes out γ-empty and
    [join_possibly_bottom] drops it. That also subsumes the old
    [itv_remove_zero] — the two halves are clamped off zero by construction,
    so a [0] sitting on a bound of the incoming divisor is removed with no
    extra machinery.

    [ZInterval.join] takes the componentwise min and max, which is the hull
    only when both sides are inhabited — a γ-empty side would contribute its
    stray bounds. On the dividend side that never arises; here it does, since
    a sign half can be ruled out entirely ([100 ÷ y = 3] admits no negative
    [y]), so the join has to check. *)
Definition interval_quot_solve_divisor_split_unopt (i2 i1 i0 : interval) : interval :=
  ZInterval.join_possibly_bottom
    (ZInterval.meet (ZInterval.itv_strictly_negative_part i1) (interval_quot_solve_divisor_neg i2 i0))
    (ZInterval.meet (ZInterval.itv_strictly_positive_part i1) (interval_quot_solve_divisor_pos i2 i0)).

(** The same thing without the two clamps on [i1], which is what gets
    extracted. Each solve half is *already* clamped off zero — that is the
    trailing [itv_strictly_{positive,negative}_part] of
    [interval_quot_solve_divisor_{pos,neg}] — and [meet_lb] is a [Z.max], so
    clamping [i1] as well contributes nothing
    ([itv_meet_strictly_positive_part_absorb], [ZIntervalTheory.v]). The two
    are equal at γ ([interval_quot_solve_divisor_split_gamma_eq],
    [QuotBackwardTheory.v]), so the lemmas proved on [_unopt] carry over;
    [_unopt] is what they are stated on.

    Keeping [_unopt] is not just bookkeeping. Those two meets are where a
    divisor half with a bound *better* than ∓1 belongs — the congruence
    product's [divisor_{neg,pos}_half] ([ZIntervalCongruenceOps.v]), which
    snaps the inner bound to the extremal divisor that is really there. The
    clamp is redundant only because an interval can claim nothing sharper
    than ∓1; a snapped half is not, and would go back exactly here.

    It also dispatches on [classify i1], which [_unopt] deliberately does not.
    That dispatch buys nothing in precision — it is emptiness of a half that
    rules the wrong sign out, and [join_possibly_bottom] already drops an
    empty half — but it lets the *computation* of that half be skipped, and
    the half costs two divisions. A divisor with [l1 ≥ 0] cannot be negative,
    so the negative half's meet is γ-empty whatever it contains; likewise
    [h1 ≤ 0] and the positive half. Only a strictly straddling divisor needs
    both, and then the join is still the guarded one, since a sign half can
    be ruled out by the *dividend* rather than by [i1].

    Equal to [_unopt] at γ, not on the nose
    ([interval_quot_solve_divisor_split_gamma_eq]): when the divisor is
    contradicted outright, both halves are γ-empty and the left-biased
    [join_possibly_bottom] returns the positive half's stray bounds where the
    [Neg] branch here returns the negative half's. Both are ⊥, and γ is all
    that [Overapproximates] and [MostPrecise] read. *)
Definition interval_quot_solve_divisor_split (i2 i1 i0 : interval) : interval :=
  match classify i1 with
  | Pos    => ZInterval.meet i1 (interval_quot_solve_divisor_pos i2 i0)
  | Neg    => ZInterval.meet i1 (interval_quot_solve_divisor_neg i2 i0)
  | Across => ZInterval.join_possibly_bottom
                (ZInterval.meet i1 (interval_quot_solve_divisor_neg i2 i0))
                (ZInterval.meet i1 (interval_quot_solve_divisor_pos i2 i0))
  end.

Definition backward_interval_quot_divisor (i2 i1 i0 : nb_interval) : interval :=
  interval_quot_solve_divisor_split (`i2) (`i1) (`i0).

(** ** Refining the dividend, after the divisor.

    A block [W(c1)] — the dividends that a *fixed* divisor [c1] sends into
    [γ i0] — is an interval with no holes ([quot_window_iff]). The solve set is
    their union over [c1], and meeting a union of intervals with [i2] loses
    exactly one thing: blocks that miss [γ i2] entirely still contribute their
    ends to the hull. Drop those blocks and nothing is lost —

<<
      hull(A ∩ ⋃ B_k) = A ∩ hull(⋃ B_k)   when every B_k meets A
>>

    — and the divisors whose block meets [γ i2] are precisely what the previous
    section computes. So the repair is not a sharper solve set (that one is
    already exact) but a smaller *divisor*: refine it first, then solve the
    dividend against the refined one.

    Done per sign half, because that is where the divisor's refinement is
    exactly the feasible set rather than its hull. The guard is not
    decoration: on a γ-empty half [interval_quot_solve_dividend] can return a
    *non-empty* interval, so the half has to be dropped explicitly.

    The meet with [i2] stays *outside* the guard, which makes this the same
    "meet the operand with a solve set" every other backward function here is
    ([refine_by], above) — the guard only chooses *which* solve set, the half's
    or ⊥.

    It has to stay outside. [⊑[itv]] is the componentwise order on the two
    bounds ([is_includedP], [ZIntervalTheory.v]), so it never notices that an
    interval is γ-empty: against [i2 = [5,10]] the constant [ZInterval.bottom]
    = [[1,0]] fails [⊑], because its low bound [1] *forgets* [x ≥ 5]. (Against
    [i2 = [-3,4]] it passes — which is worse than failing outright, since the
    obligation then holds by accident of where [i2] sits.) [meet i2 ⊥] takes
    the stronger of each bound, so it is [⊑ i2] by construction
    ([itv_meet_lower_bound_l]) and still γ-empty. That is what
    [backward_interval_quot_dividend_lower_bound] rests on, and through it the
    interface's "a refinement never grows its operand".

    A raw ⊥ escaping is no longer a correctness question — [hoist_itv] tests
    every result for γ-emptiness anyway, and turns one into [Bot] — but the
    meet still has to stay outside the guard, for the [⊑] obligation above:
    that hypothesis is stated on the refinement function, before any
    emptiness test, and weakening it to "γ-empty or [⊑]" would push the test
    into every operation's proof rather than the one packaging lemma.

    The [classify] dispatch is the divisor's, for the same reason and with the
    same payoff: a half that cannot occur is γ-empty, so it may as well not be
    computed, and a half costs two divisions. Both components branch the same
    way, which is what lets the shared form below be an equality on the nose.

    The solve step is the *unsplit* [interval_quot_solve_dividend], not
    [interval_quot_solve_dividend_split]. Every [F] reaching here is a solved
    half — [meet i1 (interval_quot_solve_divisor_{pos,neg} i2 i0)] — whose
    inner bound the divisor solver's trailing
    [itv_strictly_{positive,negative}_part] has already moved off zero, so the
    [classify] dispatch and the ∓1 clamp inside [_split] would both be no-ops.
    [interval_quot_solve_dividend_split_{pos,neg}_preclamped]
    ([QuotBackwardTheory.v]) say exactly that, and are what the bestness proofs
    of the two halves go through. *)
Definition interval_quot_dividend_from_divisor_half
    (i2 F i0 : interval) : interval :=
  ZInterval.meet i2
    (if ZInterval.non_bottomb F
     then interval_quot_solve_dividend F i0
     else ZInterval.bottom).

Definition interval_quot_dividend_refine (i2 i1 i0 : interval) : interval :=
  match classify i1 with
  | Pos => interval_quot_dividend_from_divisor_half i2
             (ZInterval.meet i1 (interval_quot_solve_divisor_pos i2 i0)) i0
  | Neg => interval_quot_dividend_from_divisor_half i2
             (ZInterval.meet i1 (interval_quot_solve_divisor_neg i2 i0)) i0
  | Across =>
      ZInterval.join_possibly_bottom
        (interval_quot_dividend_from_divisor_half i2
           (ZInterval.meet i1 (interval_quot_solve_divisor_neg i2 i0)) i0)
        (interval_quot_dividend_from_divisor_half i2
           (ZInterval.meet i1 (interval_quot_solve_divisor_pos i2 i0)) i0)
  end.

Definition backward_interval_quot_dividend (i2 i1 i0 : nb_interval) : interval :=
  interval_quot_dividend_refine (`i2) (`i1) (`i0).

(** The composed interface: each refinement computed independently, which is
    the shape the generic packaging lemma is stated on. *)
Definition impl_backward_interval_quot_unopt :=
  impl_backward_itv backward_interval_quot_dividend backward_interval_quot_divisor.

(** The extracted one, which computes the two sign halves **once** and builds
    both refinements from them. This is the whole reason the dividend's repair
    is free: it needs exactly the halves the divisor's refinement already is,
    so sharing them leaves the division count where the divisor alone put it —
    two on a sign-definite divisor, four on a straddling one — instead of
    doubling it.

    Equal to [_unopt] on the nose ([impl_backward_interval_quot_eq]), because
    both components branch on the same [classify] and each branch is the same
    pair of expressions with the halves named. *)
Definition impl_backward_interval_quot (i2 i1 i0 : nb_interval) : itv_binary_result :=
  match classify (`i1) with
  | Pos =>
      let Fp := ZInterval.meet (`i1) (interval_quot_solve_divisor_pos (`i2) (`i0)) in
      hoist_itv i2 i1 (interval_quot_dividend_from_divisor_half (`i2) Fp (`i0)) Fp
  | Neg =>
      let Fn := ZInterval.meet (`i1) (interval_quot_solve_divisor_neg (`i2) (`i0)) in
      hoist_itv i2 i1 (interval_quot_dividend_from_divisor_half (`i2) Fn (`i0)) Fn
  | Across =>
      let Fn := ZInterval.meet (`i1) (interval_quot_solve_divisor_neg (`i2) (`i0)) in
      let Fp := ZInterval.meet (`i1) (interval_quot_solve_divisor_pos (`i2) (`i0)) in
      hoist_itv i2 i1
        (ZInterval.join_possibly_bottom
           (interval_quot_dividend_from_divisor_half (`i2) Fn (`i0))
           (interval_quot_dividend_from_divisor_half (`i2) Fp (`i0)))
        (ZInterval.join_possibly_bottom Fn Fp)
  end.

(** * Backward [Z.land] / [Z.lor] / [Z.lxor]. See [BitOpBackwardTheory.v].

    Solve-then-meet — approximate the solve set, then meet it with the
    incoming operand — is best only when the solve set is exactly
    representable. That is why add and sub are exact ([interval_add_exact] /
    [interval_sub_exact] with [itv_meet_exact]) and why mul is not; for these
    three it fails twice over, since none of them is invertible and none of
    their solve sets is the forward image of anything already defined.

    These take the third route of [Abstraction.v] instead: rather than
    approximating a solve set and meeting it, the digit-DP of
    [BitOpBackwardOps.v] computes the hull of the *intersection* of the
    incoming operand with the solve set directly, one bit at a time, which is
    best ([impl_backward_interval_iand_most_precise] and its two twins).

    The names follow [API.v]'s [iand] / [ior] / [ixor] rather than the
    [Z]-level [land] / [lor] / [lxor].

    Cost: the DP is linear in the operands' bit width (about seven bits more
    than the widest finite bound), the per-bit work bounded by the 64 states
    of [BitFlags], and it stops as soon as the table empties.

    [refine_by] gains no precision here — the DP's answer is already inside
    the operand it refines ([itv_bitop_backward_below]); it is applied for the
    interface shape alone ([BackwardInterface.v]).

    One [solve] per operation, not two: both refinements come out of the same
    scan, so these go through [impl_backward_itv_pair] rather than
    [impl_backward_itv_solve]. *)

Definition solve_iand (i2 i1 i0 : nb_interval) : interval * interval :=
  BitOpBackwardOps.itv_bitop_backward_pair andb (`i2) (`i1) (`i0).

Definition solve_ior (i2 i1 i0 : nb_interval) : interval * interval :=
  BitOpBackwardOps.itv_bitop_backward_pair orb (`i2) (`i1) (`i0).

Definition solve_ixor (i2 i1 i0 : nb_interval) : interval * interval :=
  BitOpBackwardOps.itv_bitop_backward_pair xorb (`i2) (`i1) (`i0).

Definition impl_backward_interval_iand := impl_backward_itv_pair solve_iand.
Definition impl_backward_interval_ior := impl_backward_itv_pair solve_ior.
Definition impl_backward_interval_ixor := impl_backward_itv_pair solve_ixor.

(** * Backward [Z.eqb] and [Z.leb]. 
    See [EqbBackwardTheory.v] and [LeBackwardTheory.v].

    Note: a < b should be interpreted as !(a >= b) to have the best result.
    TODO: Make < instance and prove them best to make this explicit.

    The two predicates, whose third operand is a [nb_quadrivalent] rather
    than an [nb_interval]. 

    Both are plain meets, so both go through [refine_operand]. What each
    quadrivalent says:

    - [QTrue] on [c2 <= c1] bounds [c2] above by [h1] and [c1] below by [l2];
    - [QFalse] is [c1 < c2], so it bounds [c2] below by [l1 + 1] and [c1]
      above by [h2 - 1];
    - [QTop] says nothing, and refines nothing.

    Every [Z.leb] case is *exact*: the solve set is that interval on the nose,
    and every point of it is realised — a [c2 <= h1] by [c1 = max(c2, l1)],
    a [c2 >= l1 + 1] by [c1 = min(c2 - 1, h1)]. [Z.eqb] is the one that is
    only *best*: [QFalse] removes a single point, and an interval cannot hold
    a hole, so an [x] strictly inside the operand is lost
    ([backward_interval_eqb_not_exact]).

    [QBottom] cannot reach these through [nb_quadrivalent], but it is answered
    with [ZInterval.bottom] rather than folded into the [QTop] default: an
    unsatisfiable result *is* the empty refinement, and writing it that way
    keeps the functions sound on a raw [quadrivalent] should anything ever
    call them there.

    [bound_succ] / [bound_pred] are [ZInterval]'s ([ZInterval.v]): an infinity
    is its own successor, which is exactly "an absent bound stays absent". *)

Definition solve_leb_left (i2 i1 : nb_interval) (q0 : nb_quadrivalent) : interval :=
  match `q0 with
  | QTrue   => (WithTop.Top, snd (`i1))
  | QFalse  => (bound_succ (fst (`i1)), WithTop.Top)
  | QTop    => itv_top
  | QBottom => ZInterval.bottom
  end.

Definition solve_leb_right (i2 i1 : nb_interval) (q0 : nb_quadrivalent) : interval :=
  match `q0 with
  | QTrue   => (fst (`i2), WithTop.Top)
  | QFalse  => (WithTop.Top, bound_pred (snd (`i2)))
  | QTop    => itv_top
  | QBottom => ZInterval.bottom
  end.

(** [Z.eqb] is symmetric, so the right refinement is the left one on the
    swapped operands — including the [QFalse] case, where "the other operand
    is the singleton [{x}]" swaps with it. *)
Definition solve_eqb_left (i2 i1 : nb_interval) (q0 : nb_quadrivalent) : interval :=
  match `q0 with
  | QTrue   => `i1
  | QFalse  => match ZInterval.is_singleton (`i1) with
               | Some x => ZInterval.itv_remove_point (`i2) x
               | None   => itv_top
               end
  | QTop    => itv_top
  | QBottom => ZInterval.bottom
  end.

Definition solve_eqb_right (i2 i1 : nb_interval) (q0 : nb_quadrivalent) : interval :=
  solve_eqb_left i1 i2 q0.

Definition backward_interval_leb_left (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
  : interval := refine_by i2 (solve_leb_left i2 i1 q0).
Definition backward_interval_leb_right (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
  : interval := refine_by i1 (solve_leb_right i2 i1 q0).

Definition backward_interval_eqb_left (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
  : interval := refine_by i2 (solve_eqb_left i2 i1 q0).
Definition backward_interval_eqb_right (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
  : interval := refine_by i1 (solve_eqb_right i2 i1 q0).

Definition impl_backward_interval_leb :=
  impl_backward_itv_solve solve_leb_left solve_leb_right.

(** * Backward [Z.ltb], as [Z.leb] under negation. See [LeBackwardTheory.v].

    [Z.ltb c2 c1 = negb (Z.leb c1 c2)], so backward [<] is backward [<=] with
    the operands swapped *and* the two sides exchanged — refining [c2] in
    [c2 < c1] is refining the right operand of [c1 <= c2] — on the negated
    result. The negation is on the constructor, so no arithmetic is repeated
    and no new bound is computed.

    Doing it this way is what makes [<] *exact* like [<=]: an encoding such as
    [c2 <= c1 - 1] would be exact too, but it needs a bound arithmetic that
    [Top] does not have, and [c2 <= c1 /\ c2 <> c1] would lose the [QFalse]
    case to [Z.eqb]'s hole.

    The negation is [QuadrivalentOps.nb_abs_negb], the domain's own
    [abs_negb] retyped to [nb_quadrivalent]; there is no second negation
    here. *)

Definition solve_ltb_left (i2 i1 : nb_interval) (q0 : nb_quadrivalent) : interval :=
  solve_leb_right i1 i2 (nb_abs_negb q0).

Definition solve_ltb_right (i2 i1 : nb_interval) (q0 : nb_quadrivalent) : interval :=
  solve_leb_left i1 i2 (nb_abs_negb q0).

Definition backward_interval_ltb_left (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
  : interval := refine_by i2 (solve_ltb_left i2 i1 q0).
Definition backward_interval_ltb_right (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
  : interval := refine_by i1 (solve_ltb_right i2 i1 q0).

Definition impl_backward_interval_ltb :=
  impl_backward_itv_solve solve_ltb_left solve_ltb_right.
Definition impl_backward_interval_eqb :=
  impl_backward_itv_solve solve_eqb_left solve_eqb_right.

End Private.

#[local] Definition solve_add_left := Private.solve_add_left.
#[local] Definition solve_add_right := Private.solve_add_right.
#[local] Definition solve_sub_left := Private.solve_sub_left.
#[local] Definition solve_sub_right := Private.solve_sub_right.
#[local] Definition impl_backward_interval_add := Private.impl_backward_interval_add.
#[local] Definition impl_backward_interval_sub := Private.impl_backward_interval_sub.
#[local] Definition interval_quot_solve_divisor_split := Private.interval_quot_solve_divisor_split.
#[local] Definition interval_quot_dividend_from_divisor_half :=
  Private.interval_quot_dividend_from_divisor_half.
#[local] Definition interval_quot_dividend_refine := Private.interval_quot_dividend_refine.
#[local] Definition impl_backward_interval_quot := Private.impl_backward_interval_quot.
#[local] Definition solve_iand := Private.solve_iand.
#[local] Definition solve_ior := Private.solve_ior.
#[local] Definition solve_ixor := Private.solve_ixor.
#[local] Definition impl_backward_interval_iand := Private.impl_backward_interval_iand.
#[local] Definition impl_backward_interval_ior := Private.impl_backward_interval_ior.
#[local] Definition impl_backward_interval_ixor := Private.impl_backward_interval_ixor.
#[local] Definition solve_leb_left := Private.solve_leb_left.
#[local] Definition solve_leb_right := Private.solve_leb_right.
#[local] Definition solve_eqb_left := Private.solve_eqb_left.
#[local] Definition solve_eqb_right := Private.solve_eqb_right.
#[local] Definition backward_interval_leb_left := Private.backward_interval_leb_left.
#[local] Definition backward_interval_leb_right := Private.backward_interval_leb_right.
#[local] Definition impl_backward_interval_leb := Private.impl_backward_interval_leb.
#[local] Definition solve_ltb_left := Private.solve_ltb_left.
#[local] Definition solve_ltb_right := Private.solve_ltb_right.
#[local] Definition impl_backward_interval_ltb := Private.impl_backward_interval_ltb.
#[local] Definition impl_backward_interval_eqb := Private.impl_backward_interval_eqb.
