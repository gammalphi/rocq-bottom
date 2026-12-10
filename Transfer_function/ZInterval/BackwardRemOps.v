(** BackwardRemOps.v - Computational backward (refinement) transfer function for
   [Z.rem] on the ZInterval single-value abstraction. This is the executable
   core, extracted 1:1 to OCaml; the proofs are in [RemBackwardTheory.v].
   Split out of [ZIntervalBackwardOps.v] because backward rem is one of the
   largest backward operations.

    [Z.rem] is invertible in neither argument, so the "meet with the forward
    image of the inverse" route that add, sub and lxor take is closed. What
    replaces it is a fact about a *fixed* divisor: the image
    [{c2 rem c1 | c2 ∈ [l2,h2]}] is one or two intervals, computable in two
    [Z.rem] ([rem_img_pieces], below), so **feasibility of a single
    divisor is decidable in O(1) and exactly** — holes included. Both
    refinements follow from that:

    - the divisor solve set is [{c1 | c1 feasible}], and its hull is the first
      and last feasible [c1];
    - the dividend solve set is [⋃_{c1} B(c1)], where [B(c1)] is an arithmetic
      progression of intervals whose ends inside [[l2,h2]] snap out in one
      division ([rem_block_first] / [rem_block_last]).

    Unlike quot and mul, the dividend needs **no "refine the divisor first"
    repair**: its scan tests each [c1] for feasibility inherently, so an
    infeasible [c1] contributes no block and the union it hulls has no empty
    pieces. The condition of [itv_meet_is_alpha_covered] — every piece meets
    the operand — holds by construction rather than by pruning.

    **Why there is still a scan.** With [i2 = [N,N]], [i1 = [2,N-1]] and
    [i0 = [0,0]], a divisor is feasible exactly when it divides [N]: the best
    dividend refinement is [[N,N]] for composite [N] and ⊥ for prime [N], and
    the best divisor low bound is [N]'s least prime factor. So a *best*
    backward rem decides primality and exhibits a factorization, and no O(1)
    formula on six bounds does that. 

    What the O(1) detectors below buy is that the scan is rarely reached. The
    one that does the most work is the **spanning band**: every divisor
    [c1 <= h2 - l2 + 1] has image exactly [[0, c1-1]], so it is feasible iff
    [c1 >= l0 + 1] — with no arithmetic on the dividend at all. *)

(** ** The four scans.

    Each is a [Fixpoint] on [nat] fuel with its own early exit, and the two
    families **degrade differently on exhaustion**, which is the one place
    this shape must not be copied carelessly.

    The *divisor* scans only ever advance past candidates they have verified
    infeasible, so stopping early still yields a sound bound — the same
    invariant [mul_snap_out] runs on. The *dividend* scans accumulate a
    min/max **over** [c1]; stopping early would give the extremum of a
    subset, i.e. a low bound that is too *high*, which is unsound. They fall
    back to the safe floor/ceiling instead, exactly as the forward residual
    builder degrades to [[0,h1-1]]. *)

From Stdlib Require Import ZArith Lia.
Require Import
  base                       (* the [`x] notation for [proj1_sig] *)
  AbstractionCombination
  ZInterval.
Require Import Transfer_function.ZInterval.ZIntervalOps.
   (* [interval_opp] *)
Require Import Transfer_function.ZInterval.RemOps.
    (* [rem_min_fuel], the scan-fuel policy [rem_backward_fuel] shares. *)
From FastExtraction Require Import Fuel.
From FastExtraction Require Import ZPrimitives.
    (* [quot_non_zero] / [rem_non_zero], named for the typed divisors below. *)
Require Import Transfer_function.ZInterval.BackwardInterface.

Open Scope Z_scope.

Module Private.


(** *** The per-divisor image, as the one or two intervals it is.

    [rem_min_c1] and [rem_max_c1] in [RemOps.v] are the *extremes* of
    [{c2 rem c1 | c2 ∈ [l2,h2]}] for a positive divisor and a non-negative
    dividend range.  That is everything a *forward* transfer function needs,
    since it returns a hull anyway.  A backward one needs more: when the range
    wraps a multiple of [c1] the image is two intervals with a hole between
    them, and the hole is exactly what decides whether a divisor is feasible
    against an incoming result interval.

    So the image is stated here once, in full, and the two extremes are its
    min and max (proven in [RemBackwardTheory.v]) — which is why those
    definitions are left untouched and every existing forward proof keeps its
    shape.

    The divisor is typed positive ([Hc1 : 0 < c1]), the proof erases, and the
    division names the zarith primitive through [ZPrimitives] — the leaf has
    split off every other sign, so the fact is available by construction and
    no divisor branch clamps or guards.  All scans thread [Hc1] from the
    band low bound; the theory file states how each caller earns it
    ([rem_sp_lb_pos] on the magnitude of the divisor cut's negative half).

    Three cases, and the first subsumes an unbounded dividend:
    - the range spans a full residue system ([h2 - l2 >= c1 - 1], or [h2] is
      [Top]), so the image is all of [[0, c1-1]];
    - otherwise it lies within two consecutive multiples.  With
      [a := l2 rem c1] and [b := h2 rem c1], either [a <= b] and the image is
      [[a,b]], or the range crossed a multiple and the image is
      [[0,b] ∪ [a,c1-1]]. *)
Definition rem_img_pieces (l2 : Z) (h2 : WithTop.with_top Z) (c1 : Z)
                          (Hc1 : 0 < c1) : (Z * Z) * option (Z * Z) :=
  match h2 with
  | WithTop.Top => ((0, c1 - 1), None)
  | WithTop.NotTop h2 =>
      if c1 - 1 <=? h2 - l2 then ((0, c1 - 1), None)
      else
        let a := rem_non_zero l2 c1 (strictly_positive_non_zero c1 Hc1) in
        let b := rem_non_zero h2 c1 (strictly_positive_non_zero c1 Hc1) in
        if a <=? b then ((a, b), None) else ((0, b), Some (a, c1 - 1))
  end.

(** Does a piece meet the incoming result interval [[l0, h0]]?  [h0] may be
    [Top]; [l0] is always a [Z], because the dividend split clamps the result
    to the sign half it is solving and a clamped bound is never [Top]. *)
Definition rem_piece_meetsb (l0 : Z) (h0 : WithTop.with_top Z) (p : Z * Z) : bool :=
  let (lo, hi) := p in
  (l0 <=? hi) && match h0 with
                 | WithTop.Top => true
                 | WithTop.NotTop h0 => lo <=? h0
                 end.

(** The feasibility test the backward scans step on: is there a dividend in
    [[l2,h2]] whose remainder modulo [c1] lands in [[l0,h0]]?  Exact, and two
    [Z.rem] wide. *)
Definition rem_img_meetsb (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                          (h0 : WithTop.with_top Z) (Hc1 : 0 < c1) : bool :=
  let (p, q) := rem_img_pieces l2 h2 c1 Hc1 in
  rem_piece_meetsb l0 h0 p
  || match q with Some r => rem_piece_meetsb l0 h0 r | None => false end.

(** The top of the residue window a divisor [c1] admits: remainders modulo
    [c1] never reach [c1], so the incoming [[l0,h0]] is capped there.  A [Top]
    [h0] caps at [c1-1] and nowhere else, which is why this is the only place
    the unbounded case needs naming. *)
Definition rem_window_hi (c1 : Z) (h0 : WithTop.with_top Z) : Z :=
  match h0 with
  | WithTop.Top => c1 - 1
  | WithTop.NotTop h0 => Z.min h0 (c1 - 1)
  end.

(** The dividends a *fixed* divisor [c1] sends into [[l0,h0]] form an
    arithmetic progression of intervals, [k*c1 + [l0, rem_window_hi]].  These
    are its first and last elements inside [[l2,h2]], each one division wide,
    and [None] when the progression misses the range entirely — which is
    exactly when [c1] is infeasible.

    [Z.quot] and [Z.rem] agree with floor division here: [l2] and [h2] are
    non-negative and [c1] is positive, the leaf having already split off every
    other sign.  As everywhere, [c1] is typed positive and the division names
    the primitive. *)
Definition rem_block_first (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                           (h0 : WithTop.with_top Z) (Hc1 : 0 < c1) : option Z :=
  let H := rem_window_hi c1 h0 in
  if H <? l0 then None
  else
    let nzc1 := strictly_positive_non_zero c1 Hc1 in
    let q := quot_non_zero l2 c1 nzc1 in
    let r := rem_non_zero l2 c1 nzc1 in
    let c2 := if r <? l0 then q * c1 + l0
              else if H <? r then (q + 1) * c1 + l0
              else l2 in
    match h2 with
    | WithTop.Top => Some c2
    | WithTop.NotTop h2 => if c2 <=? h2 then Some c2 else None
    end.

Definition rem_block_last (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                          (h0 : WithTop.with_top Z) (Hc1 : 0 < c1) : option Z :=
  let H := rem_window_hi c1 h0 in
  if H <? l0 then None
  else
    match h2 with
    | WithTop.Top => None          (* no last element: the blocks run forever *)
    | WithTop.NotTop h2 =>
        let nzc1 := strictly_positive_non_zero c1 Hc1 in
        let q := quot_non_zero h2 c1 nzc1 in
        let r := rem_non_zero h2 c1 nzc1 in
        let c2 := if H <? r then q * c1 + H
                  else if r <? l0 then (q - 1) * c1 + H
                  else h2 in
        if l2 <=? c2 then Some c2 else None
    end.

(** Smallest feasible divisor at or above [c1], not looking past [hi].
    Returns [hi + 1] when the range holds none, which makes the divisor
    interval γ-empty and is reported once as [Bot] by [hoist_itv].

    Like everything here, the scans carry the divisor's positivity in their
    types.  The two *ascending* ones take it on the current candidate
    ([Hc1 : 0 < c1]) and pass the successor fact on; fuel 0 returns without
    dividing.  The two *descending* ones cannot: stepping down from [c1 = 1]
    visits [0], where [0 < c1 - 1] is false, but the scan at [0] exits on its
    own test before ever dividing, so what they need is a positive *floor*
    ([Hlo : 0 < lo]) -- the candidate is above it in every branch that
    divides, which the exit test's failure gives.  As in [RemOps.v], every
    step from those facts to what the divisions want is linear arithmetic on
    the bounds, so it is written [_] and left to [Program]; the tactic below
    discharges the lot, and the proofs are [Prop] and erase. *)
#[local] Obligation Tactic := intros; cbn in *; lia.

(* [Program]'s own case compilation would decorate every [match] below with
   the equation between the scrutinee and the branch pattern, which changes
   the definition's shape and defeats the plain [case:] the theory's bridges
   do.  We only want the holes filled, so: ordinary matches. *)
#[local] Unset Program Cases.

Program Fixpoint rem_div_scan_lo (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                 (l0 : Z) (h0 : WithTop.with_top Z)
                                 (c1 hi : Z) (Hc1 : 0 < c1) {struct fuel} : Z :=
  match fuel with
  | Fuel.Stop => c1
  | Fuel.More k =>
      if hi <? c1 then c1
      else if rem_img_meetsb l2 h2 c1 l0 h0 Hc1 then c1
      else rem_div_scan_lo k l2 h2 l0 h0 (c1 + 1) hi _
  end.

(** Largest feasible divisor at or below [c1], not looking past [lo]. *)
Program Fixpoint rem_div_scan_hi (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                 (l0 : Z) (h0 : WithTop.with_top Z)
                                 (c1 lo : Z) (Hlo : 0 < lo) {struct fuel} : Z :=
  match fuel with
  | Fuel.Stop => c1
  | Fuel.More k =>
      match Z_lt_dec c1 lo with
      | left Hlt => c1
      | right Hge =>
          if rem_img_meetsb l2 h2 c1 l0 h0 _ then c1
          else rem_div_scan_hi k l2 h2 l0 h0 (c1 - 1) lo Hlo
      end
  end.

Definition rem_acc_min (acc v : option Z) : option Z :=
  match v with
  | None => acc
  | Some x => Some match acc with None => x | Some a => Z.min a x end
  end.

Definition rem_acc_max (acc v : option Z) : option Z :=
  match v with
  | None => acc
  | Some x => Some match acc with None => x | Some a => Z.max a x end
  end.

(** The smallest dividend any divisor in [[c1, hi]] admits. [floor] is
    [max(l2, l0)], which no block can undercut ([c2 rem c1 <= c2] on a
    non-negative dividend), so reaching it ends the scan; [None] means no
    divisor in the range admits any dividend at all. *)
Program Fixpoint rem_dvd_scan_lo (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                 (l0 : Z) (h0 : WithTop.with_top Z)
                                 (c1 hi : Z) (floor : Z) (Hc1 : 0 < c1)
                                 (acc : option Z) {struct fuel} : option Z :=
  match fuel with
  | Fuel.Stop => Some floor
  | Fuel.More k =>
      if hi <? c1 then acc
      else
        let acc' := rem_acc_min acc (rem_block_first l2 h2 c1 l0 h0 Hc1) in
        if match acc' with Some a => a =? floor | None => false end then acc'
        else rem_dvd_scan_lo k l2 h2 l0 h0 (c1 + 1) hi floor _ acc'
  end.

(** The largest dividend any divisor in [[lo, c1]] admits, ceiling [h2].
    Descending, so it is the floor ([Hlo : 0 < lo]) that is typed, like
    [rem_div_scan_hi] above. *)
Program Fixpoint rem_dvd_scan_hi (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                 (l0 : Z) (h0 : WithTop.with_top Z)
                                 (c1 lo : Z) (ceil : Z) (Hlo : 0 < lo)
                                 (acc : option Z) {struct fuel} : option Z :=
  match fuel with
  | Fuel.Stop => Some ceil
  | Fuel.More k =>
      match Z_lt_dec c1 lo with
      | left Hlt => acc
      | right Hge =>
          let acc' := rem_acc_max acc (rem_block_last l2 h2 c1 l0 h0 _) in
          if match acc' with Some a => a =? ceil | None => false end then acc'
          else rem_dvd_scan_hi k l2 h2 l0 h0 (c1 - 1) lo ceil Hlo acc'
      end
  end.

(** How far the scans may run. A **policy**, for the reason the section header
    gives, and the same constant the forward scans use
    ([rem_min_fuel] / [rem_max_fuel], [RemOps.v]). Held equal by
    construction, so it needs no pin of its own. Running out is sound
    at any value, so this only ever costs precision. *)
Definition rem_backward_fuel : Fuel.t := RemOps.rem_min_fuel.

(** ** The leaf: non-negative dividend, positive divisor, non-negative result.

    Everything above is reached through the two sign splits below, which is
    what makes the [Top] handling tractable: after them every *low* bound is
    finite — a divisor magnitude half starts at [1], a dividend half at [0] —
    so only [h2], [h1] and [h0] can be [Top], and each has a rule rather than
    a detector cascade of its own. *)

(** Is this upper bound strictly below [v]?  [Top] never is. *)
Definition rem_bwd_hi_ltb (h : WithTop.with_top Z) (v : Z) : bool :=
  match h with WithTop.Top => false | WithTop.NotTop x => x <? v end.

Definition rem_bwd_bot : interval * interval := (ZInterval.bottom, ZInterval.bottom).

(** Does the dividend range meet the result range?  Every divisor strictly
    above the dividend leaves it alone, so they are all feasible together and
    this one test settles them. *)
Definition rem_bwd_meets (l2 : Z) (h2 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) : bool :=
  match ZInterval.meet_ub h2 h0 with
  | WithTop.Top => true
  | WithTop.NotTop v => Z.max l2 l0 <=? v
  end.

(** The divisor's low bound.  The spanning band answers it in O(1): every
    divisor at most [h2 - l2 + 1] has image exactly [[0, c1-1]], hence is
    feasible iff it is at least [l0 + 1].  Only when the band is empty -- the
    whole divisor range is non-spanning -- is there anything to scan, and then
    the dividend is bounded, so the scan's limit is finite.

    Both branches read the band bottom through [lo := max 1 (max l1 (l0+1))]:
    the clamp to [1] makes [lo >= 1] hold unconditionally, so the scan's
    [0 < c1] is established by construction and [rem_bwd_d1lo_pos] below is
    hypothesis-free.  On the reachable domain the clamp is a no-op -- the
    divisor cut has already clamped [l1 >= 1] and the result [l0 >= 0], so
    the band bottom itself is [>= 1]; below [1] the divisor interval is
    γ-unreachable, so what the clamp adds there is never read. That is the
    [log2_clamped] pattern: the precondition is discharged where the value is
    built, not threaded through every caller. *)
Program Definition rem_bwd_d1lo (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                 (l1 : Z) (h1 : WithTop.with_top Z)
                                 (l0 : Z) (h0 : WithTop.with_top Z) : Z :=
  let lo := Z.max 1 (Z.max l1 (l0 + 1)) in
  let band_hi := match h2 with
                 | WithTop.Top => h1
                 | WithTop.NotTop H2 =>
                     ZInterval.meet_ub h1 (WithTop.NotTop (H2 - l2 + 1))
                 end in
  if match band_hi with
     | WithTop.Top => true
     | WithTop.NotTop v => lo <=? v
     end
  then lo
  else match h2 with
       | WithTop.Top => lo         (* unreachable: the band always fires here *)
       | WithTop.NotTop H2 =>
           let cap := match h1 with
                      | WithTop.Top => H2 + 1
                      | WithTop.NotTop H1 => Z.min H1 (H2 + 1)
                      end in
           rem_div_scan_lo fuel l2 h2 l0 h0 lo cap _
       end.

(** Structural, no arithmetic on the operands: the ascending scan never
    returns below its start.  Load-bearing here -- [rem_bwd_d1lo_pos] reads
    the scan branch through it -- and restated by [RemBackwardTheory.v]'s
    facts of the same names, so this is the one definition of the fact. *)
Lemma rem_div_scan_lo_lb (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c1 hi : Z)
                         (Hc1 : 0 < c1) :
  c1 <= rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1.
Proof.
  revert c1 Hc1. induction fuel as [|k IH]; intros c Hc.
  - cbn [rem_div_scan_lo]. lia.
  - cbn [rem_div_scan_lo]. destruct (Z.ltb_spec hi c) as [Hlt|Hge]; [lia|].
    destruct (rem_img_meetsb l2 h2 c l0 h0 Hc) eqn:E; [lia|].
    transitivity (c + 1); [lia|].
    (* [apply IH] unifies its [Hc] slot with the obligation term the body has
       already baked, so no side goal survives. *)
    apply IH.
Qed.

(** The divisor's low bound is positive.  The clamp makes it so outright, and
    the scan branch reads it off the start [lo], which [Z.max 1 _] pins:
    [rem_div_scan_lo_lb] says the scan never returns below its start. *)
Lemma rem_bwd_d1lo_pos (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                       (l1 : Z) (h1 : WithTop.with_top Z)
                       (l0 : Z) (h0 : WithTop.with_top Z) :
  0 < rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0.
Proof.
  unfold rem_bwd_d1lo.
  destruct h2 as [|H2].
  - destruct (match h1 with
              | WithTop.Top => true
              | WithTop.NotTop v => Z.max 1 (Z.max l1 (l0 + 1)) <=? v
              end); lia.
  - destruct (match ZInterval.meet_ub h1 (WithTop.NotTop (H2 - l2 + 1)) with
              | WithTop.Top => true
              | WithTop.NotTop v => Z.max 1 (Z.max l1 (l0 + 1)) <=? v
              end) eqn:Hband; [|].
    + lia.
    + destruct h1 as [|H1]; cbn [ZInterval.meet_ub].
      * pose proof (rem_div_scan_lo_lb fuel l2 (WithTop.NotTop H2) l0 h0
                      (Z.max 1 (Z.max l1 (l0 + 1))) (H2 + 1)
                      (rem_bwd_d1lo_obligation_1 l1 l0)). lia.
      * pose proof (rem_div_scan_lo_lb fuel l2 (WithTop.NotTop H2) l0 h0
                      (Z.max 1 (Z.max l1 (l0 + 1))) (Z.min H1 (H2 + 1))
                      (rem_bwd_d1lo_obligation_1 l1 l0)). lia.
Qed.

(** The divisor's high bound.  Three O(1) answers before any scan: an
    unbounded dividend makes every divisor span; a divisor range no wider than
    a block is entirely spanning; and a divisor above the dividend is feasible
    exactly when the dividend range meets the result range -- which, read the
    other way, caps the scan at [h2] when it does not. *)
Definition rem_bwd_d1hi_at (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                           (h1 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z)
                           (d1lo : Z) (Hd1lo : 0 < d1lo) : WithTop.with_top Z :=
  let meets := rem_bwd_meets l2 h2 l0 h0 in
  match h2 with
  | WithTop.Top => h1
  | WithTop.NotTop H2 =>
      match h1 with
      | WithTop.Top =>
          if meets then WithTop.Top
          else WithTop.NotTop (rem_div_scan_hi fuel l2 h2 l0 h0 H2 d1lo Hd1lo)
      | WithTop.NotTop H1 =>
          if H1 <=? H2 - l2 + 1 then WithTop.NotTop H1
          else if andb meets (H2 <? H1) then WithTop.NotTop H1
          else WithTop.NotTop
                 (rem_div_scan_hi fuel l2 h2 l0 h0
                    (if meets then H1 else Z.min H1 H2) d1lo Hd1lo)
      end
  end.

(** [rem_bwd_d1hi] needs the divisor's low bound, and so do both refinements
    below, so it takes it as an argument and this names the instance that
    recomputes it. Every lemma in [RemBackwardTheory.v] is stated on this one;
    [rem_bwd_leaf] uses the [_at] form and passes one shared [d1lo]. Equal by
    definition, so the two views never have to be reconciled. *)
Definition rem_bwd_d1hi (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                        (l1 : Z) (h1 : WithTop.with_top Z)
                        (l0 : Z) (h0 : WithTop.with_top Z) : WithTop.with_top Z :=
  rem_bwd_d1hi_at fuel l2 h2 h1 l0 h0 (rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0)
                  (rem_bwd_d1lo_pos fuel l2 h2 l1 h1 l0 h0).

Definition rem_bwd_div_at (d1lo : Z) (d1hi : WithTop.with_top Z) : interval :=
  (WithTop.NotTop d1lo, d1hi).

Definition rem_bwd_div (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                       (l1 : Z) (h1 : WithTop.with_top Z)
                       (l0 : Z) (h0 : WithTop.with_top Z) : interval :=
  rem_bwd_div_at (rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0)
                 (rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0).

(** The dividend, against the divisor range already refined.

    One O(1) rule first: a divisor with [l0 = 0] and [c1 - 1 <= h0] has the
    whole of [[0, c1-1]] for a residue window, so it admits *every* dividend
    and nothing is learned.  In a fixpoint -- a wide result, a small divisor --
    that is the common case.

    Otherwise two scans over the divisor, each with its own early exit: the
    floor [max(l2, l0)] no block can undercut, the ceiling [h2] none can
    exceed.  Divisors past [dcap] all behave alike (above the dividend every
    remainder is the dividend itself), so one stands in for them all and the
    scans need no infinite limit. *)
Definition rem_bwd_dvd_at (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                          (l0 : Z) (h0 : WithTop.with_top Z)
                          (d1lo : Z) (Hd1lo : 0 < d1lo)
                          (d1hi : WithTop.with_top Z) : interval :=
  let Hc1 : 0 < d1lo := Hd1lo in
  if andb (l0 =? 0) match h0 with
                    | WithTop.Top => true
                    | WithTop.NotTop v => d1lo <=? v + 1
                    end
  then (WithTop.NotTop l2, h2)
  else
    let floor := Z.max l2 l0 in
    (* [floor] is always a sound dividend low bound: [l2 <= c2] and
       [l0 <= rem(c2,c1) <= c2], so [floor <= c2].  The scans only tighten it
       upward. *)
    match h2 with
    | WithTop.Top =>
        (* An unbounded dividend has no divisor "above the dividend", but it
           has a cap all the same.  Past [max(l2, h0) + 1] every divisor sees
           the whole of [[l0,h0]] as its window, and a block's first element
           is then either [max(l2,l0)] -- the same for all of them -- or
           [c1 + l0], which only grows.  So the smallest dividend is found at
           or below that cap, and the cap is *exact* rather than merely sound.
           The floor alone is **not** the answer, which is what the old
           unconditional [(floor, Top)] got wrong: the solutions of
           [[10,+inf) rem [7,7] = [0,0]] start at 14, not at 10.  Upward the
           blocks run forever, so the high is [Top] outright. *)
        let hcap := match h0 with
                    | WithTop.Top => Z.max l2 l0
                    | WithTop.NotTop H0 => Z.max l2 H0
                    end in
        let scap := Z.max d1lo
                      match d1hi with
                      | WithTop.Top => hcap + 1
                      | WithTop.NotTop v => Z.min v (hcap + 1)
                      end in
        match rem_dvd_scan_lo fuel l2 WithTop.Top l0 h0 d1lo scap floor Hc1 None with
        | Some lov => (WithTop.NotTop lov, WithTop.Top)
        | None => ZInterval.bottom
        end
    | WithTop.NotTop H2 =>
        let dcap := H2 + 1 in
        let scap := match d1hi with
                    | WithTop.Top => dcap
                    | WithTop.NotTop v => Z.min v dcap
                    end in
        let lov := rem_dvd_scan_lo fuel l2 h2 l0 h0 d1lo scap floor Hc1 None in
        let hiv := rem_dvd_scan_hi fuel l2 h2 l0 h0 scap d1lo H2 Hc1 None in
        match lov, hiv with
        | Some lov, Some hiv => (WithTop.NotTop lov, WithTop.NotTop hiv)
        | _, _ =>
            (* No feasible divisor in [[d1lo, scap]]: every feasible divisor
               (if any) sits above the dividend top, where the remainder is
               the dividend itself.  Such divisors exist exactly when the
               divisor range's high bound [d1hi] lies above [H2], and they are
               feasible exactly when the dividend range meets the result range
               -- in which case the feasible dividends are precisely that
               intersection, low [floor], high [meet_ub H2 h0].  If no divisor
               above [H2] exists the answer is a contradiction.  (This is the
               case the old unconditional [bottom] got wrong: a divisor above
               the dividend is feasible whenever the two ranges meet, so an
               empty scan does not mean there is no solution.) *)
            let above := match d1hi with
                         | WithTop.Top => true
                         | WithTop.NotTop v => Z.ltb H2 v
                         end in
            if andb above (rem_bwd_meets l2 h2 l0 h0)
            then (WithTop.NotTop floor, ZInterval.meet_ub (WithTop.NotTop H2) h0)
            else ZInterval.bottom
        end
    end.

(** The instance that recomputes the divisor bounds, which is the form every
    lemma in [RemBackwardTheory.v] is stated on. [rem_bwd_leaf] uses the [_at]
    form instead: without the sharing [rem_bwd_d1lo] is evaluated **four
    times** per leaf and [rem_bwd_d1hi] twice — [rem_bwd_d1hi] needs [d1lo],
    and both [rem_bwd_div] and [rem_bwd_dvd] need both — and each of them can
    run a scan up to [rem_backward_fuel]. Equal by definition, so the sharing
    costs the theory nothing. *)
Definition rem_bwd_dvd (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                       (l1 : Z) (h1 : WithTop.with_top Z)
                       (l0 : Z) (h0 : WithTop.with_top Z) : interval :=
  let d1lo := rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 in
  rem_bwd_dvd_at fuel l2 h2 l0 h0 d1lo
    (rem_bwd_d1lo_pos fuel l2 h2 l1 h1 l0 h0)
    (rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0).

(** The leaf, in case order — three O(1) guards, then the two refinements:

    - [h1 < l0+1]  contradiction: every remainder satisfies [l0 <= r < c1 <= h1].
    - [h2 < l0]    contradiction: every remainder satisfies [l0 <= r <= c2 <= h2].
    - [h2 < l1]    a divisor strictly above the dividend leaves it alone,
                   [c2 rem c1 = c2] — exact, and it removes the only case
                   where a scan would start above its own limit.
    - divisor      [rem_bwd_d1lo] / [rem_bwd_d1hi_at] hull the feasible [c1]
                   ([rem_bwd_div_at]).
    - dividend     [rem_bwd_dvd_at] hulls [⋃ B(c1)] over the feasible [c1].

    A contradiction is reported on *both* operands — the two refinements are
    the two projections of one relation, so they are empty together, which is
    what [Backward.pair] then hoists into a single [Bot]. *)
Definition rem_bwd_leaf (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                        (l1 : Z) (h1 : WithTop.with_top Z)
                        (l0 : Z) (h0 : WithTop.with_top Z)
  : interval * interval :=
  (* Every remainder is [< c1 <= h1] and [<= c2 <= h2]. *)
  if rem_bwd_hi_ltb h1 (l0 + 1) then rem_bwd_bot
  else if rem_bwd_hi_ltb h2 l0 then rem_bwd_bot
  (* A divisor strictly above the dividend leaves it alone: [c2 rem c1 = c2].
     Exact, and it removes the only case where a scan would start above its
     own limit. *)
  else if rem_bwd_hi_ltb h2 l1 then
    (if rem_bwd_meets l2 h2 l0 h0
     then ((WithTop.NotTop (Z.max l2 l0), ZInterval.meet_ub h2 h0),
           (WithTop.NotTop l1, h1))
     else rem_bwd_bot)
  else
    (* The divisor bounds, computed **once**. Spelling the leaf out on the
       [_at] forms is the whole optimisation: [rem_bwd_div] and [rem_bwd_dvd]
       each recompute both, and [rem_bwd_d1hi] recomputes [d1lo] again, so the
       naive composition runs [rem_bwd_d1lo] four times and [rem_bwd_d1hi]
       twice — each a possible [rem_backward_fuel] scan, and this leaf is
       reached four times through the two sign splits. *)
    let d1lo := rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 in
    let d1hi := rem_bwd_d1hi_at fuel l2 h2 h1 l0 h0 d1lo
                  (rem_bwd_d1lo_pos fuel l2 h2 l1 h1 l0 h0) in
    let div := rem_bwd_div_at d1lo d1hi in
    if ZInterval.non_bottomb div
    then let dvd := rem_bwd_dvd_at fuel l2 h2 l0 h0 d1lo
                       (rem_bwd_d1lo_pos fuel l2 h2 l1 h1 l0 h0) d1hi in
         if ZInterval.non_bottomb dvd then (dvd, div) else rem_bwd_bot
    else rem_bwd_bot.

(** The leaf on intervals. The three low bounds are always finite where this
    is called — the sign splits clamp them ([clamp_lower_bound] never yields
    [Top]) — so the other branch is unreachable, and returns the operands
    unrefined, which is sound whatever reaches it. *)
Definition rem_bwd_leaf_itv (fuel : Fuel.t) (i2 M i0 : interval) : interval * interval :=
  match i2, M, i0 with
  | (WithTop.NotTop l2, h2), (WithTop.NotTop l1, h1), (WithTop.NotTop l0, h0) =>
      rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0
  | _, _, _ => (i2, M)
  end.

(** ** The two sign splits.

    The forward pair ([rem_split_dividend] / [rem_split_divisor],
    [RemOps.v]) is the shape, not the code: a backward step has to carry
    the result interval in and the refinement back out, and each direction
    negates something the forward one does not. *)

(** The dividend cut, at [0] rather than ∓1 because [Z.rem 0 d = 0] has to land
    somewhere. [Z.rem (-c) d = -(Z.rem c d)], so the negative half is solved on
    the negated dividend and the answer negated back.

    The remainder carries the *dividend's* sign, so each half sees only the
    part of [i0] with that sign. Clamping it is what makes the leaf's
    "non-negative result" precondition true, and an empty clamp rules the half
    out — a positive dividend cannot produce a negative remainder. *)
Definition rem_bwd_dividend_split (fuel : Fuel.t) (i2 M i0 : interval)
  : interval * interval :=
  let n := ZInterval.itv_negative_or_zero_part i2 in
  let p := ZInterval.itv_positive_or_zero_part i2 in
  let jn := ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i0) in
  let jp := ZInterval.itv_positive_or_zero_part i0 in
  let rn := if andb (ZInterval.non_bottomb n) (ZInterval.non_bottomb jn)
            then let r := rem_bwd_leaf_itv fuel (ZIntervalOps.interval_opp n) M jn in
                 (ZIntervalOps.interval_opp (fst r), snd r)
            else rem_bwd_bot in
  let rp := if andb (ZInterval.non_bottomb p) (ZInterval.non_bottomb jp)
            then rem_bwd_leaf_itv fuel p M jp
            else rem_bwd_bot in
  (ZInterval.join_possibly_bottom (fst rn) (fst rp),
   ZInterval.join_possibly_bottom (snd rn) (snd rp)).

(** The divisor cut, at ∓1 — which is also the cut that removes the zero
    divisors [collecting_rem] discards, so a [{0}] divisor leaves both halves
    γ-empty and the step reports [Bot]. [Z.rem c (-d) = Z.rem c d], so the
    negative half is solved on its magnitude; unlike the forward direction,
    the *refinement* it produces is about the magnitude and has to be negated
    back out. *)
Definition rem_bwd_divisor_split (fuel : Fuel.t) (i2 i1 i0 : interval)
  : interval * interval :=
  let n := ZInterval.itv_strictly_negative_part i1 in
  let p := ZInterval.itv_strictly_positive_part i1 in
  let rn := if ZInterval.non_bottomb n
            then let r := rem_bwd_dividend_split fuel i2 (ZIntervalOps.interval_opp n) i0 in
                 (fst r, ZIntervalOps.interval_opp (snd r))
            else rem_bwd_bot in
  let rp := if ZInterval.non_bottomb p
            then rem_bwd_dividend_split fuel i2 p i0
            else rem_bwd_bot in
  (ZInterval.join_possibly_bottom (fst rn) (fst rp),
   ZInterval.join_possibly_bottom (snd rn) (snd rp)).

(** Both refinements, met with their operands. The meet is what makes
    [_lower_bound] hold on the nose — [⊑[itv]] is the pointwise bound order and
    does not see γ-emptiness, so a raw ⊥ escaping a guard would fail it against
    some operands and pass against others by accident of where they sit. *)
Definition rem_bwd_pair_at (fuel : Fuel.t) (i2 i1 i0 : nb_interval)
  : interval * interval :=
  let r := rem_bwd_divisor_split fuel (`i2) (`i1) (`i0) in
  (ZInterval.meet (`i2) (fst r), ZInterval.meet (`i1) (snd r)).

Definition rem_bwd_pair := rem_bwd_pair_at rem_backward_fuel.

Definition backward_interval_rem_dividend (i2 i1 i0 : nb_interval) : interval :=
  fst (rem_bwd_pair i2 i1 i0).

Definition backward_interval_rem_divisor (i2 i1 i0 : nb_interval) : interval :=
  snd (rem_bwd_pair i2 i1 i0).

Definition impl_backward_interval_rem :=
  impl_backward_itv backward_interval_rem_dividend backward_interval_rem_divisor.

End Private.

#[local] Definition rem_bwd_pair := Private.rem_bwd_pair.
#[local] Definition backward_interval_rem_dividend := Private.backward_interval_rem_dividend.
#[local] Definition backward_interval_rem_divisor := Private.backward_interval_rem_divisor.
#[local] Definition impl_backward_interval_rem := Private.impl_backward_interval_rem.
