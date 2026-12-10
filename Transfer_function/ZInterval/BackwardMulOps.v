(* BackwardMulOps.v - Computational backward (refinement) transfer function for
   [Z.mul] on the ZInterval single-value abstraction. This is the executable
   core, extracted 1:1 to OCaml; the proofs are in [MulBackwardTheory.v].

   Split out of [ZIntervalBackwardOps.v] because backward mul is the largest
   backward operation — its scan machinery (§1-§4 below) is half the file.
   The low-level refinement interface it shares with the other backward
   operations lives in [BackwardInterface.v]. *)

From Stdlib Require Import ZArith Lia.
From FastExtraction Require Import Fuel.
Import Fuel.Notations.
From FastExtraction Require Import ZPrimitives.   (* [fdiv_non_zero] / [cdiv_non_zero], for mul *)
Require Import
  base (* the [`x] notation for [proj1_sig] *)
  AbstractionCombination
  ZInterval.
Require Import Transfer_function.ZInterval.ZIntervalOps.   (* [interval_opp] *)
Require Import Transfer_function.ZInterval.BackwardInterface.

Open Scope Z_scope.

Module Private.
(** * Backward [Z.mul]. See [MulBackwardTheory.v].

    Unlike backward add/sub, [Z.mul] is not invertible, so the backward
    refinement is not exact: it is best only when its scan's fuel is large
    enough to cover the operand ([backward_interval_mul_right_best],
    [MulBackwardTheory.v]). The construction splits on the multiplier [c2].

    The case [c2 = 0] is exact. A zero multiplier admits every partner [c1],
    so the operand is returned unchanged ([mul_solve_is_top], §1).

    The case [c2 <> 0] is the interesting one. The multiplier [c2] is drawn
    from [i2]; for a fixed [c2], the set of partners [c1] (drawn from [i1])
    such that [c1 * c2 ∈ γ i0] is an interval — a *block* [B(c2)], with no
    holes (§1 defines it precisely). The full solve set for [i1] is the
    union of these blocks as [c2] ranges over a sign half of [i2] (its
    strictly positive or strictly negative part). Both ends of [B(c)] are
    monotone in [c], so the hull of the union over a sign half is the hull
    of the blocks at that half's two endpoints. The whole construction
    therefore reduces to placing those two endpoints in [i2].

    Each endpoint is improved in two stages of increasing cost:

<<
      stage 1  by division      §2   two divisions, no fuel, no search
      stage 2  by multiplicity  §3   a fuelled scan, one test per candidate
>>

    Write [low0/high0] for the bounds of [i0]. The multiplier [c2] ranges
    over a sign half of [i2], and [c2] reaches [i1] only when its block
    [B(c2) = [⌈low0/c2⌉, ⌊high0/c2⌋]] meets it. The two stages refine the
    same hull — the hull of the blocks at the half's two endpoints — over
    progressively smaller multiplier sets: Stage 1 takes the half's raw
    endpoints, Stage 2 its feasible extremes, and the hull shrinks at each
    step. The running example is [i2 = [1,10]], [i1 = [2,4]], [i0 = [10,10]],
    for which the block of a multiplier [c2 ∈ i2] is
    [B(c2) = [⌈10/c2⌉, ⌊10/c2⌋]].

    Stage 1 determines whether the block [B(c)] can reach [i1] at all.
    By monotonicity, the multipliers that cannot are extremal — the
    smallest of the half, whose blocks sit beyond [i1], or the largest,
    whose blocks fall short of it — and never interior. Each end of the
    half is thus decided by a single division, and the two cuts leave the
    contiguous middle. In the example, [B(1) = [10,10]] sits beyond [i1]
    and [B(10) = [1,0]] falls short, so both ends go: two divisions —
    [⌈10/c2⌉ <= 4] raises the low end to [3], and [⌊10/c2⌋ >= 2] lowers
    the high end to [5] — leave the half [[3,5]]. Its hull is
    [hull(B(3), B(5)) = hull([3,4], [2,2]) = [2,4]].

    Stage 2 determines whether the block [B(c)] is empty, i.e. whether [c]
    has a multiple in [γ i0]. These failures are scattered throughout the
    half rather than concentrated at its ends, which is why they require a
    scan and not a division: feasibility is not monotone in [c], so there is
    no binary search either. An unconditionally exact backward [Z.mul] would
    subsume integer factorization — [i0 = [N,N]] with [i1 = i2 = [2,N-1]]
    makes the low bound of the answer the smallest non-trivial divisor of
    [N] — so the scan carries a fuel budget, fixed by a policy constant.
    Running out is sound: the scan stops at a magnitude it has just
    certified infeasible, so it never crosses a feasible one. But bestness
    is a statement about a large enough fuel, not about the extracted
    default: there are operand triples where the default budget
    ([mul_snap_fuel = 8192]) is exhausted before the scan reaches the true
    feasible extremes, and the result is sound without being best
    ([backward_interval_mul_not_best_at_default_fuel],
    [MulBackwardTheory.v]).

    In the example, Stage 1 has left the half [[3,5]], but only [5] divides
    [10]: [B(3) = [4,3]] and [B(4) = [3,2]] are γ-empty, and their bounds
    have leaked into the Stage-1 hull (the [4] and the [3]). The scan walks
    inward from the low end — [3] infeasible, [4] infeasible, [5] feasible
    — snaps the endpoint to [5], and the hull collapses from [[2,4]] to
    [[2,2]] = [B(5)]. Two divisions removed eight multipliers; the scan
    removed the two the division could not reach. Here the fuel is ample
    and the scan is exact. The not-best witness
    ([backward_interval_mul_not_best_at_default_fuel]) is the same shape
    scaled up: [i0 = [N,N]] with [N = 53 406 121] prime, [i2 = [0,N]],
    [i1 = [-2,N-1]]. The only feasible multiplier is [N] itself, so the
    true answer is [[1,1]], but crossing the window of non-divisors below
    [N] takes about [15 500] steps — more than the budget of [8192]. The
    scan stops inside that run, having certified only that the magnitude
    it stopped at is infeasible, so the leaked hull is sound but loose.
    That is the box [backward_interval_mul_not_best_at_default_fuel]
    certifies, and it is the smallest of its family: every prime below it
    is best at the default fuel.

    §4 runs the two stages per quadrant, and §5 packages the result.

    Two argument orders coexist below, on purpose. The interface level takes
    its operands as [i2 i1 i0], like every backward transfer function in this
    file; the block level takes [i0] first, because everything there is a
    function of the box [i0], applied to a multiplier. *)

(** Decides whether the solve set is all of [Z]. This holds exactly when
    [0] can be both the operand and the result: a zero multiplier [c2 = 0]
    then admits every partner [c1]. This branch is *exact*, not merely
    sound. *)
Definition mul_solve_is_top (i2 i0 : interval) : bool :=
  itv_gammab i2 0 && itv_gammab i0 0.

(** ** 1. The block, by division.

    The backward mul solve set is not a quotient set, so [interval_quot] —
    the outward-rounded hull of [{c0 ÷ c2}] — is the wrong primitive. For a
    fixed [c2 <> 0], write [low0] and [high0] for the low and high bounds of
    [i0]. The partners of [c2] are

<<
      B(c2) = { c1 | c1 * c2 ∈ γ i0 }
            = [⌈low0/c2⌉, ⌊high0/c2⌋]   when c2 > 0
            = [⌈high0/c2⌉, ⌊low0/c2⌋]   when c2 < 0
>>

    an interval rounded *inward* — floor and ceiling, not the outward rounding
    of a quotient hull — and with no holes. Both operations come from the
    [ZPrimitives] module: [fdiv_non_zero] (floor) and [cdiv_non_zero]
    (ceiling).

    Here the divisor is a constant value — a specific multiplier endpoint —
    not an interval bound, so there is no [b / Top] case to interpret as in
    [quot_bound]. An infinite bound of [i0] simply maps to an infinite bound
    of the block, hence [Top ↦ Top]. *)
Definition fdiv_bound (b : WithTop.with_top Z) (z : Z) (Hz : z <> 0)
  : WithTop.with_top Z :=
  match b with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop b => WithTop.NotTop (fdiv_non_zero b z Hz)
  end.

Definition cdiv_bound (b : WithTop.with_top Z) (z : Z) (Hz : z <> 0)
  : WithTop.with_top Z :=
  match b with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop b => WithTop.NotTop (cdiv_non_zero b z Hz)
  end.

(** [B(c2)] itself. The sign test picks which end of [i0] bounds which end
    of the block; with [Top ↦ Top] that choice then lands on the correct
    side in both. *)
Definition mul_block (i0 : interval) (c2 : Z) (Hc2 : c2 <> 0) : interval :=
  if Z.ltb 0 c2
  then (cdiv_bound (fst i0) c2 Hc2, fdiv_bound (snd i0) c2 Hc2)
  else (cdiv_bound (snd i0) c2 Hc2, fdiv_bound (fst i0) c2 Hc2).

(** ** 2. Stage one: the hull of a sign half, by division.

    Two divisions per endpoint and no search: evaluate [B] at the half's
    near endpoint and at its far one, and join. Both ends of [B(c)] are
    monotone in [c] on a sign half, so that join is the hull over the
    *whole* half — exact, not merely sound. (Which endpoint attains which
    end depends on [sign low0], hence the [join] rather than a fixed
    assignment.)

    This hull doubles as the clip for Stage 2's scan. A scan that walks the
    raw half spends its first steps — and its last ones — rejecting
    candidates whose block is wholly past the operand half, one at a time,
    though the whole run could have been ruled out at once. By
    monotonicity those two runs sit at the ends of the half, so meeting
    the *other* operand with this hull removes both, and the scan starts
    inside the contiguous middle where a feasible multiplier can actually
    lie. The clip drops only multipliers that have no partner at all
    ([mul_div_hull_{pos,neg}_covers], [MulBackwardTheory.v]), so the
    answer is unchanged and only the rejected candidates are skipped:
    measured, feasibility tests per call fall from 1 274 to 4.4 at
    operand bounds ±100 000.

    The two stages thus improve one endpoint twice: here as far as
    division alone can prove, in §3 as far as a search can go. *)

(** The largest magnitude among [i0]'s finite bounds — and [None] exactly
    when it has none, i.e. when [γ i0 = Z].

    This is the magnitude past which a multiplier stops mattering. Beyond
    it the block stops moving: for a bound [v] of [i0] and [|c| >= |v|], the
    quotient [v/c] lies in [[-1,1]], so [⌈v/c⌉] and [⌊v/c⌋] are pinned to
    [0] or [±1] whatever [c] then is. The proofs use the domination that
    follows: for same-signed [y] and [c2] with [m <= |y| <= |c2|], every
    partner of [c2] is also a partner of [y]
    ([mul_clamp_mag_dominates], [MulBackwardTheory.v]). Hence a half that
    reaches past [m], or reaches to infinity, has its far endpoint clamped
    back to [m]: exact, not merely sound, and it is what keeps an unbounded
    half computable.

    [None] needs no clamp. There every [c1] is a partner, and both hulls
    below answer ⊤ without looking at the half at all. *)
Definition mul_clamp_mag (i0 : interval) : option Z :=
  match i0 with
  | (WithTop.Top, WithTop.Top) => None
  | (WithTop.NotTop a, WithTop.Top) => Some (Z.abs a)
  | (WithTop.Top, WithTop.NotTop b) => Some (Z.abs b)
  | (WithTop.NotTop a, WithTop.NotTop b) => Some (Z.max (Z.abs a) (Z.abs b))
  end.

(** The clamp magnitude is a magnitude: non-negative.  What [mul_snap_threshold]
    needs to call [sqrt_positive_or_zero]. *)
Lemma mul_clamp_mag_nonneg (i0 : interval) (m : Z) :
  mul_clamp_mag i0 = Some m -> 0 <= m.
Proof.
  destruct i0 as [a0 b0]; simpl.
  destruct a0 as [|a]; destruct b0 as [|b]; simpl; intros H.
  - discriminate.
  - injection H; intros; subst; exact (Z.abs_nonneg b).
  - injection H; intros; subst; exact (Z.abs_nonneg a).
  - injection H; intros; subst.
    pose proof (Z.le_max_l (Z.abs a) (Z.abs b)). pose proof (Z.abs_nonneg a). lia.
Qed.

(** The far endpoint of the multiplier half — the largest-magnitude
    multiplier the hull or scan will evaluate [B] at. [mul_pos_hi] is for
    a positive half (far = high bound); [mul_neg_lo] is for a negative
    half (far = low bound, since "far from zero" means more negative).
    The hull ([mul_hull2]) evaluates [B] at the half's two endpoints and
    joins the resulting blocks; this function produces the far one:

<<
      multiplier half (i2):  near ──────────────────────── far
                               │                          │
                            B(near)                     B(far)
                               ↓                          ↓
      block bounds (i1):    [⌈low0/near⌉, ⌊high0/near⌋]  [⌈low0/far⌉, ⌊high0/far⌋]
>>

    On a negative half the block formula swaps which end of [i0] bounds
    which end of [B] (the sign test in [mul_block]), but the shape is the
    same: two multiplier endpoints, two blocks, one join.

    But beyond [m] (the clamp magnitude from [mul_clamp_mag]) the block
    [B(c)] barely changes — [⌈v/c⌉] and [⌊v/c⌋] are pinned to [0] or
    [±1] — so evaluating [B] at any multiplier past [m] gives no more
    information than evaluating it at [m] itself. The far endpoint is
    therefore the half's own outer bound, cut down to [m]: it is the
    half's bound [h] when [h <= m], and [m] otherwise. The arguments are
    [m] (the clamp magnitude), [pl] (the near endpoint, positive), and
    [h] (the half's outer bound, possibly [Top]).

    Concretely, with [i0 = [10,10]] (so [m = 10]): on the half [(1,10)],
    [mul_pos_hi 10 1 10 = 10] — no clamping; on [(1,100)],
    [mul_pos_hi 10 1 100 = 10] — the far bound is cut to [m]; on
    [(1,+∞)], [mul_pos_hi 10 1 Top = 10] — [Top] becomes [m], which is
    what keeps an unbounded half computable.

    The outer [Z.max pl] / [Z.min nh] keeps the endpoint on its half's
    side of zero, and is load-bearing twice. On a γ-empty half ([hz < pl])
    it is what the sign facts ([mul_pos_hi_pos], [mul_neg_lo_neg]) need to
    be one-liners with no [non_bottom] hypothesis — otherwise a
    [non_bottom] assumption would have to be threaded through
    [mul_scan_hull_pos], which builds those proofs inside its own term,
    into [mul_refine_quadrant]'s [sH] / [sF] function parameters. And it
    binds whenever [m < pl]: [i0 = [0,0]] has [m = 0], and then the inner
    [Z.min hz 0] is non-positive, so the clamp alone would hand the scans
    a zero (or negative) endpoint, whose block divides by zero. [pl <= m]
    is *not* implied by non-bottomness of the half — [i2 = [3,5] with
    [i0 = [0,0]] is a live call — so no caller-side guard removes the
    need for it. *)
Definition mul_pos_hi (m pl : Z) (h : WithTop.with_top Z) : Z :=
  match h with
  | WithTop.Top => Z.max pl m
  | WithTop.NotTop hz => Z.max pl (Z.min hz m)
  end.

Definition mul_neg_lo (m nh : Z) (l : WithTop.with_top Z) : Z :=
  match l with
  | WithTop.Top => Z.min nh (- m)
  | WithTop.NotTop lz => Z.min nh (Z.max lz (- m))
  end.

(** The proof arguments the definitions below carry are all of two shapes,
    "this endpoint is non-zero" and "this endpoint is positive", and none of
    them carries information. They are written [_] and discharged from this
    database, which keeps each definition in the shape its extracted OCaml
    has. Every helper registers itself where it is proved.

    The database resolves to the *named* lemmas on purpose, and a generic
    [lia] would not do. The scans take their proof as an argument, and at a
    variable fuel the [Fixpoint] does not unfold, so proof irrelevance is
    not available by conversion there: [MulBackwardTheory.v] pins the exact
    terms (see its [set Hxp := …] and the comment above it). Only the
    arguments that reach [fdiv_non_zero] / [cdiv_non_zero], which discard
    them, are free — those fall through to the [lia] the tactic ends with,
    and need no lemma at all. *)
Create HintDb mul_pf.
#[local] Hint Resolve Z.lt_neq strictly_positive_non_zero
     strictly_negative_non_zero strictly_positive_part_low_pos
     strictly_negative_part_high_neg : mul_pf.



(** The sign of each endpoint. [mul_block] wants [<> 0] and the scans want
    the sign itself; the database composes the first out of the second. *)
Lemma mul_pos_hi_pos (m pl : Z) h : 0 < pl -> 0 < mul_pos_hi m pl h.
Proof. destruct h; simpl; lia. Qed.
#[local] Hint Resolve mul_pos_hi_pos : mul_pf.

Lemma mul_neg_lo_neg (m nh : Z) l : nh < 0 -> mul_neg_lo m nh l < 0.
Proof. destruct l; simpl; lia. Qed.
#[local] Hint Resolve mul_neg_lo_neg : mul_pf.

(** The hull of the two endpoint blocks, with the endpoints as plain
    arguments. Named rather than inlined so that its precision lemmas
    quantify over the endpoints as *variables*. *)
Definition mul_hull2 (i0 : interval) (x y : Z) (Hx : x <> 0) (Hy : y <> 0)
  : interval :=
  ZInterval.join (mul_block i0 x Hx) (mul_block i0 y Hy).

(** [Unset Program Cases] is what makes the extraction come out unchanged:
    left set, [Program] compiles each [match] dependently and extraction emits
    a [let filtered_var = … in] wrapper around it. No obligation here needs
    the branch equation that buys.

    [solve] around the [eauto] is not decoration either: [eauto] reports
    success on a goal it has only shelved, [first] then accepts it, and
    [Program] defers the definition with an obligation still open — which
    surfaces as "unsolved obligations when closing file", pages away from the
    definition that caused it. [solve] makes the failure local. *)
#[local] Unset Program Cases.
#[local] Obligation Tactic :=
  cbn beta; intros; first [ solve [eauto 6 with mul_pf] | lia ].

(** Hull of the blocks over the strictly positive multipliers of the half
    [h2]. On a γ-empty half the two endpoint blocks are meaningless and their
    hull need not be γ-empty, so every caller either guards on [non_bottomb]
    or discards the value — [mul_quadrant_join] does the second, on purpose;
    see there. *)
Program Definition mul_div_hull_pos (i0 h2 : interval) : interval :=
  match mul_clamp_mag i0 with
  | None => itv_top
  | Some m =>
      let near := strictly_positive_part_low (fst h2) in
      mul_hull2 i0 near (mul_pos_hi m near (snd h2)) _ _
  end.

Program Definition mul_div_hull_neg (i0 h2 : interval) : interval :=
  match mul_clamp_mag i0 with
  | None => itv_top
  | Some m =>
      let near := strictly_negative_part_high (snd h2) in
      mul_hull2 i0 near (mul_neg_lo m near (fst h2)) _ _
  end.

(** ** 3. Stage two: the multiplicity snap.

    Stage one has cut the multipliers whose block cannot reach the operand
    half. What remains may still contribute nothing: [B(c)] can be γ-empty
    outright, because [c] has no multiple in [γ i0] at all. With
    [i2 = [2,5]], [i1 = [1,6]], [i0 = [5,5]] the only feasible multiplier is
    [5], whose block is [[1,1]]; but the half's low endpoint is [2], and
    [B(2) = [⌈5/2⌉, ⌊5/2⌋] = [3,2]] is γ-empty ([2 ∤ 5]), yet its high [2]
    leaks into the hull, which comes out [[1,2]]. The far endpoint leaks
    the same way: at [i0 = [5,5]] with the half [[1,4]], [B(4) = [2,1]] is
    γ-empty and drags the low bound from [5] down to [2]. See
    [backward_interval_mul_not_best] in [MulBackwardTheory.v].

    The repair is to move each endpoint *inward*, past the infeasible
    multipliers, before its block is taken. This is exact, not merely
    sharper: [⌈low0/c⌉] and [⌊high0/c⌋] are each monotone in [c] over a
    sign half, so their extremes over any *subset* of the half — the
    feasible multipliers in particular — are attained at that subset's own
    extremes. The hull over the feasible multipliers is thus the hull of
    the blocks at the smallest and largest feasible ones, and only those
    two ever need evaluating.

    Feasibility is not monotone in [c], so there is no binary search, and
    an unconditionally exact version would be a factoring algorithm:
    [i0 = [N,N]] with [i1 = i2 = [2,N-1]] makes the answer's low bound the
    smallest non-trivial divisor of [N]. So the scan carries [nat] fuel.
    Running out is sound, because it stops at a magnitude it has just
    certified infeasible and therefore still below (or above) every
    feasible one. Bestness is a statement about a large enough fuel, not
    about the extracted default. *)

(** *** 3.1 Jumping over a whole quotient block.

    An optimization, skippable on a first reading: all any proof below
    uses of it is that both branches advance by at least one and stop at
    [lim]. What it buys is that one feasibility test decides a whole run of
    candidates instead of one.

    Feasibility depends on [c] only through [mul_block i0 c], which for
    [c > 0] is [(⌈low0/c⌉, ⌊high0/c⌋)]. Each end takes only [O(√m)]
    distinct values as [c] runs over a sign half, so on the common
    refinement of the two decompositions the block — hence the meet with
    [P], hence feasibility — is constant. One test therefore decides a
    whole run of candidates, and the scans below step to the end of the
    run instead of to the next integer. Exact, not heuristic: the same
    magnitude comes back, after fewer tests.

    [⌈a/c⌉ = -⌊(-a)/c⌋] — that is [cdiv_non_zero]'s body — so a single
    helper on the floor covers both ends. Write [q] for [v/c]. For
    [c' ≥ c > 0], [v/c' = q] holds exactly when [q*c' ≤ v] and
    [v < (q+1)*c'], and each side is either free or one division:

<<
      q > 0     q*c' ≤ v ↔ c' ≤ v/q        v < (q+1)c'  free (q+1 > 0)
      q = 0     free (q ≤ 0)               free
      q = -1    free                       free ((q+1)c' = 0 > v)
      q ≤ -2    free (q < 0)               v+1 ≤ (q+1)c' ↔ c' ≤ (v+1)/(q+1)
>>

    There is thus no case analysis on the sign of [v] at all, and both
    equivalences are the floor adjunction — [zfdiv_le_iff] and
    [zfdiv_le_iff_neg] in [MulBackwardTheory.v], which the covering proofs
    already needed. Going *downward* the two columns swap which one is
    free, and that is [mul_fdiv_start_q].

    [lim] saturates the two unbounded rows; every caller clips below its
    own limit anyway. The inner divisors are non-zero exactly in their
    live branch, so they are clamped rather than tested — [Z.max q 1] is
    [q] when [q > 0] and is never [0] — which keeps the whole definition on
    booleans, with no [sumbool] to extract and nothing new to realize. *)



(** Largest [c' ≥ c] with [v/c' = v/c], saturated at [lim], with [q = v/c]
    supplied rather than divided out. The scans call it that way: the
    feasibility test has just computed both of [n]'s block bounds, which *are*
    the two [q]s this needs, so passing them halves the jump from four
    divisions to two. [mul_fdiv_end] in [MulBackwardTheory.v] is this with the
    division put back. *)
Program Definition mul_fdiv_end_q (v q lim : Z) : Z :=
  if Z.ltb 0 q then fdiv_non_zero v (Z.max q 1) _
  else if Z.ltb q (-1)
       then fdiv_non_zero (v + 1) (Z.min (q + 1) (-1)) _
       else lim.

(** Least [c' ≥ 1] with [v/c' = v/c], again on a supplied [q]. No saturation
    is needed: the two branches are bounded below by [1] on their own, since
    [0 ≤ q] forces [0 ≤ v] and [q < 0] forces [v < 0]. *)
Program Definition mul_fdiv_start_q (v q : Z) : Z :=
  if Z.leb 0 q
  then fdiv_non_zero v (Z.max (q + 1) 1) _ + 1
  else fdiv_non_zero (v + 1) (Z.min q (-1)) _ + 1.

(** The block ends, reading [n]'s block instead of dividing again.

    [mul_block i0 n] is [(⌈low0/n⌉, ⌊high0/n⌋)] for [n > 0], and those are
    exactly the quotients these two open by computing: [⌊high0/n⌋] on the
    nose, and [⌈low0/n⌉ = - ⌊(-low0)/n⌋] up to the negation
    [cdiv_non_zero]'s body already performs. Since the feasibility test
    computes the block one line before the jump is taken, handing it over
    turns a four-division jump into a two-division one. The forms that
    take [n] and divide are [mul_blk_end] / [mul_blk_start] in
    [MulBackwardTheory.v].

    The [_, _ => lim] arm covers both the genuine [Top] bound and the
    shape mismatch that cannot arise — [B] is [i0]'s own block, so a
    finite bound of [i0] gives a finite bound of [B]. Writing it total is
    what keeps [mul_snap_next_blk] defined for any [B], which is what lets
    the scans' positivity arguments be independent of [B]. *)
Definition mul_blk_end_blk (i0 B : interval) (lim : Z) : Z :=
  Z.min (match fst i0, fst B with
         | WithTop.NotTop a, WithTop.NotTop qa => mul_fdiv_end_q (- a) (- qa) lim
         | _, _ => lim
         end)
        (match snd i0, snd B with
         | WithTop.NotTop b, WithTop.NotTop qb => mul_fdiv_end_q b qb lim
         | _, _ => lim
         end).

Definition mul_blk_start_blk (i0 B : interval) : Z :=
  Z.max (match fst i0, fst B with
         | WithTop.NotTop a, WithTop.NotTop qa => mul_fdiv_start_q (- a) (- qa)
         | _, _ => 1
         end)
        (match snd i0, snd B with
         | WithTop.NotTop b, WithTop.NotTop qb => mul_fdiv_start_q b qb
         | _, _ => 1
         end).

(** The two-phase scan: linear below the threshold, block-jump above it.

    How long a *block* has to be before jumping is worth attempting. A
    policy, like [mul_snap_fuel] below, and for the same reason: nothing
    proved depends on its value — it selects between two steps that are
    both sound, so it can cost speed and never precision or correctness.

    It exists because blocking is not free. A feasibility test is two
    divisions; the jump is [J] more, one per finite bound of [i0] — the
    other of each pair comes from the block the test has just computed.

    The quantity to gate on is the block length, not the range. The block
    at [c] is the run over which [⌊v/·⌋] is constant, and that run is about
    [c²/m] long for [m] the largest finite magnitude in [i0]
    ([mul_clamp_mag]). Below [c ≈ √m] every block has length one and every
    jump is pure loss — which a test on [lim - c] cannot see, and which is
    why the old range-only threshold measured as a no-op at every value.
    Crossing a range of magnitude [m] at threshold [K] costs
    [2√K·√m] divisions for the unit portion plus [(2+J)/√K·√m] for the
    jump portion; at the [J = 2] the shared block buys, that is minimized
    at [K = 2], and [K = 2] is where the measurement puts it too.

    The gate is monotone in [n]: [m * K < n * (n + K)] simplifies to
    [n > -1 + √(1 + 2m)] for [K = 2], a single threshold. So instead of
    re-evaluating the multiplication [m * K] at every step, the scan
    computes the threshold once and tests [n < threshold] — phase 1 is
    linear, phase 2 jumps. The [None] case (unbounded [γ i0]) returns 0
    (always jump), but [mul_scan_hull_pos] answers ⊤ before any scan runs
    there, so it never executes. *)
(* [mul_snap_threshold] is the one [Program Definition] here whose obligation
   needs the scrutinee equation [mul_clamp_mag i0 = Some m] (to prove
   [0 <= m]), so it re-enables the dependent match compilation the file's
   [Unset Program Cases] disables — and pays the [filtered_var] wrapper in the
   extraction, which is fine on a function this small. *)
#[local] Set Program Cases.
#[local] Obligation Tactic :=
  intros i0 m Hm H; symmetry in H; pose proof (mul_clamp_mag_nonneg i0 Hm H);
  rewrite Z.double_spec; lia.
Program Definition mul_snap_threshold (i0 : interval) : Z :=
  match mul_clamp_mag i0 with
  | None => 0
  | Some m => sqrt_positive_or_zero (Z.double m) _ + 1
  end.
#[local] Obligation Tactic :=
  cbn beta; intros; first [ solve [eauto 6 with mul_pf] | lia ].
#[local] Unset Program Cases.

(** The next candidate after an infeasible [n] — going away from zero,
    then towards it — taking [n]'s block. The end of [n]'s block, clipped
    into [[n, lim]]; the clip is what keeps the two range invariants of
    the scans true by construction. [threshold] is [mul_snap_threshold i0],
    computed once by the caller; the gate is the single comparison
    [n < threshold] (jump) against the linear step [n + 1].

    Note what is *not* assumed. [B] is an arbitrary interval here, not
    [mul_block i0 n] — the clamps [Z.max n (Z.min (lim-1) _) + 1] and
    [Z.min n (Z.max (lim+1) _) - 1] bound the result whatever [B] holds,
    so the invariants the [Fixpoint]s need are independent of it and the
    positivity facts below carry no hypothesis about [B]. The agreement
    with the [n]-taking [mul_snap_next] is a separate lemma
    ([mul_snap_next_blk_eq], [MulBackwardTheory.v]), and it is the only
    place [0 < n] is needed. *)
Definition mul_snap_next_blk (i0 B : interval) (threshold n lim : Z) : Z :=
  if andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)
  then Z.max n (Z.min (lim - 1) (mul_blk_end_blk i0 B (lim - 1))) + 1
  else n + 1.

Definition mul_snap_prev_blk (i0 B : interval) (threshold n lim : Z) : Z :=
  if andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)
  then Z.min n (Z.max (lim + 1) (mul_blk_start_blk i0 B)) - 1
  else n - 1.

(** Every candidate a scan walks is a legal multiplier magnitude. These two
    are what the [Fixpoint]s below need to typecheck; the rest of what the
    jump satisfies is in [MulBackwardTheory.v]. *)
Lemma mul_snap_next_blk_pos (i0 B : interval) (threshold n lim : Z) (Hn : 0 < n) :
  0 < mul_snap_next_blk i0 B threshold n lim.
Proof.
  unfold mul_snap_next_blk.
  destruct (andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)); lia.
Qed.

Lemma mul_snap_prev_blk_pos (i0 B : interval) (threshold n lim : Z) :
  0 < lim -> lim < n -> 0 < mul_snap_prev_blk i0 B threshold n lim.
Proof.
  intros Hlim H; unfold mul_snap_prev_blk.
  destruct (andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)); lia.
Qed.

(** *** 3.2 The two scans.

    The scan splits into two independent walks, one from each end of the
    half, so each can stop early at the first feasible multiplier it finds.
    [mul_snap_out] starts at [near] (closest to zero) and moves outward;
    [mul_snap_in] starts at [far] and moves inward. A single scan from one
    end would have to walk the entire half to find both extremes; the
    two-scan structure finds each extreme independently, and the total
    work is the distance from each end to its nearest feasible multiplier,
    not the length of the half. On an all-infeasible half the two scans
    meet in the middle and detect the crossing (§3.3) — each walking half
    the range instead of one walking the whole.

    In the running example ([i2 = [1,10]] after Stage 1, [i0 = [10,10]]),
    only [c = 5] is feasible. [mul_snap_out] walks [1→2→3→4→5] and stops;
    [mul_snap_in] walks [10→9→8→7→6→5] and stops. Each found the same
    extreme, and neither walked the full half. *)

(** Smallest feasible magnitude at or above [n], not going past [lim].
    "Outward" is away from zero, the direction the endpoint nearest zero
    has to move. On fuel exhaustion the scan returns the candidate it
    stopped at, not the [n] it started from — and that is sound for the
    same reason the whole budget is: it stopped at a magnitude it had just
    certified infeasible, so it is still below every feasible one. *)
Fixpoint mul_snap_out (fuel : Fuel.t) (i0 P : interval) (threshold n lim : Z) (Hn : 0 < n) : Z :=
  match fuel with
  | Fuel.Stop => n
  | Fuel.More k =>
      let B := mul_block i0 n (strictly_positive_non_zero n Hn) in
      if ZInterval.intersects P B then n
      else if Z_lt_dec n lim
           then mul_snap_out k i0 P threshold (mul_snap_next_blk i0 B threshold n lim) lim
                  (mul_snap_next_blk_pos i0 B threshold n lim Hn)
           else n
  end.

(** Largest feasible magnitude at or below [n], not going past [lim], with
    the same behaviour on exhaustion. "Inward" is toward zero, the direction
    the endpoint furthest from zero has to move. [lim] is the other
    endpoint, and [0 < lim] is what keeps every candidate a legal
    multiplier — the reason this one carries a hypothesis the outward scan
    does not. *)
Fixpoint mul_snap_in (fuel : Fuel.t) (i0 P : interval) (threshold n lim : Z)
                     (Hlim : 0 < lim) (Hn : 0 < n) : Z :=
  match fuel with
  | Fuel.Stop => n
  | Fuel.More k =>
      let B := mul_block i0 n (strictly_positive_non_zero n Hn) in
      if ZInterval.intersects P B then n
      else match Z_lt_dec lim n with
           | left H =>
               mul_snap_in k i0 P threshold (mul_snap_prev_blk i0 B threshold n lim) lim Hlim
                 (mul_snap_prev_blk_pos i0 B threshold n lim Hlim H)
           | right _ => n
           end
  end.

(** Both scans return one of the candidates they walked, and every candidate
    is positive by construction, so the result is a legal multiplier
    magnitude. Needed to build the [<> 0] arguments of [mul_hull2] below. *)
Lemma mul_snap_out_pos (fuel : Fuel.t) (i0 P : interval) (threshold n lim : Z) (Hn : 0 < n) :
  0 < mul_snap_out fuel i0 P threshold n lim Hn.
Proof.
  revert n Hn. induction fuel as [|k IH]; intros n Hn; simpl; try exact Hn.
  destruct (ZInterval.intersects P (mul_block i0 n (strictly_positive_non_zero n Hn))); [exact Hn|].
  destruct (Z_lt_dec n lim); [apply IH|exact Hn].
Qed.
#[local] Hint Resolve mul_snap_out_pos : mul_pf.

Lemma mul_snap_in_pos (fuel : Fuel.t) (i0 P : interval) (threshold n lim : Z)
                      (Hlim : 0 < lim) (Hn : 0 < n) :
  0 < mul_snap_in fuel i0 P threshold n lim Hlim Hn.
Proof.
  revert n Hn. induction fuel as [|k IH]; intros n Hn; simpl; try exact Hn.
  destruct (ZInterval.intersects P (mul_block i0 n (strictly_positive_non_zero n Hn))); [exact Hn|].
  destruct (Z_lt_dec lim n); [apply IH|exact Hn].
Qed.
#[local] Hint Resolve mul_snap_in_pos : mul_pf.

(** How far the scans are allowed to run. A policy, not a bound derived
    from the operands: the honest bound is the length of the sign half,
    and the backward interface fixes the arity at three
    ([Transfer_function/ZInterval/ZIntervalTransferAPI.v]), so there is nowhere to pass one
    in. A derived fuel would also be a [Z.to_nat] of an operand magnitude,
    and [nat] is realized as OCaml's [int] here
    ([ExtrOcamlZarith.v], rule 3), which detects no overflow — hence
    its instruction to keep [nat] out of any *value* position. A policy
    constant is exactly what respects that.

    Running out is sound at any value, so this only ever costs precision.
    The lemmas that need a full scan take the fuel as a parameter and the
    definitions below are the instances at this one.

    This is the time budget. A call runs at most 32 scans — four
    quadrants, each an [sH] and an [sF], each of those an outward and an
    inward scan, and the interface calls the pair. Measured against the
    extracted code on the hardest family ([i0 = [n,n]] prime): worst case
    ≈ 0.5 ms per call, and [8192] reaches [m ≈ 5.3 × 10⁷], every prime
    below which is best. Raising it is nearly free on average — the scans
    exit early, and the fuel bites only on the boxes that make them work
    — but it moves the not-best witness, which costs a search cycle.

    [ocaml/extraction/driver/extract.v] realizes this constant directly
    rather than letting extraction emit [succ] applied to itself 8192
    times. *)
Definition mul_snap_fuel : Fuel.t := 8192%fuel.

(** *** 3.3 The snapped hull. *)

(** The hull of the two snapped endpoint blocks — or ⊥ when the scans have
    crossed.

    That test is not an optimization; it is what makes the snap exact on an
    all-infeasible half. Both scans stop at a magnitude they have not
    tested, so the outward one certifies [[x, x'-1]] infeasible and the
    inward one [[y'+1, y]]; those two ranges cover the whole half precisely
    when [y' < x']. Without the test, an all-infeasible half hulls two
    γ-empty blocks — and the hull of two γ-empty intervals need not be
    γ-empty: [i2 = [-4,-2]], [i1 = [-6,-1]], [i0 = [5,5]] has no solution
    at all, yet [B(-4) = [-1,-2]] and [B(-2) = [-2,-3]] hull to [[-2,-2]].

    It cannot fire wrongly: a feasible [c2] in the half satisfies
    [x' <= c2 <= y'] by the two scan invariants, so [x' <= y'] and the hull
    is taken. Fuel exhaustion does not weaken this — if the scans ran out
    and still crossed, the ranges they *did* test already cover the half. *)
Program Definition mul_hull2_or_bot (i0 : interval) (x y : Z)
  (Hx : 0 < x) (Hy : 0 < y) : interval :=
  if Z.leb x y then mul_hull2 i0 x y _ _ else ZInterval.bottom.

(** The same on a negative half, whose endpoints arrive as magnitudes. *)
Program Definition mul_hull2_or_bot_neg (i0 : interval) (x y : Z)
  (Hx : 0 < x) (Hy : 0 < y) : interval :=
  if Z.leb x y then mul_hull2 i0 (- x) (- y) _ _ else ZInterval.bottom.

(** The snapped solve step on a positive half: the endpoint nearest zero moves
    up, the one furthest moves down, each stopping at the other. Guarded by
    [non_bottomb] at the call sites exactly as [mul_div_hull_pos] is. *)
Program Definition mul_scan_hull_pos (fuel : Fuel.t) (i0 P h2 : interval) : interval :=
  match mul_clamp_mag i0 with
  | None => itv_top
  | Some m =>
      let threshold := mul_snap_threshold i0 in
      let near := strictly_positive_part_low (fst h2) in
      let far := mul_pos_hi m near (snd h2) in
      mul_hull2_or_bot i0
        (mul_snap_out fuel i0 P threshold near far _)
        (mul_snap_in fuel i0 P threshold far near _ _)
        _ _
  end.

(** The magnitudes of the negative half's two endpoints, as the positives the
    scans need. *)
Lemma strictly_negative_part_high_mag_pos (h : WithTop.with_top Z) :
  0 < - strictly_negative_part_high h.
Proof. pose proof (strictly_negative_part_high_neg h). lia. Qed.
#[local] Hint Resolve strictly_negative_part_high_mag_pos : mul_pf.

Lemma mul_neg_lo_mag_pos (m : Z) (h l : WithTop.with_top Z) :
  0 < - mul_neg_lo m (strictly_negative_part_high h) l.
Proof.
  pose proof (mul_neg_lo_neg m (strictly_negative_part_high h) l
                (strictly_negative_part_high_neg h)).
  lia.
Qed.
#[local] Hint Resolve mul_neg_lo_mag_pos : mul_pf.

(** The negative half, run on magnitudes. The near endpoint (nearest zero)
    and the far one (furthest) are both negative, so their magnitudes are
    the negations and the two scans go in the same directions as above —
    "outward" from the near endpoint, "inward" from the far one. The
    results are negated back.

    [interval_opp P] and not [P]: the scans run on magnitudes, and
    [B(-n)] meets [P] exactly when [B(n)] meets [- P]. Skipping that
    negation is *unsound*, not merely imprecise; the argument is at
    [mul_feasibleb] in [MulBackwardTheory.v]. The negation is written out
    rather than hidden behind the [near]/[far] let-bindings, so that
    unfolding this definition in a proof leaves it visible instead of a
    zeta-redex. *)
Program Definition mul_scan_hull_neg (fuel : Fuel.t) (i0 P h2 : interval) : interval :=
  match mul_clamp_mag i0 with
  | None => itv_top
  | Some m =>
      let threshold := mul_snap_threshold i0 in
      let near := strictly_negative_part_high (snd h2) in
      let far := mul_neg_lo m near (fst h2) in
      mul_hull2_or_bot_neg i0
        (mul_snap_out fuel i0 (ZIntervalOps.interval_opp P) threshold (- near) (- far) _)
        (mul_snap_in fuel i0 (ZIntervalOps.interval_opp P) threshold (- far) (- near) _ _)
        _ _
  end.

(** ** 4. Refining one operand, after the other.

    Meeting [i1] with the *hull* of the solve set loses exactly one thing:
    blocks that miss [γ i1] entirely still contribute their ends to that
    hull. Drop those blocks and nothing is lost —

<<
      hull(A ∩ ⋃ B_k) = A ∩ hull(⋃ B_k)   when every B_k meets A
>>

    — and the multipliers whose block meets [γ i1] are precisely what the
    other refinement computes. The repair is thus not a sharper solve set
    (its hull is already exact) but a smaller multiplier: refine it first,
    then solve against the refined one. The same move as
    [interval_quot_dividend_refine] below, one operation over.

    It has to be done per quadrant, splitting *both* operands by sign and
    joining only at the end. Splitting the multiplier alone is not enough:
    refining against a zero-straddling [i1] takes a hull across [i1]'s own
    two halves, which re-admits values in the gap between them and destroys
    the very property the refinement was introduced to get. With
    [i2 = [-6,-1]], [i1 = [-6,2]], [i0 = [-5,-5]] the two halves of [i1]
    give multiplier sets [[1,5]] and [[-5,-5]], whose hull [[-5,5]]
    re-admits [-1], whose block [[5,5]] misses [γ i1]; the answer comes out
    [[1,2]] against the true [[1,1]]. Measured, the multiplier-only split is
    loose on 13 620 of the 753 571 boxes over [[-6,6]³] and the quadrant
    split on 4 224.

    [sH] solves for the multiplier, so it is picked by [H1]'s sign; [sF]
    solves for the operand being refined, so it is picked by [H2]'s. [U] is
    stage one on [H2] — [mul_div_hull_pos] / [mul_div_hull_neg], picked by
    [H2]'s sign for the same reason — and [H1'] is the half [sH] will scan,
    presized by it. Why that presizing is where the time goes is at §2.

    The [non_bottomb] guard is not decoration. On a γ-empty half nothing
    is feasible, so today's scans run to exhaustion and only the
    [meet H2] at the end reports ⊥ — and
    [itv_strictly_positive_part] / [itv_strictly_negative_part] produce
    γ-empty halves routinely. It is also what makes [U] meaningful: stage
    one's two endpoint blocks are meaningless on a γ-empty half, as
    [mul_div_hull_pos] says. Guard and clip are one move.

    The meet with [H1] stays *outside* the emptiness guard, for the reason
    spelled out at [interval_quot_dividend_from_divisor_half]: [⊑[itv]] is
    componentwise and never notices that an interval is γ-empty, so a raw
    [bottom] would fail [⊑ H1] and take
    [backward_interval_mul_right_lower_bound] with it. *)
Definition mul_refine_quadrant
    (U : interval)
    (sH sF : interval -> interval -> interval -> interval)
    (H2 H1 i0 : interval) : interval :=
  ZInterval.meet H1
    (if andb (ZInterval.non_bottomb H2) (ZInterval.non_bottomb H1) then
       let H1' := ZInterval.meet H1 U in
       if ZInterval.non_bottomb H1' then
         let F := ZInterval.meet H2 (sH i0 H2 H1') in
         if ZInterval.non_bottomb F then sF i0 H1 F else ZInterval.bottom
       else ZInterval.bottom
     else ZInterval.bottom).

(** The four quadrants, joined, plus the [c1 = 0] point they miss — the
    quadrants carry strict signs, and [c1 = 0] is a partner exactly when
    [0 ∈ γ i0] ([γ i2] is inhabited, which its type supplies). *)
Definition mul_quadrant_join (fuel : Fuel.t) (i2 i1 i0 : interval) : interval :=
  let n2 := ZInterval.itv_strictly_negative_part i2 in
  let p2 := ZInterval.itv_strictly_positive_part i2 in
  let n1 := ZInterval.itv_strictly_negative_part i1 in
  let p1 := ZInterval.itv_strictly_positive_part i1 in
  let sn := mul_scan_hull_neg fuel in
  let sp := mul_scan_hull_pos fuel in
  (* The presizing clip depends only on [i0] and the *multiplier* half, so
     the two quadrants that share a half share it: computed twice, not four
     times. Not put behind [non_bottomb]: on a γ-empty half the quadrant's
     own guard discards the value, and evaluating it anyway keeps the term
     syntactically [mul_div_hull_neg i0 n2], which is what
     [mul_quadrant_neg2_is_alpha_canon] is stated on. It costs nothing
     either — a sign-definite [i2] pays one wasted call where the guarded
     form paid none but computed the live half twice. *)
  let un := mul_div_hull_neg i0 n2 in
  let up := mul_div_hull_pos i0 p2 in
  ZInterval.join_possibly_bottom
    (if andb (itv_gammab i1 0) (itv_gammab i0 0)
     then ZInterval.singleton 0 else ZInterval.bottom)
    (ZInterval.join_possibly_bottom
       (ZInterval.join_possibly_bottom
          (mul_refine_quadrant un sn sn n2 n1 i0)
          (mul_refine_quadrant un sp sn n2 p1 i0))
       (ZInterval.join_possibly_bottom
          (mul_refine_quadrant up sn sp p2 n1 i0)
          (mul_refine_quadrant up sp sp p2 p1 i0))).

(** ** 5. The transfer functions.

    Two forms. The [_unopt] one keeps the [refine_by] shape in the [⊤]
    branch, which is the shape the generic calculus of [Abstraction.v]
    discharges; the optimized one skips that meet and hands back the
    incoming operand. They are provably equal
    ([backward_interval_mul_right_eq]), so the lemmas on [_unopt] carry
    over.

    The guard itself is *not* the optimization — it is part of the
    definition. When [0] can be both the multiplier and the result,
    [c2 = 0] admits every [c1] and the answer is [i1] unrefined, which the
    quadrants cannot produce: they carry strict signs, so they only ever
    see the [c2 <> 0] partners.

    The [_at] form carries the snap fuel. Every lemma whose content depends
    on the scan running to completion is stated on it; the three-ary forms
    are its instance at [mul_snap_fuel], which is what the interface and
    the extraction use. *)
Definition backward_interval_mul_right_unopt_at
    (fuel : Fuel.t) (i2 i1 i0 : nb_interval) : interval :=
  if mul_solve_is_top (`i2) (`i0) then refine_by i1 itv_top
  else mul_quadrant_join fuel (`i2) (`i1) (`i0).

Definition backward_interval_mul_right_unopt (i2 i1 i0 : nb_interval) : interval :=
  backward_interval_mul_right_unopt_at mul_snap_fuel i2 i1 i0.

(** [Z.mul] is commutative, so the left refinement is the right one with
    the operands swapped. *)
Definition backward_interval_mul_left_unopt (i2 i1 i0 : nb_interval) : interval :=
  backward_interval_mul_right_unopt i1 i2 i0.

(** The optimized right refinement: when the solve set is [⊤] the meet is
    the identity, so skip it and return the incoming operand unchanged. *)
Definition backward_interval_mul_right (i2 i1 i0 : nb_interval) : interval :=
  if mul_solve_is_top (`i2) (`i0) then `i1
  else mul_quadrant_join mul_snap_fuel (`i2) (`i1) (`i0).

Definition backward_interval_mul_left (i2 i1 i0 : nb_interval) : interval :=
  backward_interval_mul_right i1 i2 i0.

Definition impl_backward_interval_mul_unopt :=
  impl_backward_itv backward_interval_mul_left_unopt backward_interval_mul_right_unopt.

(** The optimized interface, on the optimized pair above. The two
    components carry independent guards, since [Z.mul] is commutative and
    the left refinement is the right one on the swapped operands.
    Provably equal to [impl_backward_interval_mul_unopt]
    ([impl_backward_interval_mul_eq] in [MulBackwardTheory.v]), so the
    soundness and correctness lemmas carry over.

    The guard cannot short-circuit the *packaging* as well: [None] is a
    claim about one operand, and under [Backward.pair] the answer for one
    operand depends on whether the other side came out empty. What is left
    is one [ZInterval.is_included] on an operand already known non-bottom. *)
Definition impl_backward_interval_mul :=
  impl_backward_itv backward_interval_mul_left backward_interval_mul_right.

End Private.

#[local] Definition mul_block := Private.mul_block.
#[local] Definition impl_backward_interval_mul := Private.impl_backward_interval_mul.
