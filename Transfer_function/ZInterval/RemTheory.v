(* RemTheory.v - [Z.rem] (truncating-division remainder) forward transfer
   function for the ZInterval single-value abstraction.  [Z.rem] is the
   C99 companion of [Z.quot] (both are truncation toward zero), and the
   divisor structure mirrors [QuotTheory.v]; the result, however, is
   bounded in magnitude by the divisor, which is what makes [rem] *less*
   work than [quot]: a cheap sound answer exists immediately, and the
   question is only how much precision the sign cases buy.

   STATUS: rem (Z.rem): sound for all inputs ([interval_rem_sound]), and best
   for all inputs whose divisor the shipped fuel covers, or whose dividend is
   narrower than every divisor ([interval_rem_best], side condition
   [rem_fuel_suffices]) — no other hypothesis on the operands.
   An empty image (a γ-empty dividend, a [{0}] divisor) gets the [bottom]
   sentinel, which *is* its best abstraction; the statement is on
   [itv_canon_ad] for that reason alone, [⊑[itv]] being the pointwise bound
   order under which ∅ has no best abstraction.  γ is the same either way, and
   [interval_rem_most_precise] reads the fact back on plain intervals with no
   hypothesis either.  The fuel is the one real side condition, and it is
   sufficient, not necessary: coverage rules exhaustion out, but an uncovered
   range still succeeds whenever a scan's early exit fires first — see
   [rem_max_scan_exits_at_once].  Only on exhaustion does the residual branch
   fall back to the sound [[0, h1-1]].

   [interval_rem] is two sign splits over [interval_rem_pos_pos], which is the
   single-quadrant function the bulk of this file is about — sound for all
   inputs ([interval_rem_pos_pos_sound]), and best at every combination of
   finite and [Top] bounds on a non-negative dividend and a positive divisor
   ([interval_rem_pos_pos_best]).  Which case fires: a dividend spanning a full
   block for the largest divisor ([interval_rem_pos_pos_spanning_best], image
   exactly [[0, h1-1]]), a dividend reaching [h1-1] and overlapping the divisor
   ([interval_rem_pos_pos_full_best], image exactly [[0, h1-1]]), a
    dividend whose top is below the divisor's top
    ([interval_rem_pos_pos_below_best], image exactly [[0, h2]] — the whole
    [h2 < h1] region), a divisor range strictly above the dividend's
    half-way mark ([interval_rem_pos_pos_high_div_best], image exactly
    [[l2 - h1, h2 - l1]]), a
    narrow dividend ([interval_rem_pos_pos_narrow_best], where [Z.rem] is the
    identity), a dividend unbounded above
    ([interval_rem_pos_pos_spanning_top_best], image exactly [[0, h1-1]]), a
    divisor unbounded above ([interval_rem_pos_pos_below_top_best], image
    exactly [[0, h2]] or [[0, Top]]), and the *residual* below.  The
    [[0, h1-1]] fallback ([interval_rem_pos_pos_fallbackb]) is reached only
    when a scan exhausts its fuel; outside the quadrant, the top interval.

   The two splits that turn that into [interval_rem] are the sign identities of
    truncating remainder, and neither needs a new closed form.  The dividend's
    sign comes out of the operation ([Z.rem (-c) d = -(Z.rem c d)]), so a
    negative dividend is the non-negative case negated in and out; the cut is
    at [0], since [Z.rem 0 d = 0] has to land somewhere.  The divisor's sign is
    invisible to it ([Z.rem c (-d) = Z.rem c d]), so a negative divisor *is*
    its own negation, with nothing to undo afterwards; that cut is at ∓1, which
    is also the cut that removes the zero divisors [collecting_rem] discards.
    Both cuts are exact on an interval, and a sign-definite operand leaves one
    half γ-empty, which the guard skips — so a non-negative dividend and a
    positive divisor still cost exactly one [interval_rem_pos_pos], scans
    included.  A divisor of exactly [{0}] yields the bottom sentinel, matching
    [interval_quot]'s convention of a raw [interval] result.

   The best sub-cases of the positive/positive quarter are
    [narrow], [full] ([h1-1 <= h2], overlapping), [spanning] ([h2 - l2 >= h1]),
    [below] ([h2 < h1], overlapping), [high_div] ([h1 <= l2] disjoint,
    [h2 < 2 * l1]), and the *residual* — a divisor range no higher than the
    dividend's bottom and narrower than a block, non-singleton, disjoint —
    whose hull [[mn, mx]] is best ([interval_rem_residual_best]): [mn] comes
    from the min remainder scan, [mx] from either the O(1) top-block closed
    form ([h2 < 2 * h1], a single division) or the max remainder scan, and both
     are *attained* in the image by the per-divisor attainment lemmas.  So the
     whole positive/positive quarter is closed: best everywhere except when a
     scan exhausts its fuel, where it degrades to the sound [[0, h1-1]]
     ([interval_rem_pos_pos_best], which also folds in the [Top] bound
     combinations).

   A nonzero constant divisor with the dividend inside a single [Z.quot _ n]
   block is not a case of its own here: [narrow], [high_div] and [residual]
   each answer it exactly, and the affine-map fact is stated on its own as
   [interval_rem_const_shift_best].

   This is the plain-interval instance of the interval×congruence
   development in [Transfer_function/ZIntervalCongruence/RemTheory.v]; the
   two share the affine-map idea for the constant-divisor case, but this
   one has no congruence to sharpen the envelope with.  The shared
   [itv_add_const] machinery lives in [AddTheory.v]. *)

From Stdlib Require Import ZArith Lia Zquot.
Require Import ssreflect ssrbool ssrfun.
From FastExtraction Require Import Fuel.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice
  BoundAbstraction AbstractionCombination BoundLattice
  autoreflect
  ZTheory
  ZInterval ZIntervalTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.AddTheory
  Transfer_function.ZInterval.RemOps
  Transfer_function.ZInterval.OppTheory.

Import RemOps.Private.

Open Scope Z_scope.
Generalizable All Variables.

Section Interval_rem.

(** * The algorithm, in one place.

    This section is the map for the whole file: how [interval_rem_pos_pos] is
    computed, which cases are O(1), which need a scan, and how the scans
    behave in the worst case.  Each claim below is a lemma further down; the
    point here is the shape.  The executable side lives in [RemOps.v];
    this file proves its soundness and bestness.

   ** The dispatch.  [interval_rem_pos_pos_spec i2 i1] — the reference
    spelling the lemmas below are stated against — tries the closed forms in
    order and falls back to the residual scans.  Every closed form is O(1) —
    constant work in the interval bounds — and *best* (the image's hull is
    exact).  [RemOps.interval_rem_pos_pos] computes the same thing as one
    ordered decision tree; [interval_rem_pos_pos_E] is the bridge.

    - [interval_rem_fullb] / [interval_rem_spanningb] — the dividend reaches
      the divisor's top [h1-1] and overlaps, or spans a full block for the
      largest divisor.  The image's hull is exactly [[0, h1-1]] (best,
      [interval_rem_pos_pos_full_best] / [interval_rem_pos_pos_spanning_best]).
    - [interval_narrow_divb] — every divisor exceeds every dividend in
      magnitude, so [Z.rem] is the identity: the image's hull is [i2] itself
      (best, [interval_rem_pos_pos_narrow_best]).
    - [interval_rem_belowb] — [h2 < h1]: the dividend's top is below the
      divisor's top.  The image's hull is exactly [[0, h2]] (best,
      [interval_rem_pos_pos_below_best]).
    - [interval_rem_high_divb] — [h2 < 2 * l1]: every divisor sits in the
      upper half of the dividend, so [Z.rem c2 c1 = c2 - c1] (quotient 1).
      The image's hull is exactly [[l2 - h1, h2 - l1]] (best,
      [interval_rem_pos_pos_high_div_best]).
    - Otherwise the *residual* region (below).

   ** The residual region.

    The residual is the disjoint positive/positive shape not caught above:
    the divisor range lies no higher than the dividend's bottom, is narrower
    than a block, and is disjoint:

        [0 <= l2], [0 < l1], [l1 <= h1], [h1 <= l2], [l2 <= h2],
        [d := h2 - l2 < h1], [2 * l1 <= h2]   (the last excludes [high_div])

    Its image's hull is exactly [[mn, mx]] with both endpoints attained — there
    is no cheaper sound answer (best, [interval_rem_residual_best]).  The two
    bounds are computed independently, each with its own early exit.

    ** The maximum has an O(1) fast path.  In the residual region the divisor
    range can overlap the *top* quotient-block of [h2] — the divisors [c1]
    with [c1 > h2/2], where [h2 rem c1 = h2 - c1] (quotient exactly 1) — iff
    it reaches [h2/2 + 1], i.e. iff [h2 < 2 * h1].  Within that block
    [h2 rem c1 = h2 - c1] *decreases* as [c1] grows (and never wraps, because
    [c1 <= l2] keeps [h2 - c1 >= d]), so the block's maximum is at its low
    edge [A := h2/2 + 1], equal to [h2 - A]; every divisor below the block is
    bounded by [c1 - 1 <= A - 1].  Hence [mx = h2 - max(l1, h2/2 + 1)] in one
    division ([rem_max_top], used by [rem_max_result] when [h2 < 2 * h1]).
    This covers most of the residual at no scanning cost at all.

    ** The scans. When [h2 >= 2 * h1] the maximum sits in an arbitrary
    quotient-block of [h2] and is factorization-bound, so [rem_max_result]
    falls back to [rem_max_scan]; the minimum is always factorization-bound
    ([min = 0] iff some divisor in [l1..h1] divides an element of [l2..h2] —
    no O(1) test exists), so [rem_min_scan] always runs.  The two scans walk
    the divisor range [c1 in [l1..h1]]:
    - [rem_min_scan] ascends from [l1], accumulating [Z.min]; it exits at the
      first divisor with [rem_min_c1 = 0] (the absolute minimum, un-beatable).
    - [rem_max_scan] descends from [h1], accumulating [Z.max]; it exits as
      soon as the running max reaches [c1 - 1], which no smaller divisor can
      exceed ([rem_max_c1 <= c'-1 < c1-1] for [c' < c1]).
    Each is a [Fixpoint] on a [nat] fuel constant ([rem_min_fuel] /
    [rem_max_fuel]); running out returns [None] and the residual builder
    degrades the whole answer to the sound [[0, h1-1]].

    ** Empirical behaviour, and the linear worst case.  In practice both scans
    exit early: the min exits at step 1 in ~85% of residual cases (the
    pigeonhole [d + 1 >= l1] already gives [rem_min_c1 l1 = 0], and [min > 0]
    is rare, ~1%); the max exits early in ~98% of its fallback cases.  The
    worst case, though, is genuinely linear in the divisor range, not
    sqrt-like: with a singleton dividend ([d = 0]) the max scan descends
    ~[h1 / 3] steps (e.g. [h2 = 500000, h1 = 250000] → ~83334), and the min
    scan up to ~[h1 / 2].  No sqrt(n) algorithm exists: a per-quotient-block
    decomposition is not exact on block bottoms alone (the wrap value [c1 - 1]
    sits at the top of a block), and even evaluating both block endpoints is
    ~2x slower than the scan's early exit; the min's [min = 0] question is a
    factorization oracle.  This is why the scans take fuel: they are exact up
    to [h2 ~ 2^16], and beyond that degrade to the sound [[0, h1-1]] — a
    precision/termination tradeoff, not an algorithmic gap.

   (The single-value development is the plain-interval instance of the
    interval×congruence one in
    [Transfer_function/ZIntervalCongruence/RemTheory.v].) *)

(** * Foundational arithmetic of [Z.rem].

    Pure [ZArith], no abstract domains.  [Z.rem] uses [|d|] as its modulus
    and has the sign of the dividend; it relates to [Z.quot] by
    [c rem n = c - n * (c quot n)]. *)

(** * Specification-only companions of [RemOps.v].

    These four detectors and the fuel-coverage predicate are not computed by
    [interval_rem]: [interval_rem_reaches_topb] replaced the first two in the
    dispatch, and the fuel trio only ever appears in side conditions.  They
    live here so [RemOps.v] holds nothing but the extracted core. *)

(** *** Proof-free views of the guarded scans.

    The residual scans in [RemOps.v] carry the order facts their divisor's
    non-zeroness is built from, so their applied forms mention proof terms.
    Nothing below reasons about those proofs — the value does not depend on
    them — so each guarded definition gets a view with the [Prop] arguments
    dropped, and a [_v_E] bridge proved once by induction on the fuel with
    the varying divisor and its proof generalised together (never inducting
    on the proof).  Every statement in this file is against the views; the
    bridges are used only where the extracted function itself appears. *)
Definition rem_max_c1_v (h2 d c1 : Z) : Z :=
  if Z.rem h2 c1 <? d then c1 - 1 else Z.rem h2 c1.

Definition rem_min_c1_v (l2 h2 c1 : Z) : Z :=
  if Z.quot (l2 + c1 - 1) c1 * c1 <=? h2 then 0 else Z.rem l2 c1.

Lemma rem_max_c1_v_E (h2 d c1 : Z) (Hc1 : 0 < c1) :
  rem_max_c1 h2 d c1 Hc1 = rem_max_c1_v h2 d c1.
Proof. by rewrite /rem_max_c1 /rem_max_c1_v /ZPrimitives.rem_non_zero. Qed.

Lemma rem_min_c1_v_E (l2 h2 c1 : Z) (Hc1 : 0 < c1) :
  rem_min_c1 l2 h2 c1 Hc1 = rem_min_c1_v l2 h2 c1.
Proof.
  by rewrite /rem_min_c1 /rem_min_c1_v /ZPrimitives.rem_non_zero
             /ZPrimitives.quot_non_zero.
Qed.

Fixpoint rem_max_scan_v (fuel : Fuel.t) (h2 d l1 c1 acc : Z) : option Z :=
  match fuel with
  | Fuel.Stop => None
  | Fuel.More k =>
      let a := Z.max acc (rem_max_c1_v h2 d c1) in
      if a >=? c1 - 1 then Some a
      else if c1 =? l1 then Some a
      else rem_max_scan_v k h2 d l1 (c1 - 1) a
  end.

Fixpoint rem_min_scan_v (fuel : Fuel.t) (l2 h2 h1 c1 acc : Z) : option Z :=
  match fuel with
  | Fuel.Stop => None
  | Fuel.More k =>
      let a := Z.min acc (rem_min_c1_v l2 h2 c1) in
      if a =? 0 then Some a
      else if c1 =? h1 then Some a
      else rem_min_scan_v k l2 h2 h1 (c1 + 1) a
  end.

Lemma rem_max_scan_v_E (fuel : Fuel.t) (h2 d l1 : Z) :
  forall (c1 acc : Z) (Hl1 : 0 < l1) (Hc1 : l1 <= c1),
    rem_max_scan fuel h2 d l1 c1 acc Hl1 Hc1
    = rem_max_scan_v fuel h2 d l1 c1 acc.
Proof.
  elim: fuel => [|k IH] c1 acc Hl1 Hc1 //=.
  rewrite rem_max_c1_v_E.
  case: (_ >=? _) => //.
  case: (Z.eq_dec c1 l1) => [->|Hne]; first by rewrite Z.eqb_refl.
  by rewrite (proj2 (Z.eqb_neq c1 l1) Hne) IH.
Qed.

Lemma rem_min_scan_v_E (fuel : Fuel.t) (l2 h2 h1 : Z) :
  forall (c1 acc : Z) (Hc1 : 0 < c1),
    rem_min_scan fuel l2 h2 h1 c1 acc Hc1
    = rem_min_scan_v fuel l2 h2 h1 c1 acc.
Proof.
  elim: fuel => [|k IH] c1 acc Hc1 //=.
  rewrite rem_min_c1_v_E.
  case: (_ =? 0) => //.
  by case: (c1 =? h1) => //; rewrite IH.
Qed.

Definition rem_max_result_v (h2 d l1 h1 : Z) : option Z :=
  if h2 <? ZPrimitives.two * h1 then Some (rem_max_top h2 l1)
  else rem_max_scan_v rem_max_fuel h2 d l1 h1 0.

Lemma rem_max_result_v_E (h2 d l1 h1 : Z) (Hl1 : 0 < l1) (Hh1 : l1 <= h1) :
  rem_max_result h2 d l1 h1 Hl1 Hh1 = rem_max_result_v h2 d l1 h1.
Proof.
  rewrite /rem_max_result /rem_max_result_v.
  by case: (_ <? _) => //; rewrite rem_max_scan_v_E.
Qed.

Definition interval_rem_residual_v (i2 i1 : interval) : interval :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      let d := h2 - l2 in
      match rem_min_scan_v rem_min_fuel l2 h2 h1 l1 (h1 - 1) with
      | Some mn =>
          match rem_max_result_v h2 d l1 h1 with
          | Some mx => (WithTop.NotTop mn, WithTop.NotTop mx)
          | None => (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))
          end
      | None => (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))
      end
  | _, _ => (WithTop.Top, WithTop.Top)
  end.

Lemma interval_rem_residual_v_E (l2 h2 l1 h1 : Z)
                                (Hl1 : 0 < l1) (Hh1 : l1 <= h1) :
  interval_rem_residual l2 h2 l1 h1 Hl1 Hh1
  = interval_rem_residual_v (WithTop.NotTop l2, WithTop.NotTop h2)
                            (WithTop.NotTop l1, WithTop.NotTop h1).
Proof.
  rewrite /interval_rem_residual /interval_rem_residual_v rem_min_scan_v_E.
  case: (rem_min_scan_v _ _ _ _ _ _) => // mn.
  by rewrite rem_max_result_v_E.
Qed.


(** ** The reference dispatch's detectors and result views.

    These name the cases of [interval_rem_pos_pos_spec] below, which is the
    guard-by-guard spelling every bestness lemma in this file is stated
    against.  [RemOps.interval_rem_pos_pos] computes the same function as one
    ordered decision tree with the quadrant carried in its type, and
    [interval_rem_pos_pos_E] is the bridge; none of the definitions here is
    reachable from the extracted code. *)

(** Narrow-dividend detection: when the dividend [i2] is bounded and every
    divisor in [i1] exceeds it in magnitude ([itv_abs_min] of [i1] bounds
    every divisor below by [B] and both dividend bounds are strictly below
    [B]), [Z.rem] is the identity ([Z_rem_small_abs]), so the best result
    interval is just [i2]. *)
Definition interval_narrow_divb (i2 i1 : interval) : bool :=
  match i2, ZIntervalOps.itv_abs_min i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), Some b =>
      (Z.abs l2 <? b) && (Z.abs h2 <? b)
  | _, _ => false
  end.

(** Positive dividend × positive divisor ([0 <= l2], [0 < l1]), non-empty ([l1 <=
    h1], [l2 <= h2]), where the dividend is crossed by h2 [l1 <= h2 < h1].  The
    image's hull is then exactly [[0, h2]], both endpoints are attained.
    (the high bound is attained with c2=h2,c1=h2+1; 0 with c2=h2,c1=h2). *)
Definition interval_rem_belowb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1) && (l2 <=? h2) && (h2 <? h1) && (l1 <=? h2)
  | _, _ => false
  end.

(** The best interval when the dividend top is below the divisor's top:
   [[0, h2]]. *)
Definition interval_rem_below (i2 : interval) : interval :=
  match i2 with
  | (WithTop.NotTop _, WithTop.NotTop h2) => (WithTop.NotTop 0, WithTop.NotTop h2)
  | _ => (WithTop.Top, WithTop.Top) 
  (* XXX: Likewise. Probably we want interval_rem_belowb as a precondition.
     This function is 
   *)
  end.

(** A variant of interval_rem_belowb where h1 is unbounded.
    TODO: Should be blent with interval_rem_belowb.
 *)
Definition interval_rem_below_topb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.Top) =>
      (0 <=? l2) && (0 <? l1) && (l2 <=? h2) && (l1 <=? h2)
  | (WithTop.NotTop l2, WithTop.Top), (WithTop.NotTop l1, WithTop.Top) =>
      (0 <=? l2) && (0 <? l1)
  | _, _ => false
  end.

(** The best interval in the below-top case: [[0, h2]] ([[0, Top]] when the
    dividend is unbounded above). *)
Definition interval_rem_below_top (i2 : interval) : interval :=
  match i2 with
  | (WithTop.NotTop _, WithTop.NotTop h2) => (WithTop.NotTop 0, WithTop.NotTop h2)
  | (WithTop.NotTop _, WithTop.Top) => (WithTop.NotTop 0, WithTop.Top)
  | _ => (WithTop.Top, WithTop.Top)
  end.

(** Positive dividend × positive divisor, dividend strictly above the divisor
    half-way mark: [0 <= l2], [0 < l1], [l1 <= h1], [h1 <= l2], [l2 <= h2],
    [2 * l1 > h2].  Every divisor then sits in the upper half of every
    dividend, so [Z.rem c2 c1 = c2 - c1] (the truncating quotient is exactly
    1) and the image is exactly the hull [[l2 - h1, h2 - l1]], both
    endpoints attained — witnesses in [RemTheory]
    ([interval_rem_pos_pos_high_div_best]).  This is the clean O(1) sub-case
    of the residual region where the [[0, h1-1]] sound answer is never
    reached.  (The [h1 <= l2] is the residual disjointness; the enclosing
    [0 <= l2]/[0 < l1] keep it inside the positive quarter.) *)
Definition interval_rem_high_divb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1) && (h1 <=? l2)
      && (l2 <=? h2) && (h2 <? 2 * l1)
  | _, _ => false
  end.

(** The best interval in the high-divisor case: [[l2 - h1, h2 - l1]]. *)
Definition interval_rem_high_div (i2 i1 : interval) : interval :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (WithTop.NotTop (l2 - h1), WithTop.NotTop (h2 - l1))
  | _, _ => (WithTop.Top, WithTop.Top)
  end.

(** Residual-region detector: exactly the [min,max]-scan region above (see the
    header), including the explicit [2 * l1 <= h2] that excludes the
    already-closed [high] case, and [h2 - l2 < h1] excluding [spanning]. *)
Definition interval_rem_residualb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1) && (h1 <=? l2) && (l2 <=? h2)
      && (h2 - l2 <? h1) && (2 * l1 <=? h2)
  | _, _ => false
  end.

(** Positive dividend × positive divisor, dividend *unbounded above*
    ([h2 = Top]) and divisor finite [l1,h1]: the dividend spans a full block
    mod every finite divisor, so the image is exactly [[0, h1-1]].
    This is the [h2 = Top] variant of the spanning case. The non-top
    test is [interval_rem_spanningb].

    TODO: Shouldn't this be groupped with the interval_rem_spanningb test? *)
Definition interval_rem_spanning_topb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.Top), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1)
  | _, _ => false
  end.

(** The best interval in the spanning case: [[0, h1-1]]. *)
Definition interval_rem_spanning (i1 : interval) : interval :=
  match i1 with
  | (_, WithTop.NotTop h1) => (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))
  | _ => (WithTop.Top, WithTop.Top) 
  (* TODO: Isn't this unreachable?  Take spanningb \/ spanning_topb as a precondition?
     This function is probably not useful in the implementation; we can report the interval
     directly from h1. *)
  end.

(** Positive dividend × positive divisor: [0 <= l2], [0 < l1], [l1 <= h1].
    Every remainder then lies in [[0, h1-1]] (by [Z_rem_bounds]), so
    [[0, h1-1]] is a *sound* over-approximation — the cheap answer that
    replaces [Top] in the hard case. *)
Definition interval_rem_pos_pos_fallbackb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1)
  | _, _ => false
  end.

(** The two ways a non-negative dividend can reach the divisor's top, as one
    guard.  [interval_rem_fullb] and [interval_rem_spanningb] share the
    positive-quadrant prefix and give the same answer, [[0, h1-1]], each best
    on its own precondition; grouped, the prefix and the destructuring are
    evaluated once and the two tails are what the [||] chooses between. *)
Definition interval_rem_reaches_topb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1)
      && (((l2 <=? h1 - 1) && (h1 - 1 <=? h2) && (l1 <=? h2))
          || (h2 - l2 >=? h1))
  | _, _ => false
  end.

(** Positive dividend × positive divisor, dividend spanning a full block for
    the largest divisor: [h2 - l2 >= h1].  The image is then exactly
    [[0, h1-1]], both endpoints attained — witnesses in [RemTheory]
    ([interval_rem_pos_pos_spanning_best]); flagship
    [[0,10] rem [3,4] = [0,3]]. *)
Definition interval_rem_spanningb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1) && (h2 - l2 >=? h1)
  | _, _ => false
  end.

(** Positive dividend × positive divisor, dividend reaching [h1-1] and
    overlapping the divisor: [interval_rem_pos_pos_fallbackb] plus [l2 <= h1-1 <= h2]
    and [l1 <= h2].  Then [0] is attained (some [x] in the overlap has
    [x rem x = 0]) and [h1-1] is attained (at [c2 = h1-1], [c1 = h1]), so
    the image's hull is exactly [[0, h1-1]] — best.  This is the
    complementary case to [interval_rem_spanningb]: it covers dividends that
    reach the divisor's top without spanning a full block (e.g.
    [[3,6] rem [4,5] = [0,4]]). *)
Definition interval_rem_fullb (i2 i1 : interval) : bool :=
  match i2, i1 with
  | (WithTop.NotTop l2, WithTop.NotTop h2), (WithTop.NotTop l1, WithTop.NotTop h1) =>
      (0 <=? l2) && (0 <? l1) && (l1 <=? h1) && (l2 <=? h1 - 1)
      && (h1 - 1 <=? h2) && (l1 <=? h2)
  | _, _ => false
  end.

(** A fuel computed from the divisor range, guaranteed to cover both scans (see
    [rem_fuel_for_spec] in [RemTheory.v]): each scan walks [c1] across
    [[l1, h1]] one step per fuel unit, so a fuel equal to the width [h1 - l1 + 1]
    covers it.  Theorem-land only: it is a [Z.to_nat] of an operand magnitude,
    the value position [ExtrOcamlNatProofOnly.v] keeps [nat] out of, and nothing
    extracted refers to it. *)
Definition rem_fuel_for (l1 h1 : Z) : nat := Z.to_nat (h1 - l1 + 1).

(** ** When the shipped fuel is enough.

    The scans walk *one sign half* of the divisor range — the leaf sees
    [itv_strictly_positive_part i1], or the negation of
    [itv_strictly_negative_part i1], never [i1] itself.  So the shipped fuel
    covers an input exactly when each half spans at most [rem_min_fuel]
    values.  On a sign-definite divisor that is the divisor's own width; the
    per-half form matters for a divisor that crosses zero, and for one
    unbounded on the side the leaf never sees — [[-100000, Top]] has a
    100000-wide negative half however narrow its interval reads.

    A half with a [Top] bound never reaches a scan, so it is covered for
    free. *)
Definition rem_half_fuel_ok (i : interval) : bool :=
  match i with
  | (WithTop.NotTop a, WithTop.NotTop b) => Nat.leb (rem_fuel_for a b) rem_min_fuel
  | _ => true
  end.

Definition rem_fuel_covers (i1 : interval) : bool :=
  rem_half_fuel_ok (ZInterval.itv_strictly_positive_part i1)
  && rem_half_fuel_ok (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)).

(** No scan runs on a narrow input, so it needs no fuel at all. *)
Definition rem_fuel_suffices (i2 i1 : interval) : bool :=
  rem_fuel_covers i1 || interval_narrow_divb i2 i1.

(** A singleton divisor is always covered: each sign half has at most one
    value. *)
Lemma rem_fuel_covers_singleton (n : Z) :
  rem_fuel_covers (WithTop.NotTop n, WithTop.NotTop n).
Proof.
  have Hle : forall a b, b <= a -> (rem_fuel_for a b <= rem_min_fuel)%nat.
  { move=> a b Hab. apply: (Nat.le_trans _ 1); last by apply/Nat.leb_le; vm_compute.
    rewrite /rem_fuel_for. lia. }
  apply/andP; split; apply/Nat.leb_le; apply: Hle; cbn; lia.
Qed.

(** The dispatch, guard by guard — the shape every bestness lemma below is
    stated against.  In order, each case best: a dividend reaching [h1-1] and
    overlapping the divisor and a dividend spanning a full block, grouped as
    [interval_rem_reaches_topb] (hull exactly [[0, h1-1]]); a narrow dividend
    ([interval_narrow_divb], identity); a dividend top below the divisor's top
    ([interval_rem_belowb], exactly [[0, h2]]); a divisor range in the
    dividend's upper half ([interval_rem_high_divb], exactly
    [[l2 - h1, h2 - l1]]); the residual region ([interval_rem_residualb],
    exact hull via the two scans); a dividend unbounded above
    ([interval_rem_spanning_topb], exactly [[0, h1-1]]); a divisor unbounded
    above ([interval_rem_below_topb], exactly [[0, h2]] or [[0, Top]]) — and
    the sound [[0, h1-1]] ([interval_rem_pos_pos_fallbackb]) for a positive
    dividend × positive divisor otherwise; the top interval (sound only)
    outside the quadrant.

    [RemOps.interval_rem_pos_pos] computes the same function on the quadrant
    as one ordered decision tree, taking the quadrant and both non-emptiness
    facts as erased arguments instead of testing them;
    [interval_rem_pos_pos_E] is the bridge, and [interval_rem_pos_pos_sound]
    and [interval_rem_pos_pos_best] are the only two places it is used. *)
Definition interval_rem_pos_pos_spec (i2 i1 : interval) : interval :=
  if interval_rem_reaches_topb i2 i1 then interval_rem_spanning i1
  else if interval_narrow_divb i2 i1 then i2
  else if interval_rem_belowb i2 i1 then interval_rem_below i2
  else if interval_rem_high_divb i2 i1 then interval_rem_high_div i2 i1
  else if interval_rem_residualb i2 i1 then interval_rem_residual_v i2 i1
  else if interval_rem_spanning_topb i2 i1 then interval_rem_spanning i1
  else if interval_rem_below_topb i2 i1 then interval_rem_below_top i2
  else if interval_rem_pos_pos_fallbackb i2 i1 then interval_rem_spanning i1
  else (WithTop.Top, WithTop.Top).

(** The bridge from the executable dispatch to the reference above.  Every
    side condition is an argument of [RemOps.interval_rem_pos_pos], so this
    holds whenever the term typechecks: off the quadrant, or on an empty
    operand, the two spellings do differ — both are sound there and neither is
    best — but the split functions never build such a call. *)
Lemma interval_rem_pos_pos_E
      (l2 : Z) (h2 : WithTop.with_top Z) (l1 : Z) (h1 : WithTop.with_top Z)
      (Hl2 : 0 <= l2) (Hl1 : 0 < l1)
      (Hn2 : non_bottom (WithTop.NotTop l2, h2))
      (Hn1 : non_bottom (WithTop.NotTop l1, h1)) :
  interval_rem_pos_pos l2 h2 l1 h1 Hl2 Hl1 Hn2 Hn1
  = interval_rem_pos_pos_spec (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1).
Proof.
  have E1 : (0 <=? l2) = true by apply/Z.leb_le.
  have E2 : (0 <? l1) = true by apply/Z.ltb_lt.
  move: Hn2. move: Hn1.
  case: h1 => [|h1]; case: h2 => [|h2] Hn1 Hn2;
    rewrite /interval_rem_pos_pos /interval_rem_pos_pos_spec.
  - (* divisor and dividend both unbounded above: [below_top] *)
    by cbn [interval_rem_reaches_topb interval_narrow_divb interval_rem_belowb
            interval_rem_high_divb interval_rem_residualb
            interval_rem_spanning_topb interval_rem_below_topb
            interval_rem_pos_pos_fallbackb interval_rem_below_top andb];
       rewrite E1 E2.
  - (* divisor unbounded above, dividend finite: [narrow] or [below_top] *)
    have Hl2h2 : l2 <= h2 := Hn2.
    have Eabs2 : Z.abs l2 = l2 by apply: Z.abs_eq; lia.
    have Eabsh : Z.abs h2 = h2 by apply: Z.abs_eq; lia.
    cbn [interval_rem_reaches_topb interval_rem_belowb interval_rem_high_divb
         interval_rem_residualb interval_rem_spanning_topb
         interval_rem_pos_pos_fallbackb interval_narrow_divb ZIntervalOps.itv_abs_min
         ZIntervalOps.Private.itv_abs_min
         interval_rem_below_topb interval_rem_below_top andb].
    rewrite E1 E2 Eabs2 Eabsh.
    case: (Z.lt_ge_cases h2 l1) => Hcmp.
    + have A : (h2 <? l1) = true by apply/Z.ltb_lt.
      have B : (l2 <? l1) = true by apply/Z.ltb_lt; lia.
      by rewrite A B.
    + have A : (h2 <? l1) = false by apply/Z.ltb_ge.
      have B : (l1 <=? h2) = true by apply/Z.leb_le.
      have C : (l2 <=? h2) = true by apply/Z.leb_le.
      by rewrite A B C !andbF.
  - (* dividend unbounded above, divisor finite: [spanning_top] *)
    have Hl1h1 : l1 <= h1 := Hn1.
    have E3 : (l1 <=? h1) = true by apply/Z.leb_le.
    by cbn [interval_rem_reaches_topb interval_narrow_divb interval_rem_belowb
            interval_rem_high_divb interval_rem_residualb
            interval_rem_spanning_topb interval_rem_spanning andb];
       rewrite E1 E2 E3.
  - (* all four bounds finite: the five-case tree *)
    have Hl2h2 : l2 <= h2 := Hn2.
    have Hl1h1 : l1 <= h1 := Hn1.
    have E3 : (l1 <=? h1) = true by apply/Z.leb_le.
    have E4 : (l2 <=? h2) = true by apply/Z.leb_le.
    have Eabs2 : Z.abs l2 = l2 by apply: Z.abs_eq; lia.
    have Eabsh : Z.abs h2 = h2 by apply: Z.abs_eq; lia.
    rewrite /interval_rem_quadrant /ZPrimitives.two.
    cbn [interval_rem_reaches_topb interval_narrow_divb ZIntervalOps.itv_abs_min
         ZIntervalOps.Private.itv_abs_min
         interval_rem_belowb interval_rem_high_divb interval_rem_residualb
         interval_rem_spanning_topb interval_rem_below_topb
         interval_rem_pos_pos_fallbackb interval_rem_spanning
         interval_rem_below interval_rem_high_div andb].
    rewrite E1 E2 E3 E4 Eabs2 Eabsh.
    case: (Z.lt_ge_cases h2 h1) => Hh2h1.
    { (* [h2 < h1]: narrow or below *)
      have A : (h2 <? h1) = true by apply/Z.ltb_lt.
      have D2 : (h2 - l2 >=? h1) = false by rewrite Z.geb_leb; apply/Z.leb_gt; lia.
      rewrite A D2.
      case: (Z.lt_ge_cases h2 l1) => Hcmp.
      - (* narrow *)
        have B : (h2 <? l1) = true by apply/Z.ltb_lt.
        have C : (l2 <? l1) = true by apply/Z.ltb_lt; lia.
        have F : (l1 <=? h2) = false by apply/Z.leb_gt; lia.
        by rewrite B C F !andbF.
      - (* below: the spec takes [full] when [h2 = h1-1] and [below] otherwise,
           and [[0, h1-1]] is then [[0, h2]] *)
        have B : (h2 <? l1) = false by apply/Z.ltb_ge.
        have F : (l1 <=? h2) = true by apply/Z.leb_le.
        rewrite B F.
        case: (Z.le_gt_cases (h1 - 1) h2) => Hedge.
        + have G : (h1 - 1 <=? h2) = true by apply/Z.leb_le.
          have H : (l2 <=? h1 - 1) = true by apply/Z.leb_le; lia.
          have Eedge : h1 - 1 = h2 by lia.
          by rewrite G H Eedge.
        + have G : (h1 - 1 <=? h2) = false by apply/Z.leb_gt.
          by rewrite G !andbF. }
    { (* [h1 <= h2] *)
      have A : (h2 <? h1) = false by apply/Z.ltb_ge.
      rewrite A.
      case: (Z.lt_ge_cases l2 h1) => Hl2h1.
      - (* spanning, low block *)
        have B : (l2 <? h1) = true by apply/Z.ltb_lt.
        have H : (l2 <=? h1 - 1) = true by apply/Z.leb_le; lia.
        have G : (h1 - 1 <=? h2) = true by apply/Z.leb_le; lia.
        have F : (l1 <=? h2) = true by apply/Z.leb_le; lia.
        by rewrite B H G F.
      - have B : (l2 <? h1) = false by apply/Z.ltb_ge.
        have H : (l2 <=? h1 - 1) = false by apply/Z.leb_gt; lia.
        have K : (h1 <=? l2) = true by apply/Z.leb_le.
        rewrite B H K.
        case: (Z.le_gt_cases h1 (h2 - l2)) => Hwide.
        + (* spanning, full block *)
          have C : (h1 <=? h2 - l2) = true by apply/Z.leb_le.
          have D2 : (h2 - l2 >=? h1) = true by apply/Z.geb_le.
          by rewrite C D2 orbT.
        + have C : (h1 <=? h2 - l2) = false by apply/Z.leb_gt.
          have D2 : (h2 - l2 >=? h1) = false by rewrite Z.geb_leb; apply/Z.leb_gt; lia.
          have Nb : (h2 <? l1) = false by apply/Z.ltb_ge; lia.
          have Nl : (l1 <=? h2) = true by apply/Z.leb_le; lia.
          rewrite C D2 Nb !andbF.
          case: (Z.lt_ge_cases h2 (2 * l1)) => Hhigh.
          * (* high *)
            have P : (h2 <? 2 * l1) = true by apply/Z.ltb_lt.
            by rewrite P.
          * (* residual *)
            have P : (h2 <? 2 * l1) = false by apply/Z.ltb_ge.
            have Q : (h2 - l2 <? h1) = true by apply/Z.ltb_lt; lia.
            have R : (2 * l1 <=? h2) = true by apply/Z.leb_le.
            rewrite P Q R.
            by rewrite (interval_rem_residual_v_E l2 h2 l1 h1). }
Qed.

(** [Z.rem] uses [|d|] as its modulus: invariant under the sign of the
    divisor. *)
Lemma Z_rem_abs_r (c d : Z) : Z.rem c (Z.abs d) = Z.rem c d.
Proof.
  case: (Z.le_gt_cases 0 d) => Hd.
  - by rewrite Z.abs_eq.
  - by rewrite (Z.abs_neq d ltac:(lia)) (Z.rem_opp_r c d ltac:(lia)).
Qed.

(** [Z.rem] in terms of [Z.quot]. *)
Lemma Z_rem_quot_eq (c n : Z) : Z.rem c n = c - n * Z.quot c n.
Proof. have := Z.quot_rem' c n. lia. Qed.

(** When the dividend is strictly smaller in magnitude than the divisor,
    [Z.rem] is the identity.  This is what lets the divisor interval
    recognise [rem] as a no-op on a narrow dividend. *)
Lemma Z_rem_small_abs (c d : Z) : Z.abs c < Z.abs d -> Z.rem c d = c.
Proof.
  move=> Hlt.
  have He : 0 < Z.abs d by lia.
  rewrite -Z_rem_abs_r. set e := Z.abs d in He Hlt *.
  have Hne : e <> 0 by lia.
  case: (Z.le_gt_cases 0 c) => Hc.
  - apply: Z.rem_small. lia.
  - have Hs : Z.rem (-c) e = -c by apply: Z.rem_small; lia.
    by rewrite -(Z.opp_involutive c) (Z.rem_opp_l _ _ Hne) Hs.
Qed.

(** Sign and magnitude of [Z.rem]: a non-negative dividend yields a
    remainder in [[0, |d|)]; a non-positive dividend yields one in
    [(-|d|, 0]]. *)
Lemma Z_rem_bounds (c d : Z) : d <> 0 ->
  (0 <= c -> 0 <= Z.rem c d < Z.abs d) /\
  (c <= 0 -> - Z.abs d < Z.rem c d <= 0).
Proof.
  move=> Hd.
  have He : 0 < Z.abs d by lia.
  rewrite -Z_rem_abs_r.
  set e := Z.abs d in He *.
  have Hne : e <> 0 by lia.
  split=> Hc.
  - exact: Z.rem_bound_pos c e Hc He.
  - rewrite -(Z.opp_involutive c) (Z.rem_opp_l _ _ Hne).
    have Hb := Z.rem_bound_pos (- c) e ltac:(lia) He.
    lia.
Qed.

(** [|Z.rem c d| < |d|] for a nonzero divisor. *)
Lemma Z_rem_abs_lt (c d : Z) : d <> 0 -> Z.abs (Z.rem c d) < Z.abs d.
Proof.
  move=> Hd.
  have [Hpos Hneg] := Z_rem_bounds c d Hd.
  case: (Z.le_gt_cases 0 c) => Hc.
  - have := Hpos Hc. lia.
  - have := Hneg ltac:(lia). lia.
Qed.

(** [|Z.rem c d| <= |c|]: the remainder never exceeds the dividend in
    magnitude.  With a non-negative dividend this bounds the remainder above by
    the dividend, which is what lets an unbounded divisor ([h1 = Top]) still
    give the finite [[0, h2]] hull. *)
Lemma Z_rem_abs_le_l (c d : Z) : d <> 0 -> Z.abs (Z.rem c d) <= Z.abs c.
Proof.
  move=> Hd.
  case: (Z.lt_ge_cases (Z.abs c) (Z.abs d)) => Hcd.
  - rewrite (Z_rem_small_abs c d Hcd). lia.
  - have := Z_rem_abs_lt c d Hd. lia.
Qed.

(** [Z.quot _ n] is constant across an interval whose two endpoints share
    the same quotient: since [Z.quot] (truncation toward zero) is monotone
    in the dividend for fixed [n], equal quotients at the endpoints squeeze
    every value in between to that same block.  This is the certificate the
    constant-divisor [rem] case uses to read [q] off the dividend interval. *)
Lemma Z_quot_const_on_interval (l h n c : Z) :
  l <= c <= h -> Z.quot l n = Z.quot h n -> Z.quot c n = Z.quot l n.
Proof.
  move=> [Hlc Hch] Heq.
  case: (Z.lt_trichotomy n 0) => [Hn | [Hn | Hn]].
  - have R : forall x, Z.quot x n = - Z.quot x (- n).
    { move=> x. by rewrite -(Zquot_opp_r x (- n)) Z.opp_involutive. }
    rewrite !R in Heq *.
    have H1 := Z_quot_monotone l c (- n) ltac:(lia) Hlc.
    have H2 := Z_quot_monotone c h (- n) ltac:(lia) Hch.
    lia.
  - subst n. by rewrite !Zquot_0_r.
  - have H1 := Z_quot_monotone l c n ltac:(lia) Hlc.
    have H2 := Z_quot_monotone c h n ltac:(lia) Hch.
    lia.
Qed.

(** * Set-level facts about [collecting_rem]. *)

(** [Z.rem] of a divisor set that is entirely a nonzero constant [n], with a
    dividend whose quotient is constant [q], is the affine map [c ↦ c - n*q]:
    the result set is the collecting sum of the dividend set with the singleton
    [{-n*q}]. *)
Lemma collecting_rem_const_block (i2 i1 : interval) (n q : Z) :
  (exists c1, c1 ∈ γ[itv] i1 /\ c1 <> 0) ->
  (forall c1, c1 ∈ γ[itv] i1 -> c1 = n) ->
  (forall c2, c2 ∈ γ[itv] i2 -> Z.quot c2 n = q) ->
  collecting_rem (γ[itv] i2) (γ[itv] i1) ⊆⊇
  collecting_binary_forward Z.add (γ[itv] i2) {[ x | x = - (n * q) ]}.
Proof.
  move=> [d1 [Hd1 Hd1ne]] Hconst Hblock.
  apply propset_equiv_iff => x. split.
  - move=> [c2 [c1 [Hc2 [Hc1 [_ Heq]]]]].
    have Hc1n := Hconst c1 Hc1. subst c1.
    rewrite (Z_rem_quot_eq c2 n) (Hblock c2 Hc2) in Heq.
    exists c2, (- (n * q)).
    split; [exact: Hc2 | split; [by apply/propset_elem_of_iff | lia]].
  - move=> [c2 [k [Hc2 [Hk Hsum]]]].
    move/propset_elem_of_iff: Hk => Hk.
    have Hd1n := Hconst d1 Hd1.
    exists c2, n.
    have Hn : n <> 0 by move: Hd1ne; rewrite Hd1n.
    split; [exact: Hc2 | split; [by rewrite -Hd1n | split; [exact: Hn |]]].
    rewrite (Z_rem_quot_eq c2 n) (Hblock c2 Hc2). lia.
Qed.

(** [Z.rem] is the identity when every dividend value is strictly smaller in
    magnitude than every nonzero divisor value. *)
Lemma collecting_rem_identity (i2 i1 : interval) :
  (exists c1, c1 ∈ γ[itv] i1 /\ c1 <> 0) ->
  (forall c2, c2 ∈ γ[itv] i2 ->
    forall c1, c1 ∈ γ[itv] i1 -> c1 <> 0 -> Z.abs c2 < Z.abs c1) ->
  collecting_rem (γ[itv] i2) (γ[itv] i1) ⊆⊇ γ[itv] i2.
Proof.
  move=> [d1 [Hd1 Hd1ne]] Hnarrow.
  apply propset_equiv_iff => x. split.
  - move=> [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
    have Hsmall := Hnarrow c2 Hc2 c1 Hc1 Hc1ne.
    by rewrite (Z_rem_small_abs c2 c1 Hsmall) in Heq; rewrite -Heq.
  - move=> Hx.
    exists x, d1. split; [exact: Hx | split; [exact: Hd1 | split; [exact: Hd1ne |]]].
    exact: Z_rem_small_abs x d1 (Hnarrow x Hx d1 Hd1 Hd1ne).
Qed.

(** * The detectors. *)

(** [itv_abs_min] spec: it certifies a positive lower bound on the
    magnitude of every element of the interval. *)
Lemma itv_abs_min_spec (i : interval) (B : Z) :
  ZIntervalOps.itv_abs_min i = Some B ->
  0 < B /\ (forall c, c ∈ γ[itv] i -> B <= Z.abs c).
Proof.
  rewrite /ZIntervalOps.itv_abs_min.
  case: i => [[|l] [|h]] //=.
  - (* (Top, NotTop h) *)
    case Hh: (h <? 0) => // [= <-]. move: Hh => /Z.ltb_lt Hh.
    split; first lia.
    move=> c [_ Hhi]. have : c <= h by exact: Hhi. lia.
  - (* (NotTop l, Top) *)
    case Hl: (0 <? l) => // [= <-]. move: Hl => /Z.ltb_lt Hl.
    split; first lia.
    move=> c [Hlo _]. have : l <= c by exact: Hlo. lia.
  - (* (NotTop l, NotTop h) *)
    case Hl: (0 <? l) => [|]; last case Hh: (h <? 0) => //.
    + move=> [= <-]. move: Hl => /Z.ltb_lt Hl.
      split; first lia.
      move=> c [Hlo _]. have : l <= c by exact: Hlo. lia.
    + move=> [= <-]. move: Hh => /Z.ltb_lt Hh.
      split; first lia.
      move=> c [_ Hhi]. have : c <= h by exact: Hhi. lia.
Qed.

(** [interval_narrow_divb] certifies: every divisor value is nonzero and
    exceeds every dividend value in magnitude. *)
Lemma interval_narrow_divb_spec (i2 i1 : interval) :
  interval_narrow_divb i2 i1 ->
  (forall c1, c1 ∈ γ[itv] i1 -> c1 <> 0) /\
  (forall c2, c2 ∈ γ[itv] i2 ->
   forall c1, c1 ∈ γ[itv] i1 -> Z.abs c2 < Z.abs c1).
Proof.
  rewrite /interval_narrow_divb.
  case: i2 => [l2b h2b]. case: l2b => [|l2] //; case: h2b => [|h2] //.
  case HB: (ZIntervalOps.itv_abs_min i1) => [B|] //.
  move=> /andP [/Z.ltb_lt Hl2 /Z.ltb_lt Hh2].
  have [HBpos HBlow] := itv_abs_min_spec i1 B HB.
  split.
  - move=> c1 Hc1. have := HBlow c1 Hc1. lia.
  - move=> c2 Hc2 c1 Hc1.
    have HB1 := HBlow c1 Hc1.
    have Hc2abs : Z.abs c2 < B.
    { move/itv_gammaP: Hc2. simpl. move=> /andP [/Z.leb_le Hl /Z.leb_le Hh].
      lia. }
    lia.
Qed.

(** * Soundness of the envelope. *)

(** *** Positive dividend × positive divisor: sound [[0, h1-1]].

    When [0 <= l2], [0 < l1] and [l1 <= h1], every remainder lies in
    [[0, h1-1]] by [Z_rem_bounds] (the remainder is non-negative and strictly
    below the divisor, which is at most [h1]).  This is the cheap sound answer
    that replaces [Top] in the hard case. *)
Lemma collecting_rem_pos_pos_sound (l2 h2 l1 h1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 ->
  collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                 (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))
  ⊆ γ[itv] (WithTop.NotTop 0, WithTop.NotTop (h1 - 1)).
Proof.
  move=> Hl2 Hl1 Hl1h1.
  have Hh1 : 0 < h1 by lia.
  move=> x [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
  move/itv_gammaP: Hc2 => Hc2. move/itv_gammaP: Hc1 => Hc1.
  simpl in Hc2, Hc1.
  move: Hc2 => /andP [/Z.leb_le Hl2c /Z.leb_le Hch2].
  move: Hc1 => /andP [/Z.leb_le Hl1c /Z.leb_le Hch1].
  have Hc1pos : 0 < c1 by lia.
  have Hc1ne' : c1 <> 0 by lia.
  have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne'.
  have Hr : 0 <= Z.rem c2 c1 < Z.abs c1 := Hpos ltac:(lia).
  apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | apply/Z.leb_le]; lia.
Qed.

(** *** Dividend top below the divisor top ([h2 < h1]).

    When the dividend's top sits strictly below the divisor's top ([h2 < h1])
    and the two ranges overlap ([l1 <= h2]), every remainder is in [[0, h2]],
    and both endpoints are attained: [h2] at [(h2, h1)] (since [h2 < h1],
    [h2 rem h1 = h2]) and [0] at [(m, m)] for [m := max(l2, l1)] (which lies
    in both the dividend and divisor ranges: [l2 <= m <= h2] and
    [l1 <= m <= h1]).  So the image's hull is exactly [[0, h2]].  This is the
    whole [h2 < h1] region of the positive/positive quarter — the dividend may
    start below the divisor's minimum, unlike the narrower "inside" shape
    ([l1 <= l2]) this generalises. *)

(** Soundness: every remainder lies in [[0, h2]]. *)
Lemma collecting_rem_below_sound (l2 h2 l1 h1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> l2 <= h2 -> h2 < h1 ->
  collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                 (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))
  ⊆ γ[itv] (WithTop.NotTop 0, WithTop.NotTop h2).
Proof.
  move=> Hl2 Hl1 Hl1h1 Hl2h2 Hh2h1.
  move=> x [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
  move/itv_gammaP: Hc2 => Hc2. move/itv_gammaP: Hc1 => Hc1.
  simpl in Hc2, Hc1.
  move: Hc2 => /andP [/Z.leb_le Hl2c /Z.leb_le Hch2].
  move: Hc1 => /andP [/Z.leb_le Hl1c /Z.leb_le Hch1].
  have Hc1pos : 0 < c1 by lia.
  have Hc1ne' : c1 <> 0 by lia.
  have Hc2pos : 0 <= c2 by lia.
  have Hr_le : Z.rem c2 c1 <= c2.
  { rewrite (Z_rem_quot_eq c2 c1).
    have Hq : 0 <= Z.quot c2 c1 := Z.quot_pos c2 c1 Hc2pos Hc1pos.
    lia. }
  have Hr0 : 0 <= Z.rem c2 c1.
  { have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne'.
    lia. }
  apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | apply/Z.leb_le]; lia.
Qed.

(** *** Positive dividend, unbounded above, × finite positive divisor.

    When the dividend is unbounded above ([h2 = Top]) and the divisor is a
    finite positive range [l1,h1], every remainder lies in [[0, h1-1]] by
    [Z_rem_bounds] (non-negative, strictly below the divisor which is at most
    [h1]).  This is the sound half of [interval_rem_spanning_topb]. *)
Lemma collecting_rem_spanning_top_sound (l2 l1 h1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 ->
  collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.Top))
                 (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))
  ⊆ γ[itv] (WithTop.NotTop 0, WithTop.NotTop (h1 - 1)).
Proof.
  move=> Hl2 Hl1 Hl1h1.
  have Hh1 : 0 < h1 by lia.
  move=> x [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
  move/itv_gammaP: Hc2 => Hc2. move/itv_gammaP: Hc1 => Hc1.
  simpl in Hc2, Hc1.
  move: Hc2 => /andP [/Z.leb_le Hl2c _].
  move: Hc1 => /andP [/Z.leb_le Hl1c /Z.leb_le Hch1].
  have Hc1pos : 0 < c1 by lia.
  have Hc1ne' : c1 <> 0 by lia.
  have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne'.
  have Hr : 0 <= Z.rem c2 c1 < Z.abs c1 := Hpos ltac:(lia).
  apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | apply/Z.leb_le]; lia.
Qed.

(** Positive dividend, finite, × divisor unbounded above ([h1 = Top]).

    Every remainder is in [[0, h2]]: non-negative (divisor positive, dividend
    non-negative) and never exceeding the dividend, hence at most [h2]
    ([Z_rem_abs_le_l]).  This is the sound half of [interval_rem_below_topb]. *)
Lemma collecting_rem_below_top_sound (l2 h2 l1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 ->
  collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                 (γ[itv] (WithTop.NotTop l1, WithTop.Top))
  ⊆ γ[itv] (WithTop.NotTop 0, WithTop.NotTop h2).
Proof.
  move=> Hl2 Hl2h2 Hl1.
  move=> x [c2 [c1 [Hc2 [Hc1 [Hc1ne Hec]]]]].
  move/itv_gammaP: Hc2 => Hc2. move/itv_gammaP: Hc1 => Hc1.
  simpl in Hc2, Hc1.
  move: Hc2 => /andP [/Z.leb_le Hl2c /Z.leb_le Hch2].
  move: Hc1 => /andP [/Z.leb_le Hl1c _].
  have Hc1pos : 0 < c1 by lia.
  have Hc1ne' : c1 <> 0 by lia.
  have Hr0 : 0 <= Z.rem c2 c1.
  { have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne'. lia. }
  have Hrle : Z.rem c2 c1 <= c2.
  { have Habs := Z_rem_abs_le_l c2 c1 Hc1ne'.
    have Hc2ge : 0 <= c2 by lia.
    lia. }
  rewrite -Hec. apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | apply/Z.leb_le]; lia.
Qed.

(** Soundness of the below-top envelope branch, stated at the interval level.
    [interval_rem_below_topb] fires exactly when the divisor is unbounded above
    ([h1 = Top]) and the dividend is non-negative and overlaps it (finite or
    unbounded).  The result [interval_rem_below_top i2] is then sound: every
    remainder of a non-negative dividend is in [[0, h2]] (or [[0, Top]]). *)
Lemma interval_rem_below_top_envelope_sound (i2 i1 : interval) :
  interval_rem_below_topb i2 i1 = true ->
  Overapproximates (A:=itv) (interval_rem_below_top i2)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  rewrite /interval_rem_below_topb /interval_rem_below_top.
  case: i2 => [[|l2] [|h2]] //.
  - (* dividend Top *)
    case: i1 => [[|l1] [|h1]] //.
    move=> /andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1].
    move=> c [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
    have Hl2c : l2 <= c2 := gamma_itv_low l2 WithTop.Top c2 Hc2.
    have Hc2ge : 0 <= c2 by lia.
    have Hr : 0 <= Z.rem c2 c1.
    { have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne. exact: (proj1 (Hpos Hc2ge)). }
    rewrite -Heq. apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. exact: Hr.
  - (* dividend finite [l2,h2] *)
    case: i1 => [[|l1] [|h1]] //.
    move=> /andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl2h2] /Z.leb_le Hl1h2].
    move=> c Hc. exact: (collecting_rem_below_top_sound l2 h2 l1 Hl2 Hl2h2 Hl1 c Hc).
Qed.

(** *** Positive dividend unbounded above, × finite divisor: best [[0, h1-1]].

    The dividend is [Top] above, so it spans a full block mod the largest
    divisor [h1], giving the same exact [[0, h1-1]] hull as the finite
    [interval_rem_spanning_best] — both endpoints are attained and every
    remainder lies inside. *)
Lemma interval_rem_spanning_top_best (l2 l1 h1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 ->
  BestAbstraction (A:=itv) (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))
    (collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.Top))
                    (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))).
Proof.
  move=> Hl2 Hl1 Hl1h1.
  have Hh1 : 0 < h1 by lia.
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_itv_attained 0 (h1 - 1)).
  - (* 0 attained at (m, h1) with m a multiple of h1 in [l2, ∞) *)
    have Hh1gt : 0 < h1 by lia.
    have Hl2ge : 0 <= l2 by lia.
    set m := (Z.quot l2 h1 + 1) * h1.
    have Hl2m : l2 <= m.
    { rewrite /m.
      have Hrem : 0 <= Z.rem l2 h1 /\ Z.rem l2 h1 < h1 := Z.rem_bound_pos l2 h1 Hl2ge Hh1gt.
      rewrite (Z_rem_quot_eq l2 h1) in Hrem.
      lia. }
    have Hmrem : Z.rem m h1 = 0.
    { rewrite /m. exact: (Z_rem_mult (Z.quot l2 h1 + 1) h1). }
    have Hm2 : m ∈ γ[itv] (WithTop.NotTop l2, WithTop.Top).
    { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. lia. }
    have Hh1m : h1 ∈ γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1).
    { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
    have Hh1ne : h1 <> 0 by lia.
    exists m, h1. split; [exact: Hm2 | split; [exact: Hh1m | split; [exact: Hh1ne | by rewrite Hmrem]]].
  - (* h1-1 attained at (m, h1) with rem m h1 = h1-1, m in [l2, ∞) *)
    have Hh1gt : 0 < h1 by lia.
    have Hl2ge : 0 <= l2 by lia.
    have Hmrem : Z.rem ((Z.quot l2 h1 + 2) * h1 - 1) h1 = h1 - 1.
    { have Hq : h1 - 1 = Z.rem ((Z.quot l2 h1 + 2) * h1 - 1) h1.
      { have Hqge0 : 0 <= Z.quot l2 h1.
        { apply: Z.quot_pos; lia. }
        apply: (Zrem_unique_full ((Z.quot l2 h1 + 2) * h1 - 1) h1 (Z.quot l2 h1 + 1) (h1 - 1));
          [left; split; [lia | lia] | lia]. }
      symmetry. exact: Hq. }
    have Hm2m : l2 <= (Z.quot l2 h1 + 2) * h1 - 1.
    { have Hrem : 0 <= Z.rem l2 h1 /\ Z.rem l2 h1 < h1 := Z.rem_bound_pos l2 h1 Hl2ge Hh1gt.
      rewrite (Z_rem_quot_eq l2 h1) in Hrem. lia. }
    have Hm2g : (Z.quot l2 h1 + 2) * h1 - 1 ∈ γ[itv] (WithTop.NotTop l2, WithTop.Top).
    { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. lia. }
    have Hm1 : h1 ∈ γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1).
    { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
    have Hh1ne : h1 <> 0 by lia.
    exists ((Z.quot l2 h1 + 2) * h1 - 1), h1.
    split; [exact: Hm2g | split; [exact: Hm1 | split; [exact: Hh1ne | by rewrite Hmrem]]].
  - (* soundness: every remainder in [0, h1-1] *)
    move=> c [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
    have Hl2c : l2 <= c2 := gamma_itv_low l2 WithTop.Top c2 Hc2.
    move/itv_gammaP: Hc1 => /andP [/Z.leb_le Hl1c /Z.leb_le Hch1].
    have Hc1pos : 0 < c1 by lia.
    have Hc1ne' : c1 <> 0 by lia.
    have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne'.
    have Hr : 0 <= Z.rem c2 c1 < Z.abs c1 := Hpos ltac:(lia).
    rewrite -Heq. lia.
Qed.

(** [0] is attained at [(m, m)] for [m := max(l2, l1)]. *)
Lemma collecting_rem_below_0 (l2 h2 l1 h1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> l2 <= h2 -> h2 < h1 -> l1 <= h2 ->
  0 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                     (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
Proof.
  move=> Hl2 Hl1 Hl1h1 Hl2h2 Hh2h1 Hl1h2.
  set m := Z.max l2 l1.
  have Hl2m : l2 <= m by rewrite /m; lia.
  have Hmh2 : m <= h2 by rewrite /m; lia.
  have Hl1m : l1 <= m by rewrite /m; lia.
  have Hmh1 : m < h1 by lia.
  have Hm1 : m ∈ γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1).
  { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
  have Hm2 : m ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2).
  { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
  have Hmne : m <> 0 by lia.
  exists m, m.
  split; [exact: Hm2 |].
  split; [exact: Hm1 |].
  split; [exact: Hmne |].
  have Hrem : Z.rem m m = 0.
  { have Hne : m <> 0 by lia.
    have Hmm := Z.rem_mul 1 m Hne.
    by rewrite Z.mul_1_l in Hmm. }
  rewrite Hrem. reflexivity.
Qed.

(** [h2] is attained at [(h2, h1)]. *)
Lemma collecting_rem_below_h2 (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> l1 <= h2 -> h2 < h1 ->
  h2 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                      (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
Proof.
  move=> Hl2 Hl2h2 Hl1h2 Hh2h1.
  have Hh2in2 : h2 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2).
  { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
  have Hh1in1 : h1 ∈ γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1).
  { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
  have Hh1ne : h1 <> 0 by lia.
  have Hh2rem : Z.rem h2 h1 = h2.
  { apply: Z_rem_small_abs. lia. }
  exists h2, h1.
  split; [exact: Hh2in2 |].
  split; [exact: Hh1in1 |].
  split; [exact: Hh1ne |].
  rewrite Hh2rem. reflexivity.
Qed.

(** The below-top case is best: with an unbounded divisor [l1, Top) and a finite
    dividend [l2,h2] overlapping it, the image is exactly [[0, h2]].  [0] is
    attained at [(m,m)] with [m := max(l2,l1)] (both in range, since
    [l1 <= h2]), and [h2] is attained at [(h2, h2+1)] (a divisor above [h2]'s
    magnitude, so [h2 rem (h2+1) = h2]). *)
Lemma interval_rem_below_top_best (l2 h2 l1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h2 ->
  BestAbstraction (A:=itv) (WithTop.NotTop 0, WithTop.NotTop h2)
    (collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                    (γ[itv] (WithTop.NotTop l1, WithTop.Top))).
Proof.
  move=> Hl2 Hl2h2 Hl1 Hl1h2.
  have H0 : 0 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                                (γ[itv] (WithTop.NotTop l1, WithTop.Top)).
  { set m := Z.max l2 l1.
    have Hl2m : l2 <= m by rewrite /m; lia.
    have Hmh2 : m <= h2 by rewrite /m; lia.
    have Hl1m : l1 <= m by rewrite /m; lia.
    have Hm1 : m ∈ γ[itv] (WithTop.NotTop l1, WithTop.Top).
    { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. lia. }
    have Hm2 : m ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2).
    { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
    have Hmne : m <> 0 by lia.
    exists m, m. split; [exact: Hm2 | split; [exact: Hm1 | split; [exact: Hmne |]]].
    exact: (Z_rem_same m). }
  have Hh2 : h2 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                                  (γ[itv] (WithTop.NotTop l1, WithTop.Top)).
  { set d := h2 + 1.
    have Hd1 : d ∈ γ[itv] (WithTop.NotTop l1, WithTop.Top).
    { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. lia. }
    have Hd2 : h2 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2).
    { apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia. }
    have Hdne : d <> 0 by lia.
    have Hrem : Z.rem h2 d = h2.
    { apply: Z_rem_small_abs. lia. }
    exists h2, d. split; [exact: Hd2 | split; [exact: Hd1 | split; [exact: Hdne | by rewrite Hrem]]]. }
  have Hsub : collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                             (γ[itv] (WithTop.NotTop l1, WithTop.Top))
             ⊆ γ[itv] (WithTop.NotTop 0, WithTop.NotTop h2).
  { apply: collecting_rem_below_top_sound; lia. }
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_itv_attained 0 h2).
  - exact: H0.
  - exact: Hh2.
  - move=> c Hc. move: (Hsub c Hc). move/itv_gammaP. simpl.
    move=> /andP [/Z.leb_le H0c /Z.leb_le Hch]. lia.
Qed.

(** Dividend and divisor both unbounded above: [[l2, Top] × [l1, Top]] gives
    the image exactly [[0, Top]].  [0] is attained at [(m, m)] for
    [m := max(l2, l1)] ([Z_rem_same]), and the image is unbounded above —
    [c1 := max (M+2) (l2+1)] with [c2 := c1 - 1] gives
    [c2 rem c1 = c2 = c1 - 1 > M] — so [Top] is the lubtop.  Every remainder
    is non-negative (positive dividend, [Z_rem_bounds]), so [0] is the glb. *)
Lemma interval_rem_both_top_best (l2 l1 : Z) :
  0 <= l2 -> 0 < l1 ->
  BestAbstraction (A:=itv) (WithTop.NotTop 0, WithTop.Top)
    (collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.Top))
                    (γ[itv] (WithTop.NotTop l1, WithTop.Top))).
Proof.
  move=> Hl2 Hl1.
  apply: is_alpha_is_best_abstraction.
  apply/Conjunction.is_alpha_pair_iff; split.
  - (* glbtop: 0 attained and is the minimum. *)
    apply: glbtop_of_min.
    + set m := Z.max l2 l1.
      have Hm2 : m ∈ γ[itv] (WithTop.NotTop l2, WithTop.Top).
      { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. lia. }
      have Hm1 : m ∈ γ[itv] (WithTop.NotTop l1, WithTop.Top).
      { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. lia. }
      have Hmne : m <> 0 by lia.
      exists m, m. split; [exact Hm2 | split; [exact Hm1 | split; [exact Hmne | exact: (Z_rem_same m)]]].
      + move=> z. unfold_set => -[c2 [c1 [Hc2 [Hc1 [Hc1ne Hz]]]]].
        have Hc2ge : 0 <= c2.
        { have := gamma_itv_low l2 WithTop.Top c2 Hc2. lia. }
        have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne.
        have Hr := proj1 (Hpos Hc2ge).
        rewrite -Hz. lia.
  - apply: lubtop_top_of_unbounded => M.
    set c1 := Z.max (Z.max (M + 2) l1) (l2 + 1).
    have Hc1l1 : l1 <= c1 by rewrite /c1; lia.
    have Hc1 : c1 ∈ γ[itv] (WithTop.NotTop l1, WithTop.Top).
      { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. exact: Hc1l1. }
    have Hc2 : c1 - 1 ∈ γ[itv] (WithTop.NotTop l2, WithTop.Top).
      { apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | by []]. lia. }
    have Hne : c1 <> 0 by lia.
    have Hr : Z.rem (c1 - 1) c1 = c1 - 1.
    { have H1 : Z.rem (c1 - 1) (Z.abs c1) = c1 - 1.
      { have Hp : 0 <= c1 - 1 by lia. have Hs : c1 - 1 < Z.abs c1 by lia.
        apply: Z.rem_small. lia. }
      rewrite (Z_rem_abs_r (c1 - 1) c1) in H1. exact H1. }
    exists (c1 - 1). split.
    + exists (c1 - 1), c1. split; [exact Hc2 | split; [exact Hc1 | split; [exact Hne | rewrite Hr; by []]]].
    + by lia.
Qed.

(** Flagship: [[5,5] rem [3,8] = [0,5]].  The dividend top {5} sits below the
    divisor top 8 and the dividend overlaps the divisor range, so the image is
    the hull of [5 rem 3 = 2], [5 rem 4 = 1], …, [5 rem 8 = 5]: exactly
    [[0, 5]]. *)
Example interval_rem_below_flagship :
  interval_rem_pos_pos_spec (WithTop.NotTop 5, WithTop.NotTop 5)
               (WithTop.NotTop 3, WithTop.NotTop 8)
  = (WithTop.NotTop 0, WithTop.NotTop 5).
Proof. by vm_compute. Qed.


(** *** Positive dividend × positive divisor, dividend above the divisor's
    half-way mark ([h2 < 2 * l1]).

    When the divisor range sits strictly in the upper half of the dividend
    ([h1 <= l2] disjoint, [h2 < 2 * l1]), every divisor [c1] has
    [c1 <= c2 < 2 * c1] for every dividend [c2], so the truncating quotient is
    exactly 1 and [Z.rem c2 c1 = c2 - c1].  The image is then the exact hull
    [[l2 - h1, h2 - l1]].  This is the clean O(1) sub-case of the residual
    region (see [interval_rem_high_divb]). *)

(** Soundness: every remainder is a difference of a dividend and a divisor,
    bounded by [[l2 - h1, h2 - l1]]. *)
Lemma collecting_rem_high_div_sound (l2 h2 l1 h1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> l2 <= h2 -> h2 < 2 * l1 ->
  collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                 (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))
  ⊆ γ[itv] (WithTop.NotTop (l2 - h1), WithTop.NotTop (h2 - l1)).
Proof.
  move=> Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 H2l1.
  move=> x [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
  move/itv_gammaP: Hc2 => Hc2. move/itv_gammaP: Hc1 => Hc1.
  simpl in Hc2, Hc1.
  move: Hc2 => /andP [/Z.leb_le Hl2c /Z.leb_le Hch2].
  move: Hc1 => /andP [/Z.leb_le Hl1c /Z.leb_le Hch1].
  have Hc1pos : 0 < c1 by lia.
  have Hc2c1 : c1 <= c2 by lia.
  have Hlt : c2 < 2 * c1.
  { have Hc1l1 : c1 >= l1 by lia.
    have : h2 < 2 * l1 by lia.
    have : 2 * c1 >= 2 * l1 by lia.
    have : c2 <= h2 by lia.
    lia. }
  have Hc1pos2 : 0 < c1 by lia.
  have Hq : Z.quot c2 c1 = 1.
  { have Hlo : 1 <= Z.quot c2 c1 by apply: Zquot_le_lower_bound; lia.
    have Hup : Z.quot c2 c1 < 2 by apply: Zquot_lt_upper_bound; lia.
    lia. }
  have Hrem : Z.rem c2 c1 = c2 - c1.
    rewrite (Z_rem_quot_eq c2 c1) Hq. lia.
  rewrite Hrem in Heq.
  apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia.
Qed.

(** The lower bound [l2 - h1] is attained: at [c2 = l2], [c1 = h1]. *)
Lemma collecting_rem_high_div_lo (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> h2 < 2 * l1 ->
  l2 - h1 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                            (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
Proof.
  move=> Hl2 Hl2h2 Hl1 Hl1h1 Hh1l2 H2l1.
  have Hh1pos : 0 < h1 by lia.
  have Hh1ne : h1 <> 0 by lia.
  have Hh2lt : h2 < 2 * h1 by lia.
  have Hl2lth : l2 < 2 * h1 by lia.
  have Hl2gt : h1 <= l2 by lia.
  have Hq : Z.quot l2 h1 = 1.
  { have Hlo : 1 <= Z.quot l2 h1 by apply: Zquot_le_lower_bound; lia.
    have Hup : Z.quot l2 h1 < 2 by apply: Zquot_lt_upper_bound; lia.
    lia. }
  have Hrem : Z.rem l2 h1 = l2 - h1.
  { rewrite (Z_rem_quot_eq l2 h1) Hq. lia. }
  exists l2, h1.
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [exact: Hh1ne |].
  rewrite Hrem. reflexivity.
Qed.

(** The upper bound [h2 - l1] is attained: at [c2 = h2], [c1 = l1]. *)
Lemma collecting_rem_high_div_hi (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> h2 < 2 * l1 ->
  h2 - l1 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                           (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
Proof.
  move=> Hl2 Hl2h2 Hl1 Hl1h1 Hh1l2 H2l1.
  have Hl1ne : l1 <> 0 by lia.
  have Hlt : h2 < 2 * l1 by lia.
  have Hl1c2 : l1 <= h2 by lia.
  have Hq : Z.quot h2 l1 = 1.
  { have Hlo : 1 <= Z.quot h2 l1 by apply: Zquot_le_lower_bound; lia.
    have Hup : Z.quot h2 l1 < 2 by apply: Zquot_lt_upper_bound; lia.
    lia. }
  have Hrem : Z.rem h2 l1 = h2 - l1.
  { rewrite (Z_rem_quot_eq h2 l1) Hq. lia. }
  exists h2, l1.
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [exact: Hl1ne |].
  rewrite Hrem. reflexivity.
Qed.

(** Flagship: [[13,20] rem [11,12] = [1,9]].  Every divisor {11,12} exceeds
    half the dividend's top ([2*11 = 22 > 20]) and sits disjointly below the
    dividend range [13,20], so each remainder is a dividend minus a divisor:
    [13 rem 11 = 2], …, [20 rem 12 = 8], and the hull is exactly
    [[13-12, 20-11] = [1,9]]. *)
Example interval_rem_high_div_flagship :
  interval_rem_pos_pos_spec (WithTop.NotTop 13, WithTop.NotTop 20)
               (WithTop.NotTop 11, WithTop.NotTop 12)
   = (WithTop.NotTop 1, WithTop.NotTop 9).
Proof. by vm_compute. Qed.


(** *** Residual region: per-divisor [min,max] bounds.

    The residual region (see [interval_rem_residualb]) is the last
    sound-only case: the divisor range no higher than the dividend's bottom,
    narrower than a block, and disjoint.  For each divisor [c1] the dividend
    window [l2..h2] is narrower than [c1], so within a single quotient block
    the remainder is monotone in the dividend, and the extremum of [c1] is a
    closed form.  These are the computational core of the residual scans
    [rem_max_scan]/[rem_min_scan]. *)

(** Remainder is non-decreasing in the dividend within one quotient block.
    The wrap-free side condition [h - a <= Z.rem h c] is what places [a] in
    [h]'s block; from it the block is recovered internally. *)
Lemma collecting_rem_block_mono (a h c : Z) :
  0 < c -> 0 <= a -> a <= h -> h - a <= Z.rem h c ->
  Z.rem a c <= Z.rem h c.
Proof.
  move=> Hc Ha Hah Hno.
  have Hhr : 0 <= Z.rem h c < c by exact: (Z.rem_bound_pos h c ltac:(lia) Hc).
  set q := Z.quot h c.
  have Hhq : h = c * q + Z.rem h c by rewrite /q; exact: (Z_quot_rem_eq h c).
  have Hqc : c * q <= a. { lia. }
  have Haq : a < c * (q + 1).
  { have Hh' : h < c * (q + 1).
    { rewrite Hhq. lia. }
    lia. }
  have Hqa : Z.quot a c = q.
  { have Hlo : q <= Z.quot a c.
    { apply: Zquot_le_lower_bound; lia. }
    have Hup : Z.quot a c <= q.
    { have Hlt := Zquot_lt_upper_bound a c (q + 1) Ha Hc (ltac:(lia) : a < (q + 1) * c).
      lia. }
    lia. }
  have Hdec : Z.rem a c = a - c * (Z.quot a c).
  { have Heq : a = c * (Z.quot a c) + Z.rem a c.
    { exact: (Z_quot_rem_eq a c). }
    lia. }
  have Hra : Z.rem a c = a - c * q by rewrite Hqa in Hdec.
  have Hrh : Z.rem h c = h - c * q.
  { have Heq : h = c * q + Z.rem h c := Hhq. lia. }
  lia.
Qed.

(** Per-divisor maximum: every remainder in the window is at most
    [rem_max_c1].  Either the top's remainder is below the window width, in
    which case the window wraps past a multiple and reaches [c1-1]; or the
    window never wraps and the maximum is the top endpoint's remainder. *)
(** *** Plain-vocabulary views of the per-divisor extremes.

    [rem_max_c1_v] / [rem_min_c1_v] are already stated in [Z.rem] / [Z.quot];
    these unfold them under the [0 < c1] every use has, so a proof reads the
    same whether or not the guarded form is in play.  [rem_max_top] still
    divides through [ZPrimitives.quot_non_zero]. *)
Lemma rem_max_c1_E (h2 d c1 : Z) : 0 < c1 ->
  rem_max_c1_v h2 d c1 = if Z.rem h2 c1 <? d then c1 - 1 else Z.rem h2 c1.
Proof. by rewrite /rem_max_c1_v. Qed.

Lemma rem_min_c1_E (l2 h2 c1 : Z) : 0 < c1 ->
  rem_min_c1_v l2 h2 c1 =
    if Z.quot (l2 + c1 - 1) c1 * c1 <=? h2 then 0 else Z.rem l2 c1.
Proof. by rewrite /rem_min_c1_v. Qed.

Lemma rem_max_top_E (h2 l1 : Z) :
  rem_max_top h2 l1 = h2 - Z.max l1 (Z.quot h2 2 + 1).
Proof. by rewrite /rem_max_top /ZPrimitives.quot_non_zero. Qed.

Lemma rem_max_c1_bound (l2 h2 c2 c1 : Z) :
  0 < c1 -> 0 <= l2 -> l2 <= c2 -> c2 <= h2 ->
  Z.rem c2 c1 <= rem_max_c1_v h2 (h2 - l2) c1.
Proof.
  move=> Hc1 Hl2 Hl2c2 Hc2h2.
  rewrite (rem_max_c1_E _ _ c1 ltac:(lia)).
  case Hlt : (Z.rem h2 c1 <? h2 - l2).
  - have Hc2r : Z.rem c2 c1 < c1 by exact: (proj2 (Z.rem_bound_pos c2 c1 ltac:(lia) Hc1)).
    apply/Z.leb_le. lia.
  - have Hge : h2 - l2 <= Z.rem h2 c1 by move: Hlt => /Z.ltb_ge; lia.
    have Hc2ge0 : 0 <= c2 by lia.
    have Hh2c2 : h2 - c2 <= Z.rem h2 c1 by lia.
    have Hm : Z.rem c2 c1 <= Z.rem h2 c1
      := collecting_rem_block_mono c2 h2 c1 Hc1 Hc2ge0 Hc2h2 Hh2c2.
    exact: Hm.
Qed.

(** The same monotonicity, given the block directly: two dividends with the
    same quotient have their remainders in the order of the dividends
    themselves. *)
Lemma collecting_rem_block_incr (l c2 c : Z) :
  0 < c -> 0 <= l -> l <= c2 -> Z.quot l c = Z.quot c2 c ->
  Z.rem l c <= Z.rem c2 c.
Proof.
  move=> Hc Hl Hlc2 Hq.
  have Hlq : Z.rem l c = l - c * Z.quot l c.
  { have Heq : l = c * (Z.quot l c) + Z.rem l c by exact: (Z_quot_rem_eq l c).
    lia. }
  have Hc2q : Z.rem c2 c = c2 - c * Z.quot c2 c.
  { have Heq : c2 = c * (Z.quot c2 c) + Z.rem c2 c by exact: (Z_quot_rem_eq c2 c).
    lia. }
  rewrite Hlq Hc2q Hq. lia.
Qed.

(** The ceiling of [k/c] (as a quotient) is at most [q] whenever [q*c] is a
    multiple at or above [k]: the smallest such multiple dominates. *)
Lemma ceil_minimal (k c q : Z) : 0 < c -> 0 <= k ->
  k <= q * c ->
  Z.quot (k + c - 1) c <= q.
Proof.
  move=> Hc Hk Hkq.
  have Hq : Z.quot (k + c - 1) c = (k + c - 1) / c.
  { apply: (Zquot_Zdiv_pos (k + c - 1) c). lia. apply/Z.leb_le. lia. }
  rewrite Hq.
  have Hl : k + c - 1 < (q + 1) * c. { lia. }
  have Hd : (k + c - 1) / c < q + 1.
  { apply: (Zdiv_lt_upper_bound (k + c - 1) c (q + 1) Hc Hl). }
  lia.
Qed.

(** Per-divisor minimum: every remainder in the window is at least
    [rem_min_c1].  Either some multiple of [c1] lies in the window, giving [0]
    (the absolute minimum); or the window sits strictly between two consecutive
    multiples, where the remainder increases with the dividend, so the minimum
    is the bottom endpoint's remainder [l2 rem c1].  The ceiling [m] is the
    smallest multiple of [c1] at or above [l2]; [m > h2] is exactly the "no
    multiple in the window" case. *)
Lemma collecting_rem_min_c1_bound (l2 h2 c2 c1 : Z) :
  0 < c1 -> 0 <= l2 -> l2 <= c2 -> c2 <= h2 ->
  rem_min_c1_v l2 h2 c1 <= Z.rem c2 c1.
Proof.
  move=> Hc1 Hl2 Hl2c2 Hc2h2.
  rewrite (rem_min_c1_E _ _ c1 ltac:(lia)).
  case Hm : (Z.quot (l2 + c1 - 1) c1 * c1 <=? h2).
  - have Hr0 : 0 <= Z.rem c2 c1 by exact: (proj1 (Z.rem_bound_pos c2 c1 ltac:(lia) Hc1)).
    apply/Z.leb_le. lia.
  - move: Hm => /Z.leb_gt Hm'.
    (* no multiple in the window: l2 and c2 share a block *)
    have Hc2lt : c2 < Z.quot (l2 + c1 - 1) c1 * c1 by lia.
    have Hq : Z.quot l2 c1 = Z.quot c2 c1.
    { (* both in [(q-1)*c1, q*c1) where q*c1 is the ceil multiple *) 
      set q := Z.quot l2 c1.
      have Hql : q * c1 <= l2.
      { have Heq : l2 = c1 * (Z.quot l2 c1) + Z.rem l2 c1 by exact: (Z_quot_rem_eq l2 c1).
        have Hr : 0 <= Z.rem l2 c1 by exact: (proj1 (Z.rem_bound_pos l2 c1 ltac:(lia) Hc1)).
        rewrite /q in Heq. lia. }
      have Hc2u : c2 < (q + 1) * c1.
      { have Hc2m : c2 < Z.quot (l2 + c1 - 1) c1 * c1 by lia.
        have Hl2lt : l2 < (q + 1) * c1.
        { have Heq : l2 = c1 * (Z.quot l2 c1) + Z.rem l2 c1 by exact: (Z_quot_rem_eq l2 c1).
          have Hr : Z.rem l2 c1 < c1 by exact: (proj2 (Z.rem_bound_pos l2 c1 ltac:(lia) Hc1)).
          rewrite /q in Heq. lia. }
        have Hle : Z.quot (l2 + c1 - 1) c1 <= q + 1.
        { have Hm2 : l2 <= (q + 1) * c1. { lia. }
          apply: (ceil_minimal l2 c1 (q + 1) Hc1 Hl2 Hm2). }
        have Hle' : Z.quot (l2 + c1 - 1) c1 * c1 <= (q + 1) * c1.
        { have Hc1pos : 0 <= c1 by lia.
          apply: Z.mul_le_mono_nonneg_r; lia. }
        lia. }
      have Hc2ge0 : 0 <= c2 by lia.
      (* quot c2 c1 = q by squeezing with the block [q*c1, (q+1)*c1) *)
      have Hqb : q <= Z.quot c2 c1.
      { have H : q * c1 <= c2. { lia. }
        exact: (Zquot_le_lower_bound c2 c1 q Hc1 H). }
      have Hbc : Z.quot c2 c1 <= q.
      { have Hup : Z.quot c2 c1 < q + 1.
        { have Hlt := Zquot_lt_upper_bound c2 c1 (q + 1) Hc2ge0 Hc1 Hc2u.
          lia. }
        lia. }
      rewrite /q. lia. }
    have Hinc := collecting_rem_block_incr l2 c2 c1 Hc1 Hl2 Hl2c2 Hq.
    exact: Hinc.
Qed.


(** *** Scan soundness.

    The residual scans [rem_min_scan] / [rem_max_scan] run a bounded fold over
    the divisor range, accumulating per-divisor [min]/[max] values.  Their
    soundness is that a [Some] return is a valid lower/upper bound on every
    per-divisor extremum over the whole window, so the residual builder's
    answer [[min, max]] is a sound hull of the image. *)

(** Per-divisor minima are non-negative. *)
Lemma rem_min_c1_nonneg (l2 h2 c1 : Z) : 0 < c1 -> 0 <= l2 ->
  0 <= rem_min_c1_v l2 h2 c1.
Proof.
  move=> Hc1 Hl2. rewrite (rem_min_c1_E _ _ c1 ltac:(lia)).
  case: (Z.quot (l2 + c1 - 1) c1 * c1 <=? h2).
  - lia.
  - exact: (proj1 (Z.rem_bound_pos l2 c1 ltac:(lia) Hc1)).
Qed.

(** Per-divisor maxima are at most [c1-1] for the divisor [c1]: either the wrap
    [c1-1] itself, or a remainder below [c1].  This is what makes the max scan
    stop early: once the running max reaches [c1-1], no smaller divisor can
    beat it. *)
Lemma rem_max_c1_le_c1m1 (h2 d c1 : Z) : 0 <= h2 -> 0 < c1 ->
  rem_max_c1_v h2 d c1 <= c1 - 1.
Proof.
  move=> Hh2 Hc1.
  rewrite (rem_max_c1_E _ _ c1 ltac:(lia)).
  case: (Z.rem h2 c1 <? d).
  - lia.
  - have Hr : Z.rem h2 c1 < c1.
    exact: (proj2 (Z.rem_bound_pos h2 c1 ltac:(lia) Hc1)).
    lia.
Qed.

(** *** The O(1) top-block maximum.

    In the residual region the divisor range's bottom satisfies
    [2 * l1 <= h2], so [l1 <= h2/2] and the divisor range can overlap the
    *top* quotient-block of [h2] (the divisors [c1] with [c1 > h2/2], where
    [h2 rem c1 = h2 - c1] — quotient exactly 1) iff it reaches
    [h2/2 + 1], i.e. iff [h2 < 2 * h1].  When it does, the maximum remainder
    is a *single* division: within the block [h2 rem c1 = h2 - c1] *decreases*
    as [c1] grows (and never wraps, because [c1 <= l2] so [h2 - c1 >= d]),
    so the block's maximum is at its low edge [A := h2/2 + 1], equal to
    [h2 - A]; every divisor below the block is bounded by
    [rem_max_c1 <= c1-1 <= A-1 < h2 - A].  This is the one cheap step the
    whole [h2 < 2 * h1] subcase (most of the residual) reduces to — not an
    unrolled division per block, but a single closed-form [Z.quot]. *)

(** The divisor range's bottom never exceeds the top block's low edge
    [A := h2/2 + 1]: [2 * l1 <= h2] gives [l1 <= h2/2 < h2/2 + 1]. *)
Lemma rem_top_edge_l (h2 l1 : Z) : 0 < l1 -> 2 * l1 <= h2 ->
  l1 <= Z.quot h2 2 + 1.
Proof.
  move=> Hl1 H2l1.
  have Hq : l1 <= Z.quot h2 2.
  { have := (Zquot_le_lower_bound h2 2 l1 ltac:(lia) ltac:(lia)). exact. }
  lia.
Qed.

(** The top quotient-block of [h2] is non-empty and its low edge
    [h2/2 + 1] sits inside the divisor range: [h2 < 2 * h1] forces it. *)
Lemma rem_top_edge_h (h2 h1 : Z) : 0 <= h2 -> h2 < 2 * h1 ->
  Z.quot h2 2 + 1 <= h1.
Proof.
  move=> Hh2 Hlt.
  have Hq' : Z.quot h2 2 < h1.
  { apply: (Zquot_lt_upper_bound h2 2 h1 ltac:(lia) ltac:(lia) (ltac:(lia) : h2 < h1 * 2)). }
  lia.
Qed.

(** The O(1) maximum is an upper bound on every per-divisor maximum in the
    residual region, when the divisor range reaches [h2]'s top block
    ([h2 < 2 * h1]). *)
Lemma rem_max_top_ub (l2 h2 l1 h1 c1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> l2 <= h2 ->
  h2 - l2 < h1 -> 2 * l1 <= h2 -> h2 < 2 * h1 -> l1 <= c1 -> c1 <= h1 ->
  rem_max_c1_v h2 (h2 - l2) c1 <= rem_max_top h2 l1.
Proof.
  move=> Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hd H2l1 Hh2h Hl1c1 Hc1h1.
  have Hh2 : 0 <= h2 by lia.
  set A := Z.quot h2 2 + 1.
  have Hl1A : l1 <= A by apply: (rem_top_edge_l h2 l1); lia.
  have HA : A <= h1 by apply: (rem_top_edge_h h2 h1); lia.
  have Htop : rem_max_top h2 l1 = h2 - A.
  { rewrite rem_max_top_E /A. rewrite (Z.max_r l1 (Z.quot h2 2 + 1) Hl1A). reflexivity. }
  rewrite Htop.
  case: (Z.lt_ge_cases c1 A).
  - (* c1 below the top block: rem_max_c1 <= c1-1 <= A-1 < h2-A *)
    move=> Hclt.
    have Hc1m1 : rem_max_c1_v h2 (h2 - l2) c1 <= c1 - 1.
    { apply: rem_max_c1_le_c1m1; lia. }
    have Hle : c1 - 1 <= h2 - A.
    { have Hqr := (Z.quot_rem' h2 2).  (* h2 = 2*q + rem, 0 <= rem < 2 *)
      have [Hr0 Hr1] := (Z.rem_bound_pos h2 2 ltac:(lia) ltac:(lia)).
      have Hh2lo : 2 * A - 2 <= h2.
      { have Hf1 : 2 * A - 2 = 2 * Z.quot h2 2 by rewrite /A; lia.
        have Hf2 : 2 * Z.quot h2 2 = h2 - Z.rem h2 2 by lia.
        lia. }
      have Hc1A : c1 <= A - 1 by lia.   (* c1 < A, integers *)
      lia. }
    lia.
  - (* c1 in the top block: rem_max_c1 = h2 - c1 <= h2 - A *)
    move=> Hc1ge.
    have H2A : h2 < 2 * A.
    { have Hqr := (Z.quot_rem' h2 2).  (* h2 = 2*q + rem, 0 <= rem < 2 *)
      have [Hr0 Hr1] := (Z.rem_bound_pos h2 2 ltac:(lia) ltac:(lia)).
      rewrite /A. lia. }
    have H2c1 : h2 < 2 * c1 by lia.
    have Hq : Z.quot h2 c1 = 1.
    { have Hlo : 1 <= Z.quot h2 c1.
      { apply: (Zquot_le_lower_bound h2 c1 1 ltac:(lia) (ltac:(lia) : 1 * c1 <= h2)). }
      have Hup : Z.quot h2 c1 < 2.
      { apply: (Zquot_lt_upper_bound h2 c1 2 ltac:(lia) ltac:(lia) H2c1). }
      lia. }
    have Hrem : Z.rem h2 c1 = h2 - c1.
    { rewrite (Z_rem_quot_eq h2 c1) Hq. lia. }
    rewrite (rem_max_c1_E _ _ c1 ltac:(lia)).
    case Hlt : (Z.rem h2 c1 <? h2 - l2).
    + (* wrap branch is impossible: rem h2 c1 = h2 - c1 >= h2 - l2 *)
      move: Hlt. rewrite Hrem. move/Z.ltb_lt. lia.
    + rewrite Hrem. lia.
Qed.

(** The O(1) maximum is *attained*: at the divisor [A := h2/2 + 1], which lies
    in the divisor range's top block (when [h2 < 2 * h1]).  Together with
    [rem_max_top_ub] this makes [rem_max_top] the exact image maximum. *)
Lemma rem_max_top_attained (l2 h2 l1 h1 : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> l2 <= h2 ->
  2 * l1 <= h2 -> h2 < 2 * h1 ->
  (exists c1, l1 <= c1 <= h1 /\ rem_max_c1_v h2 (h2 - l2) c1 = rem_max_top h2 l1).
Proof.
  move=> Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 H2l1 Hh2h.
  set A := Z.quot h2 2 + 1.
  have Hl1A : l1 <= A by apply: (rem_top_edge_l h2 l1); lia.
  have HA : A <= h1 by apply: (rem_top_edge_h h2 h1); lia.
  exists A. split; [lia |].
  have Htop : rem_max_top h2 l1 = h2 - A.
  { rewrite rem_max_top_E /A. rewrite (Z.max_r l1 (Z.quot h2 2 + 1) Hl1A). reflexivity. }
  rewrite Htop.
  have H2A : h2 < 2 * A.
  { have Hqr := (Z.quot_rem' h2 2).
    have [Hr0 Hr1] := Z.rem_bound_pos h2 2 ltac:(lia) ltac:(lia).
    rewrite /A. lia. }
  have Hq : Z.quot h2 A = 1.
  { have Hlo : 1 <= Z.quot h2 A.
    { apply: (Zquot_le_lower_bound h2 A 1 ltac:(lia) (ltac:(lia) : 1 * A <= h2)). }
    have Hup : Z.quot h2 A < 2.
    { apply: (Zquot_lt_upper_bound h2 A 2 ltac:(lia) ltac:(lia) H2A). }
    lia. }
  have Hrem : Z.rem h2 A = h2 - A.
  { rewrite (Z_rem_quot_eq h2 A) Hq. lia. }
  rewrite (rem_max_c1_E _ _ A ltac:(lia)).
  case Hlt : (Z.rem h2 A <? h2 - l2).
  + move: Hlt. rewrite Hrem. move/Z.ltb_lt. lia.
  + rewrite Hrem. reflexivity.
Qed.

(** *** Per-divisor attainment.

    Bestness of the residual scans rests on the per-divisor extremum being
    *attained* in the image, not just bounded.  Both [rem_min_c1] and
    [rem_max_c1] are either a value at an endpoint of the dividend window or
    the wrap value [c1-1], each realised by an explicit [c2]. *)

(** The per-divisor minimum [rem_min_c1] is attained: either [0] at the
    smallest multiple of [c1] inside the window, or [l2 rem c1] at [c2 = l2]. *)
Lemma collecting_rem_min_c1_attained (l2 h2 c1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < c1 ->
  (exists c2, l2 <= c2 <= h2 /\ Z.rem c2 c1 = rem_min_c1_v l2 h2 c1).
Proof.
  move=> Hl2 Hl2h2 Hc1.
  set q := Z.quot (l2 + c1 - 1) c1.
  rewrite (rem_min_c1_E _ _ c1 ltac:(lia)).
  case Hm : (q * c1 <=? h2).
  - have Hmle : q * c1 <= h2 := proj1 (Z.leb_le _ _) Hm.
    have Hmge : l2 <= q * c1.
    { have Hdec : l2 + c1 - 1 = c1 * q + Z.rem (l2 + c1 - 1) c1.
      { rewrite /q. exact: (Z_quot_rem_eq (l2 + c1 - 1) c1). }
      have Hr : Z.rem (l2 + c1 - 1) c1 < c1.
      { exact: (proj2 (Z.rem_bound_pos (l2 + c1 - 1) c1 ltac:(lia) Hc1)). }
      lia. }
    exists (q * c1).
    split; [lia |].
    exact: (Z_rem_mult q c1).
  - exists l2.
    split; [lia |].
    reflexivity.
Qed.

Lemma collecting_rem_max_c1_attained (l2 h2 c1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < c1 ->
  (exists c2, l2 <= c2 <= h2 /\ Z.rem c2 c1 = rem_max_c1_v h2 (h2 - l2) c1).
Proof.
  move=> Hl2 Hl2h2 Hc1.
  rewrite (rem_max_c1_E _ _ c1 ltac:(lia)).
  case Hlt : (Z.rem h2 c1 <? h2 - l2).
  - have Hlt' : Z.rem h2 c1 < h2 - l2.
    { exact: (proj1 (Z.ltb_lt _ _) Hlt). }
    (* The window wraps past the largest multiple of [c1] not exceeding [h2],
       which is [c1 * Z.quot h2 c1].  The point [c1 * Z.quot h2 c1 - 1] lies
       in the window and has remainder [c1 - 1]. *)
    have Hmeq : h2 - Z.rem h2 c1 = c1 * Z.quot h2 c1.
    { have Heq : h2 = c1 * Z.quot h2 c1 + Z.rem h2 c1.
      { exact: (Z_quot_rem_eq h2 c1). }
      lia. }
    have Hc2 : l2 <= c1 * Z.quot h2 c1 - 1.
    { have Hlt0 : Z.rem h2 c1 < h2 - l2 := Hlt'.
      have Hrem0 : 0 <= Z.rem h2 c1.
      { exact: (proj1 (Z.rem_bound_pos h2 c1 ltac:(lia) Hc1)). }
      rewrite -Hmeq. lia. }
    have Hc2' : c1 * Z.quot h2 c1 - 1 <= h2.
    { have Hrem0 : 0 <= Z.rem h2 c1.
      { exact: (proj1 (Z.rem_bound_pos h2 c1 ltac:(lia) Hc1)). }
      rewrite -Hmeq. lia. }
    have Hrem : Z.rem (c1 * Z.quot h2 c1 - 1) c1 = c1 - 1.
    { have Hr' : c1 - 1 = Z.rem (c1 * Z.quot h2 c1 - 1) c1.
      { apply: (Zrem_unique_full (c1 * Z.quot h2 c1 - 1) c1
                 (Z.quot h2 c1 - 1) (c1 - 1)).
        - left.
          have Hc1abs : Z.abs c1 = c1 by lia.
          split; [lia |]. rewrite Hc1abs. lia.
        - lia. }
      exact: (esym Hr'). }
    have Hr : Z.rem (c1 * Z.quot h2 c1 - 1) c1 = rem_max_c1_v h2 (h2 - l2) c1.
    { rewrite (rem_max_c1_E _ _ c1 ltac:(lia)) Hlt. exact: Hrem. }
    exists (c1 * Z.quot h2 c1 - 1).
    split.
    { split; [exact: Hc2 | exact: Hc2']. }
    { exact: Hrem. }
  - have Hge : h2 - l2 <= Z.rem h2 c1.
    { move: Hlt => /Z.ltb_ge. exact. }
    exists h2. split; [lia |]. by [].
Qed.
Lemma rem_min_scan_lb (fuel : Fuel.t) (l2 h2 l1 h1 c1 acc a : Z) :
  l1 <= h1 -> 0 < l1 -> 0 <= l2 -> l1 <= c1 -> c1 <= h1 ->
  (forall c', l1 <= c' -> c' < c1 -> acc <= rem_min_c1_v l2 h2 c') ->
  rem_min_scan_v fuel l2 h2 h1 c1 acc = Some a ->
  forall c', l1 <= c' -> c' <= h1 -> a <= rem_min_c1_v l2 h2 c'.
Proof.
  move=> Hlh Hl1 Hl2 Hl1c1 Hc1h1 Hacc.
  elim: fuel c1 acc Hl1c1 Hc1h1 Hacc => [|k IH] c1 acc Hl1c1 Hc1h1 Hacc //.
  simpl.
  case H0 : (Z.min acc (rem_min_c1_v l2 h2 c1) =? 0).
  - have H0eq : Z.min acc (rem_min_c1_v l2 h2 c1) = 0.
    { exact: (proj1 (Z.eqb_eq _ _) H0). }
    move=> Hret c' Hl1c' Hc'h1.
    have Hnn : 0 <= rem_min_c1_v l2 h2 c' by apply: rem_min_c1_nonneg; lia.
    have Ha0 : a = 0.
    { move: Hret. rewrite H0eq. by case. }
    rewrite Ha0. exact: Hnn.
  - move=> Hret.
    case: (Z.eqb_spec c1 h1).
    + move=> Hc1eqh1.
      have Ha1 : a = Z.min acc (rem_min_c1_v l2 h2 c1).
      { move: Hret. rewrite Hc1eqh1 Z.eqb_refl.
        by case=> Ha1'; exact: (esym Ha1'). }
      move=> c' Hl1' Hc'h1.
      case: (Z.lt_ge_cases c' c1).
      * move=> Hcl. have := Hacc c' Hl1' Hcl.
        have : Z.min acc (rem_min_c1_v l2 h2 c1) <= acc by apply Z.le_min_l.
        by lia.
      * move=> Hge'. have Hc'eq : c' = c1 by lia.
        rewrite Hc'eq.
        have Hr : Z.min acc (rem_min_c1_v l2 h2 c1) <= rem_min_c1_v l2 h2 c1 by apply Z.le_min_r.
        rewrite Ha1. exact: Hr.
    + move=> Hc1h1ne.
      have Hc1' : c1 + 1 <= h1 by lia.
      have Hl1'c1' : l1 <= c1 + 1 by lia.
      have Hnewacc : forall c'', l1 <= c'' -> c'' < c1 + 1 -> Z.min acc (rem_min_c1_v l2 h2 c1) <= rem_min_c1_v l2 h2 c''.
      { move=> c'' Hl1'' Hlt.
        case: (Z.lt_ge_cases c'' c1).
        - move=> Hcl. have := Hacc c'' Hl1'' Hcl.
          have : Z.min acc (rem_min_c1_v l2 h2 c1) <= acc by apply Z.le_min_l.
          by lia.
        - move=> Hge'. have Hc'' : c'' = c1 by lia. rewrite Hc''.
          apply Z.le_min_r.
      }
      have Hret' : rem_min_scan_v k l2 h2 h1 (c1 + 1) (Z.min acc (rem_min_c1_v l2 h2 c1)) = Some a.
      { move: Hret. rewrite (proj2 (Z.eqb_neq c1 h1) Hc1h1ne). exact. }
      have Hrec := IH (c1 + 1) (Z.min acc (rem_min_c1_v l2 h2 c1)) Hl1'c1' Hc1' Hnewacc Hret'.
      move=> c' Hl1' Hc'.
      exact: (Hrec c' Hl1' Hc').
Qed.

(** Per-divisor minima are at most [c1-1] (like the maxima): either [0] or
    [l2 rem c1 < c1].  This is what lets the sentinel value [h1-1] of the
    min-scan stand in for "not yet below [h1-1]". *)
Lemma rem_min_c1_le_c1m1 (l2 h2 c1 : Z) : 0 < c1 -> 0 <= l2 ->
  rem_min_c1_v l2 h2 c1 <= c1 - 1.
Proof.
  move=> Hc1 Hl2. rewrite (rem_min_c1_E _ _ c1 ltac:(lia)).
  case: (Z.quot (l2 + c1 - 1) c1 * c1 <=? h2).
  - lia.
  - have [Hr0 Hr1] := Z.rem_bound_pos l2 c1 ltac:(lia) Hc1. lia.
Qed.

(** A [min_scan] returning [Some a] *realises* [a] as a per-divisor minimum:
    the returned value is the running minimum of the processed [rem_min_c1]
    values, and each is attained at some divisor, so [a] is attained at a
    divisor in [[l1, h1]].  Combined with [collecting_rem_min_c1_attained]
    this gives the attained image lower bound needed for residual bestness.
    The invariant on [acc] (sentinel [h1-1], or realized below [c1]) is the
    scan's accumulator: it is always either untouched or a realised value. *)
Lemma rem_min_scan_attained (fuel : Fuel.t) (l2 h2 l1 h1 c1 acc a : Z) :
  l1 <= h1 -> 0 < l1 -> 0 <= l2 -> l1 <= c1 -> c1 <= h1 ->
  (acc = h1 - 1 \/ (exists c, l1 <= c < c1 /\ rem_min_c1_v l2 h2 c = acc)) ->
  rem_min_scan_v fuel l2 h2 h1 c1 acc = Some a ->
  exists c, l1 <= c <= h1 /\ rem_min_c1_v l2 h2 c = a.
Proof.
  move=> Hlh Hl1 Hl2 Hl1c1 Hc1h1 Hinv.
  elim: fuel c1 acc Hl1c1 Hc1h1 Hinv => [|k IH] c1 acc Hl1c1 Hc1h1 Hinv Hret //.
  simpl in Hret.
  case H0 : (Z.min acc (rem_min_c1_v l2 h2 c1) =? 0).
  - have H0eq : Z.min acc (rem_min_c1_v l2 h2 c1) = 0 := proj1 (Z.eqb_eq _ _) H0.
    have Ha0 : a = 0.
    { move: Hret. rewrite H0eq. by case. }
    have Hor : acc = 0 \/ rem_min_c1_v l2 h2 c1 = 0.
    { rewrite -H0eq. lia. }
    rewrite Ha0.
    case: Hor => [Hacc0 | Hrmc10].
    { case: Hinv => [Hsent | [c [Hc Hac]]].
      { have Hc1one : c1 = 1 by lia.
        have Hrmc10' : rem_min_c1_v l2 h2 1 = 0.
        { rewrite (rem_min_c1_E _ _ 1 ltac:(lia)). case: (Z.quot (l2 + 1 - 1) 1 * 1 <=? h2).
          - by [].
          - have : Z.rem l2 1 = 0 := Z.rem_1_r l2. by move=> ->. }
        exists c1; split; [lia |]. rewrite Hc1one. exact: Hrmc10'. }
      { exists c; split; [lia |]. rewrite Hacc0 in Hac. exact: Hac. } }
    { exists c1; split; [lia |]. exact: Hrmc10. }
  - have H0ne : Z.min acc (rem_min_c1_v l2 h2 c1) <> 0 := proj1 (Z.eqb_neq _ _) H0.
    have Hminv : (Z.min acc (rem_min_c1_v l2 h2 c1) = h1 - 1) \/
                  (exists c, l1 <= c < c1 + 1 /\ rem_min_c1_v l2 h2 c = Z.min acc (rem_min_c1_v l2 h2 c1)).
    { have Hor : (Z.min acc (rem_min_c1_v l2 h2 c1) = acc) \/
                  (Z.min acc (rem_min_c1_v l2 h2 c1) = rem_min_c1_v l2 h2 c1).
      { lia. }
      case: Hor.
      - move=> Hnewv. (* = acc *)
        case: Hinv => [Hsent | [c [Hc Hac]]].
        + left. rewrite Hnewv. exact: Hsent.
        + right. exists c. split; [lia |]. rewrite Hnewv. exact: Hac.
      - move=> Hnew. right. exists c1. split; [lia |]. exact: (esym Hnew). }
    case: (Z.eqb_spec c1 h1) => [Hc1h1eq | Hc1h1ne].
    { rewrite Hc1h1eq in H0ne.
      have Hretv : a = Z.min acc (rem_min_c1_v l2 h2 c1).
      { move: Hret. rewrite Hc1h1eq Z.eqb_refl.
        rewrite (proj2 (Z.eqb_neq (Z.min acc (rem_min_c1_v l2 h2 h1)) 0) H0ne).
        by move=> [<-]. }
      case: Hminv => [Hsent | [c [Hc Hac]]].
      { have Hrmc1 : rem_min_c1_v l2 h2 c1 = h1 - 1.
        { have Hle := rem_min_c1_le_c1m1 l2 h2 c1 ltac:(lia) Hl2.
          have Hge : h1 - 1 <= rem_min_c1_v l2 h2 c1.
          { have : h1 - 1 <= Z.min acc (rem_min_c1_v l2 h2 c1) by lia.
            have : Z.min acc (rem_min_c1_v l2 h2 c1) <= rem_min_c1_v l2 h2 c1 by apply Z.le_min_r.
            lia. }
          have : c1 = h1 by lia. lia. }
        exists c1; split; [lia |]. rewrite Hretv. rewrite Hsent Hrmc1. by []. }
      { exists c; split; [lia |]. rewrite Hretv. exact: Hac. } }
    { have H1 : rem_min_scan_v k l2 h2 h1 (c1 + 1) (Z.min acc (rem_min_c1_v l2 h2 c1)) = Some a.
      { move: Hret. rewrite H0 (proj2 (Z.eqb_neq c1 h1) Hc1h1ne). simpl. by []. }
      move: (IH (c1+1) (Z.min acc (rem_min_c1_v l2 h2 c1)) ltac:(lia) ltac:(lia) Hminv H1).
      exact. }
Qed.

(** A [rem_max_scan] returning [Some a] upper-bounds every per-divisor
    maximum: [a >= rem_max_c1 h2 d c'] for every [c'] in [[l1, h1]]. *)
Lemma rem_max_scan_ub (fuel : Fuel.t) (l2 h2 d l1 h1 c1 acc a : Z) :
  l1 <= h1 -> 0 < l1 -> 0 <= h2 -> l1 <= c1 -> c1 <= h1 ->
  (forall c', c1 < c' -> c' <= h1 -> acc >= rem_max_c1_v h2 d c') ->
  rem_max_scan_v fuel h2 d l1 c1 acc = Some a ->
  forall c', l1 <= c' -> c' <= h1 -> a >= rem_max_c1_v h2 d c'.
Proof.
  move=> Hlh Hl1 Hh2 Hl1c1 Hc1h1 Hacc.
  elim: fuel c1 acc Hl1c1 Hc1h1 Hacc => [|k IH] c1 acc Hl1c1 Hc1h1 Hacc //.
  simpl.
  set a1 := Z.max acc (rem_max_c1_v h2 d c1).
  case H0 : (a1 >=? c1 - 1).
  - have H0ge : c1 - 1 <= a1.
    { exact: (proj1 (Z.geb_le a1 (c1 - 1)) H0). }
    move=> Hret c' Hl1' Hc'.
    have Ha : a = a1.
    { move: Hret => [Ha1']. exact: (esym Ha1'). }
    rewrite Ha.
    case: (Z.lt_ge_cases c' c1).
    * move=> Hcl.  (* c' < c1: rem_max_c1 c' <= c'-1 < c1-1 <= a1 *)
      have Hrc : rem_max_c1_v h2 d c' <= c' - 1.
      { apply: rem_max_c1_le_c1m1; lia. }
      lia.
    * move=> Hge'. case: (Z.lt_ge_cases c1 c').
      -- move=> Hclt. have := Hacc c' Hclt Hc'.
         have Hmx : acc <= a1 by rewrite /a1; apply Z.le_max_l.
         lia.
      -- move=> Hg. have Hc'eq : c' = c1 by lia. rewrite Hc'eq.
         have Hmx : rem_max_c1_v h2 d c1 <= a1 by rewrite /a1; apply Z.le_max_r.
         lia.
  - move=> Hret.
    case: (Z.eqb_spec c1 l1).
    + move=> Hc1eq.
      have Ha1a : a = a1.
      { move: Hret. rewrite Hc1eq Z.eqb_refl. by case. }
      move=> c' Hl1' Hc'.
      case: (Z.lt_ge_cases c1 c').
      * move=> Hclt. have := Hacc c' Hclt Hc'.
        have Hmx : acc <= a1 by rewrite /a1; apply Z.le_max_l.
        lia.
      * move=> Hge. have Hc'eq : c' = c1 by lia.
        rewrite Hc'eq.
        have Hmx : rem_max_c1_v h2 d c1 <= a1 by rewrite /a1; apply Z.le_max_r.
        rewrite Ha1a. lia.
    + move=> Hc1ne.
      have Hl1c1' : l1 <= c1 - 1.
      { have : l1 <= c1 - 1 by lia. lia. }
      have Hc1h1' : c1 - 1 <= h1 by lia.
      have Hnewacc : forall c', c1 - 1 < c' -> c' <= h1 -> Z.max acc (rem_max_c1_v h2 d c1) >= rem_max_c1_v h2 d c'.
      { move=> c'' Hgt Hle.
        case: (Z.lt_ge_cases c'' c1).
        * move=> Hlt. (* c1-1 < c'' < c1, impossible *) 
          have : c1 - 1 < c'' < c1. lia.
          lia.
        * move=> Hge. case: (Z.lt_ge_cases c1 c'').
          - move=> Hcl. have := Hacc c'' Hcl Hle.
            have Hmax : acc <= Z.max acc (rem_max_c1_v h2 d c1) by apply Z.le_max_l.
            lia.
          - move=> Hg. have Hc'' : c'' = c1 by lia. rewrite Hc''.
            have Hmax : rem_max_c1_v h2 d c1 <= Z.max acc (rem_max_c1_v h2 d c1) by apply Z.le_max_r.
            lia.
      }
      have Hret' : rem_max_scan_v k h2 d l1 (c1 - 1) (Z.max acc (rem_max_c1_v h2 d c1)) = Some a.
      { move: Hret. rewrite (proj2 (Z.eqb_neq c1 l1) Hc1ne). exact. }
      have Hrec := IH (c1 - 1) (Z.max acc (rem_max_c1_v h2 d c1)) Hl1c1' Hc1h1' Hnewacc Hret'.
      move=> c' Hl1' Hc'.
      exact: (Hrec c' Hl1' Hc').
Qed.

(** Per-divisor maxima are non-negative (for a non-negative dividend). *)
Lemma rem_max_c1_nonneg (h2 d c1 : Z) : 0 <= h2 -> 0 < c1 ->
  0 <= rem_max_c1_v h2 d c1.
Proof.
  move=> Hh2 Hc1. rewrite (rem_max_c1_E _ _ c1 ltac:(lia)).
  case: (Z.rem h2 c1 <? d).
  - lia.
  - have [Hr0 Hr1] := Z.rem_bound_pos h2 c1 ltac:(lia) Hc1. lia.
Qed.

(** The per-divisor maximum at divisor [1] is [0]. *)
Lemma rem_max_c1_1 (h2 d : Z) : rem_max_c1_v h2 d 1 = 0.
Proof.
  rewrite (rem_max_c1_E _ _ 1 ltac:(lia)). have : Z.rem h2 1 = 0 := Z.rem_1_r h2.
  move=> ->. case: (0 <? d). lia. by [].
Qed.

(** A [max_scan] returning [Some a] *realises* [a] as a per-divisor maximum:
    the returned value is the running maximum of the processed [rem_max_c1]
    values, each attained at a divisor, so [a] is attained at a divisor in
    [[l1, h1]].  The accumulator [acc] is [0] initially, or already realised in
    [[c1, h1]].  With [collecting_rem_max_c1_attained] this is the attained
    image upper bound needed for residual bestness. *)
Lemma rem_max_scan_attained (fuel : Fuel.t) (l2 h2 d l1 h1 c1 acc a : Z) :
  0 < l1 -> l1 <= h1 -> l1 <= c1 -> c1 <= h1 -> 0 <= h2 ->
  (acc = 0 \/ (exists c, c1 <= c <= h1 /\ rem_max_c1_v h2 d c = acc)) ->
  rem_max_scan_v fuel h2 d l1 c1 acc = Some a ->
  exists c, l1 <= c <= h1 /\ rem_max_c1_v h2 d c = a.
Proof.
  move=> Hl1 Hlh Hl1c1 Hc1h1 Hh2 Hacc.
  elim: fuel c1 acc Hl1c1 Hc1h1 Hacc => [|k IH] c1 acc Hl1c1 Hc1h1 Hacc Hret //.
  simpl in Hret.
  set anew := Z.max acc (rem_max_c1_v h2 d c1).
  have Hnewreal : anew = acc \/ anew = rem_max_c1_v h2 d c1.
  { rewrite /anew. lia. }
  have Hnewinv : anew = 0 \/ (exists c, c1 <= c <= h1 /\ rem_max_c1_v h2 d c = anew).
  { case: Hnewreal.
    - move=> Hnewv. case: Hacc.
      * move=> Hacc0. left. rewrite Hnewv Hacc0. by [].
      * move=> [c [Hc Hac]]. right. exists c; split; [lia |]. rewrite Hnewv. exact: Hac.
    - move=> Hnew. right. exists c1; split; [lia |]. exact: (esym Hnew). }
  case Hge : (anew >=? c1 - 1).
  - have Ha : a = anew. { move: Hret. rewrite Hge. by move=> [<-]. }
    rewrite Ha.
    case: Hnewinv => [Hacc0 | [c [Hc Hac]]].
    + have Hc1one : c1 = 1 by lia.
      exists c1; split; [lia |]. rewrite Hacc0 Hc1one. apply: rem_max_c1_1.
    + exists c; split; [lia |]. exact: Hac.
  - case: (Z.eqb_spec c1 l1) => [Hc1l1 | Hc1l1ne].
    { have Ha : anew = a.
      { move: Hret. rewrite /anew Hge Hc1l1 Z.eqb_refl. simpl.
        by move=> [<-]. }
      rewrite -Ha.
      case: Hnewinv => [Hacc0 | [c [Hc Hac]]].
      { have Hrmc1 : rem_max_c1_v h2 d c1 = 0.
        { have Hnn := rem_max_c1_nonneg h2 d c1 ltac:(lia) ltac:(lia).
          have : rem_max_c1_v h2 d c1 <= anew by rewrite /anew; apply Z.le_max_r.
          lia. }
        exists c1; split; [lia |]. rewrite Hacc0. exact: Hrmc1. }
      { exists c; split; [lia |]. exact: Hac. } }
    { have Hret' : rem_max_scan_v k h2 d l1 (c1 - 1) anew = Some a.
      { move: Hret. rewrite Hge /anew.
        rewrite (proj2 (Z.eqb_neq c1 l1) Hc1l1ne). by []. }
      have Hnewinv' : anew = 0 \/ (exists c, c1 - 1 <= c <= h1 /\ rem_max_c1_v h2 d c = anew).
      { case: Hnewinv => [H0 | [c [Hc Hac]]].
        - left. exact: H0.
        - right. exists c. split; [lia |]. exact: Hac. }
      have Hl1c1' : l1 <= c1 - 1 by lia.
      have Hc1h1' : c1 - 1 <= h1 by lia.
      move: (IH (c1-1) anew Hl1c1' Hc1h1' Hnewinv' Hret').
      exact. }
Qed.

(** * Scan completion: a fuel covering the divisor range makes the scans return
    [Some].

    The residual bestness needs both scans to succeed, but the shipped fuel
    constant is a *policy* that can be exceeded (beyond [h1 ~ 2^16] the max
    scan exhausts).  The exhaustive form feeds a fuel computed from the
    divisor range width, which provably covers every step: [rem_min_scan]
    walks [c1] up from [l1] and [rem_max_scan] down from [h1], one divisor per
    fuel unit, so a fuel of [h1 - l1 + 1] steps reaches the far end and forces
    the terminal [Some].  [Z.of_nat fuel >= h1 - l1 + 1] is the covering
    hypothesis; [rem_fuel_for] delivers exactly that.

    The one subtlety is the scan's *early exits*: [rem_min_scan] stops as soon
    as it sees a [0] remainder, and [rem_max_scan] as soon as the running max
    reaches [c1-1].  Both are genuine [Some] returns (the absolute extremum),
    so they only make the scan finish *sooner*, never return [None].  Hence a
    fuel that reaches the far end is enough: the scan either early-exits
    before the budget runs out or lands on the terminal divisor and returns
     its accumulated [Some]. *)

(** The min scan, from [c1] with accumulator [acc], returns [Some] whenever
    the fuel can carry it to the end [h1]: each step either early-exits at a
    [0] or when [c1 = h1], or advances [c1] by one, so [h1 - c1 + 1] steps
    reach the far end and force a terminal [Some]. *)
Lemma rem_min_scan_complete (fuel : Fuel.t) (l2 h2 l1 h1 c1 acc : Z) :
  l1 <= c1 -> c1 <= h1 ->
  Z.of_nat fuel >= h1 - c1 + 1 ->
  exists a, rem_min_scan_v fuel l2 h2 h1 c1 acc = Some a.
Proof.
  elim: fuel c1 acc => [|k IH] c1 acc Hl1c1 Hc1h1 Hfuel.
  - have : h1 - c1 + 1 <= 0 by lia. exfalso. lia.
  - set a := Z.min acc (rem_min_c1_v l2 h2 c1).
    case H0 : (a =? 0).
    + exists a. rewrite /rem_min_scan_v H0. by [].
    + case Hc1 : (c1 =? h1).
      * exists a. rewrite /rem_min_scan_v H0 Hc1. by [].
      * have Hc1' : l1 <= c1 + 1 by lia.
        have Hh1' : c1 + 1 <= h1 by lia.
        have Hfuel' : Z.of_nat k >= h1 - (c1 + 1) + 1 by lia.
        have [b Hb] := IH (c1 + 1) a Hc1' Hh1' Hfuel'.
        exists b.
        rewrite /rem_min_scan_v H0 Hc1.
        exact Hb.
Qed.

(** The max scan, one step per divisor as it descends from [c1] to [l1],
    returns [Some] when the fuel covers the distance [c1 - l1 + 1].  Its
    early exits (running max reaches [c1-1], or [c1 = l1]) are genuine [Some]
    returns. *)
(** The fuel is not the binding constraint when the early exit fires on the
    first step: at [c1 = h1] the wrap value [h1 - 1] is already unbeatable, so
    one unit of fuel answers however wide the divisor range is.  This is what
    makes [rem_fuel_covers] sufficient and not necessary. *)
Lemma rem_max_scan_exits_at_once (k : Fuel.t) (h2 d l1 h1 : Z) :
  0 < h1 -> Z.rem h2 h1 < d -> rem_max_scan_v (Fuel.More k) h2 d l1 h1 0 = Some (h1 - 1).
Proof.
  move=> Hh1 Hlt.
  rewrite /rem_max_scan_v (rem_max_c1_E _ _ h1 ltac:(lia)).
  have -> : (Z.rem h2 h1 <? d) = true by apply/Z.ltb_lt.
  have -> : Z.max 0 (h1 - 1) = h1 - 1 by lia.
  by have -> : (h1 - 1 >=? h1 - 1) = true by apply/Z.geb_le; lia.
Qed.

Lemma rem_max_scan_complete (fuel : Fuel.t) (l2 h2 d l1 h1 c1 acc : Z) :
  l1 <= c1 -> c1 <= h1 ->
  Z.of_nat fuel >= c1 - l1 + 1 ->
  exists a, rem_max_scan_v fuel h2 d l1 c1 acc = Some a.
Proof.
  elim: fuel c1 acc l1 => [|k H1] c1 acc l1 Hl1c1 Hc1h1 Hfuel /=.
  - have : c1 - l1 + 1 <= 0 by lia. exfalso. lia.
  - case Ha : (Z.max acc (rem_max_c1_v h2 d c1) >=? c1 - 1).
    + exists (Z.max acc (rem_max_c1_v h2 d c1)). by [].
    + case Hc1 : (c1 =? l1).
      * exists (Z.max acc (rem_max_c1_v h2 d c1)). by [].
      * have Hl1c1' : l1 <= c1 - 1 by lia.
        have Hc1h1' : c1 - 1 <= h1 by lia.
        have Hfuel' : Z.of_nat k >= (c1 - 1) - l1 + 1 by lia.
        have [b Hb] := H1 (c1 - 1) (Z.max acc (rem_max_c1_v h2 d c1)) l1 Hl1c1' Hc1h1' Hfuel'.
        by exists b.
Qed.

(** The residual maximum returned by [rem_max_result] is *attained* at some
    divisor in [[l1, h1]]: on the O(1) path it is the top-block edge [A] (by
    [rem_max_top_attained]); on the scan path it is the scan's returned value
    (by [rem_max_scan_attained]).  This is the [c1m] witness that
    [interval_rem_residual_best] feeds to [collecting_rem_max_c1_attained]. *)
Lemma rem_max_result_attained (l2 h2 l1 h1 mx : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> l2 <= h2 ->
  h2 - l2 < h1 -> 2 * l1 <= h2 ->
  rem_max_result_v h2 (h2 - l2) l1 h1 = Some mx ->
  exists c1m, l1 <= c1m <= h1 /\
              rem_max_c1_v h2 (h2 - l2) c1m = mx.
Proof.
  move=> Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 H2l1 Hres.
  move: Hres. rewrite /rem_max_result_v.
  case H2h : (h2 <? 2 * h1).
  - (* O(1) path *)
    move=> Hmxeq. have Hmxtop : mx = rem_max_top h2 l1 by case: Hmxeq.
    subst mx.
    have H2h' : h2 < 2 * h1 := proj1 (Z.ltb_lt _ _) H2h.
    have [c1m [Hc1m Hc1mval]] := rem_max_top_attained l2 h2 l1 h1 Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 H2l1 H2h'.
    exists c1m. split; [exact: Hc1m |].
    rewrite -Hc1mval. reflexivity.
  - (* scan path *)
    move=> Hmxeq.
    have Hsat := rem_max_scan_attained rem_max_fuel l2 h2 (h2 - l2) l1 h1 h1 0 mx Hl1 Hl1h1 (ltac:(lia)) (ltac:(lia)) (ltac:(lia)).
    have Hinv : 0 = 0 \/ (exists c, h1 <= c <= h1 /\ rem_max_c1_v h2 (h2 - l2) c = 0).
    { left. reflexivity. }
    exact: (Hsat Hinv Hmxeq).
Qed.

(** The residual maximum returned by [rem_max_result] upper-bounds every
    per-divisor maximum: on the O(1) path by [rem_max_top_ub], on the scan path
    by [rem_max_scan_ub]. *)
Lemma rem_max_result_ub (l2 h2 l1 h1 mx : Z) :
  0 < l1 -> l1 <= h1 -> h1 <= l2 -> l2 <= h2 -> h2 - l2 < h1 -> 2 * l1 <= h2 ->
  rem_max_result_v h2 (h2 - l2) l1 h1 = Some mx ->
  forall c1, l1 <= c1 -> c1 <= h1 -> rem_max_c1_v h2 (h2 - l2) c1 <= mx.
Proof.
  move=> Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 H2l1 Hres.
  move: Hres. rewrite /rem_max_result_v.
  case H2h : (h2 <? 2 * h1).
  - move=> Hmxeq. have Hmxtop : mx = rem_max_top h2 l1 by case: Hmxeq.
    move=> c1 Hl1c1 Hc1h1. rewrite Hmxtop.
    apply: (rem_max_top_ub l2 h2 l1 h1 c1); lia.
  - move=> Hmxeq.
    move=> c1 Hl1c1 Hc1h1.
    have Hscan := rem_max_scan_ub rem_max_fuel l2 h2 (h2 - l2) l1 h1 h1 0 mx
                    Hl1h1 Hl1 (ltac:(lia) : 0 <= h2) (ltac:(lia)) (ltac:(lia))
                    (ltac:(lia): forall c', h1 < c' -> c' <= h1 -> 0 >= rem_max_c1_v h2 (h2 - l2) c') Hmxeq.
    have := Hscan c1 Hl1c1 Hc1h1. lia.
Qed.

(** *** Positive dividend × positive divisor, dividend reaching [h1-1].

    When the dividend reaches [h1-1] ([l2 <= h1-1 <= h2]) and overlaps the
    divisor ([l1 <= h2]), the image's hull is exactly [[0, h1-1]]: [0] is
    attained at some [x] in the overlap ([x rem x = 0]), and [h1-1] is
    attained at [c2 = h1-1], [c1 = h1].  Combined with
    [collecting_rem_pos_pos_sound], this makes [[0, h1-1]] the *best*
    abstraction.  This is the complementary case to [collecting_rem_spanning]:
    it covers dividends that reach the divisor's top without spanning a full
    block. *)

(** [0] is attained: some [x] lies in both the dividend and divisor ranges,
    and [x rem x = 0]. *)
Lemma collecting_rem_full_0 (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h1 -> l1 <= h2 -> l2 <= h1 ->
  0 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                      (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
Proof.
  move=> Hl2 Hl2h2 Hl1 Hl1h1 Hl1h2 Hl2h1.
  set x := Z.max l1 l2.
  have Hx1 : l1 <= x by rewrite /x; lia.
  have Hx2 : l2 <= x by rewrite /x; lia.
  have Hx3 : x <= h1 by rewrite /x; lia.
  have Hx4 : x <= h2 by rewrite /x; lia.
  have Hxne : x <> 0 by lia.
  exists x, x.
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [exact: Hxne |].
  have Hxrem : Z.rem x x = 0.
  { have Hxne' : x <> 0 by lia.
    have Hrm : Z.rem (1 * x) x = 0 := Z.rem_mul 1 x Hxne'.
    by rewrite Z.mul_1_l in Hrm. }
  rewrite Hxrem. reflexivity.
Qed.

(** [h1-1] is attained: at [c2 = h1-1], [c1 = h1]. *)
Lemma collecting_rem_full_h1m1 (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h1 -> l2 <= h1 - 1 -> h1 - 1 <= h2 ->
  h1 - 1 ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                           (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
Proof.
  move=> Hl2 Hl2h2 Hl1 Hl1h1 Hl2h1m1 Hh1m1h2.
  have Hh1 : 0 < h1 by lia.
  have Hh1m1 : 0 <= h1 - 1 by lia.
  have Hh1m1lt : h1 - 1 < h1 by lia.
  have Hh1ne : h1 <> 0 by lia.
  have Hrem : Z.rem (h1 - 1) h1 = h1 - 1 := Z.rem_small _ _ (conj Hh1m1 Hh1m1lt).
  exists (h1 - 1), h1.
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
  split; [exact: Hh1ne |].
  rewrite Hrem. reflexivity.
Qed.

(** *** Positive dividend × positive divisor, spanning a full block.

    When [0 <= l2], [0 < l1] and [h2 - l2 >= h1], every divisor [c1] has the
    dividend range [[l2,h2]] spanning a full block mod [c1], so the image is
    exactly [[0, h1-1]]: [0] and [h1-1] are both attained (at the largest
    multiple of [h1] not exceeding [h2], and one below it), and every
    remainder lies in [[0, h1-1]] by [Z_rem_bounds]. *)

Lemma collecting_rem_spanning (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h1 -> h2 - l2 >= h1 ->
  collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                 (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))
  ⊆⊇ γ[itv] (WithTop.NotTop 0, WithTop.NotTop (h1 - 1)).
Proof.
  move=> Hl2 Hl2h2 Hl1 Hl1h1 Hspan.
  have Hh1 : 0 < h1 by lia.
  have Hh2 : 0 <= h2 by lia.
  apply propset_equiv_iff => x. split.
  - move=> [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
    move/itv_gammaP: Hc2 => Hc2. move/itv_gammaP: Hc1 => Hc1.
    simpl in Hc2, Hc1.
    move: Hc2 => /andP [/Z.leb_le Hl2c /Z.leb_le Hch2].
    move: Hc1 => /andP [/Z.leb_le Hl1c /Z.leb_le Hch1].
    have Hc1pos : 0 < c1 by lia.
    have Hc1ne' : c1 <> 0 by lia.
    have [Hpos _] := Z_rem_bounds c2 c1 Hc1ne'.
    have Hr : 0 <= Z.rem c2 c1 < Z.abs c1 := Hpos ltac:(lia).
    apply/itv_gammaP. simpl. apply/andP; split; [apply/Z.leb_le | apply/Z.leb_le]; lia.
  - move=> Hx. move/itv_gammaP: Hx => Hx. simpl in Hx.
    move: Hx => /andP [/Z.leb_le H0x /Z.leb_le Hxh].
    (* The dividend range [l2,h2] has length >= h1, so it contains a complete
       residue system mod h1: for any x in [0,h1-1] there is a c2 in [l2,h2]
       with Z.rem c2 h1 = x.  Use c1 = h1 (in [l1,h1]). *)
    have Hxh' : x < h1 by lia.
    have Hr : 0 <= Z.rem l2 h1 < h1 := Z.rem_bound_pos l2 h1 Hl2 Hh1.
    have Hr0 : 0 <= Z.rem l2 h1 := proj1 Hr.
    case: (Z.lt_ge_cases x (Z.rem l2 h1)) => Hxr.
    + (* x < Z.rem l2 h1: c2 = l2 + (x - Z.rem l2 h1) + h1. *)
      set c2 := l2 + (x - Z.rem l2 h1) + h1.
      have Hc2l : l2 <= c2 by rewrite /c2; lia.
      have Hc2h : c2 <= h2.
      { have Hc2h1 : c2 <= l2 + h1 by rewrite /c2; lia.
        have : l2 + h1 <= h2 by lia.
        lia. }
      have Hc2rem : Z.rem c2 h1 = x.
      { rewrite /c2.
        have Hadd : Z.rem (l2 + ((x - Z.rem l2 h1) + h1)) h1 =
                    Z.rem (Z.rem l2 h1 + Z.rem ((x - Z.rem l2 h1) + h1) h1) h1.
        { apply: Z.add_rem; nia. }
        rewrite -Z.add_assoc Hadd.
        have Hd : 0 <= (x - Z.rem l2 h1) + h1 by lia.
        have Hdlt : (x - Z.rem l2 h1) + h1 < h1 by lia.
        have Hrem : Z.rem ((x - Z.rem l2 h1) + h1) h1 = (x - Z.rem l2 h1) + h1
          := Z.rem_small _ _ (conj Hd Hdlt).
        rewrite Hrem.
        have Hadd2 : Z.rem (Z.rem l2 h1 + (x - Z.rem l2 h1 + h1)) h1 = Z.rem (x + h1) h1.
        { have Hc : Z.rem l2 h1 + (x - Z.rem l2 h1 + h1) = x + h1 by lia.
          by rewrite Hc. }
        rewrite Hadd2.
        have Hx : Z.rem (x + h1) h1 = x.
        { have Hadd3 : Z.rem (x + h1) h1 = Z.rem (Z.rem x h1 + Z.rem h1 h1) h1.
          { apply: Z.add_rem; nia. }
          rewrite Hadd3.
          have Hxrrem : Z.rem x h1 = x := Z.rem_small _ _ (conj H0x Hxh').
          have Hh1r : Z.rem h1 h1 = 0.
          { have Hh1ne : h1 <> 0 by lia.
            have Hrm : Z.rem (1 * h1) h1 = 0 := Z.rem_mul 1 h1 Hh1ne.
            by rewrite Z.mul_1_l in Hrm. }
          rewrite Hxrrem Hh1r. rewrite Z.add_0_r. exact: Hxrrem. }
        exact: Hx. }
      exists c2, h1.
      split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
      split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
      split; [by rewrite /is_nonzero; lia |].
      rewrite Hc2rem. reflexivity.
    + (* Z.rem l2 h1 <= x. *)
      case: (Z.lt_ge_cases (Z.rem l2 h1) x) => Hxr'.
      * (* Z.rem l2 h1 < x: c2 = l2 + (x - Z.rem l2 h1). *)
        set c2 := l2 + (x - Z.rem l2 h1).
        have Hc2l : l2 <= c2 by rewrite /c2; lia.
        have Hc2h : c2 <= h2.
        { have Hc2h1 : c2 <= l2 + h1 - 1 by rewrite /c2; lia.
          have : l2 + h1 - 1 <= h2 by lia.
          lia. }
        have Hc2rem : Z.rem c2 h1 = x.
        { rewrite /c2.
          have Hd : 0 <= x - Z.rem l2 h1 by lia.
          have Hdlt : x - Z.rem l2 h1 < h1 by lia.
          have Hrem : Z.rem (x - Z.rem l2 h1) h1 = x - Z.rem l2 h1
            := Z.rem_small _ _ (conj Hd Hdlt).
          have Hadd : Z.rem (l2 + (x - Z.rem l2 h1)) h1 =
                      Z.rem (Z.rem l2 h1 + Z.rem (x - Z.rem l2 h1) h1) h1.
          { apply: Z.add_rem; nia. }
          rewrite Hadd Hrem.
          have -> : Z.rem l2 h1 + (x - Z.rem l2 h1) = x by lia.
          exact: Z.rem_small _ _ (conj H0x Hxh'). }
        exists c2, h1.
        split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
        split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
        split; [by rewrite /is_nonzero; lia |].
        rewrite Hc2rem. reflexivity.
      * (* Z.rem l2 h1 = x: c2 = l2. *)
        have Hxr0 : x = Z.rem l2 h1 by lia.
        exists l2, h1.
        split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
        split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
        split; [by rewrite /is_nonzero; lia |].
        rewrite Hxr0. reflexivity.
Qed.

(** Flagship: [[0,10] rem [3,4] = [0,3]].  The dividend spans a full block for
    the largest divisor [4] ([10 - 0 >= 4]), so the image is exactly
    [[0, 3]]. *)
Example interval_rem_spanning_flagship :
  interval_rem_spanningb (WithTop.NotTop 0, WithTop.NotTop 10)
                         (WithTop.NotTop 3, WithTop.NotTop 4)
  = true.
Proof. by vm_compute. Qed.

(** Flagship, at the leaf level: [[0,10] rem [3,4] = [0,3]]. *)
Example interval_rem_flagship :
  interval_rem_pos_pos_spec (WithTop.NotTop 0, WithTop.NotTop 10)
               (WithTop.NotTop 3, WithTop.NotTop 4)
  = (WithTop.NotTop 0, WithTop.NotTop 3).
Proof. by vm_compute. Qed.

(** Flagship for the residual region: [[5,5] rem [2,3] = [1,2]].  The divisor
    range [2..3] is disjoint below the dividend [5] and narrower than a block
    ([d = 0 < 3]), so it is residual; the remainders are [5 rem 2 = 1] and
    [5 rem 3 = 2], whose hull [1,2] is attained.  Exercises the residual
    builder's two scans (and the O(1) max path, since [5 < 2 * 3]). *)
Example interval_rem_residual_flagship :
  interval_rem_pos_pos_spec (WithTop.NotTop 5, WithTop.NotTop 5)
               (WithTop.NotTop 2, WithTop.NotTop 3)
  = (WithTop.NotTop 1, WithTop.NotTop 2).
Proof. by vm_compute. Qed.

(** Soundness of the residual builder when the min scan returns [Some mn] and
    the divisor range's maximum remainder is upper-bounded by [mx] (which both
    the O(1) top-block form and the [rem_max_scan] fallback deliver): the
    resulting [[mn, mx]] is a hull of the image.  [mn] lower-bounds every
    per-divisor minimum (by the scan lemma) and [mx] upper-bounds every
    per-divisor maximum (by the supplied bound), and each per-divisor
    [min]/[max] bounds the actual remainders (by the per-divisor lemmas). *)
Lemma interval_rem_residual_sound (fuel_min : Fuel.t) (l2 h2 l1 h1 mn mx : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> l2 <= h2 -> h2 - l2 < h1 ->
  rem_min_scan_v fuel_min l2 h2 h1 l1 (h1 - 1) = Some mn ->
  (forall c1, l1 <= c1 -> c1 <= h1 -> rem_max_c1_v h2 (h2 - l2) c1 <= mx) ->
  collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                 (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))
  ⊆ γ[itv] (WithTop.NotTop mn, WithTop.NotTop mx).
Proof.
  move=> Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 Hmn Hmax.
  move=> x [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
  move/itv_gammaP: Hc2 => Hc2. move/itv_gammaP: Hc1 => Hc1.
  simpl in Hc2, Hc1.
  move: Hc2 => /andP [/Z.leb_le Hl2c2 /Z.leb_le Hc2h2].
  move: Hc1 => /andP [/Z.leb_le Hl1c1 /Z.leb_le Hc1h1].
  have Hc1pos : 0 < c1 by lia.
  have Hc2pos : 0 <= c2 by lia.
  have Hlb : mn <= rem_min_c1_v l2 h2 c1.
  { have Hinv : forall c', l1 <= c' -> c' < l1 -> (h1 - 1) <= rem_min_c1_v l2 h2 c'.
    { move=> c' Hl1c' Hlt. have : False by lia. exact. }
    have Hscan := rem_min_scan_lb fuel_min l2 h2 l1 h1 l1 (h1 - 1) mn
                    Hl1h1 Hl1 Hl2 (ltac:(lia)) (ltac:(lia)) Hinv Hmn.
    have := Hscan c1 Hl1c1 Hc1h1. exact. }
  have Hm1 : rem_min_c1_v l2 h2 c1 <= Z.rem c2 c1.
  { apply: (collecting_rem_min_c1_bound l2 h2 c2 c1). exact: Hc1pos. exact: Hl2. exact: Hl2c2. exact: Hc2h2. }
  have Hub : rem_max_c1_v h2 (h2 - l2) c1 <= mx.
  { exact: (Hmax c1 Hl1c1 Hc1h1). }
  have Hm2 : Z.rem c2 c1 <= rem_max_c1_v h2 (h2 - l2) c1.
  { apply: (rem_max_c1_bound l2 h2 c2 c1). exact: Hc1pos. exact: Hl2. exact: Hl2c2. exact: Hc2h2. }
  apply/itv_gammaP. simpl. apply/andP; split; apply/Z.leb_le; lia.
Qed.

(** Bestness of the residual builder: when the min scan returns [Some mn] and
    the divisor range's maximum remainder is *attained* at some divisor [c1m]
    with value [mx] (which both the O(1) top-block form and the max scan
    deliver), the image's hull is exactly [[mn, mx]].  [mn] is attained in the
    image by [rem_min_scan_attained] then [collecting_rem_min_c1_attained];
    [mx] by [c1m] then [collecting_rem_max_c1_attained]; soundness is
    [interval_rem_residual_sound].  So the residual region is *best*, not just
    sound — the last hole in the positive/positive quarter. *)
Lemma interval_rem_residual_best (fuel_min : Fuel.t) (l2 h2 l1 h1 mn mx c1m : Z) :
  0 <= l2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 -> l2 <= h2 -> h2 - l2 < h1 ->
  rem_min_scan_v fuel_min l2 h2 h1 l1 (h1 - 1) = Some mn ->
  l1 <= c1m -> c1m <= h1 ->
  rem_max_c1_v h2 (h2 - l2) c1m = mx ->
  (forall c1, l1 <= c1 -> c1 <= h1 -> rem_max_c1_v h2 (h2 - l2) c1 <= mx) ->
  BestAbstraction (A:=itv) (WithTop.NotTop mn, WithTop.NotTop mx)
    (collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                    (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))).
Proof.
  move=> Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 Hmn Hc1ml Hc1mh Hc1m Hmxub.
  have Hmn_real : exists c1, l1 <= c1 <= h1 /\ rem_min_c1_v l2 h2 c1 = mn.
  { apply: (rem_min_scan_attained fuel_min l2 h2 l1 h1 l1 (h1 - 1) mn).
    - exact: Hl1h1.
    - exact: Hl1.
    - exact: Hl2.
    - lia.
    - lia.
    - left. reflexivity.
    - exact: Hmn. }
  have [c1n [Hc1nrange Hc1nmn]] := Hmn_real.
  have Hc1nl : l1 <= c1n := proj1 Hc1nrange.
  have Hc1nh : c1n <= h1 := proj2 Hc1nrange.
  have Hc1npos : 0 < c1n by lia.
  have [c2n [Hc2n Hc2nrem]] := collecting_rem_min_c1_attained l2 h2 c1n Hl2 Hl2h2 Hc1npos.
  have Hmn_at : mn ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                                    (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
  { exists c2n, c1n.
    split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
    split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
    split; [by rewrite /is_nonzero; lia |].
    rewrite Hc2nrem Hc1nmn. reflexivity. }
  have Hmx_real : mx ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                                      (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1)).
  {     have Hc1mpos : 0 < c1m by lia.
    have [c2m [Hc2m Hc2mrem]] := collecting_rem_max_c1_attained l2 h2 c1m Hl2 Hl2h2 Hc1mpos.
    exists c2m, c1m.
    split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
    split; [apply/itv_gammaP; simpl; apply/andP; split; apply/Z.leb_le; lia |].
    split; [by rewrite /is_nonzero; lia |].
    rewrite Hc2mrem. exact: Hc1m. }
  have Hsub : collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                             (γ[itv] (WithTop.NotTop l1, WithTop.NotTop h1))
             ⊆ γ[itv] (WithTop.NotTop mn, WithTop.NotTop mx).
  { exact: (interval_rem_residual_sound fuel_min l2 h2 l1 h1 mn mx
              Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 Hmn Hmxub). }
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_itv_attained mn mx).
  - exact: Hmn_at.
  - exact: Hmx_real.
  - move=> c Hc. move: (Hsub c Hc). move/itv_gammaP. simpl.
    move=> /andP [/Z.leb_le Hmn_c /Z.leb_le Hc_mx]. lia.
Qed.

(** An empty dividend (a γ-empty interval, [h2 < l2]) makes the collecting
    image empty, whatever the divisor. *)
Lemma collecting_rem_empty_dividend (l2 h2 : Z) (i1 : interval) :
  h2 < l2 ->
  forall c, ~ c ∈ collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                                (γ[itv] i1).
Proof.
  move=> Hgt c [c2 [_ [Hc2 _]]].
  have Hc2' : c2 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2) by exact: Hc2.
  have Hl2c : l2 <= c2 := gamma_itv_low l2 (WithTop.NotTop h2) c2 Hc2'.
  have Hch2 : c2 <= h2 := gamma_itv_high (WithTop.NotTop l2) h2 c2 Hc2'.
  lia.
Qed.

(** The envelope is sound on all inputs: on the [spanning] branch it is
    [[0, h1-1]]; on the [narrow_divb] branch [Z.rem] is the identity;
    otherwise the top interval. *)
(** The grouped guard is exactly the disjunction it stands for. *)
Lemma interval_rem_reaches_topb_E (i2 i1 : interval) :
  interval_rem_reaches_topb i2 i1
  = interval_rem_fullb i2 i1 || interval_rem_spanningb i2 i1.
Proof.
  rewrite /interval_rem_reaches_topb /interval_rem_fullb /interval_rem_spanningb.
  case: i2 => [[|l2] [|h2]]; case: i1 => [[|l1] [|h1]] //=.
  by case: (0 <=? l2); case: (0 <? l1); case: (l1 <=? h1);
     case: (l2 <=? h1 - 1); case: (h1 - 1 <=? h2); case: (l1 <=? h2);
     case: (h2 - l2 >=? h1).
Qed.

Lemma interval_rem_pos_pos_spec_sound (i2 i1 : interval) :
  Overapproximates (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E.
  case Hfull: (interval_rem_fullb i2 i1).
    - move: Hfull. rewrite /interval_rem_fullb.
      case: i2 => [[|l2] [|h2]] //. case: i1 => [[|l1] [|h1]] //.
      move=> /andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hl2h1m1] /Z.leb_le Hh1m1h2] /Z.leb_le Hl1h2].
      have Hh1 : 0 < h1 by lia.
      case: (Z.le_gt_cases l2 h2) => Hl2h2.
      + move=> c Hc. exact: (collecting_rem_pos_pos_sound l2 h2 l1 h1 Hl2 Hl1 Hl1h1 c Hc).
      + (* l2 > h2: the dividend γ is empty, so the collecting set is empty. *)
        move=> c Hc.
        case: (collecting_rem_empty_dividend l2 h2
                 (WithTop.NotTop l1, WithTop.NotTop h1) Hl2h2 c Hc).
    - case Hsp: (interval_rem_spanningb i2 i1).
      + clear Hfull. move: Hsp. rewrite /interval_rem_spanningb.
        case: i2 => [[|l2] [|h2]] //. case: i1 => [[|l1] [|h1]] //.
        move=> /andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.geb_le Hspan].
        move=> c Hc. exact: (collecting_rem_pos_pos_sound l2 h2 l1 h1 Hl2 Hl1 Hl1h1 c Hc).
      + case Hnb: (interval_narrow_divb i2 i1).
        * have [Hnz Hnarrow] := interval_narrow_divb_spec i2 i1 Hnb.
          move=> c [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
          rewrite -Heq (Z_rem_small_abs c2 c1 (Hnarrow c2 Hc2 c1 Hc1)).
          exact: Hc2.
        * case Hbl: (interval_rem_belowb i2 i1).
          -- clear Hfull Hsp Hnb. move: Hbl. rewrite /interval_rem_belowb.
            case: i2 => [[|l2] [|h2]] //. case: i1 => [[|l1] [|h1]] //.
            move=> /andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hl2h2] /Z.ltb_lt Hh2h1] /Z.leb_le Hl1h2].
            rewrite /interval_rem_below.
            move=> c Hc. exact: (collecting_rem_below_sound l2 h2 l1 h1 Hl2 Hl1 Hl1h1 Hl2h2 Hh2h1 c Hc).
          -- case Hhd: (interval_rem_high_divb i2 i1).
          ++ clear Hfull Hsp Hnb Hbl. move: Hhd. rewrite /interval_rem_high_divb.
            case: i2 => [[|l2] [|h2]] //. case: i1 => [[|l1] [|h1]] //.
            move=> /andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hh1l2] /Z.leb_le Hl2h2] /Z.ltb_lt H2l1].
            rewrite /interval_rem_high_div.
            move=> c Hc.
            exact: (collecting_rem_high_div_sound l2 h2 l1 h1 Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 H2l1 c Hc).
          ++ case Hrd: (interval_rem_residualb i2 i1).
          ** clear Hfull Hsp Hnb Hbl Hhd. move: Hrd. rewrite /interval_rem_residualb.
            case: i2 => [[|l2] [|h2]] //. case: i1 => [[|l1] [|h1]] //.
            move=> /andP [/andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hh1l2] /Z.leb_le Hl2h2] /Z.ltb_lt Hdh1] /Z.leb_le H2l1h2].
            rewrite /interval_rem_residual_v.
            case Hmn : (rem_min_scan_v rem_min_fuel l2 h2 h1 l1 (h1 - 1)) => [mn|].
             *** case Hmx : (rem_max_result_v h2 (h2 - l2) l1 h1) => [mx|].
             **** have Hmxbound : forall c1, l1 <= c1 -> c1 <= h1 ->
                                     rem_max_c1_v h2 (h2 - l2) c1 <= mx
                 := rem_max_result_ub l2 h2 l1 h1 mx Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 H2l1h2 Hmx.
               move=> c Hc.
               exact: (interval_rem_residual_sound rem_min_fuel l2 h2 l1 h1 mn mx Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 Hmn Hmxbound c Hc).
            **** (* max exhausted: degrade to [0,h1-1], sound *)
                move=> c Hc. exact: (collecting_rem_pos_pos_sound l2 h2 l1 h1 Hl2 Hl1 Hl1h1 c Hc).
            *** (* min exhausted: degrade to [0,h1-1], sound *)
                move=> c Hc. exact: (collecting_rem_pos_pos_sound l2 h2 l1 h1 Hl2 Hl1 Hl1h1 c Hc).
          ** case Hst: (interval_rem_spanning_topb i2 i1).
          *** clear Hfull Hsp Hnb Hbl Hhd Hrd. move: Hst. rewrite /interval_rem_spanning_topb.
            case: i2 => [[|l2] [|h2]] //. case: i1 => [[|l1] [|h1]] //.
            move=> /andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1].
            rewrite /interval_rem_spanning.
            move=> c Hc. exact: (collecting_rem_spanning_top_sound l2 l1 h1 Hl2 Hl1 Hl1h1 c Hc).
          *** case Hbt: (interval_rem_below_topb i2 i1).
          **** clear Hfull Hsp Hnb Hbl Hhd Hrd Hst.
            exact: (interval_rem_below_top_envelope_sound i2 i1 Hbt).
          **** case Hpp: (interval_rem_pos_pos_fallbackb i2 i1).
          ***** clear Hfull Hsp Hnb Hbl Hhd Hrd Hst Hbt. move: Hpp. rewrite /interval_rem_pos_pos_fallbackb.
            case: i2 => [[|l2] [|h2]] //. case: i1 => [[|l1] [|h1]] //.
            move=> /andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1].
            case: (Z.le_gt_cases l2 h2) => Hl2h2.
             ****** move=> c Hc. exact: (collecting_rem_pos_pos_sound l2 h2 l1 h1 Hl2 Hl1 Hl1h1 c Hc).
             ****** (* l2 > h2: the dividend γ is empty, so the collecting set is empty. *)
                 move=> c Hc.
                 case: (collecting_rem_empty_dividend l2 h2
                          (WithTop.NotTop l1, WithTop.NotTop h1) Hl2h2 c Hc).
            ***** move=> c _. apply/itv_gammaP. by [].
Qed.

(** The executable dispatch inherits it through the bridge. *)
Lemma interval_rem_pos_pos_sound
      (l2 : Z) (h2 : WithTop.with_top Z) (l1 : Z) (h1 : WithTop.with_top Z)
      (Hl2 : 0 <= l2) (Hl1 : 0 < l1)
      (Hn2 : non_bottom (WithTop.NotTop l2, h2))
      (Hn1 : non_bottom (WithTop.NotTop l1, h1)) :
  Overapproximates (A:=itv) (interval_rem_pos_pos l2 h2 l1 h1 Hl2 Hl1 Hn2 Hn1)
    (collecting_rem (γ[itv] (WithTop.NotTop l2, h2))
                    (γ[itv] (WithTop.NotTop l1, h1))).
Proof. rewrite interval_rem_pos_pos_E. exact: interval_rem_pos_pos_spec_sound. Qed.

(** * Best abstraction on the detected cases. *)

(** Narrow dividend: the envelope is the dividend interval, which is the best
    abstraction by [collecting_rem_identity] and maximal reduction of the
    (non-bottom) dividend. *)
Lemma interval_rem_pos_pos_narrow_best (i2 i1 : interval) :
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 = false ->
  interval_narrow_divb i2 i1 ->
  non_bottom i2 ->
  (exists c1, c1 ∈ γ[itv] i1 /\ c1 <> 0) ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hsp Hnb Hn2 [d1 [Hd1 Hd1ne]].
  have [Hnz Hnarrow] := interval_narrow_divb_spec i2 i1 Hnb.
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull Hsp Hnb.
  have Hbest : BestAbstraction (A:=itv) i2 (γ[itv] i2)
    := is_alpha_is_best_abstraction _ _ (non_bottom_is_alpha_gamma _ Hn2).
  apply: (best_abstraction_equiv (A:=itv) i2 _ _ Hbest).
  symmetry.
  apply: collecting_rem_identity.
  - by exists d1; split.
  - move=> c2 Hc2 c1 Hc1 _. exact: Hnarrow.
Qed.

(** A constant divisor whose quotient block contains the whole dividend:
    [Z.rem _ n] is the shift [c ↦ c - n*q], whose best interval is the shifted
    dividend, by [collecting_rem_const_block] and [itv_add_const_best] applied
    to the dividend's own best abstraction.

    Not a case of the dispatch: [narrow] answers it when the block is [0],
    [high] when it is [1], and [residual] — whose scans then run a single step
    — when it is higher.  The fact is about [Z.rem] rather than about the
    envelope, which is why it is stated on its own. *)
Lemma interval_rem_const_shift_best (l2 h2 n q : Z) :
  n <> 0 -> l2 <= h2 -> Z.quot l2 n = q -> Z.quot h2 n = q ->
  BestAbstraction (A:=itv)
    (ZIntervalOps.itv_add_const (- (n * q)) (WithTop.NotTop l2, WithTop.NotTop h2))
    (collecting_rem (γ[itv] (WithTop.NotTop l2, WithTop.NotTop h2))
                    (γ[itv] (WithTop.NotTop n, WithTop.NotTop n))).
Proof.
  move=> Hn Hl2h2 Hql Hqh.
  set i2 := (WithTop.NotTop l2, WithTop.NotTop h2).
  set i1 := (WithTop.NotTop n, WithTop.NotTop n).
  have Hn2 : non_bottom i2 by [].
  have Hnmem : n ∈ γ[itv] i1.
  { apply/itv_gammaP. cbn [itv_gammab glb_gammab lub_gammab].
    by apply/andP; split; apply/Z.leb_le; lia. }
  have Hconst : forall c1, c1 ∈ γ[itv] i1 -> c1 = n.
  { move=> c1 /itv_gammaP /andP [/Z.leb_le A /Z.leb_le B]. lia. }
  have Hdiv_wit : exists c1, c1 ∈ γ[itv] i1 /\ c1 <> 0 by exists n; split.
  have Hblock : forall c2, c2 ∈ γ[itv] i2 -> Z.quot c2 n = q.
  { move=> c2 /itv_gammaP /andP [/Z.leb_le A /Z.leb_le B].
    rewrite (Z_quot_const_on_interval l2 h2 n c2); by [ lia | rewrite Hql Hqh ]. }
  have Hbest : BestAbstraction (A:=itv) i2 (γ[itv] i2)
    := is_alpha_is_best_abstraction _ _ (non_bottom_is_alpha_gamma _ Hn2).
  apply: (best_abstraction_equiv (A:=itv) (ZIntervalOps.itv_add_const (- (n * q)) i2)
           _ _ (itv_add_const_best (- (n * q)) i2 _ Hbest)).
  symmetry.
  exact: collecting_rem_const_block i2 i1 n q Hdiv_wit Hconst Hblock.
Qed.

(** *** Below case, at the envelope level.

    When [interval_rem_belowb] fires, the envelope is [[0, h2]], which is the
    best abstraction of the image. *)
(* TODO: We should prove exact here, and derive best from it. *)
Lemma interval_rem_pos_pos_below_best (i2 i1 : interval) :
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 = false ->
  interval_narrow_divb i2 i1 = false ->
  interval_rem_belowb i2 i1 ->
  non_bottom i2 ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hsp Hnb Hbl Hn2.
  case: i2 i1 Hn2 Hfull Hsp Hnb Hbl
    => [[|l2] [|h2]] [[|l1] [|h1]] // Hn2 Hfull Hsp Hnb Hbl.
  move: (Hbl). rewrite {1}/interval_rem_belowb.
  move=> /andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hl2h2] /Z.ltb_lt Hh2h1] /Z.leb_le Hl1h2].
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull Hsp Hnb Hbl.
  (* [0] is attained at [(m,m)] with [m := max(l2,l1)], [h2] at [(h2,h1)], and
     every remainder is bounded by the dividend, so the hull is exactly
     [[0, h2]]. *)
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_itv_attained 0 h2).
  - apply: collecting_rem_below_0; lia.
  - apply: collecting_rem_below_h2; lia.
  - move=> c Hc.
    move: (collecting_rem_below_sound l2 h2 l1 h1 ltac:(lia) ltac:(lia) ltac:(lia)
             ltac:(lia) ltac:(lia) c Hc).
    move/itv_gammaP => /=. move=> /andP [/Z.leb_le H0c /Z.leb_le Hch]. lia.
Qed.

(** *** High-divisor case, at the envelope level.

    When [interval_rem_high_divb] fires, the envelope is [[l2 - h1, h2 - l1]],
    which is the best abstraction of the image. *)
Lemma interval_rem_pos_pos_high_div_best (i2 i1 : interval) :
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 = false ->
  interval_narrow_divb i2 i1 = false ->
  interval_rem_belowb i2 i1 = false ->
  interval_rem_high_divb i2 i1 ->
  non_bottom i2 ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hsp Hnb Hbl Hhd Hn2.
  case: i2 i1 Hn2 Hfull Hsp Hnb Hbl Hhd
    => [[|l2] [|h2]] [[|l1] [|h1]] // Hn2 Hfull Hsp Hnb Hbl Hhd.
  move: (Hhd). rewrite {1}/interval_rem_high_divb.
  move=> /andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hh1l2] /Z.leb_le Hl2h2] /Z.ltb_lt H2l1].
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull Hsp Hnb Hbl Hhd.
  (* every divisor sits in the dividend's upper half, so the truncating
     quotient is exactly [1] and [Z.rem c2 c1 = c2 - c1]: the hull is the
     shifted difference [[l2 - h1, h2 - l1]], both ends attained. *)
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_itv_attained (l2 - h1) (h2 - l1)).
  - apply: collecting_rem_high_div_lo; lia.
  - apply: collecting_rem_high_div_hi; lia.
  - move=> c Hc.
    move: (collecting_rem_high_div_sound l2 h2 l1 h1 ltac:(lia) ltac:(lia) ltac:(lia)
             ltac:(lia) ltac:(lia) ltac:(lia) c Hc).
    move/itv_gammaP => /=. move=> /andP [/Z.leb_le Hlo_c /Z.leb_le Hc_hi]. lia.
Qed.

(** *** Spanning case, at the envelope level.

    When [interval_rem_spanningb] fires, the envelope is [[0, h1-1]], which is
    the best abstraction of the image. *)
Lemma interval_rem_pos_pos_spanning_best (i2 i1 : interval) :
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 ->
  non_bottom i2 ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hsp Hn2.
  case: i2 i1 Hn2 Hfull Hsp => [[|l2] [|h2]] [[|l1] [|h1]] // Hn2 Hfull Hsp.
  move: (Hsp). rewrite {1}/interval_rem_spanningb.
  move=> /andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.geb_le Hspan].
  have Hl2h2 : l2 <= h2 by simpl in Hn2; lia.
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull Hsp.
  (* the dividend spans a full block mod every divisor, so the image is the
     whole of [[0, h1-1]] — not merely bounded by it. *)
  apply: (best_abstraction_equiv _ (γ[itv] (WithTop.NotTop 0, WithTop.NotTop (h1 - 1)))).
  - apply: is_alpha_is_best_abstraction.
    apply: non_bottom_is_alpha_gamma. simpl. lia.
  - symmetry.
    exact: collecting_rem_spanning l2 h2 l1 h1 Hl2 Hl2h2 Hl1 Hl1h1 ltac:(lia).
Qed.

(** *** Full case, at the envelope level.

    When [interval_rem_fullb] fires, the envelope is [[0, h1-1]], which is the
    best abstraction of the image. *)
Lemma interval_rem_pos_pos_full_best (i2 i1 : interval) :
  interval_rem_fullb i2 i1 ->
  non_bottom i2 ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hn2.
  case: i2 i1 Hn2 Hfull => [[|l2] [|h2]] [[|l1] [|h1]] // Hn2 Hfull.
  move: (Hfull). rewrite {1}/interval_rem_fullb.
  move=> /andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hl2h1m1] /Z.leb_le Hh1m1h2] /Z.leb_le Hl1h2].
  have Hl2h2 : l2 <= h2 by simpl in Hn2; lia.
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull.
  (* the dividend reaches the divisor's top without spanning a block: [0] is
     attained in the overlap and [h1-1] at [(h1-1, h1)], so the hull is
     exactly [[0, h1-1]]. *)
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_itv_attained 0 (h1 - 1)).
  - apply: collecting_rem_full_0; lia.
  - apply: collecting_rem_full_h1m1; lia.
  - move=> c Hc.
    move: (collecting_rem_pos_pos_sound l2 h2 l1 h1 ltac:(lia) ltac:(lia) ltac:(lia) c Hc).
    move/itv_gammaP => /=. move=> /andP [/Z.leb_le H0c /Z.leb_le Hch]. lia.
Qed.

(** *** Dividend unbounded above, × finite divisor, at the envelope level.

    When [interval_rem_spanning_topb] fires, the envelope is [[0, h1-1]],
    best by [interval_rem_spanning_top_best]. *)
Lemma interval_rem_pos_pos_spanning_top_best (i2 i1 : interval) :
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 = false ->
  interval_narrow_divb i2 i1 = false ->
  interval_rem_belowb i2 i1 = false ->
  interval_rem_high_divb i2 i1 = false ->
  interval_rem_residualb i2 i1 = false ->
  interval_rem_spanning_topb i2 i1 ->
  non_bottom i2 ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hsp Hnb Hbl Hhd Hrd Hst Hn2.
  case: i2 i1 Hn2 Hfull Hsp Hnb Hbl Hhd Hrd Hst =>
    [[|l2] [|h2]] [[|l1] [|h1]] // Hn2 Hfull Hsp Hnb Hbl Hhd Hrd Hst.
  move: (Hst). rewrite {1}/interval_rem_spanning_topb.
  move=> /andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1].
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull Hsp Hnb Hbl Hhd Hrd Hst.
  exact: interval_rem_spanning_top_best l2 l1 h1 Hl2 Hl1 Hl1h1.
Qed.

(** *** Divisor-unbounded above, at the envelope level.

    When [interval_rem_below_topb] fires, the divisor is [l1, Top] and the
    envelope is [[0, h2]] (finite dividend) or [[0, Top]] (dividend Top),
    best by [interval_rem_below_top_best] / [interval_rem_both_top_best]. *)
Lemma interval_rem_pos_pos_below_top_best (i2 i1 : interval) :
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 = false ->
  interval_narrow_divb i2 i1 = false ->
  interval_rem_belowb i2 i1 = false ->
  interval_rem_high_divb i2 i1 = false ->
  interval_rem_residualb i2 i1 = false ->
  interval_rem_spanning_topb i2 i1 = false ->
  interval_rem_below_topb i2 i1 ->
  non_bottom i2 ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hsp Hnb Hbl Hhd Hrd Hst Hbt Hn2.
  case: i2 i1 Hn2 Hfull Hsp Hnb Hbl Hhd Hrd Hst Hbt =>
    [[|l2] [|h2]] [[|l1] [|h1]] // Hn2 Hfull Hsp Hnb Hbl Hhd Hrd Hst Hbt;
    rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull Hsp Hnb Hbl Hhd Hrd Hst Hbt;
    move: (Hbt); rewrite {1}/interval_rem_below_topb.
  - (* dividend unbounded above as well: [[0, Top]] *)
    move=> /andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1].
    exact: interval_rem_both_top_best l2 l1 Hl2 Hl1.
  - (* dividend finite [l2,h2]: [[0, h2]] *)
    move=> /andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl2h2] /Z.leb_le Hl1h2].
    exact: interval_rem_below_top_best l2 h2 l1 Hl2 Hl2h2 Hl1 Hl1h2.
Qed.

(** *** Residual case, at the envelope level.

    When [interval_rem_residualb] fires and both scans succeed (the min scan
    returns [Some mn] and [rem_max_result] returns [Some mx]), the envelope is
    the exact hull [[mn, mx]] — best by [interval_rem_residual_best], with the
    [c1m] witness and the upper bound supplied by [rem_max_result_attained] /
    [rem_max_result_ub].  When either scan exhausts its fuel the builder
    degrades to the sound [[0, h1-1]] and there is no bestness claim here. *)
Lemma interval_rem_pos_pos_residual_best (i2 i1 : interval) (mn mx : Z) :
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 = false ->
  interval_narrow_divb i2 i1 = false ->
  interval_rem_belowb i2 i1 = false ->
  interval_rem_high_divb i2 i1 = false ->
  interval_rem_residualb i2 i1 ->
  non_bottom i2 ->
  (exists l2 h2 l1 h1,
     i2 = (WithTop.NotTop l2, WithTop.NotTop h2) /\
     i1 = (WithTop.NotTop l1, WithTop.NotTop h1) /\
     rem_min_scan_v rem_min_fuel l2 h2 h1 l1 (h1 - 1) = Some mn /\
     rem_max_result_v h2 (h2 - l2) l1 h1 = Some mx) ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hfull Hsp Hnb Hbl Hhd Hrd Hn2 [l2 [h2 [l1 [h1 [H_i2 [H_i1 [Hmn Hmx]]]]]]].
  rewrite H_i2 H_i1 in Hfull Hsp Hnb Hbl Hhd Hrd Hn2 *.
  move: (Hrd) => /=.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] /Z.leb_le Hh1l2] /Z.leb_le Hl2h2] /Z.ltb_lt Hdh1] /Z.leb_le H2l1h2].
  have [c1m [Hc1m Hc1mval]] := rem_max_result_attained l2 h2 l1 h1 mx
                                  Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 H2l1h2 Hmx.
  have Hmxub : forall c1, l1 <= c1 -> c1 <= h1 -> rem_max_c1_v h2 (h2 - l2) c1 <= mx
    := rem_max_result_ub l2 h2 l1 h1 mx Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 H2l1h2 Hmx.
  have Hres := interval_rem_residual_best rem_min_fuel l2 h2 l1 h1 mn mx c1m
                 Hl2 Hl1 Hl1h1 Hh1l2 Hl2h2 Hdh1 Hmn (proj1 Hc1m) (proj2 Hc1m) Hc1mval Hmxub.
  rewrite /interval_rem_pos_pos_spec interval_rem_reaches_topb_E Hfull Hsp Hnb Hbl Hhd Hrd.
  rewrite /interval_rem_residual_v Hmn Hmx.
  exact Hres.
Qed.

(** * Fuel arithmetic.

    [rem_fuel_for l1 h1] is the width of the divisor range as a [nat].  Each
    scan walks one divisor per fuel unit, so a fuel of [h1 - l1 + 1] reaches
    the far end — which is what [rem_fuel_covers] asks of each sign half. *)

(** [rem_fuel_for] equals the range width when the divisor is finite and
    ordered. *)
Lemma rem_fuel_for_spec (l1 h1 : Z) :
  l1 <= h1 -> Z.of_nat (rem_fuel_for l1 h1) = h1 - l1 + 1.
Proof.
  move=> Hlh. rewrite /rem_fuel_for.
  have Hnn : 0 <= h1 - l1 + 1 by lia.
  by rewrite Z2Nat.id.
Qed.

(** When the shipped fuel covers the divisor range ([rem_fuel_for l1 h1] fits
    in [rem_min_fuel]), the residual min scan at the shipped fuel returns
    [Some]. *)
Lemma rem_min_scan_shipped_some (l2 h2 l1 h1 : Z) :
  l1 <= h1 -> 0 < l1 -> 0 <= l2 ->
  (rem_fuel_for l1 h1 <= rem_min_fuel)%nat ->
  exists mn, rem_min_scan_v rem_min_fuel l2 h2 h1 l1 (h1 - 1) = Some mn.
Proof.
  move=> Hlh Hl1 Hl2 Hcov.
  apply: (rem_min_scan_complete rem_min_fuel l2 h2 l1 h1 l1 (h1 - 1)).
  - reflexivity.
  - exact: Hlh.
  - rewrite -(rem_fuel_for_spec l1 h1 Hlh).
    have Hfuel : Z.of_nat (rem_fuel_for l1 h1) <= Z.of_nat rem_min_fuel
      by exact: (proj1 (Nat2Z.inj_le _ _) Hcov).
    lia.
Qed.

(** When the shipped fuel covers the divisor range, the residual maximum at
    the shipped fuel returns [Some]. *)
Lemma rem_max_result_shipped_some (l2 h2 l1 h1 : Z) :
  l1 <= h1 -> 0 < l1 ->
  (rem_fuel_for l1 h1 <= rem_max_fuel)%nat ->
  exists mx, rem_max_result_v h2 (h2 - l2) l1 h1 = Some mx.
Proof.
  move=> Hlh Hl1 Hcov.
  rewrite /rem_max_result_v.
  case H2h : (h2 <? 2 * h1).
  - exists (rem_max_top h2 l1). by [].
  - have [mx Hmx] :=
      (rem_max_scan_complete rem_max_fuel l2 h2 (h2 - l2) l1 h1 h1 0
         Hlh (Z.le_refl h1) ltac:(rewrite -(rem_fuel_for_spec l1 h1 Hlh); lia)).
    by exists mx.
Qed.

(** ** The residual branch is best at the shipped fuel
    whenever that fuel covers the divisor range.

    The side condition is the coverage predicate: the divisor range's width
    [h1 - l1 + 1] must fit in [rem_min_fuel] (and hence [rem_max_fuel], both
    [65536]).  The scans then never exhaust on the residual branch, so every
    branch is best — the analogue of
    [backward_interval_mul_right_most_precise_at_default_fuel]. *)

(** The residual branch is best at the shipped fuel when that fuel covers the
    divisor range: the coverage makes both scans succeed, so the builder is the
    exact hull [[mn, mx]]. *)
Lemma interval_rem_pos_pos_residual_shipped_best (i2 i1 : interval) :
  non_bottom i2 ->
  interval_rem_fullb i2 i1 = false ->
  interval_rem_spanningb i2 i1 = false ->
  interval_narrow_divb i2 i1 = false ->
  interval_rem_belowb i2 i1 = false ->
  interval_rem_high_divb i2 i1 = false ->
  interval_rem_residualb i2 i1 ->
  (exists l1 h1, i1 = (WithTop.NotTop l1, WithTop.NotTop h1) /\
                  (rem_fuel_for l1 h1 <= rem_min_fuel)%nat) ->
  BestAbstraction (A:=itv) (interval_rem_pos_pos_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hn2 Hfull Hsp Hnb Hbl Hhd Hrd [l1 [h1 [H_i1 Hcov]]].
  (* the residual inequalities and scan witnesses, extracted from Hrd *)
  have Hwit : exists l2 h2, i2 = (WithTop.NotTop l2, WithTop.NotTop h2) /\
               (exists mn, rem_min_scan_v rem_min_fuel l2 h2 h1 l1 (h1 - 1) = Some mn) /\
               (exists mx, rem_max_result_v h2 (h2 - l2) l1 h1 = Some mx).
  { move: Hrd. clear Hn2 Hfull Hsp Hnb Hbl Hhd. rewrite H_i1 /interval_rem_residualb.
    case: i2 => [[|l2] [|h2]] //.
    move=> /andP [/andP [/andP [/andP [/andP [/andP [/Z.leb_le Hl2 /Z.ltb_lt Hl1] /Z.leb_le Hl1h1] _] _] _] _].
    have Hl1p : 0 < l1 by lia.
    have Hl2p : 0 <= l2 by lia.
    have [mn Hmn] : exists mn, rem_min_scan_v rem_min_fuel l2 h2 h1 l1 (h1 - 1) = Some mn.
    { exact: (rem_min_scan_shipped_some l2 h2 l1 h1 Hl1h1 Hl1p Hl2p Hcov). }
    have [mx Hmx] : exists mx, rem_max_result_v h2 (h2 - l2) l1 h1 = Some mx.
    { have Hcovm : (rem_fuel_for l1 h1 <= rem_max_fuel)%nat.
      { rewrite /rem_max_fuel /rem_min_fuel. exact: Hcov. }
      exact: (rem_max_result_shipped_some l2 h2 l1 h1 Hl1h1 Hl1p Hcovm). }
    exists l2, h2. split; [by [] |]. split; [by exists mn | by exists mx]. }
  destruct Hwit as [l2 [h2 [H_i2 [Hmn Hmx]]]].
  destruct Hmn as [mn Hmn]. destruct Hmx as [mx Hmx].
  apply: (interval_rem_pos_pos_residual_best i2 i1 mn mx).
  - move: Hfull. by rewrite H_i2 H_i1.
  - move: Hsp. by rewrite H_i2 H_i1.
  - move: Hnb. by rewrite H_i2 H_i1.
  - move: Hbl. by rewrite H_i2 H_i1.
  - move: Hhd. by rewrite H_i2 H_i1.
  - move: Hrd. by rewrite H_i2 H_i1.
  - exact: Hn2.
  - by exists l2, h2, l1, h1.
Qed.

(** A non-bottom interval contains its own low bound, when that bound is
    finite.  The divisor's low bound is the witness every image-non-emptiness
    obligation below wants. *)
Lemma gamma_itv_low_mem (i : interval) (l : Z) :
  fst i = WithTop.NotTop l -> non_bottom i -> l ∈ γ[itv] i.
Proof.
  move: i => [[|la] [|ha]] // [<-] Hn; unfold_set; simpl in *;
    repeat split; lia.
Qed.

(** * The pos/pos quadrant is covered by the best detectors.

    On a *nonempty* positive-dividend × positive-divisor input, at least one
    of the best detectors always fires — the sound-only [[0, h1-1]] and
    [Top,Top] fallbacks are unreachable.  This totality is what lets the
    pos/pos bestness lemma dispatch the six per-branch best lemmas with no
    residual "sound only" case. *)

(** [itv_abs_min] on a positive interval is its low bound. *)
Lemma itv_abs_min_pos_itv (l h : Z) : 0 < l -> l <= h ->
  ZIntervalOps.itv_abs_min (WithTop.NotTop l, WithTop.NotTop h) = Some l.
Proof.
  move=> Hl Hh. rewrite /ZIntervalOps.itv_abs_min /=. by rewrite (proj2 (Z.ltb_lt 0 l) Hl).
Qed.

(** With [h1 <= l2], one of spanning / high-div / residual fires. *)
Lemma rem_pos_h1_l2_three (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h1 -> h1 <= l2 ->
  interval_rem_spanningb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true \/
  interval_rem_high_divb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true \/
  interval_rem_residualb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true.
Proof.
  move=> Hl2 Hl2h2 Hl1 Hl1h1 Hh1l2.
  have H0l2b : (0 <=? l2) = true by apply Z.leb_le; lia.
  have H0l1b : (0 <? l1) = true by apply Z.ltb_lt; lia.
  have Hl1h1b : (l1 <=? h1) = true by apply Z.leb_le; lia.
  have Hl2hb : (l2 <=? h2) = true by apply Z.leb_le; lia.
  have Hh1l2b : (h1 <=? l2) = true by apply Z.leb_le; lia.
  case: (Z.lt_ge_cases (h2 - l2) h1) => Hdl.
  - case: (Z.lt_ge_cases h2 (2*l1)) => H2.
    + right; left.
      rewrite /interval_rem_high_divb.
      have H2b : (h2 <? 2*l1) = true by apply Z.ltb_lt; lia.
      by rewrite H0l2b H0l1b Hl1h1b Hh1l2b Hl2hb H2b.
    + right; right.
      rewrite /interval_rem_residualb.
      have Hdlb : (h2 - l2 <? h1) = true by apply Z.ltb_lt; lia.
      have H2b : (2*l1 <=? h2) = true by apply Z.leb_le; lia.
      by rewrite H0l2b H0l1b Hl1h1b Hh1l2b Hl2hb Hdlb H2b.
  - left.
    rewrite /interval_rem_spanningb.
    have Hdlb : (h2 - l2 >=? h1) = true by apply Z.geb_le; lia.
    by rewrite H0l2b H0l1b Hl1h1b Hdlb.
Qed.

(** Full totality: on a nonempty pos-pos input one of the six best detectors
    fires. *)
Lemma rem_pos_total (l2 h2 l1 h1 : Z) :
  0 <= l2 -> l2 <= h2 -> 0 < l1 -> l1 <= h1 ->
  (interval_rem_spanningb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true \/
   interval_rem_fullb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true \/
   interval_narrow_divb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true \/
   interval_rem_belowb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true \/
   interval_rem_high_divb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true \/
   interval_rem_residualb (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1) = true).
Proof.
  move=> Hl20 Hl2h2 Hl10 Hl1h1.
  have H0l2b : (0 <=? l2) = true by apply Z.leb_le; lia.
  have H0l1b : (0 <? l1) = true by apply Z.ltb_lt; lia.
  have Hl1h1b : (l1 <=? h1) = true by apply Z.leb_le; lia.
  have Hl2h2b : (l2 <=? h2) = true by apply Z.leb_le; lia.
  have Hamin : ZIntervalOps.itv_abs_min (WithTop.NotTop l1, WithTop.NotTop h1) = Some l1
    := itv_abs_min_pos_itv l1 h1 Hl10 Hl1h1.
  case: (Z.lt_ge_cases h2 l1) => Hh2l1.
  - right; right; left.  (* narrow *)
    rewrite /interval_narrow_divb.
    rewrite Hamin.
    apply/andP; split.
    + apply/Z.ltb_lt. rewrite (Z.abs_eq l2 Hl20). lia.
    + apply/Z.ltb_lt. rewrite (Z.abs_eq h2 (Z.le_trans _ _ _ Hl20 Hl2h2)). lia.
  - case: (Z.lt_ge_cases h2 h1) => Hh2h1.
    + right; right; right; left.  (* below *)
      rewrite /interval_rem_belowb.
      have Hl1h2b : (l1 <=? h2) = true by apply Z.leb_le; lia.
      have Hh2h1b : (h2 <? h1) = true by apply Z.ltb_lt; lia.
      by rewrite H0l2b H0l1b Hl1h1b Hl2h2b Hh2h1b Hl1h2b.
    + case: (Z.lt_ge_cases l2 h1) => Hl2h1.
      * right; left.  (* full *)
        rewrite /interval_rem_fullb.
        have Hl2h1m1 : (l2 <=? h1 - 1) = true by apply Z.leb_le; lia.
        have Hh1m1h2 : (h1 - 1 <=? h2) = true by apply Z.leb_le; lia.
        have Hl1h2b : (l1 <=? h2) = true by apply Z.leb_le; lia.
        by rewrite H0l2b H0l1b Hl1h1b Hl2h1m1 Hh1m1h2 Hl1h2b.
      * (* h1 <= l2 *) have [Hs | [Hhd | Hres]] :=
                          rem_pos_h1_l2_three l2 h2 l1 h1 Hl20 Hl2h2 Hl10 Hl1h1 Hl2h1.
        { left. exact: Hs. }
        { right; right; right; right; left. exact: Hhd. }
        { right; right; right; right; right. exact: Hres. }
Qed.

(** * The pos/pos leaf is best, at every combination of finite and [Top] bounds.

    This is the case the whole envelope was built for, and it is closed at all
    four bound shapes.  Only the low bounds have to be finite and signed: the
    dividend's [l2] non-negative, the divisor's [l1] positive.  Which detector
    fires is decided by the two high bounds.

    - both finite: the six-way dispatch, exhaustive by [rem_pos_total],
    - dividend unbounded: [interval_rem_spanning_topb], image [[0, h1-1]],
    - divisor unbounded: [interval_narrow_divb] when [h2 < l1] (the dividend is
      then untouched), else [interval_rem_below_topb], image [[0, h2]],
    - both unbounded: [interval_rem_below_topb], image [[0, Top]].

    The fuel hypothesis is stated per finite divisor range, so it is vacuous on
    the three unbounded shapes — where no scan runs anyway — and a narrow
    dividend stands in for it.  A constant divisor
    in a single block is not a shape of its own: [narrow], [high] and
    [residual] each answer it exactly (see
    [interval_rem_const_shift_best]). *)
Lemma interval_rem_pos_pos_best (l2 l1 : Z) (h2 h1 : WithTop.with_top Z)
      (Hl2 : 0 <= l2) (Hl1 : 0 < l1)
      (Hn2 : non_bottom (WithTop.NotTop l2, h2))
      (Hn1 : non_bottom (WithTop.NotTop l1, h1)) :
  (forall b, h1 = WithTop.NotTop b -> (rem_fuel_for l1 b <= rem_min_fuel)%nat) \/
  interval_narrow_divb (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1) ->
  BestAbstraction (A:=itv)
    (interval_rem_pos_pos l2 h2 l1 h1 Hl2 Hl1 Hn2 Hn1)
    (collecting_rem (γ[itv] (WithTop.NotTop l2, h2))
                    (γ[itv] (WithTop.NotTop l1, h1))).
Proof.
  move=> Hcov.
  rewrite interval_rem_pos_pos_E.
  have H0l2 : (0 <=? l2) = true by apply/Z.leb_le; lia.
  have H0l1 : (0 <? l1) = true by apply/Z.ltb_lt; lia.
  (* the one non-zero divisor witness the narrow case asks for *)
  have Hwit : exists c1, c1 ∈ γ[itv] (WithTop.NotTop l1, h1) /\ c1 <> 0.
  { exists l1. split; last lia.
    exact: (gamma_itv_low_mem (WithTop.NotTop l1, h1) l1 erefl Hn1). }
  case: h2 Hn2 Hcov => [|h2] Hn2 Hcov.
  - (* dividend unbounded above *)
    case: h1 Hn1 Hcov Hwit => [|h1] Hn1 Hcov Hwit.
    + (* divisor unbounded too: image [[0, Top]] *)
      have Hbt : interval_rem_below_topb (WithTop.NotTop l2, WithTop.Top)
                                         (WithTop.NotTop l1, WithTop.Top)
        by rewrite /interval_rem_below_topb /= H0l2 H0l1.
      exact: (interval_rem_pos_pos_below_top_best
                (WithTop.NotTop l2, WithTop.Top) (WithTop.NotTop l1, WithTop.Top)
                erefl erefl erefl erefl erefl erefl erefl Hbt Hn2).
    + (* divisor finite: image [[0, h1-1]] *)
      have Hst : interval_rem_spanning_topb (WithTop.NotTop l2, WithTop.Top)
                                            (WithTop.NotTop l1, WithTop.NotTop h1).
      { rewrite /interval_rem_spanning_topb /= H0l2 H0l1 /=.
        apply/Z.leb_le; simpl in Hn1; lia. }
      exact: (interval_rem_pos_pos_spanning_top_best
                (WithTop.NotTop l2, WithTop.Top)
                (WithTop.NotTop l1, WithTop.NotTop h1)
                erefl erefl erefl erefl erefl erefl Hst Hn2).
  - (* dividend finite *)
    have Hl2h2 : l2 <= h2 by simpl in Hn2; lia.
    case: h1 Hn1 Hcov Hwit => [|h1] Hn1 Hcov Hwit.
    + (* divisor unbounded above *)
      have Hamin : ZIntervalOps.itv_abs_min (WithTop.NotTop l1, WithTop.Top) = Some l1
        by rewrite /ZIntervalOps.itv_abs_min /ZIntervalOps.Private.itv_abs_min H0l1.
      case Hn : (interval_narrow_divb (WithTop.NotTop l2, WithTop.NotTop h2)
                                      (WithTop.NotTop l1, WithTop.Top)).
      { (* every divisor exceeds the dividend in magnitude: [Z.rem] is the
           identity and the answer is the dividend itself *)
        exact: (interval_rem_pos_pos_narrow_best
                  (WithTop.NotTop l2, WithTop.NotTop h2)
                  (WithTop.NotTop l1, WithTop.Top)
                  erefl erefl Hn Hn2 Hwit). }
      (* not narrow: the dividend reaches the divisor, so [below_top] fires *)
      have Hl1h2 : l1 <= h2.
      { move: Hn. rewrite /interval_narrow_divb Hamin.
        case: (Z.le_gt_cases l1 h2) => // Hgt.
        rewrite (proj2 (Z.ltb_lt (Z.abs l2) l1) ltac:(lia))
                (proj2 (Z.ltb_lt (Z.abs h2) l1) ltac:(lia)) //. }
      have Hbt : interval_rem_below_topb (WithTop.NotTop l2, WithTop.NotTop h2)
                                         (WithTop.NotTop l1, WithTop.Top).
      { rewrite /interval_rem_below_topb /= H0l2 H0l1 /=.
        by rewrite (proj2 (Z.leb_le l2 h2) Hl2h2) (proj2 (Z.leb_le l1 h2) Hl1h2). }
      exact: (interval_rem_pos_pos_below_top_best
                (WithTop.NotTop l2, WithTop.NotTop h2)
                (WithTop.NotTop l1, WithTop.Top)
                erefl erefl Hn erefl erefl erefl erefl Hbt Hn2).
    + (* both finite: the six-way dispatch, exhaustive by [rem_pos_total] *)
      have Hl1h1 : l1 <= h1 by simpl in Hn1; lia.
      case Hfull : (interval_rem_fullb (WithTop.NotTop l2, WithTop.NotTop h2)
                                       (WithTop.NotTop l1, WithTop.NotTop h1)).
      { exact: (interval_rem_pos_pos_full_best _ _ Hfull Hn2). }
      case Hsp : (interval_rem_spanningb (WithTop.NotTop l2, WithTop.NotTop h2)
                                         (WithTop.NotTop l1, WithTop.NotTop h1)).
      { exact: (interval_rem_pos_pos_spanning_best _ _ Hfull Hsp Hn2). }
      case Hn : (interval_narrow_divb (WithTop.NotTop l2, WithTop.NotTop h2)
                                      (WithTop.NotTop l1, WithTop.NotTop h1)).
      { exact: (interval_rem_pos_pos_narrow_best _ _ Hfull Hsp Hn Hn2 Hwit). }
      case Hbl : (interval_rem_belowb (WithTop.NotTop l2, WithTop.NotTop h2)
                                      (WithTop.NotTop l1, WithTop.NotTop h1)).
      { exact: (interval_rem_pos_pos_below_best _ _ Hfull Hsp Hn Hbl Hn2). }
      case Hhd : (interval_rem_high_divb (WithTop.NotTop l2, WithTop.NotTop h2)
                                         (WithTop.NotTop l1, WithTop.NotTop h1)).
      { exact: (interval_rem_pos_pos_high_div_best _ _ Hfull Hsp Hn Hbl Hhd Hn2). }
      case Hrd : (interval_rem_residualb (WithTop.NotTop l2, WithTop.NotTop h2)
                                         (WithTop.NotTop l1, WithTop.NotTop h1)).
      { apply: (interval_rem_pos_pos_residual_shipped_best _ _
                  Hn2 Hfull Hsp Hn Hbl Hhd Hrd).
        exists l1, h1; split=> //.
        by case: Hcov => [H|]; [exact: H h1 erefl | rewrite Hn]. }
      (* all six false contradicts totality *)
      exfalso.
      have Htot := rem_pos_total l2 h2 l1 h1 Hl2 Hl2h2 Hl1 Hl1h1.
      by case: Htot => [H|[H|[H|[H|[H|H]]]]]; congruence.
Qed.

(** * Reaching the other quadrants.

    Everything above lives in the non-negative dividend × positive divisor
    quadrant, which is what [interval_rem_pos_pos] was built for.  The remaining
    three are reached by the two sign identities of truncating remainder, and
    neither needs a single new closed form:

    - [Z.rem (-c) d = -(Z.rem c d)] — the dividend's sign comes out of the
      operation, so a negative dividend is the non-negative case negated in
      and out.  Splitting a zero-crossing dividend has to keep the value [0],
      so the cut is at [0] and not at ∓1.
    - [Z.rem c (-d) = Z.rem c d] — the divisor's sign is invisible to the
      operation, so a negative divisor *is* its own negation.  Here the cut is
      at ∓1, which is also the cut that removes the zero divisors
      [collecting_rem] discards.

    The four set-level lemmas below are the concrete-side content of those two
    statements; [ZIntervalOps]'s [rem_split_dividend_spec] / [rem_split_divisor_spec]
    are the abstract-side counterpart, and the bestness proofs are the two
    read together. *)

(** Negating the dividend negates the image. *)
Lemma collecting_rem_opp_l (T2 T1 : ℘ Z) :
  collecting_rem {[ z | -z ∈ T2 ]} T1 ⊆⊇
  {[ z | -z ∈ collecting_rem T2 T1 ]}.
Proof.
  unfold_set_equiv => c; split;
    move=> [c2 [c1 [Hc2 [Hc1 [Hne Heq]]]]];
    exists (- c2), c1; unfold_set;
    rewrite ?Z.opp_involutive (Z.rem_opp_l c2 c1 Hne);
    by repeat split => //; lia.
Qed.

(** Negating the divisor leaves the image alone — the asymmetry with
    [collecting_quot_opp_r], where the result flips sign too. *)
Lemma collecting_rem_opp_r (T2 T1 : ℘ Z) :
  collecting_rem T2 {[ z | -z ∈ T1 ]} ⊆⊇ collecting_rem T2 T1.
Proof.
  unfold_set_equiv => c; split;
    move=> [c2 [c1 [Hc2 [Hc1 [Hne Heq]]]]];
    exists c2, (- c1); unfold_set;
    rewrite ?Z.opp_involutive (Z.rem_opp_r c2 c1 ltac:(rewrite /is_nonzero in Hne *; lia));
    by repeat split => //; rewrite /is_nonzero in Hne *; lia.
Qed.

(** Splitting the dividend at [0].  Every integer is non-positive or
    non-negative, so this needs nothing about intervals. *)
Lemma collecting_rem_split_dividend (S2 S1 : ℘ Z) :
  collecting_rem S2 S1 ⊆⊇
  collecting_rem {[ z | z ∈ S2 /\ z <= 0 ]} S1 ∪
  collecting_rem {[ z | z ∈ S2 /\ 0 <= z ]} S1.
Proof.
  exact: (collecting_binary_forward_partial_split_zero_l is_nonzero Z.rem S2 S1).
Qed.

(** Splitting the divisor by sign.  Legitimate only because [collecting_rem]
    has already discarded the zero divisors. *)
Lemma collecting_rem_split_divisor_set (S2 S1 : ℘ Z) :
  collecting_rem S2 S1 ⊆⊇
  collecting_rem S2 {[ z | z ∈ S1 /\ z < 0 ]} ∪
  collecting_rem S2 {[ z | z ∈ S1 /\ 0 < z ]}.
Proof.
  exact: (collecting_non_zero_split_sign_r Z.rem S2 S1).
Qed.

(** γ of a negated interval is the negation of its γ — the set-level form of
    [gamma_interval_opp] ([OppTheory.v]), in the shape the transports below
    rewrite with.  Named [_set] to keep it apart from the pointwise one. *)
Lemma gamma_interval_opp_set (i : interval) :
  γ[itv] (ZIntervalOps.interval_opp i) ⊆⊇ {[ z | -z ∈ γ[itv] i ]}.
Proof.
  move: i => [[|l] [|h]]; split=> z Hz; move: Hz; unfold_set; simpl;
    move=> *; repeat split; lia.
Qed.

(** The guarded join both split functions are built from.

    A γ-empty half contributes nothing to the image, so its leaf never has to
    be evaluated — which is what keeps a sign-definite operand at exactly one
    envelope, scans included.  Where both halves are non-empty this is plain
    [ZInterval.join], a least upper bound on [itv] ([itv_join_is_lub]).  The
    [bottom] fallback is unreachable under these hypotheses: it is the answer
    for an empty image, which has no best abstraction on [itv] at all. *)
Lemma rem_guarded_join_is_alpha (n p fn fp : interval) (S Sn Sp : ℘ Z) :
  S ⊆⊇ Sn ∪ Sp ->
  (ZInterval.non_bottomb n -> IsAlpha (A:=itv) fn Sn) ->
  (ZInterval.non_bottomb n = false -> forall c, c ∈ Sn -> False) ->
  (ZInterval.non_bottomb p -> IsAlpha (A:=itv) fp Sp) ->
  (ZInterval.non_bottomb p = false -> forall c, c ∈ Sp -> False) ->
  (exists c, c ∈ S) ->
  IsAlpha (A:=itv)
    (if ZInterval.non_bottomb n then
       if ZInterval.non_bottomb p then ZInterval.join fn fp else fn
     else if ZInterval.non_bottomb p then fp else ZInterval.bottom) S.
Proof.
  move=> HS Hn Hne Hp Hpe Hex.
  move: (HS) => [Hsub Hsup].
  case En : (ZInterval.non_bottomb n); case Ep : (ZInterval.non_bottomb p).
  - exact: (is_alpha_join_split _ _ _ _ _ _ HS (Hn En) (Hp Ep)).
  - (* the positive half is empty: the image is the negative half's *)
    apply: (is_alpha_set_equiv _ Sn S _ (Hn En)); split=> z Hz.
    + apply Hsup. by left.
    + case: (Hsub z Hz) => // Hz'. by case: (Hpe Ep z Hz').
  - (* mirror *)
    apply: (is_alpha_set_equiv _ Sp S _ (Hp Ep)); split=> z Hz.
    + apply Hsup. by right.
    + case: (Hsub z Hz) => [Hz' | //]. by case: (Hne En z Hz').
  - (* both empty: so is the image, contradicting [Hex] *)
    exfalso. move: Hex => [c Hc].
    case: (Hsub c Hc) => Hc'; [exact: (Hne En c Hc') | exact: (Hpe Ep c Hc')].
Qed.

(** [collecting_rem] respects set equivalence in each argument. *)
Lemma collecting_rem_equiv_l (T2 T2' T1 : ℘ Z) :
  T2 ⊆⊇ T2' -> collecting_rem T2 T1 ⊆⊇ collecting_rem T2' T1.
Proof.
  move=> [Hs Hs']; split=> c [c2 [c1 [Hc2 [Hc1 [Hne Heq]]]]];
    exists c2, c1; repeat split => //; by [apply Hs | apply Hs'].
Qed.

Lemma collecting_rem_equiv_r (T2 T1 T1' : ℘ Z) :
  T1 ⊆⊇ T1' -> collecting_rem T2 T1 ⊆⊇ collecting_rem T2 T1'.
Proof.
  move=> [Hs Hs']; split=> c [c2 [c1 [Hc2 [Hc1 [Hne Heq]]]]];
    exists c2, c1; repeat split => //; by [apply Hs | apply Hs'].
Qed.

(** The four sign halves, as set equivalences on γ. *)
Lemma gamma_itv_negative_or_zero_part (i : interval) :
  γ[itv] (ZInterval.itv_negative_or_zero_part i) ⊆⊇ {[ z | z ∈ γ[itv] i /\ z <= 0 ]}.
Proof. split=> z Hz; by apply/itv_negative_or_zero_partE. Qed.

Lemma gamma_itv_positive_or_zero_part (i : interval) :
  γ[itv] (ZInterval.itv_positive_or_zero_part i) ⊆⊇ {[ z | z ∈ γ[itv] i /\ 0 <= z ]}.
Proof. split=> z Hz; by apply/itv_positive_or_zero_partE. Qed.

Lemma gamma_itv_strictly_negative_part (i : interval) :
  γ[itv] (ZInterval.itv_strictly_negative_part i) ⊆⊇ {[ z | z ∈ γ[itv] i /\ z < 0 ]}.
Proof.
  split=> z Hz.
  - have [H1 H2] := proj1 (itv_strictly_negative_partE i z) Hz.
    by unfold_set; split=> //; lia.
  - unfold_set in Hz. apply/itv_strictly_negative_partE.
    by split; [tauto | lia].
Qed.

Lemma gamma_itv_strictly_positive_part (i : interval) :
  γ[itv] (ZInterval.itv_strictly_positive_part i) ⊆⊇ {[ z | z ∈ γ[itv] i /\ 0 < z ]}.
Proof.
  split=> z Hz.
  - have [H1 H2] := proj1 (itv_strictly_positive_partE i z) Hz.
    by unfold_set; split=> //; lia.
  - unfold_set in Hz. apply/itv_strictly_positive_partE.
    by split; [tauto | lia].
Qed.

(** [interval_rem_pos_pos_best] with the operands left as intervals and
    only their low bounds named — the form the split proofs feed. *)
Lemma interval_rem_pos_pos_spec_is_alpha (a b : interval) (la lb : Z) :
  fst a = WithTop.NotTop la -> 0 <= la ->
  fst b = WithTop.NotTop lb -> 0 < lb ->
  non_bottom a -> non_bottom b ->
  (forall c, snd b = WithTop.NotTop c -> (rem_fuel_for lb c <= rem_min_fuel)%nat) \/
  interval_narrow_divb a b ->
  IsAlpha (A:=itv) (interval_rem_pos_pos_spec a b) (collecting_rem (γ[itv] a) (γ[itv] b)).
Proof.
  move: a b => [la' ha] [lb' hb] /= Ha Hla Hb Hlb Hna Hnb Hcov.
  subst la' lb'.
  apply: best_abstraction_is_is_alpha.
  rewrite -(interval_rem_pos_pos_E la ha lb hb Hla Hlb Hna Hnb).
  exact: (interval_rem_pos_pos_best la lb ha hb Hla Hlb Hna Hnb Hcov).
Qed.

(** The low bound each leaf call presents to the envelope: the negated
    non-positive half and the non-negative half both start at a finite,
    non-negative value, whatever the shape of the original bounds. *)
Lemma itv_negative_or_zero_part_opp_low (i : interval) :
  exists la, fst (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i))
             = WithTop.NotTop la /\ 0 <= la.
Proof. move: i => [l [|h]] /=; [exists 0 | exists (- Z.min h 0)]; split=> //; lia. Qed.

Lemma itv_positive_or_zero_part_low (i : interval) :
  exists la, fst (ZInterval.itv_positive_or_zero_part i) = WithTop.NotTop la /\ 0 <= la.
Proof. move: i => [[|l] h] /=; [exists 0 | exists (Z.max l 0)]; split=> //; lia. Qed.

(** ** The reference splits.

    The two sign cuts, spelled with interval-valued halves and the boolean
    [non_bottomb] guard, as [RemOps]'s splits were before they were rewritten
    to hand the leaf a [Z] low bound and the facts that go with it.  Every
    lemma below is stated against these; [rem_split_dividend_E] and
    [rem_split_divisor_E] are the two bridges. *)
Definition rem_split_dividend_spec (i2 i1 : interval) : interval :=
  let n := ZInterval.itv_negative_or_zero_part i2 in
  let p := ZInterval.itv_positive_or_zero_part i2 in
  if ZInterval.non_bottomb n then
    if ZInterval.non_bottomb p
    then ZInterval.join
           (ZIntervalOps.interval_opp (interval_rem_pos_pos_spec (ZIntervalOps.interval_opp n) i1))
           (interval_rem_pos_pos_spec p i1)
    else ZIntervalOps.interval_opp (interval_rem_pos_pos_spec (ZIntervalOps.interval_opp n) i1)
  else if ZInterval.non_bottomb p then interval_rem_pos_pos_spec p i1
  else ZInterval.bottom.

Definition rem_split_divisor_spec (i2 i1 : interval) : interval :=
  let n := ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1) in
  let p := ZInterval.itv_strictly_positive_part i1 in
  if ZInterval.non_bottomb n then
    if ZInterval.non_bottomb p
    then ZInterval.join (rem_split_dividend_spec i2 n) (rem_split_dividend_spec i2 p)
    else rem_split_dividend_spec i2 n
  else if ZInterval.non_bottomb p then rem_split_dividend_spec i2 p
  else ZInterval.bottom.

(** The four sign halves, as the [Z] low bound plus bound high bound the
    executable splits build them from.  [interval_opp] of a half is where the
    clamp's value shows: [clamp_upper_bound 0] and [clamp_upper_bound (-1)]
    never yield [Top], so the negated half's low bound is a value. *)
Lemma itv_positive_or_zero_part_E (l h : WithTop.with_top Z) :
  ZInterval.itv_positive_or_zero_part (l, h)
  = (WithTop.NotTop (ZInterval.positive_or_zero_part_low l), h).
Proof. by case: l. Qed.

Lemma itv_opp_negative_or_zero_part_E (l h : WithTop.with_top Z) :
  ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part (l, h))
  = (WithTop.NotTop (- ZInterval.negative_or_zero_part_high h), ZIntervalOps.bound_opp l).
Proof. by case: h. Qed.

Lemma itv_strictly_positive_part_E (l h : WithTop.with_top Z) :
  ZInterval.itv_strictly_positive_part (l, h)
  = (WithTop.NotTop (ZInterval.strictly_positive_part_low l), h).
Proof. by case: l. Qed.

Lemma itv_opp_strictly_negative_part_E (l h : WithTop.with_top Z) :
  ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part (l, h))
  = (WithTop.NotTop (- ZInterval.strictly_negative_part_high h), ZIntervalOps.bound_opp l).
Proof. by case: h. Qed.

(** Negating an interval does not change whether it is γ-empty. *)
Lemma non_bottomb_opp (i : interval) :
  ZInterval.non_bottomb (ZIntervalOps.interval_opp i) = ZInterval.non_bottomb i.
Proof.
  case: i => [[|a] [|b]] //=.
  by apply/idP/idP => /Z.leb_le ?; apply/Z.leb_le; lia.
Qed.

(** The two split bridges.  Same guards, same halves, same leaf — the
    executable versions carry the sign and non-emptiness facts instead of
    re-deriving them. *)
Lemma rem_split_dividend_E (l2 h2 : WithTop.with_top Z) (l1 : Z)
      (h1 : WithTop.with_top Z) (Hl1 : 0 < l1)
      (Hn1 : non_bottom (WithTop.NotTop l1, h1)) :
  rem_split_dividend l2 h2 l1 h1 Hl1 Hn1
  = rem_split_dividend_spec (l2, h2) (WithTop.NotTop l1, h1).
Proof.
  rewrite /rem_split_dividend /rem_split_dividend_spec.
  have Gn : ZInterval.non_bottomb (ZInterval.itv_negative_or_zero_part (l2, h2))
          = ZInterval.non_bottomb
              (WithTop.NotTop (- ZInterval.negative_or_zero_part_high h2),
               ZIntervalOps.bound_opp l2)
    by rewrite -(itv_opp_negative_or_zero_part_E l2 h2) non_bottomb_opp.
  rewrite Gn (itv_opp_negative_or_zero_part_E l2 h2) (itv_positive_or_zero_part_E l2 h2).
  case: (ZInterval.half_non_bottom_dec (- ZInterval.negative_or_zero_part_high h2)
                                       (ZIntervalOps.bound_opp l2)) => Hnn;
    case: (ZInterval.half_non_bottom_dec (ZInterval.positive_or_zero_part_low l2) h2)
      => Hnp;
    rewrite ?(introT (non_bottombP _) Hnn)
            ?(introT (non_bottombP _) Hnp)
            ?(introF (non_bottombP _) Hnn)
            ?(introF (non_bottombP _) Hnp)
            ?interval_rem_pos_pos_E //.
Qed.

Lemma rem_split_divisor_E (i2 i1 : interval) :
  rem_split_divisor i2 i1 = rem_split_divisor_spec i2 i1.
Proof.
  case: i2 => [l2 h2]; case: i1 => [l1 h1].
  rewrite /rem_split_divisor /rem_split_divisor_spec.
  rewrite (itv_opp_strictly_negative_part_E l1 h1) (itv_strictly_positive_part_E l1 h1).
  case: (ZInterval.half_non_bottom_dec (- ZInterval.strictly_negative_part_high h1)
                                       (ZIntervalOps.bound_opp l1)) => Hnn;
    case: (ZInterval.half_non_bottom_dec (ZInterval.strictly_positive_part_low l1) h1)
      => Hnp;
    rewrite ?(introT (non_bottombP _) Hnn)
            ?(introT (non_bottombP _) Hnp)
            ?(introF (non_bottombP _) Hnn)
            ?(introF (non_bottombP _) Hnp)
            ?rem_split_dividend_E //.
Qed.

(** A narrow input stays narrow through both splits: each half's bounds are
    no larger in magnitude than the whole's.  The divisor half has to be
    non-empty, since a γ-empty half can carry a low bound below [itv_abs_min]
    of the whole. *)
Lemma interval_narrow_divb_dividend_halves (i2 i1 : interval) (l1 : Z) :
  fst i1 = WithTop.NotTop l1 -> 0 < l1 ->
  interval_narrow_divb i2 i1 ->
  interval_narrow_divb (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i2)) i1 /\
  interval_narrow_divb (ZInterval.itv_positive_or_zero_part i2) i1.
Proof.
  case: i1 => [l h] /= -> Hl1.
  have Ha : ZIntervalOps.itv_abs_min (WithTop.NotTop l1, h) = Some l1.
  { have H0 : (0 <? l1) = true by apply/Z.ltb_lt.
    by case: h => [|h] /=; rewrite H0. }
  rewrite /interval_narrow_divb Ha.
  case: i2 => [[|l2] [|h2]] // /andP [/Z.ltb_lt H1 /Z.ltb_lt H2] /=.
  split; apply/andP; split; apply/Z.ltb_lt; lia.
Qed.

Lemma interval_narrow_divb_divisor_half (i2 i1 h : interval) :
  h = ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1) \/
  h = ZInterval.itv_strictly_positive_part i1 ->
  non_bottom h -> interval_narrow_divb i2 i1 -> interval_narrow_divb i2 h.
Proof.
  rewrite /interval_narrow_divb.
  case: i2 => [[|l2] [|h2]] //.
  case: i1 => [[|l1] [|h1]] [->|->] /=;
    repeat (case: ifP => /=; rewrite ?Z.ltb_lt ?Z.ltb_ge);
    rewrite ?Z.leb_le; move=> *; try done;
    repeat match goal with H : is_true (_ && _) |- _ => case/andP: H => /Z.ltb_lt ? /Z.ltb_lt ? end;
    try (apply/andP; split; apply/Z.ltb_lt); lia.
Qed.

(** * The dividend split is best.

    For a strictly positive divisor, [rem_split_dividend_spec] is the best
    abstraction of the image.  The non-negative half is the envelope leaf run
    directly; the non-positive one is that leaf run on the negated dividend
    and negated back, which is [Z.rem_opp_l] read through
    [collecting_rem_opp_l] on the concrete side and [is_alpha_opp_iff] on the
    abstract one. *)
Lemma rem_split_dividend_is_alpha (i2 i1 : interval) (l1 : Z) :
  fst i1 = WithTop.NotTop l1 -> 0 < l1 -> non_bottom i1 -> non_bottom i2 ->
  (forall c, snd i1 = WithTop.NotTop c -> (rem_fuel_for l1 c <= rem_min_fuel)%nat) \/
  interval_narrow_divb i2 i1 ->
  IsAlpha (A:=itv) (rem_split_dividend_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> H_l1 Hl1 Hn1 Hn2 Hcov.
  set n := ZInterval.itv_negative_or_zero_part i2.
  set p := ZInterval.itv_positive_or_zero_part i2.
  have [Hcovn Hcovp] :
    ((forall c, snd i1 = WithTop.NotTop c -> (rem_fuel_for l1 c <= rem_min_fuel)%nat) \/
     interval_narrow_divb (ZIntervalOps.interval_opp n) i1) /\
    ((forall c, snd i1 = WithTop.NotTop c -> (rem_fuel_for l1 c <= rem_min_fuel)%nat) \/
     interval_narrow_divb p i1).
  { case: Hcov => [H | /(interval_narrow_divb_dividend_halves i2 i1 l1 H_l1 Hl1) [H H']];
      split; by [left | right]. }
  rewrite /rem_split_dividend_spec -/n -/p.
  apply: (rem_guarded_join_is_alpha n p _ _ _
            (collecting_rem (γ[itv] n) (γ[itv] i1))
            (collecting_rem (γ[itv] p) (γ[itv] i1))).
  - (* the two halves cover the image *)
    have [A1 A2] := collecting_rem_split_dividend (γ[itv] i2) (γ[itv] i1).
    have [B1 B2] := collecting_rem_equiv_l _ _ (γ[itv] i1) (gamma_itv_negative_or_zero_part i2).
    have [C1 C2] := collecting_rem_equiv_l _ _ (γ[itv] i1) (gamma_itv_positive_or_zero_part i2).
    split=> z Hz.
    + case: (A1 z Hz) => Hz'; [left; exact: B2 | right; exact: C2].
    + apply A2. case: Hz => Hz'; [left; exact: B1 | right; exact: C1].
  - (* the non-positive half, through [Z.opp] on both sides *)
    move=> En.
    have Hnn : non_bottom n := elimT (non_bottombP n) En.
    have Hno : non_bottom (ZIntervalOps.interval_opp n) := interval_opp_preserves_non_bottom _ Hnn.
    have [la [Hla Hla0]] := itv_negative_or_zero_part_opp_low i2.
    have Hinner : IsAlpha (A:=itv) (interval_rem_pos_pos_spec (ZIntervalOps.interval_opp n) i1)
                    (collecting_rem (γ[itv] (ZIntervalOps.interval_opp n)) (γ[itv] i1))
      := interval_rem_pos_pos_spec_is_alpha _ _ la l1 Hla Hla0 H_l1 Hl1 Hno Hn1 Hcovn.
    apply: (is_alpha_set_equiv _ _ _ _ ((is_alpha_opp_iff _ _).1 Hinner)).
    apply: propset_opp_equiv_inv.
    transitivity (collecting_rem {[ z | -z ∈ γ[itv] n ]} (γ[itv] i1)).
    + exact: (collecting_rem_equiv_l _ _ _ (gamma_interval_opp_set n)).
    + exact: (collecting_rem_opp_l (γ[itv] n) (γ[itv] i1)).
  - (* the non-positive half is empty *)
    move=> En c [c2 [c1 [Hc2 _]]].
    have Hnn : ~ non_bottom n by move=> /(introT (non_bottombP n)); rewrite En.
    by case: (proj1 (non_bottom_empty n Hnn) c2 Hc2).
  - (* the non-negative half, directly *)
    move=> Ep.
    have Hnp : non_bottom p := elimT (non_bottombP p) Ep.
    have [la [Hla Hla0]] := itv_positive_or_zero_part_low i2.
    exact: (interval_rem_pos_pos_spec_is_alpha _ _ la l1 Hla Hla0 H_l1 Hl1 Hnp Hn1 Hcovp).
  - (* the non-negative half is empty *)
    move=> Ep c [c2 [c1 [Hc2 _]]].
    have Hnp : ~ non_bottom p by move=> /(introT (non_bottombP p)); rewrite Ep.
    by case: (proj1 (non_bottom_empty p Hnp) c2 Hc2).
  - (* the image is non-empty: [l1] is a legal divisor *)
    have [c2 Hc2] := proj1 (non_bottom_non_empty i2) Hn2.
    have Hl1mem := gamma_itv_low_mem i1 l1 H_l1 Hn1.
    exists (Z.rem c2 l1), c2, l1.
    by repeat split => //; rewrite /is_nonzero; lia.
Qed.

(** * The divisor split, and the headline.

    The divisor's sign is invisible to [Z.rem] ([Z.rem_opp_r]), so the
    negative half is handled by its negation with nothing to undo afterwards —
    the asymmetry with the dividend, whose sign comes back out. *)

(** Each half the leaf sees starts at a finite, strictly positive bound. *)
Lemma itv_strictly_negative_part_opp_low (i : interval) :
  exists a, fst (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i))
            = WithTop.NotTop a /\ 0 < a.
Proof. move: i => [l [|h]] /=; [exists 1 | exists (- Z.min h (-1))]; split=> //; lia. Qed.

Lemma itv_strictly_positive_part_low (i : interval) :
  exists a, fst (ZInterval.itv_strictly_positive_part i) = WithTop.NotTop a /\ 0 < a.
Proof. move: i => [[|l] h] /=; [exists 1 | exists (Z.max l 1)]; split=> //; lia. Qed.

(** [rem_half_fuel_ok] in the per-bound form [rem_split_dividend_is_alpha] wants. *)
Lemma rem_half_fuel_okP (i : interval) (a : Z) :
  rem_half_fuel_ok i -> fst i = WithTop.NotTop a ->
  forall b, snd i = WithTop.NotTop b -> (rem_fuel_for a b <= rem_min_fuel)%nat.
Proof. move: i => [[|x] [|y]] //= H [<-] b [<-]. by apply/Nat.leb_le. Qed.

Lemma rem_split_divisor_is_alpha (i2 i1 : interval) :
  non_bottom i2 ->
  (exists c1, c1 ∈ γ[itv] i1 /\ c1 <> 0) ->
  rem_fuel_suffices i2 i1 ->
  IsAlpha (A:=itv) (rem_split_divisor_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  move=> Hn2 [cw [Hcw Hcw0]] Hcov.
  set n := ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1).
  set p := ZInterval.itv_strictly_positive_part i1.
  have [an [Han Han0]] := itv_strictly_negative_part_opp_low i1.
  have [ap [Hap Hap0]] := itv_strictly_positive_part_low i1.
  (* the negated negative half abstracts the same image as the negative half *)
  have Hneg : collecting_rem (γ[itv] i2) (γ[itv] n) ⊆⊇
              collecting_rem (γ[itv] i2) {[ z | z ∈ γ[itv] i1 /\ z < 0 ]}.
  { transitivity (collecting_rem (γ[itv] i2)
                    {[ z | -z ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) ]});
      first exact: (collecting_rem_equiv_r _ _ _ (gamma_interval_opp_set _)).
    transitivity (collecting_rem (γ[itv] i2)
                    (γ[itv] (ZInterval.itv_strictly_negative_part i1)));
      first exact: collecting_rem_opp_r.
    exact: (collecting_rem_equiv_r _ _ _ (gamma_itv_strictly_negative_part i1)). }
  have Hpos : collecting_rem (γ[itv] i2) (γ[itv] p) ⊆⊇
              collecting_rem (γ[itv] i2) {[ z | z ∈ γ[itv] i1 /\ 0 < z ]}
    := collecting_rem_equiv_r _ _ _ (gamma_itv_strictly_positive_part i1).
  rewrite /rem_split_divisor_spec -/n -/p.
  apply: (rem_guarded_join_is_alpha n p _ _ _
            (collecting_rem (γ[itv] i2) (γ[itv] n))
            (collecting_rem (γ[itv] i2) (γ[itv] p))).
  - (* the two halves cover the image *)
    have [A1 A2] := collecting_rem_split_divisor_set (γ[itv] i2) (γ[itv] i1).
    have [B1 B2] := Hneg. have [C1 C2] := Hpos.
    split=> z Hz.
    + case: (A1 z Hz) => Hz'; [left; exact: B2 | right; exact: C2].
    + apply A2. case: Hz => Hz'; [left; exact: B1 | right; exact: C1].
  - move=> /(elimT (non_bottombP n)) Hnn.
    apply: (rem_split_dividend_is_alpha i2 n an Han Han0 Hnn Hn2).
    case/orP: Hcov => [/andP [_ Hfn] | Hna]; first by left; exact: rem_half_fuel_okP.
    by right; apply: (interval_narrow_divb_divisor_half i2 i1 n); [left | |].
  - move=> En c [c2 [c1 [_ [Hc1 _]]]].
    have Hnn : ~ non_bottom n by move=> /(introT (non_bottombP n)); rewrite En.
    by case: (proj1 (non_bottom_empty n Hnn) c1 Hc1).
  - move=> /(elimT (non_bottombP p)) Hnp.
    apply: (rem_split_dividend_is_alpha i2 p ap Hap Hap0 Hnp Hn2).
    case/orP: Hcov => [/andP [Hfp _] | Hna]; first by left; exact: rem_half_fuel_okP.
    by right; apply: (interval_narrow_divb_divisor_half i2 i1 p); [right | |].
  - move=> Ep c [c2 [c1 [_ [Hc1 _]]]].
    have Hnp : ~ non_bottom p by move=> /(introT (non_bottombP p)); rewrite Ep.
    by case: (proj1 (non_bottom_empty p Hnp) c1 Hc1).
  - (* the image is non-empty: [cw] is a legal divisor *)
    have [c2 Hc2] := proj1 (non_bottom_non_empty i2) Hn2.
    exists (Z.rem c2 cw), c2, cw.
    by repeat split => //; rewrite /is_nonzero; lia.
Qed.

(** * Soundness of the split, on every input.

    Unconditional: no fuel hypothesis, no non-bottom hypothesis, no non-zero
    divisor.  A scan that exhausts its fuel degrades the leaf to the sound
    [[0, h1-1]], and an empty half contributes nothing. *)

(** The guarded join is sound whenever each half's leaf is. *)
Lemma rem_guarded_join_sound (n p fn fp : interval) (S Sn Sp : ℘ Z) :
  S ⊆ Sn ∪ Sp ->
  (Sn ⊆ γ[itv] fn) -> (ZInterval.non_bottomb n = false -> forall c, c ∈ Sn -> False) ->
  (Sp ⊆ γ[itv] fp) -> (ZInterval.non_bottomb p = false -> forall c, c ∈ Sp -> False) ->
  S ⊆ γ[itv]
    (if ZInterval.non_bottomb n then
       if ZInterval.non_bottomb p then ZInterval.join fn fp else fn
     else if ZInterval.non_bottomb p then fp else ZInterval.bottom).
Proof.
  move=> HS Hn Hne Hp Hpe c Hc.
  have Hjn : γ[itv] fn ⊆ γ[itv] (ZInterval.join fn fp)
    by move=> z Hz; apply: (join_sound itv); left.
  have Hjp : γ[itv] fp ⊆ γ[itv] (ZInterval.join fn fp)
    by move=> z Hz; apply: (join_sound itv); right.
  case En : (ZInterval.non_bottomb n); case Ep : (ZInterval.non_bottomb p);
    case: (HS c Hc) => Hc'.
  - exact: Hjn _ (Hn _ Hc').
  - exact: Hjp _ (Hp _ Hc').
  - exact: Hn _ Hc'.
  - by case: (Hpe Ep c Hc').
  - by case: (Hne En c Hc').
  - exact: Hp _ Hc'.
  - by case: (Hne En c Hc').
  - by case: (Hpe Ep c Hc').
Qed.

(** The negated half's leaf is sound for the half's own image: negating the
    dividend in and the answer out is [Z.rem_opp_l] on both sides. *)
Lemma rem_opp_half_sound (m i1 : interval) :
  collecting_rem (γ[itv] m) (γ[itv] i1) ⊆
  γ[itv] (ZIntervalOps.interval_opp (interval_rem_pos_pos_spec (ZIntervalOps.interval_opp m) i1)).
Proof.
  move=> c [c2 [c1 [Hc2 [Hc1 [Hne Heq]]]]].
  have Hm : (- c2) ∈ γ[itv] (ZIntervalOps.interval_opp m).
  { apply: (proj2 (gamma_interval_opp_set m)). by unfold_set; rewrite Z.opp_involutive. }
  have Hin : (- c) ∈ collecting_rem (γ[itv] (ZIntervalOps.interval_opp m)) (γ[itv] i1).
  { exists (- c2), c1. split; first exact: Hm.
    split; first exact: Hc1. split; first exact: Hne.
    by rewrite (Z.rem_opp_l c2 c1 Hne) Heq. }
  apply: (proj2 (gamma_interval_opp_set
                   (interval_rem_pos_pos_spec (ZIntervalOps.interval_opp m) i1))).
  unfold_set. exact: interval_rem_pos_pos_spec_sound _ _ _ Hin.
Qed.

Lemma rem_split_dividend_sound (i2 i1 : interval) :
  Overapproximates (A:=itv) (rem_split_dividend_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  set n := ZInterval.itv_negative_or_zero_part i2.
  set p := ZInterval.itv_positive_or_zero_part i2.
  rewrite /Overapproximates /rem_split_dividend_spec -/n -/p.
  apply: (rem_guarded_join_sound n p _ _ _
            (collecting_rem (γ[itv] n) (γ[itv] i1))
            (collecting_rem (γ[itv] p) (γ[itv] i1))).
  - have [A1 _] := collecting_rem_split_dividend (γ[itv] i2) (γ[itv] i1).
    have [_ B2] := collecting_rem_equiv_l _ _ (γ[itv] i1) (gamma_itv_negative_or_zero_part i2).
    have [_ C2] := collecting_rem_equiv_l _ _ (γ[itv] i1) (gamma_itv_positive_or_zero_part i2).
    move=> z Hz. case: (A1 z Hz) => Hz'; [left; exact: B2 | right; exact: C2].
  - exact: rem_opp_half_sound.
  - move=> En c [c2 [c1 [Hc2 _]]].
    have Hnn : ~ non_bottom n by move=> /(introT (non_bottombP n)); rewrite En.
    by case: (proj1 (non_bottom_empty n Hnn) c2 Hc2).
  - exact: (interval_rem_pos_pos_spec_sound p i1).
  - move=> Ep c [c2 [c1 [Hc2 _]]].
    have Hnp : ~ non_bottom p by move=> /(introT (non_bottombP p)); rewrite Ep.
    by case: (proj1 (non_bottom_empty p Hnp) c2 Hc2).
Qed.

Lemma rem_split_divisor_sound (i2 i1 : interval) :
  Overapproximates (A:=itv) (rem_split_divisor_spec i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] i1)).
Proof.
  set n := ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1).
  set p := ZInterval.itv_strictly_positive_part i1.
  (* a negative divisor is its own negation, by [Z.rem_opp_r] *)
  have Hneg : collecting_rem (γ[itv] i2) {[ z | z ∈ γ[itv] i1 /\ z < 0 ]} ⊆
              collecting_rem (γ[itv] i2) (γ[itv] n).
  { move=> c [c2 [c1 [Hc2 [Hc1 [Hne Heq]]]]].
    unfold_set in Hc1. move: Hc1 => [Hc1 Hc1neg].
    have Hhalf : c1 ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1)
      by apply/itv_strictly_negative_partE; split=> //; lia.
    have Hnm : (- c1) ∈ γ[itv] n
      by apply: (proj2 (gamma_interval_opp_set _)); unfold_set; rewrite Z.opp_involutive.
    exists c2, (- c1). split; first exact: Hc2. split; first exact: Hnm.
    split; first by rewrite /is_nonzero; lia.
    by rewrite (Z.rem_opp_r c2 c1 ltac:(lia)). }
  have Hpos : collecting_rem (γ[itv] i2) {[ z | z ∈ γ[itv] i1 /\ 0 < z ]} ⊆
              collecting_rem (γ[itv] i2) (γ[itv] p).
  { move=> c [c2 [c1 [Hc2 [Hc1 [Hne Heq]]]]].
    unfold_set in Hc1. move: Hc1 => [Hc1 Hc1pos].
    exists c2, c1. split; first exact: Hc2.
    split; first by apply/itv_strictly_positive_partE; split=> //; lia.
    by split. }
  rewrite /Overapproximates /rem_split_divisor_spec -/n -/p.
  apply: (rem_guarded_join_sound n p _ _ _
            (collecting_rem (γ[itv] i2) (γ[itv] n))
            (collecting_rem (γ[itv] i2) (γ[itv] p))).
  - have [A1 _] := collecting_rem_split_divisor_set (γ[itv] i2) (γ[itv] i1).
    move=> z Hz. case: (A1 z Hz) => Hz'; [left; exact: Hneg | right; exact: Hpos].
  - exact: rem_split_dividend_sound.
  - move=> En c [c2 [c1 [_ [Hc1 _]]]].
    have Hnn : ~ non_bottom n by move=> /(introT (non_bottombP n)); rewrite En.
    by case: (proj1 (non_bottom_empty n Hnn) c1 Hc1).
  - exact: rem_split_dividend_sound.
  - move=> Ep c [c2 [c1 [_ [Hc1 _]]]].
    have Hnp : ~ non_bottom p by move=> /(introT (non_bottombP p)); rewrite Ep.
    by case: (proj1 (non_bottom_empty p Hnp) c1 Hc1).
Qed.

(** * The empty image, and the [bottom] sentinel.

    Where the image is empty — a γ-empty dividend, or a divisor with no
    non-zero value, [{0}] included — every guard in both splits is false and
    the answer is the [bottom] sentinel *literally*, not merely something
    γ-empty.  That distinction is what lets the outer join compose: joining two
    arbitrary γ-empty intervals need not be γ-empty ([(1,0) ⊔ (5,4) = (1,4)]),
    but joining [bottom] with itself is [bottom]. *)

Lemma rem_split_dividend_bottom (i2 i1 : interval) :
  ZInterval.non_bottomb i2 = false -> rem_split_dividend_spec i2 i1 = ZInterval.bottom.
Proof.
  move: i2 => [[|l2] [|h2]] // Hn2.
  rewrite /rem_split_dividend_spec /ZInterval.itv_negative_or_zero_part /ZInterval.itv_positive_or_zero_part /=.
  move/Z.leb_gt: Hn2 => Hn2.
  rewrite (proj2 (Z.leb_gt l2 (Z.min h2 0)) ltac:(lia))
          (proj2 (Z.leb_gt (Z.max l2 0) h2) ltac:(lia)) //.
Qed.

Lemma rem_split_divisor_bottom_dividend (i2 i1 : interval) :
  ZInterval.non_bottomb i2 = false -> rem_split_divisor_spec i2 i1 = ZInterval.bottom.
Proof.
  move=> Hn2. rewrite /rem_split_divisor_spec !(rem_split_dividend_bottom _ _ Hn2).
  by case: (ZInterval.non_bottomb _); case: (ZInterval.non_bottomb _).
Qed.

Lemma rem_split_divisor_bottom_divisor (i2 i1 : interval) :
  (forall c1, c1 ∈ γ[itv] i1 -> c1 = 0) -> rem_split_divisor_spec i2 i1 = ZInterval.bottom.
Proof.
  move=> Hz. rewrite /rem_split_divisor_spec.
  have Hp : ZInterval.non_bottomb (ZInterval.itv_strictly_positive_part i1) = false.
  { case E : (ZInterval.non_bottomb _) => //.
    have [c Hc] := proj1 (non_bottom_non_empty _) (elimT (non_bottombP _) E).
    have [Hc1 Hc0] := proj1 (itv_strictly_positive_partE i1 c) Hc.
    by move: (Hz c Hc1); lia. }
  have Hn : ZInterval.non_bottomb
              (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)) = false.
  { case E : (ZInterval.non_bottomb _) => //.
    have [c Hc] := proj1 (non_bottom_non_empty _) (elimT (non_bottombP _) E).
    have Hc' : (- c) ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1)
      by move: (proj1 (gamma_interval_opp_set _) c Hc); unfold_set.
    have [Hc1 Hc0] := proj1 (itv_strictly_negative_partE i1 (- c)) Hc'.
    by move: (Hz _ Hc1); lia. }
  by rewrite Hp Hn.
Qed.

(** * The headline.

    [interval_rem] is sound on every input, and best on every input the
    shipped fuel covers.  Nothing else is assumed: a γ-empty dividend or a
    divisor with no non-zero value gives an empty image, and there the answer
    is the [bottom] sentinel, which is the best abstraction of ∅.

    The statement is on [itv_canon_ad] rather than [itv] for that last step
    alone.  [⊑[itv]] is the *pointwise bound* order, so [bottom = (1,0)] is
    not below [(2,3)] and ∅ has no best abstraction on [itv] at all
    ([Abstraction.v]'s [not_best_abstraction]); [itv_canon_ad] is the same
    domain with the γ-empty intervals collapsed, which is exactly the
    difference.  γ is unchanged, so [interval_rem_most_precise] below reads the
    result back as an ordinary statement about intervals, and
    [interval_rem_best_itv] gives the [itv] form for callers that already know
    the image is non-empty. *)

Theorem interval_rem_sound (i2 : interval) (i1 : nb_interval) :
  Overapproximates (A:=itv) (interval_rem i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] (`i1))).
Proof. rewrite /interval_rem rem_split_divisor_E. exact: rem_split_divisor_sound. Qed.

(** A non-zero divisor exists exactly when one of the divisor's sign halves is
    non-empty — the same two guards [rem_split_divisor_spec] dispatches on. *)
Lemma rem_divisor_nonzero_witness (i1 : interval) :
  ZInterval.non_bottomb (ZInterval.itv_strictly_positive_part i1)
  || ZInterval.non_bottomb (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)) ->
  exists c1, c1 ∈ γ[itv] i1 /\ c1 <> 0.
Proof.
  move=> /orP [E | E];
    have [c Hc] := proj1 (non_bottom_non_empty _) (elimT (non_bottombP _) E).
  - have [Hc1 Hc0] := proj1 (itv_strictly_positive_partE i1 c) Hc.
    exists c. split=> //. lia.
  - have Hc' : (- c) ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1)
      by move: (proj1 (gamma_interval_opp_set _) c Hc); unfold_set.
    have [Hc1 Hc0] := proj1 (itv_strictly_negative_partE i1 (- c)) Hc'.
    exists (- c). split=> //. lia.
Qed.

Lemma rem_divisor_halves_empty (i1 : interval) :
  ZInterval.non_bottomb (ZInterval.itv_strictly_positive_part i1) = false ->
  ZInterval.non_bottomb
    (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)) = false ->
  forall c1, c1 ∈ γ[itv] i1 -> c1 = 0.
Proof.
  move=> Hp Hn c1 Hc1.
  case: (Z.lt_trichotomy c1 0) => [Hlt | [// | Hgt]]; exfalso.
  - have Hmem : (- c1) ∈ γ[itv]
      (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)).
    { apply: (proj2 (gamma_interval_opp_set _)). unfold_set. rewrite Z.opp_involutive.
      apply/itv_strictly_negative_partE. split=> //; lia. }
    have Hex : exists c, c ∈ γ[itv]
                 (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1))
      by exists (- c1).
    move: (introT (non_bottombP _) (proj2 (non_bottom_non_empty _) Hex)).
    by rewrite Hn.
  - have Hmem : c1 ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1)
      by apply/itv_strictly_positive_partE; split=> //; lia.
    have Hex : exists c, c ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1)
      by exists c1.
    move: (introT (non_bottombP _) (proj2 (non_bottom_non_empty _) Hex)).
    by rewrite Hp.
Qed.

Theorem interval_rem_best (i2 : interval) (i1 : nb_interval) :
  rem_fuel_suffices i2 (`i1) ->
  BestAbstraction (A:=itv_canon_ad) (interval_rem i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] (`i1))).
Proof.
  move=> Hcov. rewrite /interval_rem rem_split_divisor_E.
  apply: is_alpha_is_best_abstraction.
  case Hn2 : (ZInterval.non_bottomb i2); last first.
  { (* no dividend: empty image, [bottom] answer *)
    have Hnn : ~ non_bottom i2 by move=> /(introT (non_bottombP i2)); rewrite Hn2.
    apply: is_alpha_canon_of_bottom.
    - by rewrite (rem_split_divisor_bottom_dividend i2 (`i1) Hn2).
    - move=> c [c2 [c1 [Hc2 _]]].
      by case: (proj1 (non_bottom_empty i2 Hnn) c2 Hc2). }
  have Hn2' : non_bottom i2 := elimT (non_bottombP i2) Hn2.
  case Hz : (ZInterval.non_bottomb (ZInterval.itv_strictly_positive_part (`i1))
             || ZInterval.non_bottomb
                  (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part (`i1)))).
  - (* a non-zero divisor exists: the [itv] result lifts *)
    apply: is_alpha_itv_to_canon.
    exact: (rem_split_divisor_is_alpha i2 (`i1) Hn2'
              (rem_divisor_nonzero_witness (`i1) Hz) Hcov).
  - (* every divisor is [0]: empty image, [bottom] answer *)
    move: Hz => /Bool.orb_false_iff [Hp Hn].
    have Hzero := rem_divisor_halves_empty (`i1) Hp Hn.
    apply: is_alpha_canon_of_bottom.
    + by rewrite (rem_split_divisor_bottom_divisor i2 (`i1) Hzero).
    + move=> c [c2 [c1 [_ [Hc1 [Hne _]]]]].
      by move: (Hzero c1 Hc1) Hne; rewrite /is_nonzero; lia.
Qed.

(** The same fact read on plain intervals: no sound interval is strictly more
    precise than [interval_rem]'s answer.  [MostPrecise] compares through γ,
    so the empty image is no obstacle here and no hypothesis is needed. *)
Corollary interval_rem_most_precise (i2 : interval) (i1 : nb_interval) :
  rem_fuel_suffices i2 (`i1) ->
  MostPrecise (A:=itv) (interval_rem i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] (`i1))).
Proof.
  move=> Hcov.
  exact: (best_abstraction_is_most_precise (A:=itv_canon_ad) _ _
            (interval_rem_best i2 i1 Hcov)).
Qed.

(** The [itv] form, for a caller that already knows the image is non-empty. *)
Corollary interval_rem_best_itv (i2 : interval) (i1 : nb_interval) :
  non_bottom i2 ->
  (exists c1, c1 ∈ γ[itv] (`i1) /\ c1 <> 0) ->
  rem_fuel_suffices i2 (`i1) ->
  BestAbstraction (A:=itv) (interval_rem i2 i1)
    (collecting_rem (γ[itv] i2) (γ[itv] (`i1))).
Proof.
  move=> Hn2 Hwit Hcov.
  rewrite /interval_rem rem_split_divisor_E.
  apply: is_alpha_is_best_abstraction.
  exact: (rem_split_divisor_is_alpha i2 (`i1) Hn2 Hwit Hcov).
Qed.

End Interval_rem.
