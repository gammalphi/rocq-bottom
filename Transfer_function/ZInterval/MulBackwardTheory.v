(* MulBackwardTheory.v - Backward (refinement) transfer function for [Z.mul] on
   the ZInterval single-value abstraction.

   Follow calculational style : we split the backward collecting semantics into
   "incoming set ∩ solve set", then handle the solve set. [Z.mul] admits no
   inverse, but that turns out to matter much less than it looks:

     - at [c2 = 0] every [c1] satisfies [0 * c1 = 0], so no function can recover
       [c1] from [c0] and [c2]. This case is exact ([mul_solve_is_top]);
     - elsewhere the solve set is [{c1 | c1 * c2 ∈ γ i0}] for some
       [c2 ∈ γ i2] — an *interval* for each [c2], with no holes
       ([mul_block_iff]). The existential over [c0] absorbs the divisibility,
       so nothing about it has to be expressed.

   That second point is the correction. Divisibility looked inexpressible only
   because the solve step used [interval_quot], the hull of [{c0 ÷ c2}], which
   rounds *outward*; the block bounds are a genuine floor and ceiling, and
   round *inward*. [2 * c1 = 1] now reports ⊥ rather than [[0,0]]
   ([backward_interval_mul_divisibility_reported]), and every finite bound
   tightens by up to one ([backward_interval_mul_inward_low_bound]).

   What remained after that was structural, not arithmetic: the solve set is a
   *union* of blocks, and meeting its hull with [i1] lets the gaps between
   blocks back in. The repair is the quot dividend's — refine the other operand
   first — plus a *snap*, which walks each endpoint of the multiplier half past
   the infeasible multipliers before its block is taken. Both are done, and the
   transfer function is now **best** ([backward_interval_mul_right_best]).

   The snap is where the fuel comes in. Feasibility is not monotone in the
   multiplier, so an unconditionally exact backward [Z.mul] would be a
   factoring algorithm; the search therefore
   carries a budget, and bestness is available relative to a budget that covers
   the scan range. [backward_interval_mul_not_best_at_default_fuel] is a box
   beyond the shipped [mul_snap_fuel], and it is why the theorem is stated
   unconditionally on the *exhaustive* form — the same function at a fuel
   computed from [i0] — and conditionally on the shipped one.

   We also implement an optimized version (fast-pathing the case where nothing
   can be learned), by proving equivalence with the unoptimized version
   [impl_backward_interval_mul_eq].

   STATUS: mul (Z.mul) backward left/right: sound at every fuel, and **best**
   at any fuel covering the scan ranges — hence unconditionally best on
   [backward_interval_mul_{left,right}_exhaustive], which is theorem-land only
   and is not extracted. *)

Require Import Abstraction AbstractLattice.
Require Import Primitives.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Quadrivalent.
From Stdlib Require Import Lia.
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import ZTheory.
Require Import Transfer_function.ZInterval.ZIntervalOps.
Require Import Transfer_function.ZInterval.BackwardInterface.
Require Import Transfer_function.ZInterval.BackwardMulOps.
Require Import Transfer_function.ZInterval.QuotTheory.
Require Import Transfer_function.ZInterval.AddBackwardTheory.
Require Import Transfer_function.ZInterval.BackwardInterfaceTheory.
Open Scope Z_scope.
Generalizable All Variables.

(** * The solve step.

    Everything specific to multiplication lives here: the abstract
    operation over-approximating

      [{c1 | ∃ c2 ∈ γ i2, c0 ∈ γ i0, c2 * c1 = c0}].

    The set is [⋃_{c2 ∈ γ i2, c2 <> 0} B(c2)] with
    [B(c2) = {c1 | c1 * c2 ∈ γ i0}], so everything below is first about one
    block ([mul_block_iff]) and then about the hull over a sign half. *)

(** ** The arithmetic.

    [Z.div] is a floor, and the four bounds of a block are two floors and two
    ceilings, one pair per sign of the multiplier. All four are the same
    adjunction after the signs are moved around, so it is proved once. Stdlib
    has the two implications separately ([Z.div_le_lower_bound] and
    [Z.mul_div_le]) but not the [iff]. *)
Lemma zfdiv_le_iff (a b q : Z) : 0 < b -> (q <= a / b <-> b * q <= a).
Proof.
  move=> Hb; split=> H; last by apply: Z.div_le_lower_bound.
  have Hle := Z.mul_div_le a b Hb.
  have Hm : b * q <= b * (a / b) by apply: Z.mul_le_mono_nonneg_l; lia.
  lia.
Qed.

(** The same at a negative divisor, where the order flips.  [Z.div_opp_opp]
    is the whole content: [a / b] is [(-a) / (-b)], whose divisor is
    positive. *)
Lemma zfdiv_le_iff_neg (a b q : Z) : b < 0 -> (q <= a / b <-> a <= b * q).
Proof.
  move=> Hb.
  have Hbn : b <> 0 by lia.
  rewrite -(Z.div_opp_opp a b Hbn).
  have Hz := zfdiv_le_iff (- a) (- b) q ltac:(lia).
  replace (- b * q) with (- (b * q)) in Hz by ring.
  lia.
Qed.

Lemma cdiv_le_iff_pos (a c2 c1 : Z) (H : c2 <> 0) :
  0 < c2 -> (cdiv_non_zero a c2 H <= c1 <-> a <= c1 * c2).
Proof.
  move=> Hp. rewrite cdiv_non_zero_div.
  have Hz := zfdiv_le_iff (- a) c2 (- c1) Hp.
  replace (c2 * - c1) with (- (c1 * c2)) in Hz by ring.
  lia.
Qed.

Lemma fdiv_ge_iff_pos (b c2 c1 : Z) (H : c2 <> 0) :
  0 < c2 -> (c1 <= fdiv_non_zero b c2 H <-> c1 * c2 <= b).
Proof.
  move=> Hp. rewrite fdiv_non_zero_div.
  have Hz := zfdiv_le_iff b c2 c1 Hp.
  replace (c2 * c1) with (c1 * c2) in Hz by ring.
  lia.
Qed.

Lemma cdiv_le_iff_neg (b c2 c1 : Z) (H : c2 <> 0) :
  c2 < 0 -> (cdiv_non_zero b c2 H <= c1 <-> c1 * c2 <= b).
Proof.
  move=> Hn. rewrite cdiv_non_zero_div.
  have Hz := zfdiv_le_iff_neg (- b) c2 (- c1) Hn.
  replace (c2 * - c1) with (- (c1 * c2)) in Hz by ring.
  lia.
Qed.

Lemma fdiv_ge_iff_neg (a c2 c1 : Z) (H : c2 <> 0) :
  c2 < 0 -> (c1 <= fdiv_non_zero a c2 H <-> a <= c1 * c2).
Proof.
  move=> Hn. rewrite fdiv_non_zero_div.
  have Hz := zfdiv_le_iff_neg a c2 c1 Hn.
  replace (c2 * c1) with (c1 * c2) in Hz by ring.
  lia.
Qed.

(** ** One block.

    [B(c2)] is exactly the partners of [c2] — no holes, and no slack. This is
    the mul analogue of [quot_window_iff], and it is the whole reason the
    solve step can be inward-rounded: nothing about divisibility has to be
    expressed, because the *existential over [c0]* absorbs it.

    Stated one *bound* at a time, not one block at a time. The hull over a
    sign half takes its two ends from *different* endpoints of the half —
    which one depends on the sign of [c1] — so [mul_div_hull_pos_covers] below
    needs the halves separately, and [mul_block_iff] is then their pairing.

    Note how the two negative-multiplier statements cross [glbtop] and
    [lubtop]: multiplying by a negative [c2] swaps the ends. *)
Lemma cdiv_bound_glbtop_pos (l : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  0 < c2 -> (c1 ∈ γ[glbtop] (cdiv_bound l c2 H) <-> c1 * c2 ∈ γ[glbtop] l).
Proof.
  move=> Hp. case: l => [|a].
  - split=> _ /=; by unfold_set.
  - rewrite /= /ZInterval.glb_gammab; unfold_set.
    exact: cdiv_le_iff_pos.
Qed.

Lemma fdiv_bound_lubtop_pos (h : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  0 < c2 -> (c1 ∈ γ[lubtop] (fdiv_bound h c2 H) <-> c1 * c2 ∈ γ[lubtop] h).
Proof.
  move=> Hp. case: h => [|b].
  - split=> _ /=; by unfold_set.
  - rewrite /= /ZInterval.lub_gammab; unfold_set.
    exact: fdiv_ge_iff_pos.
Qed.

Lemma cdiv_bound_glbtop_neg (h : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  c2 < 0 -> (c1 ∈ γ[glbtop] (cdiv_bound h c2 H) <-> c1 * c2 ∈ γ[lubtop] h).
Proof.
  move=> Hn. case: h => [|b].
  - split=> _ /=; by unfold_set.
  - rewrite /= /ZInterval.lub_gammab; unfold_set.
    exact: cdiv_le_iff_neg.
Qed.

Lemma fdiv_bound_lubtop_neg (l : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  c2 < 0 -> (c1 ∈ γ[lubtop] (fdiv_bound l c2 H) <-> c1 * c2 ∈ γ[glbtop] l).
Proof.
  move=> Hn. case: l => [|a].
  - split=> _ /=; by unfold_set.
  - rewrite /= /ZInterval.glb_gammab; unfold_set.
    exact: fdiv_ge_iff_neg.
Qed.

(** Introduction forms. The [iff]s above are what [mul_block_iff] wants; the
    covering proofs want to *build* a bound membership, and a plain
    implication applies where a view has to guess a direction. *)
Lemma cdiv_bound_glbtopI_pos (l : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  0 < c2 -> c1 * c2 ∈ γ[glbtop] l -> c1 ∈ γ[glbtop] (cdiv_bound l c2 H).
Proof. move=> Hp Hm. by apply (cdiv_bound_glbtop_pos l c2 c1 H Hp). Qed.

Lemma fdiv_bound_lubtopI_pos (h : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  0 < c2 -> c1 * c2 ∈ γ[lubtop] h -> c1 ∈ γ[lubtop] (fdiv_bound h c2 H).
Proof. move=> Hp Hm. by apply (fdiv_bound_lubtop_pos h c2 c1 H Hp). Qed.

Lemma cdiv_bound_glbtopI_neg (h : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  c2 < 0 -> c1 * c2 ∈ γ[lubtop] h -> c1 ∈ γ[glbtop] (cdiv_bound h c2 H).
Proof. move=> Hn Hm. by apply (cdiv_bound_glbtop_neg h c2 c1 H Hn). Qed.

Lemma fdiv_bound_lubtopI_neg (l : WithTop.with_top Z) (c2 c1 : Z) (H : c2 <> 0) :
  c2 < 0 -> c1 * c2 ∈ γ[glbtop] l -> c1 ∈ γ[lubtop] (fdiv_bound l c2 H).
Proof. move=> Hn Hm. by apply (fdiv_bound_lubtop_neg l c2 c1 H Hn). Qed.

Lemma mul_block_iff (i0 : interval) (c2 : Z) (Hc2 : c2 <> 0) (c1 : Z) :
  c1 ∈ γ[itv] (mul_block i0 c2 Hc2) <-> c1 * c2 ∈ γ[itv] i0.
Proof.
  move: i0 => [l h]. rewrite /mul_block /=.
  case Hs: (0 <? c2).
  - have Hp : 0 < c2 by apply/Z.ltb_spec0; rewrite Hs.
    split=> [[Hlo Hhi]|[Hlo Hhi]]; split.
    + by apply/(cdiv_bound_glbtop_pos l c2 c1 Hc2 Hp).
    + by apply/(fdiv_bound_lubtop_pos h c2 c1 Hc2 Hp).
    + by apply/(cdiv_bound_glbtop_pos l c2 c1 Hc2 Hp).
    + by apply/(fdiv_bound_lubtop_pos h c2 c1 Hc2 Hp).
  - have Hn : c2 < 0 by move: Hs => /Z.ltb_ge Hge; lia.
    (* A negative multiplier swaps the ends, so each bound of [i0] is
       reached from the *other* bound of the block. *)
    split=> [[Hlo Hhi]|[Hlo Hhi]]; split.
    + by apply/(fdiv_bound_lubtop_neg l c2 c1 Hc2 Hn).
    + by apply/(cdiv_bound_glbtop_neg h c2 c1 Hc2 Hn).
    + by apply/(cdiv_bound_glbtop_neg h c2 c1 Hc2 Hn).
    + by apply/(fdiv_bound_lubtop_neg l c2 c1 Hc2 Hn).
Qed.

(** ** The hull over a sign half.

    Two things make the *two endpoint blocks* enough, and both are one [nia].

    Inside the clamped range it is the sign of [c1] that says which endpoint
    reproduces which bound: a non-negative [c1] pushes the product up at the
    far endpoint and down at the near one, a negative [c1] the other way
    round. So the two ends of the answer come from *different* endpoints,
    which is why the join below is not "[c1] is in one of the two blocks".

    Past the clamp the far endpoint already dominates [i0]'s finite bounds in
    absolute value — that is what [mul_clamp_mag] measures — and the block
    has stopped moving, so the same endpoint still works. *)
Lemma mul_cover_low (a m pl q c1 c2 : Z) :
  0 < pl -> pl <= c2 -> pl <= q -> (c2 <= q \/ m <= q) -> Z.abs a <= m ->
  a <= c1 * c2 -> a <= c1 * pl \/ a <= c1 * q.
Proof.
  move=> Hpl Hplc Hplq Hq Hm Ha.
  case: (Z_le_dec 0 c1) => Hc1; last by left; nia.
  right. case: Hq => Hq; first by nia.
  have [Hz|Hz] : c1 = 0 \/ 1 <= c1 by lia.
  - subst c1; nia.
  - nia.
Qed.

Lemma mul_cover_high (b m pl q c1 c2 : Z) :
  0 < pl -> pl <= c2 -> pl <= q -> (c2 <= q \/ m <= q) -> Z.abs b <= m ->
  c1 * c2 <= b -> c1 * pl <= b \/ c1 * q <= b.
Proof.
  move=> Hpl Hplc Hplq Hq Hm Hb.
  case: (Z_le_dec 0 c1) => Hc1; first by left; nia.
  right. case: Hq => Hq; first by nia.
  have H1 : c1 <= -1 by lia. nia.
Qed.

(** The mirror, for a negative multiplier. [nh] is the endpoint nearest zero
    and [lo] the far one, and the roles of the two signs of [c1] swap. *)
Lemma mul_cover_low_neg (b m nh lo c1 c2 : Z) :
  nh < 0 -> c2 <= nh -> lo <= nh -> (lo <= c2 \/ lo <= - m) -> Z.abs b <= m ->
  c1 * c2 <= b -> c1 * nh <= b \/ c1 * lo <= b.
Proof.
  move=> Hnh Hcn Hln Hlo Hm Hb.
  case: (Z_le_dec 0 c1) => Hc1; last by left; nia.
  right. case: Hlo => Hlo; first by nia.
  have [Hz|Hz] : c1 = 0 \/ 1 <= c1 by lia.
  - subst c1; nia.
  - nia.
Qed.

Lemma mul_cover_high_neg (a m nh lo c1 c2 : Z) :
  nh < 0 -> c2 <= nh -> lo <= nh -> (lo <= c2 \/ lo <= - m) -> Z.abs a <= m ->
  a <= c1 * c2 -> a <= c1 * nh \/ a <= c1 * lo.
Proof.
  move=> Hnh Hcn Hln Hlo Hm Ha.
  case: (Z_le_dec 0 c1) => Hc1; first by left; nia.
  right. case: Hlo => Hlo; first by nia.
  have H1 : c1 <= -1 by lia. nia.
Qed.

(** ** Membership in a join, and the clamp's two facts. *)

(** One *bound* from each side, not one side: see [mul_cover_low]. *)
Lemma itv_join_memI (A B : interval) (c : Z) :
  (c ∈ γ[glbtop] (fst A) \/ c ∈ γ[glbtop] (fst B)) ->
  (c ∈ γ[lubtop] (snd A) \/ c ∈ γ[lubtop] (snd B)) ->
  c ∈ γ[itv] (ZInterval.join A B).
Proof.
  move: A B => [la ha] [lb hb] /= Hl Hh; split;
    [ move: Hl; case: la => [|la]; case: lb => [|lb]
    | move: Hh; case: ha => [|ha]; case: hb => [|hb] ];
    rewrite /= /ZInterval.glb_gammab /ZInterval.lub_gammab; unfold_set; lia.
Qed.

(** The join of an interval with itself. Generic, like [itv_join_memI] above,
    and belongs beside [itv_join_eq_al_join] in [ZIntervalTheory.v]; kept local
    for now, as [itv_join_pb_lower_bound] below already is. It is what carries
    the *single-candidate* case of the emptiness proofs: when the two scans
    stop on the same magnitude the hull is one block, not two. *)
Lemma itv_join_idem (A : interval) : ZInterval.join A A = A.
Proof. move: A => [[|l] [|h]] //=; by rewrite ?Z.min_id ?Z.max_id. Qed.

(** ⊥ has no members. Also generic. *)
Lemma itv_gamma_bottom (c : Z) : c ∈ γ[itv] ZInterval.bottom -> False.
Proof.
  rewrite /ZInterval.bottom => -[H1 H2]; move: H1 H2;
    rewrite /ZInterval.glb_gammab /ZInterval.lub_gammab; unfold_set; lia.
Qed.

(** *** The block map without its non-zero proof.

    [itv_meet_is_alpha_covered] indexes its blocks by a plain
    [Z -> interval], which cannot carry a proof that the index is non-zero. So
    the bestness proofs index by this total version instead. Its value at [0]
    is never looked at: every index set below is a subset of a strict sign
    half. *)
Definition mul_block_at (i0 : interval) (k : Z) : interval :=
  match Z.eq_dec k 0 with
  | left _ => itv_top
  | right H => mul_block i0 k H
  end.

Lemma mul_block_at_iff (i0 : interval) (k c : Z) :
  k <> 0 -> (c ∈ γ[itv] (mul_block_at i0 k) <-> c * k ∈ γ[itv] i0).
Proof.
  move=> Hk. rewrite /mul_block_at.
  by case: (Z.eq_dec k 0) => [H0|H]; [exfalso; exact: (Hk H0)|exact: mul_block_iff].
Qed.

(** …and it *is* the block, which is what lets the emptiness proofs rewrite a
    scan's value inside one. Rewriting under [mul_block]'s own proof argument
    is a dependent-type error; [mul_block_at] takes only the value. *)
Lemma mul_block_eq_at (i0 : interval) (c : Z) (H : c <> 0) :
  mul_block i0 c H = mul_block_at i0 c.
Proof.
  rewrite /mul_block_at.
  by case: (Z.eq_dec c 0) => [H0|H']; [exfalso; exact: (H H0)|].
Qed.

Lemma mul_clamp_mag_low (a0 b0 : WithTop.with_top Z) (m a : Z) :
  mul_clamp_mag (a0, b0) = Some m -> a0 = WithTop.NotTop a -> Z.abs a <= m.
Proof. case: a0 => [|x]; case: b0 => [|y] //= [] <- [] <-; lia. Qed.

Lemma mul_clamp_mag_high (a0 b0 : WithTop.with_top Z) (m b : Z) :
  mul_clamp_mag (a0, b0) = Some m -> b0 = WithTop.NotTop b -> Z.abs b <= m.
Proof. case: a0 => [|x]; case: b0 => [|y] //= [] <- [] <-; lia. Qed.

(** The clamped endpoint keeps its half's sign, and is either still inside
    the half or already past [m] — which is the disjunction the covering
    lemmas take. *)
Lemma mul_pos_hi_ge (m pl : Z) h : pl <= mul_pos_hi m pl h.
Proof. case: h => [|hz] /=; lia. Qed.

Lemma mul_pos_hi_cases (m pl c2 : Z) h :
  c2 ∈ γ[lubtop] h -> c2 <= mul_pos_hi m pl h \/ m <= mul_pos_hi m pl h.
Proof.
  case: h => [|hz] /=; first by move=> _; right; lia.
  rewrite /ZInterval.lub_gammab; unfold_set=> Hc; lia.
Qed.

Lemma mul_neg_lo_le (m nh : Z) l : mul_neg_lo m nh l <= nh.
Proof. case: l => [|lz] /=; lia. Qed.

Lemma mul_neg_lo_cases (m nh c2 : Z) l :
  c2 ∈ γ[glbtop] l -> mul_neg_lo m nh l <= c2 \/ mul_neg_lo m nh l <= - m.
Proof.
  case: l => [|lz] /=; first by move=> _; right; lia.
  rewrite /ZInterval.glb_gammab; unfold_set=> Hc; lia.
Qed.

(** The non-zero proof does not reach the value — [fdiv_non_zero] and
    [cdiv_non_zero] never use it — so two proofs give *convertible* results
    and these hold by [//]. ([simpl never] blocks the [simpl] tactic, not
    conversion; same as [quot_non_zero], where the proof argument is
    likewise convertible.)

    They are still needed, because [rewrite] matches syntactically: the
    proof a caller has in hand is never the one [mul_div_hull_pos] built, so
    the [_eq] lemmas below have to take both. *)
Lemma fdiv_bound_pi (a : WithTop.with_top Z) (b : Z) (H H' : b <> 0) :
  fdiv_bound a b H = fdiv_bound a b H'.
Proof. by case: a => [|x]. Qed.

Lemma cdiv_bound_pi (a : WithTop.with_top Z) (b : Z) (H H' : b <> 0) :
  cdiv_bound a b H = cdiv_bound a b H'.
Proof. by case: a => [|x]. Qed.

(** [mul_block] at a multiplier whose sign is known. *)
Lemma mul_block_pos_eq (i0 : interval) (c2 : Z) (H H' : c2 <> 0) :
  0 < c2 -> mul_block i0 c2 H
            = (cdiv_bound (fst i0) c2 H', fdiv_bound (snd i0) c2 H').
Proof.
  move=> Hp. rewrite /mul_block.
  have -> : (0 <? c2) = true by apply/Z.ltb_spec0.
  by rewrite (cdiv_bound_pi _ _ H H') (fdiv_bound_pi _ _ H H').
Qed.

Lemma mul_block_neg_eq (i0 : interval) (c2 : Z) (H H' : c2 <> 0) :
  c2 < 0 -> mul_block i0 c2 H
            = (cdiv_bound (snd i0) c2 H', fdiv_bound (fst i0) c2 H').
Proof.
  move=> Hn. rewrite /mul_block.
  have -> : (0 <? c2) = false by apply/Z.ltb_ge; lia.
  by rewrite (cdiv_bound_pi _ _ H H') (fdiv_bound_pi _ _ H H').
Qed.

(** ** The two halves cover their blocks. *)

(** Stated on [mul_hull2], where the two endpoints are plain variables. That
    is the point: the halves build them out of [strictly_positive_part_low] and
    [mul_pos_hi], and a proof carrying those definitions around cannot unify
    its bound lemmas against the goal. *)
Lemma mul_hull2_pos_covers (a0 b0 : WithTop.with_top Z) (m x y c2 c1 : Z)
    (Hx : x <> 0) (Hy : y <> 0) :
  mul_clamp_mag (a0, b0) = Some m ->
  0 < x -> 0 < y -> x <= c2 -> x <= y -> (c2 <= y \/ m <= y) ->
  c1 * c2 ∈ γ[itv] (a0, b0) ->
  c1 ∈ γ[itv] (mul_hull2 (a0, b0) x y Hx Hy).
Proof.
  move=> Hm Hxp Hyp Hxc Hxy Hcase [Ha Hb].
  rewrite /mul_hull2 (mul_block_pos_eq _ x _ Hx Hxp)
          (mul_block_pos_eq _ y _ Hy Hyp).
  (* [cbn [fst snd]] and not [/=]: the latter also unfolds the γ notation
     into its record, and the bound lemmas below no longer match. *)
  apply: itv_join_memI; cbn [fst snd].
  - (* [i0]'s low bound, reached from [x] or from [y] — which one is
       decided by the sign of [c1]. *)
    case Hfa: a0 => [|a].
    + left. apply: (cdiv_bound_glbtopI_pos WithTop.Top x c1 Hx Hxp). by unfold_set.
    + have Hm' := mul_clamp_mag_low a0 b0 m a Hm Hfa.
      move: Ha; rewrite Hfa /= /ZInterval.glb_gammab; unfold_set=> Ha.
      case: (mul_cover_low a m x y c1 c2 Hxp Hxc Hxy Hcase Hm' Ha) => Hc;
        [left; apply: (cdiv_bound_glbtopI_pos (WithTop.NotTop a) x c1 Hx Hxp)
        |right; apply: (cdiv_bound_glbtopI_pos (WithTop.NotTop a) y c1 Hy Hyp)];
        rewrite /= /ZInterval.glb_gammab; by unfold_set.
  - case Hfb: b0 => [|b].
    + left. apply: (fdiv_bound_lubtopI_pos WithTop.Top x c1 Hx Hxp).
      by unfold_set.
    + have Hm' := mul_clamp_mag_high a0 b0 m b Hm Hfb.
      move: Hb; rewrite Hfb /= /ZInterval.lub_gammab; unfold_set=> Hb.
      case: (mul_cover_high b m x y c1 c2 Hxp Hxc Hxy Hcase Hm' Hb) => Hc;
        [left; apply: (fdiv_bound_lubtopI_pos (WithTop.NotTop b) x c1 Hx Hxp)
        |right; apply: (fdiv_bound_lubtopI_pos (WithTop.NotTop b) y c1 Hy Hyp)];
        rewrite /= /ZInterval.lub_gammab; by unfold_set.
Qed.

Lemma mul_hull2_neg_covers (a0 b0 : WithTop.with_top Z) (m x y c2 c1 : Z)
    (Hx : x <> 0) (Hy : y <> 0) :
  mul_clamp_mag (a0, b0) = Some m ->
  x < 0 -> y < 0 -> c2 <= x -> y <= x -> (y <= c2 \/ y <= - m) ->
  c1 * c2 ∈ γ[itv] (a0, b0) ->
  c1 ∈ γ[itv] (mul_hull2 (a0, b0) x y Hx Hy).
Proof.
  move=> Hm Hxn Hyn Hcx Hyx Hcase [Ha Hb].
  rewrite /mul_hull2 (mul_block_neg_eq _ x _ Hx Hxn)
          (mul_block_neg_eq _ y _ Hy Hyn).
  apply: itv_join_memI; cbn [fst snd].
  - (* a negative multiplier swaps the ends: the block's low bound is
       bounded by [i0]'s *high* one. *)
    case Hfb: b0 => [|b].
    + left. apply: (cdiv_bound_glbtopI_neg WithTop.Top x c1 Hx Hxn).
      by unfold_set.
    + have Hm' := mul_clamp_mag_high a0 b0 m b Hm Hfb.
      move: Hb; rewrite Hfb /= /ZInterval.lub_gammab; unfold_set=> Hb.
      case: (mul_cover_low_neg b m x y c1 c2 Hxn Hcx Hyx Hcase Hm' Hb) => Hc;
        [left; apply: (cdiv_bound_glbtopI_neg (WithTop.NotTop b) x c1 Hx Hxn)
        |right; apply: (cdiv_bound_glbtopI_neg (WithTop.NotTop b) y c1 Hy Hyn)];
        rewrite /= /ZInterval.lub_gammab; by unfold_set.
  - case Hfa: a0 => [|a].
    + left. apply: (fdiv_bound_lubtopI_neg WithTop.Top x c1 Hx Hxn).
      by unfold_set.
    + have Hm' := mul_clamp_mag_low a0 b0 m a Hm Hfa.
      move: Ha; rewrite Hfa /= /ZInterval.glb_gammab; unfold_set=> Ha.
      case: (mul_cover_high_neg a m x y c1 c2 Hxn Hcx Hyx Hcase Hm' Ha) => Hc;
        [left; apply: (fdiv_bound_lubtopI_neg (WithTop.NotTop a) x c1 Hx Hxn)
        |right; apply: (fdiv_bound_lubtopI_neg (WithTop.NotTop a) y c1 Hy Hyn)];
        rewrite /= /ZInterval.glb_gammab; by unfold_set.
Qed.

(** The halves, by instantiating at their own endpoints. *)
Lemma mul_div_hull_pos_covers_bounds (a0 b0 ipl iph : WithTop.with_top Z) (c2 c1 : Z) :
  0 < c2 -> c2 ∈ γ[itv] (ipl, iph) -> c1 * c2 ∈ γ[itv] (a0, b0) ->
  c1 ∈ γ[itv] (mul_div_hull_pos (a0, b0) (ipl, iph)).
Proof.
  move=> Hp [Hlo Hhi] Hc1.
  rewrite /mul_div_hull_pos.
  case Hm: (mul_clamp_mag (a0, b0)) => [m|]; last by split.
  have Hplc : strictly_positive_part_low ipl <= c2.
  { move: Hlo; case: ipl => [|x] /=;
      rewrite ?/ZInterval.glb_gammab; unfold_set; lia. }
  have Hpl := strictly_positive_part_low_pos ipl.
  have Hplq := mul_pos_hi_ge m (strictly_positive_part_low ipl) iph.
  apply: (mul_hull2_pos_covers a0 b0 m _ _ c2 c1 _ _ Hm Hpl
            (ltac:(lia) : 0 < mul_pos_hi m (strictly_positive_part_low ipl) iph)
            Hplc Hplq (mul_pos_hi_cases m (strictly_positive_part_low ipl) c2 iph Hhi) Hc1).
Qed.

Lemma mul_div_hull_neg_covers_bounds (a0 b0 iml imh : WithTop.with_top Z) (c2 c1 : Z) :
  c2 < 0 -> c2 ∈ γ[itv] (iml, imh) -> c1 * c2 ∈ γ[itv] (a0, b0) ->
  c1 ∈ γ[itv] (mul_div_hull_neg (a0, b0) (iml, imh)).
Proof.
  move=> Hn [Hlo Hhi] Hc1.
  rewrite /mul_div_hull_neg.
  case Hm: (mul_clamp_mag (a0, b0)) => [m|]; last by split.
  have Hcn : c2 <= strictly_negative_part_high imh.
  { move: Hhi; case: imh => [|y] /=;
      rewrite ?/ZInterval.lub_gammab; unfold_set; lia. }
  have Hnh := strictly_negative_part_high_neg imh.
  have Hln := mul_neg_lo_le m (strictly_negative_part_high imh) iml.
  apply: (mul_hull2_neg_covers a0 b0 m _ _ c2 c1 _ _ Hm Hnh
            (ltac:(lia) : mul_neg_lo m (strictly_negative_part_high imh) iml < 0)
            Hcn Hln (mul_neg_lo_cases m (strictly_negative_part_high imh) c2 iml Hlo) Hc1).
Qed.

(** The same on plain intervals, which is the form every caller wants; the
    pairs above exist only because γ-membership splits into its two bound
    conditions on an explicit pair. *)
Lemma mul_div_hull_pos_covers (i0 ip : interval) (c2 c1 : Z) :
  0 < c2 -> c2 ∈ γ[itv] ip -> c1 * c2 ∈ γ[itv] i0 ->
  c1 ∈ γ[itv] (mul_div_hull_pos i0 ip).
Proof. move: i0 ip => [a0 b0] [ipl iph]. exact: mul_div_hull_pos_covers_bounds. Qed.

Lemma mul_div_hull_neg_covers (i0 im : interval) (c2 c1 : Z) :
  c2 < 0 -> c2 ∈ γ[itv] im -> c1 * c2 ∈ γ[itv] i0 ->
  c1 ∈ γ[itv] (mul_div_hull_neg i0 im).
Proof. move: i0 im => [a0 b0] [iml imh]. exact: mul_div_hull_neg_covers_bounds. Qed.

(** ** The snap: skipping the γ-empty blocks.

    Everything here is about the two scans of [ZIntervalBackwardOps.v]. The
    soundness content is small and sits in two invariants: the outward scan
    never passes a feasible magnitude, and neither does the inward one. Both
    hold at *every* fuel, because the scan only ever steps over a magnitude it
    has just tested and found infeasible — which is what makes running out of
    fuel a loss of precision and never of soundness. *)

(** *** The spec forms, and the four bridges to what actually runs.

    [ZIntervalBackwardOps.v] keeps only the forms that take a *precomputed
    block*: the scan binds [mul_block i0 n] once per step and hands it to the
    feasibility test and to the jump, which is what makes a blocked step cost
    two divisions for the block plus one per finite bound of [i0]. The forms
    that take the multiplier [n] itself are the readable ones and the ones
    every argument below is stated on, and they are here, together with the
    four [_eq] lemmas that bridge the two. That bridge is the only place the
    difference is visible. *)

(** A multiplier is *feasible* when some multiple of it lands in [γ i0] **and
    that multiple lies in [P]**, the half the solve result is going to be met
    with. Equivalently, when its block meets [P].

    Testing only [non_bottomb (mul_block i0 c)] — a multiple somewhere in
    [γ i0], anywhere — is not enough for the bestness proof: the index set the
    covering lemma [itv_meet_is_alpha_covered] is applied to must have *every*
    block meeting the operand half, and a hull cannot guarantee that of its
    interior. Carrying [P] makes that hypothesis hold by construction, the way
    [quot_dividend_F_pos_exact] does for the quot dividend. It also costs no
    precision, ever: a strictly stronger test snaps each endpoint at least as
    far inward, and inward is the tighter direction.

    Only the magnitude matters *for the block*, which is why the two scans run
    on magnitudes and the negative half negates their results. No division
    identity is needed to see it: a witness for [c] negates into one for [-c],
    since [(-c1) * (-c2) = c1 * c2] — see [mul_feasibleb_witness_mag] below.

    **[P] is not magnitude-invariant, and that is the one trap here.**
    [mul_block i0 (- n) = interval_opp (mul_block i0 n)], so [B(-n)] meets [P]
    exactly when [B(n)] meets [- P]. A negative half therefore negates its
    partner once, in [mul_scan_hull_neg], and the scans stay magnitude-only.
    Skipping that negation is *unsound*, not merely imprecise: measured, it
    loses on 27% of random boxes (`status/backward_mul_h3_experiment.md`). *)
Definition mul_feasibleb (i0 P : interval) (c : Z) (Hc : c <> 0) : bool :=
  ZInterval.intersects P (mul_block i0 c Hc).

(** The scan runs the test on [B = mul_block i0 c Hc] directly, while every
    lemma is stated on [mul_feasibleb]. Definitionally the same test, so this
    bridge — used by every proof that rewrites the scan's body — is
    [reflexivity]. *)
Lemma mul_feasibleb_blk_eq (i0 P : interval) (c : Z) (Hc : c <> 0) :
  ZInterval.intersects P (mul_block i0 c Hc) = mul_feasibleb i0 P c Hc.
Proof. reflexivity. Qed.

(** Largest [c' ≥ c] with [v/c' = v/c], saturated at [lim]. *)
Definition mul_fdiv_end (v c lim : Z) (Hc : c <> 0) : Z :=
  mul_fdiv_end_q v (fdiv_non_zero v c Hc) lim.

(** Least [c' ≥ 1] with [v/c' = v/c]. *)
Definition mul_fdiv_start (v c : Z) (Hc : c <> 0) : Z :=
  mul_fdiv_start_q v (fdiv_non_zero v c Hc).

(** The block ends, at a *positive* [c] — which is the only sign the scans
    ever evaluate, since both of them run on magnitudes. An infinite bound of
    [i0] gives an infinite end of the block whatever [c] is, so it constrains
    nothing and contributes the saturation value. *)
Definition mul_blk_end (i0 : interval) (c lim : Z) (Hc : c <> 0) : Z :=
  Z.min (match fst i0 with
         | WithTop.Top => lim
         | WithTop.NotTop a => mul_fdiv_end (- a) c lim Hc
         end)
        (match snd i0 with
         | WithTop.Top => lim
         | WithTop.NotTop b => mul_fdiv_end b c lim Hc
         end).

Definition mul_blk_start (i0 : interval) (c : Z) (Hc : c <> 0) : Z :=
  Z.max (match fst i0 with
         | WithTop.Top => 1
         | WithTop.NotTop a => mul_fdiv_start (- a) c Hc
         end)
        (match snd i0 with
         | WithTop.Top => 1
         | WithTop.NotTop b => mul_fdiv_start b c Hc
         end).

(** [⌈a/c⌉] negated is [⌊(-a)/c⌋] — [cdiv_non_zero]'s body, read backwards. *)
Lemma cdiv_opp_fdiv (a c : Z) (Hc : c <> 0) :
  - cdiv_non_zero a c Hc = fdiv_non_zero (- a) c Hc.
Proof. rewrite cdiv_non_zero_div fdiv_non_zero_div; lia. Qed.

Lemma mul_blk_end_blk_eq (i0 : interval) (c lim : Z) (Hc : c <> 0) :
  0 < c -> mul_blk_end_blk i0 (mul_block i0 c Hc) lim = mul_blk_end i0 c lim Hc.
Proof.
  intros Hcp. unfold mul_blk_end_blk, mul_blk_end, mul_block, mul_fdiv_end.
  destruct (Z.ltb_spec 0 c) as [_|Hbad]; [|lia].
  destruct i0 as [a0 b0]; destruct a0 as [|a]; destruct b0 as [|b]; simpl;
    now rewrite ?cdiv_opp_fdiv.
Qed.

Lemma mul_blk_start_blk_eq (i0 : interval) (c : Z) (Hc : c <> 0) :
  0 < c -> mul_blk_start_blk i0 (mul_block i0 c Hc) = mul_blk_start i0 c Hc.
Proof.
  intros Hcp. unfold mul_blk_start_blk, mul_blk_start, mul_block, mul_fdiv_start.
  destruct (Z.ltb_spec 0 c) as [_|Hbad]; [|lia].
  destruct i0 as [a0 b0]; destruct a0 as [|a]; destruct b0 as [|b]; simpl;
    now rewrite ?cdiv_opp_fdiv.
Qed.

(** The next candidate after an *infeasible* [n], going away from zero: the
    end of [n]'s block, clipped into [[n, lim]]. The clip is what keeps the
    two range invariants of the scans true by construction. *)
Definition mul_snap_next (i0 : interval) (threshold n lim : Z) (Hn : 0 < n) : Z :=
  if andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)
  then Z.max n (Z.min (lim - 1)
                      (mul_blk_end i0 n (lim - 1) (strictly_positive_non_zero n Hn))) + 1
  else n + 1.

(** …and towards zero. *)
Definition mul_snap_prev (i0 : interval) (threshold n lim : Z) (Hn : 0 < n) : Z :=
  if andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)
  then Z.min n (Z.max (lim + 1)
                      (mul_blk_start i0 n (strictly_positive_non_zero n Hn))) - 1
  else n - 1.

Lemma mul_snap_next_blk_eq (i0 : interval) (threshold n lim : Z) (Hn : 0 < n) :
  mul_snap_next_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim
  = mul_snap_next i0 threshold n lim Hn.
Proof.
  unfold mul_snap_next_blk, mul_snap_next.
  destruct (andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)); [|reflexivity].
  now rewrite (mul_blk_end_blk_eq i0 n (lim - 1) (strictly_positive_non_zero n Hn) Hn).
Qed.

Lemma mul_snap_prev_blk_eq (i0 : interval) (threshold n lim : Z) (Hn : 0 < n) :
  mul_snap_prev_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim
  = mul_snap_prev i0 threshold n lim Hn.
Proof.
  unfold mul_snap_prev_blk, mul_snap_prev.
  destruct (andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)); [|reflexivity].
  now rewrite (mul_blk_start_blk_eq i0 n (strictly_positive_non_zero n Hn) Hn).
Qed.

(** Each step advances by at least one and stops at the other endpoint, which
    is all the scans and their invariants ever need of the jump: how *far* it
    goes is a matter of speed, and how far it may go is [mul_snap_next_skips]
    below. [ZIntervalBackwardOps.v] keeps only the two positivity facts, which
    the [Fixpoint]s need in order to typecheck. *)
Lemma mul_snap_next_blk_gt (i0 B : interval) (threshold n lim : Z) :
  n < mul_snap_next_blk i0 B threshold n lim.
Proof. unfold mul_snap_next_blk; destruct (andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)); lia. Qed.

Lemma mul_snap_next_blk_le (i0 B : interval) (threshold n lim : Z) :
  n < lim -> mul_snap_next_blk i0 B threshold n lim <= lim.
Proof.
  intros H; unfold mul_snap_next_blk.
  destruct (andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)); lia.
Qed.

Lemma mul_snap_prev_blk_lt (i0 B : interval) (threshold n lim : Z) :
  mul_snap_prev_blk i0 B threshold n lim < n.
Proof. unfold mul_snap_prev_blk; destruct (andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)); lia. Qed.

Lemma mul_snap_prev_blk_ge (i0 B : interval) (threshold n lim : Z) :
  lim < n -> lim <= mul_snap_prev_blk i0 B threshold n lim.
Proof.
  intros H; unfold mul_snap_prev_blk.
  destruct (andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)); lia.
Qed.

Lemma mul_snap_next_gt (i0 : interval) (threshold n lim : Z) (Hn : 0 < n) :
  n < mul_snap_next i0 threshold n lim Hn.
Proof. unfold mul_snap_next; destruct (andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)); lia. Qed.

Lemma mul_snap_prev_ge (i0 : interval) (threshold n lim : Z) (Hn : 0 < n) :
  lim < n -> lim <= mul_snap_prev i0 threshold n lim Hn.
Proof.
  intros H; unfold mul_snap_prev.
  destruct (andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)); lia.
Qed.

(** The feasibility test does not look at its non-zero proof: it reaches it
    only through [fdiv_non_zero] / [cdiv_non_zero], which discard it. So the
    proof a caller holds and the one a definition built are interchangeable
    here, by conversion — the same bargain [quot_bound] makes. *)
Lemma mul_feasibleb_irr (i0 P : interval) (c : Z) (H1 H2 : c <> 0) :
  mul_feasibleb i0 P c H1 = mul_feasibleb i0 P c H2.
Proof. reflexivity. Qed.

(** An infeasible magnitude and a feasible one differ. Factored out rather
    than inlined into the two scan invariants because the equation has to be
    used as a *substitution*: the non-zero proofs mention the magnitudes, so
    [rewrite]ing one into the other is a dependent-type error, while [subst]
    followed by a rewrite of the boolean equation is not. *)
Lemma mul_feasibleb_neq (i0 P : interval) (n c : Z) (Hn : n <> 0) (Hc : c <> 0) :
  mul_feasibleb i0 P n Hn = false -> mul_feasibleb i0 P c Hc -> n <> c.
Proof.
  move=> Hfn Hfc Heq. subst c.
  by rewrite (mul_feasibleb_irr i0 P n Hc Hn) Hfn in Hfc.
Qed.

(** Transporting feasibility along an equation between magnitudes, for the
    same reason: [rewrite]ing [n] into [c] would have to go under [Hn], and
    [subst] on a lemma-bound variable does not. Used where the far endpoint is
    shown to *be* the clamp magnitude. *)
Lemma mul_feasibleb_eq (i0 P : interval) (n c : Z) (Hn : n <> 0) (Hc : c <> 0) :
  n = c -> mul_feasibleb i0 P c Hc -> mul_feasibleb i0 P n Hn.
Proof. move=> Heq. subst n. by rewrite (mul_feasibleb_irr i0 P c Hn Hc). Qed.

(** A partner is a certificate of feasibility — but now it has to be a partner
    *in [P]*: it is then a member of both the block and [P], hence of their
    meet, and a meet with a member is non-bottom. *)
Lemma mul_feasibleb_witness (i0 P : interval) (c2 c1 : Z) (H : c2 <> 0) :
  c1 ∈ γ[itv] P -> c1 * c2 ∈ γ[itv] i0 -> mul_feasibleb i0 P c2 H.
Proof.
  move=> HP Hc. apply/intersectsP. exists c1; split=> //. by apply/mul_block_iff.
Qed.

(** Negating a point negates the interval it lives in. Stated here rather than
    in [OppTheory.v] because it is the membership form, which the transfer
    lemmas there do not expose. *)
Lemma mem_interval_opp (i : interval) (c : Z) :
  c ∈ γ[itv] i -> - c ∈ γ[itv] (interval_opp i).
Proof.
  move: i => [[|l] [|h]] /=; unfold_set => Hc; unfold_set; split=> //=; lia.
Qed.

(** The [iff], which the negative bestness proofs need in the other direction:
    the scans are handed [interval_opp P], so reading a partner back out of a
    feasible magnitude has to un-negate it. *)
Lemma mem_interval_oppE (i : interval) (c : Z) :
  c ∈ γ[itv] (interval_opp i) <-> - c ∈ γ[itv] i.
Proof.
  move: i => [[|l] [|h]] /=; split; unfold_set => Hc; unfold_set;
    move: Hc; unfold_set; move=> [H1 H2]; split=> //=; move: H1 H2 => /=; lia.
Qed.

(** …and a partner survives negation, which is the whole reason the scans may
    work on magnitudes: [(-c1) * (-c2) = c1 * c2], so a partner for [c2] is a
    partner for [-c2] once negated. No division identity, and in particular no
    need to relate [B(-c)] to [B(c)] endpoint by endpoint.

    **The partner half negates with it.** [P] is not magnitude-invariant the
    way emptiness was: the negated partner lives in [interval_opp P], which is
    exactly the half [mul_scan_hull_neg] hands to its scans. *)
Lemma mul_feasibleb_witness_mag (i0 P : interval) (c2 c1 : Z) (H : - c2 <> 0) :
  c1 ∈ γ[itv] P -> c1 * c2 ∈ γ[itv] i0 ->
  mul_feasibleb i0 (interval_opp P) (- c2) H.
Proof.
  move=> HP Hc. apply: (mul_feasibleb_witness i0 _ (- c2) (- c1)).
  - exact: mem_interval_opp.
  - by rewrite Z.mul_opp_opp.
Qed.

(** *** What the scans return.

    Four facts each, all by induction on the fuel with the candidate and its
    positivity proof generalised: the result moves in the intended direction,
    stays inside the pair of endpoints, stops on a feasible magnitude, and —
    the one that carries the soundness — never passes one. *)

(** *** The jump is exact, and that is the whole content of blocking.

    [mul_snap_next] / [mul_snap_prev] step past every candidate that shares
    [n]'s block, and feasibility is a function of the block alone, so a scan
    that has just found [n] infeasible may skip all of them at once. Once
    [mul_snap_next_skips] below is proved, everything that follows is stated
    and proved exactly as it was under unit steps — the scans are the only
    place the step strategy is visible.

    The arithmetic is one lemma, in the shape [mul_fdiv_end]'s comment
    predicts. Write [q] for [v/c]. The floor adjunction at [c] gives
    [c*q ≤ v < c*(q+1)]; the same adjunction at [c'] turns the goal
    [v/c' = q] into [c'*q ≤ v < c'*(q+1)]; and of those two, one is free by
    monotonicity and the other is the division the definition takes. *)

Lemma zfdiv_spec_lo (v c : Z) : 0 < c -> c * (v / c) <= v.
Proof.
  move=> Hc. exact: (proj1 (zfdiv_le_iff v c (v / c) Hc) (Z.le_refl (v / c))).
Qed.

Lemma zfdiv_spec_hi (v c : Z) : 0 < c -> v < c * (v / c + 1).
Proof.
  move=> Hc. case: (Z_lt_dec v (c * (v / c + 1))) => [H|Hge]; first exact: H.
  have := proj2 (zfdiv_le_iff v c (v / c + 1) Hc) (ltac:(lia)). lia.
Qed.

(** The division spec read backwards: bracketing [v] pins the quotient. *)
Lemma zfdiv_eq_of_bounds (v c q : Z) :
  0 < c -> c * q <= v -> v < c * (q + 1) -> v / c = q.
Proof.
  move=> Hc Hu Hd. apply: Z.le_antisymm; last exact: (proj2 (zfdiv_le_iff v c q Hc) Hu).
  case: (Z_lt_dec q (v / c)) => Hgt; last by lia.
  have Hge : q + 1 <= v / c by lia.
  move: (proj1 (zfdiv_le_iff v c (q + 1) Hc) Hge). lia.
Qed.

Lemma mul_fdiv_end_const (v c c' lim : Z) (Hc : c <> 0) :
  0 < c -> c <= c' -> c' <= mul_fdiv_end v c lim Hc -> v / c' = v / c.
Proof.
  move=> Hcp Hcc' Hle.
  have Hc'p : 0 < c' by lia.
  have Hlo := zfdiv_spec_lo v c Hcp.
  have Hhi := zfdiv_spec_hi v c Hcp.
  move: Hle; rewrite /mul_fdiv_end /mul_fdiv_end_q (fdiv_non_zero_div v c Hc).
  move: Hlo Hhi; set q := v / c => Hlo Hhi Hle.
  apply: (zfdiv_eq_of_bounds v c' q Hc'p).
  (* [q > 0]: the upper half is the division, the lower is free. *)
  - move: Hle; case Hq: (Z.ltb 0 q); last first.
    { move/Z.ltb_ge in Hq. case Hq2: (Z.ltb q (-1)) => _; nia. }
    move/Z.ltb_lt in Hq.
    rewrite (fdiv_non_zero_div v (Z.max q 1)).
    have -> : Z.max q 1 = q by lia.
    move=> Hle.
    have := proj1 (zfdiv_le_iff v q c' (ltac:(lia) : 0 < q)) Hle. lia.
  (* …and [q ≤ -2]: the mirror image. *)
  - move: Hle; case Hq: (Z.ltb 0 q).
    { move/Z.ltb_lt in Hq. move=> _. nia. }
    move/Z.ltb_ge in Hq. case Hq2: (Z.ltb q (-1)); last by move=> _; nia.
    move/Z.ltb_lt in Hq2.
    rewrite (fdiv_non_zero_div (v + 1) (Z.min (q + 1) (-1))).
    have -> : Z.min (q + 1) (-1) = q + 1 by lia.
    move=> Hle.
    have := proj1 (zfdiv_le_iff_neg (v + 1) (q + 1) c' (ltac:(lia) : q + 1 < 0)) Hle.
    lia.
Qed.

Lemma mul_fdiv_start_const (v c c' : Z) (Hc : c <> 0) :
  0 < c -> 0 < c' -> mul_fdiv_start v c Hc <= c' -> c' <= c -> v / c' = v / c.
Proof.
  move=> Hcp Hc'p Hle Hc'c.
  have Hlo := zfdiv_spec_lo v c Hcp.
  have Hhi := zfdiv_spec_hi v c Hcp.
  move: Hle; rewrite /mul_fdiv_start /mul_fdiv_start_q (fdiv_non_zero_div v c Hc).
  move: Hlo Hhi; set q := v / c => Hlo Hhi Hle.
  apply: (zfdiv_eq_of_bounds v c' q Hc'p).
  (* [q < 0]: the upper half is the division, the lower is free. *)
  - move: Hle; case Hq: (Z.leb 0 q).
    { move/Z.leb_le in Hq. move=> _. nia. }
    move/Z.leb_gt in Hq.
    rewrite (fdiv_non_zero_div (v + 1) (Z.min q (-1))).
    have -> : Z.min q (-1) = q by lia.
    move=> Hle.
    case: (Z_lt_dec v (c' * q)) => Hlt; last by lia.
    have := proj2 (zfdiv_le_iff_neg (v + 1) q c' Hq) (ltac:(lia) : v + 1 <= q * c').
    lia.
  (* …and [0 ≤ q]: the mirror image. *)
  - move: Hle; case Hq: (Z.leb 0 q); last first.
    { move/Z.leb_gt in Hq. move=> _. nia. }
    move/Z.leb_le in Hq.
    rewrite (fdiv_non_zero_div v (Z.max (q + 1) 1)).
    have -> : Z.max (q + 1) 1 = q + 1 by lia.
    move=> Hle.
    case: (Z_lt_dec v (c' * (q + 1))) => [H|Hge]; first exact: H.
    have := proj2 (zfdiv_le_iff v (q + 1) c' (ltac:(lia) : 0 < q + 1))
                  (ltac:(lia) : (q + 1) * c' <= v).
    lia.
Qed.

(** …lifted to the block. Both ends go through the same helper: the low one
    is [⌈a0/c⌉ = -⌊(-a0)/c⌋], which is [cdiv_non_zero]'s body. An infinite
    bound of [i0] is [Top] whatever [c] is and needs no hypothesis. *)
Lemma mul_blk_end_const (i0 : interval) (c c' lim : Z) (Hc : c <> 0) (Hc' : c' <> 0) :
  0 < c -> c <= c' -> c' <= mul_blk_end i0 c lim Hc ->
  mul_block i0 c' Hc' = mul_block i0 c Hc.
Proof.
  move: i0 => [a0 b0] Hcp Hcc' Hle.
  have Hc'p : 0 < c' by lia.
  rewrite (mul_block_pos_eq _ c' Hc' Hc' Hc'p) (mul_block_pos_eq _ c Hc Hc Hcp).
  move: Hle; rewrite /mul_blk_end; cbn [fst snd] => Hle.
  have Hle1 := Z.le_trans _ _ _ Hle (Z.le_min_l _ _).
  have Hle2 := Z.le_trans _ _ _ Hle (Z.le_min_r _ _).
  clear Hle. congr pair; cbn [fst snd].
  - move: Hle1; case: a0 => [|a] //= Hle1.
    by rewrite !cdiv_non_zero_div (mul_fdiv_end_const (- a) c c' lim Hc Hcp Hcc' Hle1).
  - move: Hle2; case: b0 => [|b] //= Hle2.
    by rewrite !fdiv_non_zero_div (mul_fdiv_end_const b c c' lim Hc Hcp Hcc' Hle2).
Qed.

Lemma mul_blk_start_const (i0 : interval) (c c' : Z) (Hc : c <> 0) (Hc' : c' <> 0) :
  0 < c -> 0 < c' -> mul_blk_start i0 c Hc <= c' -> c' <= c ->
  mul_block i0 c' Hc' = mul_block i0 c Hc.
Proof.
  move: i0 => [a0 b0] Hcp Hc'p Hle Hc'c.
  rewrite (mul_block_pos_eq _ c' Hc' Hc' Hc'p) (mul_block_pos_eq _ c Hc Hc Hcp).
  move: Hle; rewrite /mul_blk_start; cbn [fst snd] => Hle.
  have Hle1 := Z.le_trans _ _ _ (Z.le_max_l _ _) Hle.
  have Hle2 := Z.le_trans _ _ _ (Z.le_max_r _ _) Hle.
  clear Hle. congr pair; cbn [fst snd].
  - move: Hle1; case: a0 => [|a] //= Hle1.
    by rewrite !cdiv_non_zero_div (mul_fdiv_start_const (- a) c c' Hc Hcp Hc'p Hle1 Hc'c).
  - move: Hle2; case: b0 => [|b] //= Hle2.
    by rewrite !fdiv_non_zero_div (mul_fdiv_start_const b c c' Hc Hcp Hc'p Hle2 Hc'c).
Qed.

(** …and to the test, which is what the scans actually skip on. *)
Lemma mul_feasibleb_blk_end (i0 P : interval) (c c' lim : Z) (Hc : c <> 0) (Hc' : c' <> 0) :
  0 < c -> c <= c' -> c' <= mul_blk_end i0 c lim Hc ->
  mul_feasibleb i0 P c' Hc' = mul_feasibleb i0 P c Hc.
Proof.
  move=> Hcp Hcc' Hle. rewrite /mul_feasibleb.
  by rewrite (mul_blk_end_const i0 c c' lim Hc Hc' Hcp Hcc' Hle).
Qed.

Lemma mul_feasibleb_blk_start (i0 P : interval) (c c' : Z) (Hc : c <> 0) (Hc' : c' <> 0) :
  0 < c -> 0 < c' -> mul_blk_start i0 c Hc <= c' -> c' <= c ->
  mul_feasibleb i0 P c' Hc' = mul_feasibleb i0 P c Hc.
Proof.
  move=> Hcp Hc'p Hle Hc'c. rewrite /mul_feasibleb.
  by rewrite (mul_blk_start_const i0 c c' Hc Hc' Hcp Hc'p Hle Hc'c).
Qed.

(** The soundness of the jump, and the only new obligation the scans carry.
    Everything the two scans below need of blocking is here: the candidates
    stepped over were all infeasible, because they all had [n]'s block. *)
Lemma mul_snap_next_skips (i0 P : interval) (threshold n lim c : Z) (Hn : 0 < n) (Hc : c <> 0) :
  mul_feasibleb i0 P n (strictly_positive_non_zero n Hn) = false ->
  n <= c -> c < mul_snap_next i0 threshold n lim Hn ->
  mul_feasibleb i0 P c Hc = false.
Proof.
  move=> Hfn Hnc Hcn.
  case: (Z_lt_dec n c) => Hlt; last first.
  { (* [c = n], which the jump does not skip: it is the candidate just tested *)
    case Hf: (mul_feasibleb i0 P c Hc) => //.
    have := mul_feasibleb_neq i0 P n c (strictly_positive_non_zero n Hn) Hc Hfn Hf. lia. }
  move: Hcn; rewrite /mul_snap_next.
  case: (andb (Z.ltb n threshold) (Z.ltb (n + 1) lim)) => Hcn; last by lia.
  have Hle : c <= mul_blk_end i0 n (lim - 1) (strictly_positive_non_zero n Hn) by lia.
  by rewrite (mul_feasibleb_blk_end i0 P n c (lim - 1) (strictly_positive_non_zero n Hn) Hc Hn Hnc Hle).
Qed.

(** The dual. [0 < lim] and [lim < n] are the scan's own guards, and they are
    what makes every skipped candidate positive — the block lemmas say nothing
    about a non-positive multiplier. *)
Lemma mul_snap_prev_skips (i0 P : interval) (threshold n lim c : Z) (Hn : 0 < n) (Hc : c <> 0) :
  0 < lim -> lim < n ->
  mul_feasibleb i0 P n (strictly_positive_non_zero n Hn) = false ->
  mul_snap_prev i0 threshold n lim Hn < c -> c <= n ->
  mul_feasibleb i0 P c Hc = false.
Proof.
  move=> Hlim Hlt Hfn Hcn Hcn2.
  have Hcp : 0 < c by have := mul_snap_prev_ge i0 threshold n lim Hn Hlt; lia.
  case: (Z_lt_dec c n) => Hlt'; last first.
  { case Hf: (mul_feasibleb i0 P c Hc) => //.
    have := mul_feasibleb_neq i0 P n c (strictly_positive_non_zero n Hn) Hc Hfn Hf. lia. }
  move: Hcn; rewrite /mul_snap_prev.
  case: (andb (Z.ltb threshold n) (Z.ltb (lim + 1) n)) => Hcn; last by lia.
  have Hle : mul_blk_start i0 n (strictly_positive_non_zero n Hn) <= c by lia.
  by rewrite (mul_feasibleb_blk_start i0 P n c (strictly_positive_non_zero n Hn) Hc Hn Hcp Hle
                (ltac:(lia) : c <= n)).
Qed.


(** The same two, on the step the [Fixpoint]s actually take. The scans pass
    the block they have just tested rather than dividing for it again
    ([mul_snap_next_blk]), so every lemma below is stated on that form and
    reaches the two above through [mul_snap_next_blk_eq]. *)
Lemma mul_snap_next_blk_skips (i0 P : interval) (threshold n lim c : Z) (Hn : 0 < n) (Hc : c <> 0) :
  mul_feasibleb i0 P n (strictly_positive_non_zero n Hn) = false ->
  n <= c -> c < mul_snap_next_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim ->
  mul_feasibleb i0 P c Hc = false.
Proof.
  move=> Hfn Hnc; rewrite (mul_snap_next_blk_eq i0 threshold n lim Hn).
  exact: (mul_snap_next_skips i0 P threshold n lim c Hn Hc Hfn Hnc).
Qed.

Lemma mul_snap_prev_blk_skips (i0 P : interval) (threshold n lim c : Z) (Hn : 0 < n) (Hc : c <> 0) :
  0 < lim -> lim < n ->
  mul_feasibleb i0 P n (strictly_positive_non_zero n Hn) = false ->
  mul_snap_prev_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim < c -> c <= n ->
  mul_feasibleb i0 P c Hc = false.
Proof.
  move=> Hlim Hlt Hfn; rewrite (mul_snap_prev_blk_eq i0 threshold n lim Hn).
  exact: (mul_snap_prev_skips i0 P threshold n lim c Hn Hc Hlim Hlt Hfn).
Qed.

Lemma mul_snap_out_ge (fuel : nat) (i0 P : interval) (threshold n lim : Z) (Hn : 0 < n) :
  n <= mul_snap_out fuel i0 P threshold n lim Hn.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn; first by rewrite /=; lia.
  rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)); first by lia.
  case: (Z_lt_dec n lim) => _; last by lia.
  have := IH (mul_snap_next_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim) (mul_snap_next_blk_pos i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim Hn).
  have := mul_snap_next_blk_gt i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim. lia.
Qed.

Lemma mul_snap_out_le_max (fuel : nat) (i0 P : interval) (threshold n lim : Z) (Hn : 0 < n) :
  mul_snap_out fuel i0 P threshold n lim Hn <= Z.max n lim.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn; first by rewrite /=; lia.
  rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)); first by lia.
  case: (Z_lt_dec n lim) => Hc; last by lia.
  have := IH (mul_snap_next_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim) (mul_snap_next_blk_pos i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim Hn).
  have := mul_snap_next_blk_le i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim Hc. lia.
Qed.

(** The soundness invariant of the outward scan. Note [lim] plays no part:
    the scan stops at [n] whenever it would pass [lim], and [n <= c] is
    already the hypothesis. *)
Lemma mul_snap_out_le_feasible (fuel : nat) (i0 P : interval) (threshold n lim c : Z)
      (Hn : 0 < n) (Hc : c <> 0) :
  n <= c -> mul_feasibleb i0 P c Hc -> mul_snap_out fuel i0 P threshold n lim Hn <= c.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn Hnc Hf; first by rewrite /=; lia.
  rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case Hfn: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)); first by lia.
  case: (Z_lt_dec n lim) => _; last by lia.
  apply: IH; last exact: Hf.
  (* [c] cannot lie in the range the jump steps over: every candidate there
     has [n]'s block, and [n] has just been found infeasible. *)
  case: (Z_lt_dec c (mul_snap_next_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim)) => Hlt; last by lia.
  have Hsk := mul_snap_next_blk_skips i0 P threshold n lim c Hn Hc Hfn Hnc Hlt.
  by rewrite Hsk in Hf.
Qed.

Lemma mul_snap_out_fixed (fuel : nat) (i0 P : interval) (threshold n lim : Z)
      (Hn : 0 < n) (H : n <> 0) :
  mul_feasibleb i0 P n H -> mul_snap_out fuel i0 P threshold n lim Hn = n.
Proof.
  move=> Hf. case: fuel => [//|k].
  by rewrite /= mul_feasibleb_blk_eq (mul_feasibleb_irr _ _ _ _ H) Hf.
Qed.

Lemma mul_snap_in_le (fuel : nat) (i0 P : interval) (threshold n lim : Z)
      (Hlim : 0 < lim) (Hn : 0 < n) :
  mul_snap_in fuel i0 P threshold n lim Hlim Hn <= n.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn; first by rewrite /=; lia.
  rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)); first by lia.
  case: (Z_lt_dec lim n) => H; last by lia.
  have := IH (mul_snap_prev_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim) (mul_snap_prev_blk_pos i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim Hlim H).
  have := mul_snap_prev_blk_lt i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim. lia.
Qed.

Lemma mul_snap_in_ge_min (fuel : nat) (i0 P : interval) (threshold n lim : Z)
      (Hlim : 0 < lim) (Hn : 0 < n) :
  Z.min n lim <= mul_snap_in fuel i0 P threshold n lim Hlim Hn.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn; first by rewrite /=; lia.
  rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)); first by lia.
  case: (Z_lt_dec lim n) => H; last by lia.
  have := IH (mul_snap_prev_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim) (mul_snap_prev_blk_pos i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim Hlim H).
  have := mul_snap_prev_blk_ge i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim H. lia.
Qed.

Lemma mul_snap_in_ge_feasible (fuel : nat) (i0 P : interval) (threshold n lim c : Z)
      (Hlim : 0 < lim) (Hn : 0 < n) (Hc : c <> 0) :
  c <= n -> mul_feasibleb i0 P c Hc -> c <= mul_snap_in fuel i0 P threshold n lim Hlim Hn.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn Hcn Hf; first by rewrite /=; lia.
  rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case Hfn: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)); first by lia.
  case: (Z_lt_dec lim n) => H; last by lia.
  apply: IH; last exact: Hf.
  case: (Z_lt_dec (mul_snap_prev_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim) c) => Hlt; last by lia.
  have Hsk := mul_snap_prev_blk_skips i0 P threshold n lim c Hn Hc Hlim H Hfn Hlt Hcn.
  by rewrite Hsk in Hf.
Qed.

Lemma mul_snap_in_fixed (fuel : nat) (i0 P : interval) (threshold n lim : Z)
      (Hlim : 0 < lim) (Hn : 0 < n) (H : n <> 0) :
  mul_feasibleb i0 P n H -> mul_snap_in fuel i0 P threshold n lim Hlim Hn = n.
Proof.
  move=> Hf. case: fuel => [//|k].
  by rewrite /= mul_feasibleb_blk_eq (mul_feasibleb_irr _ _ _ _ H) Hf.
Qed.

(** *** What the scans return when the fuel suffices.

    The four invariants above are all one-sided: they say the scan does not
    *overshoot* a feasible magnitude. Bestness needs the other side — that the
    magnitude it stops on is itself feasible — and that is exactly what cannot
    hold at an arbitrary fuel, since a scan which runs out stops on a magnitude
    it has not tested. So these two carry a hypothesis bounding the range by
    the fuel, and they are the only place a fuel hypothesis is ever needed.

    The fuel is still counted in *steps*, and a step advances by at least one
    ([mul_snap_next_gt]), so blocking did not change the bound: it only makes
    the same budget reach further.

    The conclusion quantifies over the non-zero proof rather than building one:
    the caller holds its own, and [mul_feasibleb_irr] makes them
    interchangeable anyway. Building one here would force a [rewrite] of the
    scan's value underneath a dependent argument, which is the one move that
    does not typecheck. *)
Lemma mul_snap_out_complete (fuel : nat) (i0 P : interval) (threshold n lim c : Z)
      (Hn : 0 < n) (Hc : c <> 0) :
  lim - n < Z.of_nat fuel -> n <= c -> c <= lim -> mul_feasibleb i0 P c Hc ->
  forall H : mul_snap_out fuel i0 P threshold n lim Hn <> 0,
    mul_feasibleb i0 P (mul_snap_out fuel i0 P threshold n lim Hn) H.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn Hfuel Hnc Hcl Hf H.
  - (* No fuel at all: [n <= c <= lim] contradicts [lim - n < 0]. *)
    move: Hfuel; rewrite /= => Hfuel; lia.
  - move: H; rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case Hfn: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)).
    + move=> H. by rewrite (mul_feasibleb_irr i0 P _ H (strictly_positive_non_zero n Hn)).
    + case: (Z_lt_dec n lim) => Hnl.
      * (* [c] is past the whole block [n] belongs to, and one step of the
           fuel has been spent to get there. *)
        have Hge : mul_snap_next_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim <= c.
        { case: (Z_lt_dec c (mul_snap_next_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim)) => Hlt; last by lia.
          have Hsk := mul_snap_next_blk_skips i0 P threshold n lim c Hn Hc Hfn Hnc Hlt.
          by rewrite Hsk in Hf. }
        apply: IH; [|exact: Hge|lia|exact: Hf].
        move: Hfuel; rewrite Nat2Z.inj_succ.
        have := mul_snap_next_blk_gt i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim. lia.
      * (* The scan has reached [lim], so [c = n] — which is both feasible and
           infeasible. *)
        have Hne := mul_feasibleb_neq i0 P n c (strictly_positive_non_zero n Hn) Hc Hfn Hf. lia.
Qed.

Lemma mul_snap_in_complete (fuel : nat) (i0 P : interval) (threshold n lim c : Z)
      (Hlim : 0 < lim) (Hn : 0 < n) (Hc : c <> 0) :
  n - lim < Z.of_nat fuel -> lim <= c -> c <= n -> mul_feasibleb i0 P c Hc ->
  forall H : mul_snap_in fuel i0 P threshold n lim Hlim Hn <> 0,
    mul_feasibleb i0 P (mul_snap_in fuel i0 P threshold n lim Hlim Hn) H.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn Hfuel Hlc Hcn Hf H.
  - move: Hfuel; rewrite /= => Hfuel; lia.
  - move: H; rewrite /=; cbv zeta. rewrite mul_feasibleb_blk_eq. case Hfn: (mul_feasibleb i0 P n (strictly_positive_non_zero n Hn)).
    + move=> H. by rewrite (mul_feasibleb_irr i0 P _ H (strictly_positive_non_zero n Hn)).
    + case: (Z_lt_dec lim n) => Hnl.
      * have Hge : c <= mul_snap_prev_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim.
        { case: (Z_lt_dec (mul_snap_prev_blk i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim) c) => Hlt; last by lia.
          have Hsk := mul_snap_prev_blk_skips i0 P threshold n lim c Hn Hc Hlim Hnl Hfn Hlt Hcn.
          by rewrite Hsk in Hf. }
        apply: IH; [|lia|exact: Hge|exact: Hf].
        move: Hfuel; rewrite Nat2Z.inj_succ.
        have := mul_snap_prev_blk_lt i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim. lia.
      * have Hne := mul_feasibleb_neq i0 P n c (strictly_positive_non_zero n Hn) Hc Hfn Hf. lia.
Qed.

(** *** …and what they return when *nothing* is feasible.

    The dual of the two lemmas above, and the other half of what bestness
    needs: a scan that finds nothing runs to its limit, so the two scans end
    on opposite endpoints and [mul_hull2_or_bot] takes its crossing branch.
    That is how an empty quadrant comes back γ-empty rather than merely sound,
    which is what [IsAlpha] of ∅ demands — raw [itv] has no least element, so
    "⊥ is reported exactly" is a theorem about these two. *)
Lemma mul_snap_out_exhausts (fuel : nat) (i0 P : interval) (threshold n lim : Z) (Hn : 0 < n) :
  lim - n < Z.of_nat fuel -> n <= lim ->
  (forall c (Hc : c <> 0), n <= c -> c <= lim -> mul_feasibleb i0 P c Hc = false) ->
  mul_snap_out fuel i0 P threshold n lim Hn = lim.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn Hfuel Hnlim Hinf.
  - move: Hfuel; rewrite /= => Hfuel; lia.
  - rewrite /= mul_feasibleb_blk_eq (Hinf n (strictly_positive_non_zero n Hn) (Z.le_refl n) Hnlim).
    case: (Z_lt_dec n lim) => Hnl; last by lia.
    have Hgt := mul_snap_next_blk_gt i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim.
    have Hup := mul_snap_next_blk_le i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim Hnl.
    apply: IH.
    + move: Hfuel; rewrite Nat2Z.inj_succ; lia.
    + lia.
    + move=> c Hc H1 H2. apply: (Hinf c Hc); lia.
Qed.

Lemma mul_snap_in_exhausts (fuel : nat) (i0 P : interval) (threshold n lim : Z)
      (Hlim : 0 < lim) (Hn : 0 < n) :
  n - lim < Z.of_nat fuel -> lim <= n ->
  (forall c (Hc : c <> 0), lim <= c -> c <= n -> mul_feasibleb i0 P c Hc = false) ->
  mul_snap_in fuel i0 P threshold n lim Hlim Hn = lim.
Proof.
  move: n Hn. elim: fuel => [|k IH] n Hn Hfuel Hlimn Hinf.
  - move: Hfuel; rewrite /= => Hfuel; lia.
  - rewrite /= mul_feasibleb_blk_eq (Hinf n (strictly_positive_non_zero n Hn) Hlimn (Z.le_refl n)).
    case: (Z_lt_dec lim n) => Hnl; last by lia.
    have Hlt := mul_snap_prev_blk_lt i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim.
    have Hdown := mul_snap_prev_blk_ge i0 (mul_block i0 n (strictly_positive_non_zero n Hn)) threshold n lim Hnl.
    apply: IH.
    + move: Hfuel; rewrite Nat2Z.inj_succ; lia.
    + lia.
    + move=> c Hc H1 H2. apply: (Hinf c Hc); lia.
Qed.


(** *** Past the clamp, a multiplier keeps its own partner.

    This is what keeps the *far* endpoint's [m <= y] disjunct alive after it
    has been snapped inward, and so it is exactly the fact the [c2 > y] case of
    the covering proofs below turns on.

    It used to be [mul_clamp_mag_feasible]: the clamp magnitude has *some*
    multiple in [γ i0], exhibited as one of [0], [1], [-1]. That is no longer
    enough, because feasibility now asks for a multiple in [P] as well, and a
    strict sign half contains none of those three. The replacement invents no
    witness at all — it pulls the *existing* one back — and is both stronger
    and shorter.

    The arithmetic is one observation in two halves. Shrinking a multiplier
    towards zero, but no further than [m], moves the product towards zero too;
    on the side it moves away from, the old bound is inherited, and on the side
    it moves towards, it cannot pass [±m], which already dominates [γ i0]'s
    finite bounds ([mul_clamp_mag_low] / [mul_clamp_mag_high]). *)
Lemma mul_clamp_shrink_low (m y c1 c2 a : Z) :
  m <= Z.abs y -> Z.abs y <= Z.abs c2 -> 0 <= y * c2 ->
  Z.abs a <= m -> a <= c1 * c2 -> a <= c1 * y.
Proof.
  (* [nia] does not see through [Z.abs]; destructing makes every one of them
     compute, and the sign of [c1] has to be known too. *)
  move: y c2 c1 => [|py|py] [|pc|pc] [|p1|p1] /=; move: a => [|pa|pa] /=; nia.
Qed.

Lemma mul_clamp_shrink_high (m y c1 c2 b : Z) :
  m <= Z.abs y -> Z.abs y <= Z.abs c2 -> 0 <= y * c2 ->
  Z.abs b <= m -> c1 * c2 <= b -> c1 * y <= b.
Proof.
  move: y c2 c1 => [|py|py] [|pc|pc] [|p1|p1] /=; move: b => [|pb|pb] /=; nia.
Qed.

Lemma mul_clamp_mag_dominates (a0 b0 : WithTop.with_top Z) (m y c1 c2 : Z) :
  mul_clamp_mag (a0, b0) = Some m ->
  m <= Z.abs y -> Z.abs y <= Z.abs c2 -> 0 <= y * c2 ->
  c1 * c2 ∈ γ[itv] ((a0, b0) : interval) ->
  c1 * y ∈ γ[itv] ((a0, b0) : interval).
Proof.
  move=> Hm Hmy Hyc Hsign [Hlo Hhi]; split.
  - move: Hlo; case: a0 Hm => [|a] Hm //=.
    rewrite /ZInterval.glb_gammab; unfold_set => Hc.
    have Ha := mul_clamp_mag_low (WithTop.NotTop a) b0 m a Hm erefl.
    exact: (mul_clamp_shrink_low m y c1 c2 a Hmy Hyc Hsign Ha Hc).
  - move: Hhi; case: b0 Hm => [|b] Hm //=.
    rewrite /ZInterval.lub_gammab; unfold_set => Hc.
    have Hb := mul_clamp_mag_high a0 (WithTop.NotTop b) m b Hm erefl.
    exact: (mul_clamp_shrink_high m y c1 c2 b Hmy Hyc Hsign Hb Hc).
Qed.

(** The feasibility form: a multiplier at or past the clamp is feasible
    against the same [P], because the partner of any longer multiplier is
    still a partner here. *)
Lemma mul_clamp_mag_feasible_at (a0 b0 : WithTop.with_top Z) (P : interval)
      (m y c1 c2 : Z) (H : y <> 0) :
  mul_clamp_mag (a0, b0) = Some m ->
  m <= Z.abs y -> Z.abs y <= Z.abs c2 -> 0 <= y * c2 ->
  c1 ∈ γ[itv] P -> c1 * c2 ∈ γ[itv] ((a0, b0) : interval) ->
  mul_feasibleb (a0, b0) P y H.
Proof.
  move=> Hm Hmy Hyc Hsign HP Hc.
  apply: (mul_feasibleb_witness _ _ y c1 H HP).
  exact: (mul_clamp_mag_dominates a0 b0 m y c1 c2).
Qed.

(** The clamped endpoints never leave the pair, which the [c2 > y] case needs
    alongside [mul_pos_hi_ge] / [mul_neg_lo_le]. *)
Lemma mul_pos_hi_le (m pl : Z) h : mul_pos_hi m pl h <= Z.max pl m.
Proof. case: h => [|hz] /=; lia. Qed.

Lemma mul_neg_lo_ge (m nh : Z) l : Z.min nh (- m) <= mul_neg_lo m nh l.
Proof. case: l => [|lz] /=; lia. Qed.

(** *** Crossing certifies the half empty.

    [mul_hull2_or_bot] returns ⊥ when the two snapped endpoints have crossed,
    and that branch is *exact*, not merely sound. It falls straight out of the
    two one-sided invariants and needs no counting: a feasible magnitude in the
    half would be at or above the outward scan's stop and at or below the
    inward one's, so the two could not have crossed. Fuel exhaustion does not
    weaken it — the ranges the scans *did* test still cover the half. *)
Lemma mul_snap_crossed_infeasible (fuel : nat) (i0 P : interval) (threshold x y c : Z)
      (Hx : 0 < x) (Hy : 0 < y) (Hc : c <> 0) :
  x <= c -> c <= y ->
  mul_snap_in fuel i0 P threshold y x Hx Hy < mul_snap_out fuel i0 P threshold x y Hx ->
  mul_feasibleb i0 P c Hc = false.
Proof.
  move=> Hxc Hcy Hcross.
  have Hout := mul_snap_out_le_feasible fuel i0 P threshold x y c Hx Hc Hxc.
  have Hin := mul_snap_in_ge_feasible fuel i0 P threshold y x c Hx Hy Hc Hcy.
  case Hf: (mul_feasibleb i0 P c Hc) => //.
  have := mul_snap_out_le_feasible fuel i0 P threshold x y c Hx Hc Hxc Hf.
  have := mul_snap_in_ge_feasible fuel i0 P threshold y x c Hx Hy Hc Hcy Hf.
  lia.
Qed.

(** *** A fuel computed from the operands.

    [mul_snap_fuel] is a policy constant and there are boxes beyond it
    ([backward_interval_mul_not_best_at_default_fuel]), so the bestness theorem
    has to be stated at a fuel that provably covers the halves. This is that
    fuel. It stays in theorem-land: it is a [Z.to_nat] of an operand magnitude,
    which is exactly the value position [PrimitiveExtraction.v] warns
    [nat = int] must stay out of, and nothing extracted refers to it.

    One number covers every scan in the pipeline, including the one over the
    *refined* multiplier [F], because a scan's range depends only on [m] and on
    the endpoint it starts from: the clamped far endpoint never sits more than
    [m] away from the near one. *)
Definition mul_snap_fuel_for (i0 : interval) : nat :=
  match mul_clamp_mag i0 with
  | None => O
  | Some m => Z.to_nat (m + 1)
  end.

Lemma mul_clamp_mag_nonneg (i0 : interval) (m : Z) :
  mul_clamp_mag i0 = Some m -> 0 <= m.
Proof.
  move: i0 => [a0 b0]; case: a0 => [|a]; case: b0 => [|b] //=.
  - move=> [] <-; exact: Z.abs_nonneg.
  - move=> [] <-; exact: Z.abs_nonneg.
  - move=> [] <-.
    have := Z.le_max_l (Z.abs a) (Z.abs b). have := Z.abs_nonneg a. lia.
Qed.

Lemma mul_snap_fuel_for_val (i0 : interval) (m : Z) :
  mul_clamp_mag i0 = Some m -> Z.of_nat (mul_snap_fuel_for i0) = m + 1.
Proof.
  move=> Hm. have Hm0 := mul_clamp_mag_nonneg i0 m Hm.
  rewrite /mul_snap_fuel_for Hm Z2Nat.id; lia.
Qed.

Lemma mul_snap_fuel_for_pos (i0 : interval) (m pl : Z)
      (iph : WithTop.with_top Z) :
  mul_clamp_mag i0 = Some m -> 0 < pl ->
  mul_pos_hi m pl iph - pl < Z.of_nat (mul_snap_fuel_for i0).
Proof.
  move=> Hm Hpl. have Hm0 := mul_clamp_mag_nonneg i0 m Hm.
  rewrite (mul_snap_fuel_for_val i0 m Hm).
  have := mul_pos_hi_le m pl iph. lia.
Qed.

Lemma mul_snap_fuel_for_neg (i0 : interval) (m nh : Z)
      (iml : WithTop.with_top Z) :
  mul_clamp_mag i0 = Some m -> nh < 0 ->
  - mul_neg_lo m nh iml - - nh < Z.of_nat (mul_snap_fuel_for i0).
Proof.
  move=> Hm Hnh. have Hm0 := mul_clamp_mag_nonneg i0 m Hm.
  rewrite (mul_snap_fuel_for_val i0 m Hm).
  have := mul_neg_lo_ge m nh iml. lia.
Qed.


(** The emptiness test of [mul_hull2_or_bot] cannot fire when there is a
    witness, because the witness forces [x <= y] — which is the ordering
    obligation [mul_hull2_*_covers] already wants. So the wrapper costs one
    rewrite over the bare hull. *)
Lemma mul_hull2_or_bot_pos_covers (a0 b0 : WithTop.with_top Z)
      (m x y c2 c1 : Z) (Hx : 0 < x) (Hy : 0 < y) :
  mul_clamp_mag (a0, b0) = Some m ->
  x <= c2 -> x <= y -> (c2 <= y \/ m <= y) ->
  c1 * c2 ∈ γ[itv] ((a0, b0) : interval) ->
  c1 ∈ γ[itv] (mul_hull2_or_bot (a0, b0) x y Hx Hy).
Proof.
  move=> Hm Hxc Hxy Hcase Hc1. rewrite /mul_hull2_or_bot.
  have -> : (x <=? y) = true by apply/Z.leb_le.
  exact: (mul_hull2_pos_covers a0 b0 m x y c2 c1 _ _ Hm Hx Hy Hxc Hxy Hcase Hc1).
Qed.

(** The negative wrapper takes magnitudes and negates: [x] is the endpoint
    nearest zero, so [- x] is the *greater* of the two negatives. *)
Lemma mul_hull2_or_bot_neg_covers (a0 b0 : WithTop.with_top Z)
      (m x y c2 c1 : Z) (Hx : 0 < x) (Hy : 0 < y) :
  mul_clamp_mag (a0, b0) = Some m ->
  c2 <= - x -> x <= y -> (- y <= c2 \/ - y <= - m) ->
  c1 * c2 ∈ γ[itv] ((a0, b0) : interval) ->
  c1 ∈ γ[itv] (mul_hull2_or_bot_neg (a0, b0) x y Hx Hy).
Proof.
  move=> Hm Hxc Hxy Hcase Hc1. rewrite /mul_hull2_or_bot_neg.
  have -> : (x <=? y) = true by apply/Z.leb_le.
  exact: (mul_hull2_neg_covers a0 b0 m (- x) (- y) c2 c1 _ _ Hm
            (ltac:(lia) : - x < 0) (ltac:(lia) : - y < 0) Hxc
            (ltac:(lia) : - y <= - x) Hcase Hc1).
Qed.

(** *** The snapped halves cover their blocks.

    The same statement as [mul_solve_{pos,neg}_covers], for the snapped solve
    steps, and it reuses the very same [mul_hull2_*_covers] — the covering
    argument does not care *which* endpoints it is given, only that they
    bracket [c2] and satisfy the clamp disjunct. Two of the three obligations
    are immediate from the scan invariants, since the witness [c2] is feasible.

    The third, [c2 <= y' \/ m <= y'], is the only place with real content, and
    it splits:

    - if [c2 <= y] then the inward scan cannot have passed [c2], so
      [c2 <= y'] and the left disjunct holds;
    - otherwise [mul_pos_hi_cases] gives [m <= y], and the far endpoint turns
      out not to have moved at all. Either [x <= m], and then
      [mul_pos_hi_le] squeezes [y] between [m] and [Z.max x m = m] so that
      [y = m] — which is feasible ([mul_clamp_mag_feasible]), so the scan stops
      on it; or [m < x], and then [y = x] is already the scan's floor. Either
      way [y' = y >= m]. *)
Lemma mul_scan_hull_pos_covers_bounds (fuel : nat) (P : interval)
      (a0 b0 ipl iph : WithTop.with_top Z) (c2 c1 : Z) :
  0 < c2 -> c2 ∈ γ[itv] ((ipl, iph) : interval) ->
  (exists d, d ∈ γ[itv] P /\ d * c2 ∈ γ[itv] ((a0, b0) : interval)) ->
  c1 * c2 ∈ γ[itv] ((a0, b0) : interval) ->
  c1 ∈ γ[itv] (mul_scan_hull_pos fuel (a0, b0) P (ipl, iph)).
Proof.
  move=> Hp [Hlo Hhi] [d [HdP Hdc2]] Hc1.
  rewrite /mul_scan_hull_pos; cbn [fst snd].
  case Hm: (mul_clamp_mag (a0, b0)) => [m|]; last by split.
  (* Established before the endpoint proofs are named: its proof does
     [case: ipl], which no hypothesis mentioning [ipl] may block. *)
  have Hxc : strictly_positive_part_low ipl <= c2.
  { move: Hlo; case: ipl => [|z] /=;
      rewrite ?/ZInterval.glb_gammab; unfold_set; lia. }
  (* [set] and not [have]: the scans take these proofs as *arguments*, and at
     a variable fuel the [Fixpoint] cannot unfold, so a term built on an
     opaque [have] hypothesis is not convertible to the one in the goal.
     [set] folds the goal's own occurrences instead. *)
  set Hxp := (strictly_positive_part_low_pos ipl).
  set Hthr := (mul_snap_threshold (a0, b0)).
  set Hyp := (mul_pos_hi_pos m (strictly_positive_part_low ipl) iph Hxp).
  have Hxy := mul_pos_hi_ge m (strictly_positive_part_low ipl) iph.
  have Hcase := mul_pos_hi_cases m (strictly_positive_part_low ipl) c2 iph Hhi.
  (* The witness certifies feasibility *against [P]*, which is what the scans
     now test — the whole content of the strengthened test. *)
  have Hfeas := mul_feasibleb_witness (a0, b0) P c2 d (ltac:(lia) : c2 <> 0) HdP Hdc2.
  (* The near endpoint: the outward scan never passes a feasible magnitude. *)
  have Hx'c : mul_snap_out fuel (a0, b0) P Hthr (strictly_positive_part_low ipl)
                (mul_pos_hi m (strictly_positive_part_low ipl) iph) Hxp <= c2
    by apply: (mul_snap_out_le_feasible _ _ _ _ _ _ c2 _ _ Hxc Hfeas).
  have Hx'max := mul_snap_out_le_max fuel (a0, b0) P Hthr (strictly_positive_part_low ipl)
                   (mul_pos_hi m (strictly_positive_part_low ipl) iph) Hxp.
  have Hx'p := mul_snap_out_pos fuel (a0, b0) P Hthr (strictly_positive_part_low ipl)
                 (mul_pos_hi m (strictly_positive_part_low ipl) iph) Hxp.
  have Hy'le := mul_snap_in_le fuel (a0, b0) P Hthr
                  (mul_pos_hi m (strictly_positive_part_low ipl) iph) (strictly_positive_part_low ipl) Hxp Hyp.
  have Hy'min := mul_snap_in_ge_min fuel (a0, b0) P Hthr
                   (mul_pos_hi m (strictly_positive_part_low ipl) iph) (strictly_positive_part_low ipl) Hxp Hyp.
  have Hy'p := mul_snap_in_pos fuel (a0, b0) P Hthr
                 (mul_pos_hi m (strictly_positive_part_low ipl) iph) (strictly_positive_part_low ipl) Hxp Hyp.
  (* The far endpoint's disjunct, together with the ordering of the two
     snapped endpoints — one case analysis serves both, since the [c2 > y]
     branch needs "the scan did not move" for each. *)
  have Hdisj : (c2 <= mul_snap_in fuel (a0, b0) P Hthr
                        (mul_pos_hi m (strictly_positive_part_low ipl) iph) (strictly_positive_part_low ipl)
                        Hxp Hyp
                \/ m <= mul_snap_in fuel (a0, b0) P Hthr
                          (mul_pos_hi m (strictly_positive_part_low ipl) iph) (strictly_positive_part_low ipl)
                          Hxp Hyp)
               /\ mul_snap_out fuel (a0, b0) P Hthr (strictly_positive_part_low ipl)
                    (mul_pos_hi m (strictly_positive_part_low ipl) iph) Hxp
                  <= mul_snap_in fuel (a0, b0) P Hthr
                       (mul_pos_hi m (strictly_positive_part_low ipl) iph) (strictly_positive_part_low ipl)
                       Hxp Hyp.
  { case: (Z_le_dec c2 (mul_pos_hi m (strictly_positive_part_low ipl) iph)) => Hcy.
    - have Hc2y : c2 <= mul_snap_in fuel (a0, b0) P Hthr
                          (mul_pos_hi m (strictly_positive_part_low ipl) iph)
                          (strictly_positive_part_low ipl) Hxp Hyp
        by apply: (mul_snap_in_ge_feasible _ _ _ _ _ _ c2 _ _ _ Hcy Hfeas).
      split; [by left|lia].
    - (* [c2] is past the clamped endpoint, so [m <= y] — and then the far
         endpoint did not move, because [c2]'s own partner is still a partner
         at [y] ([mul_clamp_mag_feasible_at]). Under the old, [P]-free test
         this went through "[y = m], and [m] is feasible", and so needed a
         second case analysis to pin [y] down to [m]. *)
      have Hmy : m <= mul_pos_hi m (strictly_positive_part_low ipl) iph by case: Hcase; lia.
      have Hle := mul_pos_hi_le m (strictly_positive_part_low ipl) iph.
      have Hay : Z.abs (mul_pos_hi m (strictly_positive_part_low ipl) iph)
                 = mul_pos_hi m (strictly_positive_part_low ipl) iph
        by apply: Z.abs_eq; lia.
      have Hac : Z.abs c2 = c2 by apply: Z.abs_eq; lia.
      have Hh1 : m <= Z.abs (mul_pos_hi m (strictly_positive_part_low ipl) iph) by rewrite Hay.
      have Hh2 : Z.abs (mul_pos_hi m (strictly_positive_part_low ipl) iph) <= Z.abs c2
        by rewrite Hay Hac; lia.
      have Hh3 : 0 <= mul_pos_hi m (strictly_positive_part_low ipl) iph * c2 by nia.
      have Hyf := mul_clamp_mag_feasible_at a0 b0 P m
                    (mul_pos_hi m (strictly_positive_part_low ipl) iph) d c2
                    (strictly_positive_non_zero _ Hyp) Hm Hh1 Hh2 Hh3 HdP Hdc2.
      have Hfix : mul_snap_in fuel (a0, b0) P Hthr
                    (mul_pos_hi m (strictly_positive_part_low ipl) iph) (strictly_positive_part_low ipl)
                    Hxp Hyp = mul_pos_hi m (strictly_positive_part_low ipl) iph
        by exact: (mul_snap_in_fixed fuel (a0, b0) P _ _ _ Hxp Hyp _ Hyf).
      rewrite Hfix. split; [by right|lia]. }
  move: Hdisj => [Hd Hord].
  exact: (mul_hull2_or_bot_pos_covers a0 b0 m _ _ c2 c1 _ _ Hm Hx'c Hord Hd Hc1).
Qed.

Lemma mul_scan_hull_pos_covers (fuel : nat) (i0 P ip : interval) (c2 c1 : Z) :
  0 < c2 -> c2 ∈ γ[itv] ip -> c1 ∈ γ[itv] P -> c1 * c2 ∈ γ[itv] i0 ->
  c1 ∈ γ[itv] (mul_scan_hull_pos fuel i0 P ip).
Proof.
  move: i0 ip => [a0 b0] [ipl iph] H1 H2 H3 H4.
  apply: (mul_scan_hull_pos_covers_bounds fuel P a0 b0 ipl iph c2 c1 H1 H2 _ H4).
  by exists c1.
Qed.

(** The negative half, mirrored. The scans run on magnitudes, so every
    comparison arrives negated; [mul_feasibleb_witness_mag] is what supplies
    the feasibility of [- c2] without any statement about [B(-c)] versus
    [B(c)]. The [c2 < y] branch is [mul_neg_lo_ge] against [mul_neg_lo_le],
    exactly as [mul_pos_hi_le] against [mul_pos_hi_ge] above. *)
Lemma mul_scan_hull_neg_covers_bounds (fuel : nat) (P : interval)
      (a0 b0 iml imh : WithTop.with_top Z) (c2 c1 : Z) :
  c2 < 0 -> c2 ∈ γ[itv] ((iml, imh) : interval) ->
  (exists d, d ∈ γ[itv] P /\ d * c2 ∈ γ[itv] ((a0, b0) : interval)) ->
  c1 * c2 ∈ γ[itv] ((a0, b0) : interval) ->
  c1 ∈ γ[itv] (mul_scan_hull_neg fuel (a0, b0) P (iml, imh)).
Proof.
  move=> Hn [Hlo Hhi] [d [HdP Hdc2]] Hc1.
  rewrite /mul_scan_hull_neg; cbn [fst snd].
  case Hm: (mul_clamp_mag (a0, b0)) => [m|]; last by split.
  have Hcn : c2 <= strictly_negative_part_high imh.
  { move: Hhi; case: imh => [|z] /=;
      rewrite ?/ZInterval.lub_gammab; unfold_set; lia. }
  set HnX := (strictly_negative_part_high_mag_pos imh).
  set Hthr := (mul_snap_threshold (a0, b0)).
  set HnY := (mul_neg_lo_mag_pos m imh iml).
  have Hyx := mul_neg_lo_le m (strictly_negative_part_high imh) iml.
  have Hcase := mul_neg_lo_cases m (strictly_negative_part_high imh) c2 iml Hlo.
  (* [- c2] is a feasible magnitude, by the negated partner — and the partner
     half negates with it, which is exactly the [interval_opp P] the scans of
     this half are handed. *)
  have Hfeas := mul_feasibleb_witness_mag (a0, b0) P c2 d
                  (ltac:(lia) : - c2 <> 0) HdP Hdc2.
  (* Named, not [ltac:(lia)]: the scan's [n] is still a metavariable when the
     argument is elaborated, so [lia] has nothing to work on. *)
  have HnXc : - strictly_negative_part_high imh <= - c2 by lia.
  have Hx'c : mul_snap_out fuel (a0, b0) (interval_opp P) Hthr (- strictly_negative_part_high imh)
                (- mul_neg_lo m (strictly_negative_part_high imh) iml) HnX <= - c2
    by apply: (mul_snap_out_le_feasible _ _ _ _ _ _ (- c2) _ _ HnXc Hfeas).
  have Hx'max := mul_snap_out_le_max fuel (a0, b0) (interval_opp P) Hthr
                   (- strictly_negative_part_high imh)
                   (- mul_neg_lo m (strictly_negative_part_high imh) iml) HnX.
  have Hx'p := mul_snap_out_pos fuel (a0, b0) (interval_opp P) Hthr
                 (- strictly_negative_part_high imh)
                 (- mul_neg_lo m (strictly_negative_part_high imh) iml) HnX.
  have Hy'le := mul_snap_in_le fuel (a0, b0) (interval_opp P) Hthr
                  (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                  (- strictly_negative_part_high imh) HnX HnY.
  have Hy'min := mul_snap_in_ge_min fuel (a0, b0) (interval_opp P) Hthr
                   (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                   (- strictly_negative_part_high imh) HnX HnY.
  have Hy'p := mul_snap_in_pos fuel (a0, b0) (interval_opp P) Hthr
                 (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                 (- strictly_negative_part_high imh) HnX HnY.
  have Hdisj : (- mul_snap_in fuel (a0, b0) (interval_opp P) Hthr
                    (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                    (- strictly_negative_part_high imh) HnX HnY <= c2
                \/ - mul_snap_in fuel (a0, b0) (interval_opp P) Hthr
                       (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                       (- strictly_negative_part_high imh) HnX HnY <= - m)
               /\ - mul_snap_in fuel (a0, b0) (interval_opp P) Hthr
                      (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                      (- strictly_negative_part_high imh) HnX HnY
                  <= - mul_snap_out fuel (a0, b0) (interval_opp P) Hthr
                         (- strictly_negative_part_high imh)
                         (- mul_neg_lo m (strictly_negative_part_high imh) iml) HnX.
  { case: (Z_le_dec (mul_neg_lo m (strictly_negative_part_high imh) iml) c2) => Hcy.
    - have HnYc : - c2 <= - mul_neg_lo m (strictly_negative_part_high imh) iml by lia.
      have Hc2y : - c2 <= mul_snap_in fuel (a0, b0) (interval_opp P) Hthr
                            (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                            (- strictly_negative_part_high imh) HnX HnY
        by apply: (mul_snap_in_ge_feasible _ _ _ _ _ _ (- c2) _ _ _ HnYc Hfeas).
      split; [by left; lia|lia].
    - (* Mirror of the positive [c2 > y] branch: the multiplier is past the
         clamp, so its own partner is still a partner at the clamped endpoint
         and the inward scan does not move. *)
      have Hmy : mul_neg_lo m (strictly_negative_part_high imh) iml <= - m by case: Hcase; lia.
      have Hge := mul_neg_lo_ge m (strictly_negative_part_high imh) iml.
      have Hlo0 : mul_neg_lo m (strictly_negative_part_high imh) iml < 0 by lia.
      have Hay : Z.abs (mul_neg_lo m (strictly_negative_part_high imh) iml)
                 = - mul_neg_lo m (strictly_negative_part_high imh) iml
        by apply: Z.abs_neq; lia.
      have Hac : Z.abs c2 = - c2 by apply: Z.abs_neq; lia.
      have Hh1 : m <= Z.abs (mul_neg_lo m (strictly_negative_part_high imh) iml)
        by rewrite Hay; lia.
      have Hh2 : Z.abs (mul_neg_lo m (strictly_negative_part_high imh) iml) <= Z.abs c2
        by rewrite Hay Hac; lia.
      have Hh3 : 0 <= mul_neg_lo m (strictly_negative_part_high imh) iml * c2 by nia.
      have Hdom := mul_clamp_mag_dominates a0 b0 m
                     (mul_neg_lo m (strictly_negative_part_high imh) iml) d c2
                     Hm Hh1 Hh2 Hh3 Hdc2.
      have Hyf := mul_feasibleb_witness_mag (a0, b0) P
                    (mul_neg_lo m (strictly_negative_part_high imh) iml) d
                    (strictly_positive_non_zero _ HnY) HdP Hdom.
      have Hfix : mul_snap_in fuel (a0, b0) (interval_opp P) Hthr
                    (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                    (- strictly_negative_part_high imh) HnX HnY
                  = - mul_neg_lo m (strictly_negative_part_high imh) iml
        by exact: (mul_snap_in_fixed fuel (a0, b0) (interval_opp P)
                     _ _ _ HnX HnY _ Hyf).
      rewrite Hfix. split; [by right; lia|lia]. }
  move: Hdisj => [Hd Hord].
  have Hxc2 : c2 <= - mul_snap_out fuel (a0, b0) (interval_opp P) Hthr
                        (- strictly_negative_part_high imh)
                        (- mul_neg_lo m (strictly_negative_part_high imh) iml) HnX by lia.
  have Hxy2 : mul_snap_out fuel (a0, b0) (interval_opp P) Hthr (- strictly_negative_part_high imh)
                 (- mul_neg_lo m (strictly_negative_part_high imh) iml) HnX
              <= mul_snap_in fuel (a0, b0) (interval_opp P) Hthr
                   (- mul_neg_lo m (strictly_negative_part_high imh) iml)
                   (- strictly_negative_part_high imh) HnX HnY by lia.
  exact: (mul_hull2_or_bot_neg_covers a0 b0 m _ _ c2 c1 _ _ Hm Hxc2 Hxy2 Hd Hc1).
Qed.

Lemma mul_scan_hull_neg_covers (fuel : nat) (i0 P im : interval) (c2 c1 : Z) :
  c2 < 0 -> c2 ∈ γ[itv] im -> c1 ∈ γ[itv] P -> c1 * c2 ∈ γ[itv] i0 ->
  c1 ∈ γ[itv] (mul_scan_hull_neg fuel i0 P im).
Proof.
  move: i0 im => [a0 b0] [iml imh] H1 H2 H3 H4.
  apply: (mul_scan_hull_neg_covers_bounds fuel P a0 b0 iml imh c2 c1 H1 H2 _ H4).
  by exists c1.
Qed.

(** A member of either side is a member of the guarded join: a side that has
    a member is non-bottom, so the guard cannot have dropped it. *)
Lemma itv_join_pb_memI (A B : interval) (c : Z) :
  c ∈ γ[itv] A \/ c ∈ γ[itv] B -> c ∈ γ[itv] (ZInterval.join_possibly_bottom A B).
Proof.
  move=> H.
  have Hnb : forall X : interval, c ∈ γ[itv] X -> ZInterval.non_bottomb X.
  { move=> X HX; apply/non_bottombP; apply/non_bottom_non_empty; by exists c. }
  rewrite /ZInterval.join_possibly_bottom.
  case HA: (ZInterval.non_bottomb A); case HB: (ZInterval.non_bottomb B).
  - apply: itv_join_memI; move: A B HA HB H => [la ha] [lb hb] _ _;
      by case=> [[H1 H2]|[H1 H2]]; [left|right].
  - by case: H => // /Hnb; rewrite HB.
  - by case: H => // /Hnb; rewrite HA.
  - by case: H => // /Hnb; rewrite ?HA ?HB.
Qed.


(** * Backward [Z.mul]. *)

(** The soundness and precision lemmas below are stated on the [_unopt] versions
    — the direct solve-then-meet transcription — because that is the shape the
    generic calculus of [Abstraction.v] discharges. The optimized versions
    ([backward_interval_mul_right] / [_left]) are proved equal to them by
    [backward_interval_mul_{right,left}_eq] just below, so they inherit
    soundness ([backward_interval_mul_{right,left}_sound] below restate it for
    the optimized names) and the precision examples are unaffected since they
    compute the same result. *)

(** A value of definite sign lands in the half of that sign. Standalone
    rather than inline: the four uses below would otherwise each have to
    generalise [i2] / [i1] past their [non_bottom] proofs. *)
Lemma mem_strictly_positive_part (i : interval) (c : Z) :
  c ∈ γ[itv] i -> 0 < c -> c ∈ γ[itv] (ZInterval.itv_strictly_positive_part i).
Proof.
  move: i => [l h] [Hl Hh] Hs; split=> //=.
  move: Hl; case: l => [|z] //=; rewrite /ZInterval.glb_gammab; unfold_set; lia.
Qed.

Lemma mem_strictly_negative_part (i : interval) (c : Z) :
  c ∈ γ[itv] i -> c < 0 -> c ∈ γ[itv] (ZInterval.itv_strictly_negative_part i).
Proof.
  move: i => [l h] [Hl Hh] Hs; split=> //=.
  move: Hh; case: h => [|z] //=; rewrite /ZInterval.lub_gammab; unfold_set; lia.
Qed.

(** One quadrant is sound as soon as the two solve steps cover their
    witnesses. Note what [sF] is asked for: coverage from *any* half
    containing [c2], not from [H2] — the refined [F] is what it is actually
    applied to, and all the caller knows about [F] is that [c2] survived
    into it. [sH] is now asked for the same thing, and for the same reason:
    it is applied to the presized [H1'], and all the caller knows about
    [H1'] is that [c1] survived the clip into it. *)
Lemma mul_refine_quadrant_sound
    (U : interval)
    (sH sF : interval -> interval -> interval -> interval)
    (H2 H1 i0 : interval) (c2 c1 : Z) :
  c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] H1 ->
  c1 ∈ γ[itv] (U) ->
  (forall G, c1 ∈ γ[itv] G -> c2 ∈ γ[itv] (sH i0 H2 G)) ->
  (forall F, c2 ∈ γ[itv] F -> c1 ∈ γ[itv] (sF i0 H1 F)) ->
  c1 ∈ γ[itv] (mul_refine_quadrant U sH sF H2 H1 i0).
Proof.
  move=> HH2 HH1 HuF HsH HsF.
  rewrite /mul_refine_quadrant.
  have Hguard : andb (ZInterval.non_bottomb H2) (ZInterval.non_bottomb H1)
    by apply/andP; split; apply/non_bottombP; apply/non_bottom_non_empty;
       [exists c2|exists c1].
  rewrite Hguard.
  have Hc1' : c1 ∈ γ[itv] (ZInterval.meet H1 (U))
    by apply/itv_meetE; split.
  have HnbH1' : ZInterval.non_bottomb (ZInterval.meet H1 (U))
    by apply/non_bottombP; apply/non_bottom_non_empty; exists c1.
  rewrite HnbH1'.
  have HnbF : ZInterval.non_bottomb
                (ZInterval.meet H2 (sH i0 H2 (ZInterval.meet H1 (U))))
    by apply/non_bottombP; apply/non_bottom_non_empty; exists c2;
       apply/itv_meetE; split=> //; exact: HsH.
  rewrite HnbF.
  apply/itv_meetE; split=> //. apply: HsF. apply/itv_meetE; split=> //.
  exact: HsH.
Qed.

(** ** Towards bestness: the solve step is α of its block union.

    Soundness only ever needed the covering direction, "a partner lands in the
    hull". Bestness needs the hull's two bounds to be *attained*, and that is
    where the snap stops being a precision hack: an endpoint block is non-empty
    precisely because the scan stopped on a feasible magnitude, so its bounds
    are its own members. *)

(** The converse of [mul_feasibleb_witness]: a feasible multiplier really does
    have a partner, and the partner is in [P]. *)
Lemma mul_feasibleb_inv (i0 P : interval) (c : Z) (H : c <> 0) :
  mul_feasibleb i0 P c H -> exists d, d ∈ γ[itv] P /\ d * c ∈ γ[itv] i0.
Proof.
  move=> /intersectsP [d [HP Hb]]. exists d; split=> //. by apply/mul_block_iff.
Qed.

(** The same, read on a magnitude: the scans of the negative half test
    [- c2] against [interval_opp P], and the partner that comes back has to be
    negated to become a partner of [c2]. Inverse of
    [mul_feasibleb_witness_mag]. *)
Lemma mul_feasibleb_inv_mag (i0 P : interval) (n : Z) (H : n <> 0) :
  mul_feasibleb i0 (interval_opp P) n H ->
  exists d, d ∈ γ[itv] P /\ d * (- n) ∈ γ[itv] i0.
Proof.
  move=> /(mul_feasibleb_inv i0 (interval_opp P) n H) [e [He Hen]].
  exists (- e); split; first exact: (proj1 (mem_interval_oppE P e) He).
  by rewrite Z.mul_opp_opp.
Qed.

(** A feasible multiplier has a non-empty block — the part of feasibility that
    does not mention [P], and the one the attainment argument uses. *)
Lemma mul_feasibleb_non_bottom (i0 P : interval) (c : Z) (H : c <> 0) :
  mul_feasibleb i0 P c H -> non_bottom (mul_block i0 c H).
Proof.
  move=> Hf. exact: (intersects_non_bottom_r P (mul_block i0 c H)).
Qed.

(** The LUB property of [ZInterval.join] read at γ: anything containing both
    sides contains their join. This is what carries a bound established about
    the two endpoint blocks over to an arbitrary sound interval, which is the
    second half of [is_alpha_same_abstraction]'s hypothesis below. *)
Lemma itv_join_gamma_lub (A B c : interval) :
  non_bottom A -> non_bottom B ->
  γ[itv] A ⊆ γ[itv] c -> γ[itv] B ⊆ γ[itv] c ->
  γ[itv] (ZInterval.join A B) ⊆ γ[itv] c.
Proof.
  move=> HA HB HAc HBc.
  move: (non_bottom_MaximallyReduced A HA) => /best_abstraction_iff [_ HoptA].
  move: (non_bottom_MaximallyReduced B HB) => /best_abstraction_iff [_ HoptB].
  have Hle : ZInterval.join A B ⊑[itv] c.
  { rewrite itv_join_eq_al_join.
    exact: (@join_lub _ _ itv_join_is_lub A B c (HoptA c HAc) (HoptB c HBc)). }
  (* γ is order-preserving by [ad_γ_order_preserving]; naming the instance is
     what lets it be applied here, exactly as [AbstractionCombination.v] does. *)
  have OP : OrderPreserving (γ[itv] ) (⊑[itv]) (⊆) by apply: ad_γ_order_preserving.
  exact: (OP _ _ Hle).
Qed.

(** [α] of the union of two non-empty intervals is their join. Proved on
    [itv_canon_ad] — where the join *is* a LUB — and read back on [itv], which
    is legitimate because a join of two non-empty intervals is non-empty. *)
Lemma itv_join_is_alpha_union (A B : interval) :
  non_bottom A -> non_bottom B ->
  IsAlpha (A:=itv) (ZInterval.join A B) (γ[itv] A ∪ γ[itv] B).
Proof.
  move=> HA HB.
  have HnbA : ZInterval.non_bottomb A by apply/non_bottombP.
  have HnbB : ZInterval.non_bottomb B by apply/non_bottombP.
  have Hjpb : ZInterval.join_possibly_bottom A B = ZInterval.join A B
    by rewrite /ZInterval.join_possibly_bottom HnbA HnbB.
  have Hcanon : IsAlpha (A:=itv_canon_ad) (ZInterval.join A B)
                  (γ[itv] A ∪ γ[itv] B).
  { rewrite -Hjpb.
    apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _
              (γ[itv] A) (γ[itv] B)).
    - by split=> z Hz.
    - apply: is_alpha_itv_to_canon. exact: non_bottom_is_alpha_gamma.
    - apply: is_alpha_itv_to_canon. exact: non_bottom_is_alpha_gamma. }
  move: Hcanon => /is_alpha_itv_canon_iff [_ H]. apply: H.
  apply/non_bottombP. rewrite -Hjpb.
  apply/non_bottom_non_empty.
  have [z Hz] : exists c, c ∈ γ[itv] A by apply/non_bottom_non_empty.
  exists z. apply: itv_join_pb_memI. by left.
Qed.


(** The multipliers a scan accepts — those of [ip] with a partner in [P] — and
    the union of their blocks, which is the set the solve step abstracts.
    Both are written with the partner spelled out rather than through
    [mul_feasibleb], so that neither carries a non-zero proof. *)
Definition mul_feasible_set (i0 P ip : interval) : ℘ Z :=
  {[ k | k ∈ γ[itv] ip /\ exists d, d ∈ γ[itv] P /\ d * k ∈ γ[itv] i0 ]}.

Definition mul_solve_set (i0 P ip : interval) : ℘ Z :=
  {[ c | exists k, k ∈ mul_feasible_set i0 P ip /\ c * k ∈ γ[itv] i0 ]}.

(** The non-split form of the covering lemma, with feasibility as a partner
    rather than as a boolean. *)
Lemma mul_scan_hull_pos_covers_feasible (fuel : nat) (i0 P ip : interval)
      (c2 c1 : Z) :
  0 < c2 -> c2 ∈ γ[itv] ip ->
  (exists d, d ∈ γ[itv] P /\ d * c2 ∈ γ[itv] i0) ->
  c1 * c2 ∈ γ[itv] i0 ->
  c1 ∈ γ[itv] (mul_scan_hull_pos fuel i0 P ip).
Proof.
  move: i0 ip => [a0 b0] [ipl iph]. exact: mul_scan_hull_pos_covers_bounds.
Qed.

Lemma mul_scan_hull_neg_covers_feasible (fuel : nat) (i0 P im : interval)
      (c2 c1 : Z) :
  c2 < 0 -> c2 ∈ γ[itv] im ->
  (exists d, d ∈ γ[itv] P /\ d * c2 ∈ γ[itv] i0) ->
  c1 * c2 ∈ γ[itv] i0 ->
  c1 ∈ γ[itv] (mul_scan_hull_neg fuel i0 P im).
Proof.
  move: i0 im => [a0 b0] [iml imh]. exact: mul_scan_hull_neg_covers_bounds.
Qed.

(** A feasible multiplier at or before the clamped endpoint, given any feasible
    multiplier at all: past the clamp the endpoint inherits the partner
    ([mul_clamp_mag_dominates]), so the scan range always contains one. *)
Lemma mul_pos_feasible_in_range (i0 P : interval) (m pl k : Z)
      (iph : WithTop.with_top Z) :
  mul_clamp_mag i0 = Some m -> 0 < pl -> pl <= k ->
  k ∈ γ[lubtop] iph ->
  (exists d, d ∈ γ[itv] P /\ d * k ∈ γ[itv] i0) ->
  exists k1, pl <= k1 /\ k1 <= mul_pos_hi m pl iph /\ 0 < k1 /\
             (exists d, d ∈ γ[itv] P /\ d * k1 ∈ γ[itv] i0).
Proof.
  move: i0 => [a0 b0] Hm Hpl Hplk Hkh [d [HdP Hdk]].
  have Hcase := mul_pos_hi_cases m pl k iph Hkh.
  have Hge := mul_pos_hi_ge m pl iph.
  case: (Z_le_dec k (mul_pos_hi m pl iph)) => Hky.
  - by exists k; do 3 (split; first lia); exists d.
  - (* [k] is past the clamped endpoint, so the endpoint keeps [k]'s partner *)
    have Hmy : m <= mul_pos_hi m pl iph by case: Hcase; lia.
    have Hyp := mul_pos_hi_pos m pl iph Hpl.
    have Hay : Z.abs (mul_pos_hi m pl iph) = mul_pos_hi m pl iph
      by apply: Z.abs_eq; lia.
    have Hak : Z.abs k = k by apply: Z.abs_eq; lia.
    exists (mul_pos_hi m pl iph); do 3 (split; first lia); exists d; split=> //.
    have Hh1 : m <= Z.abs (mul_pos_hi m pl iph) by rewrite Hay; lia.
    have Hh2 : Z.abs (mul_pos_hi m pl iph) <= Z.abs k by rewrite Hay Hak; lia.
    have Hh3 : 0 <= mul_pos_hi m pl iph * k
      by apply: Z.mul_nonneg_nonneg; lia.
    exact: (mul_clamp_mag_dominates a0 b0 m (mul_pos_hi m pl iph) d k
              Hm Hh1 Hh2 Hh3 Hdk).
Qed.

(** The mirror, on the negative half. *)
Lemma mul_neg_feasible_in_range (i0 P : interval) (m nh k : Z)
      (iml : WithTop.with_top Z) :
  mul_clamp_mag i0 = Some m -> nh < 0 -> k <= nh ->
  k ∈ γ[glbtop] iml ->
  (exists d, d ∈ γ[itv] P /\ d * k ∈ γ[itv] i0) ->
  exists k1, mul_neg_lo m nh iml <= k1 /\ k1 <= nh /\ k1 < 0 /\
             (exists d, d ∈ γ[itv] P /\ d * k1 ∈ γ[itv] i0).
Proof.
  move: i0 => [a0 b0] Hm Hnh Hknh Hkl [d [HdP Hdk]].
  have Hcase := mul_neg_lo_cases m nh k iml Hkl.
  have Hle := mul_neg_lo_le m nh iml.
  case: (Z_le_dec (mul_neg_lo m nh iml) k) => Hky.
  - by exists k; do 3 (split; first lia); exists d.
  - have Hmy : mul_neg_lo m nh iml <= - m by case: Hcase; lia.
    have Hyn := mul_neg_lo_neg m nh iml Hnh.
    have Hay : Z.abs (mul_neg_lo m nh iml) = - mul_neg_lo m nh iml
      by apply: Z.abs_neq; lia.
    have Hak : Z.abs k = - k by apply: Z.abs_neq; lia.
    exists (mul_neg_lo m nh iml); do 3 (split; first lia); exists d; split=> //.
    have Hh1 : m <= Z.abs (mul_neg_lo m nh iml) by rewrite Hay; lia.
    have Hh2 : Z.abs (mul_neg_lo m nh iml) <= Z.abs k by rewrite Hay Hak; lia.
    have Hh3 : 0 <= mul_neg_lo m nh iml * k by nia.
    exact: (mul_clamp_mag_dominates a0 b0 m (mul_neg_lo m nh iml) d k
              Hm Hh1 Hh2 Hh3 Hdk).
Qed.


(** The three bound facts the α proof needs about the clamped positive range.
    Standalone because their proofs [case] on a bound, which no hypothesis
    mentioning it may block — and the α proof carries a positivity hypothesis
    about the whole half. *)
Lemma strictly_positive_part_low_le (l : WithTop.with_top Z) (k : Z) :
  0 < k -> k ∈ γ[glbtop] l -> strictly_positive_part_low l <= k.
Proof.
  move=> Hk; case: l => [|z] /=; first lia.
  rewrite /ZInterval.glb_gammab; unfold_set; lia.
Qed.

Lemma strictly_positive_part_low_ge_mem (l : WithTop.with_top Z) (n : Z) :
  strictly_positive_part_low l <= n -> n ∈ γ[glbtop] l.
Proof.
  case: l => [|z] //=. rewrite /ZInterval.glb_gammab; unfold_set; lia.
Qed.

Lemma lubtop_le_mem (h : WithTop.with_top Z) (n y : Z) :
  n <= y -> y ∈ γ[lubtop] h -> n ∈ γ[lubtop] h.
Proof.
  case: h => [|z] //=. rewrite /ZInterval.lub_gammab; unfold_set; lia.
Qed.

Lemma mul_pos_hi_mem (m : Z) (l h : WithTop.with_top Z) (k : Z) :
  strictly_positive_part_low l <= k -> k ∈ γ[lubtop] h ->
  mul_pos_hi m (strictly_positive_part_low l) h ∈ γ[lubtop] h.
Proof.
  move=> Hk; case: h => [|hz] //=.
  rewrite /ZInterval.lub_gammab; unfold_set; lia.
Qed.

(** The mirrors, for the clamped negative range. *)
Lemma strictly_negative_part_high_ge (h : WithTop.with_top Z) (k : Z) :
  k < 0 -> k ∈ γ[lubtop] h -> k <= strictly_negative_part_high h.
Proof.
  move=> Hk; case: h => [|z] /=; first lia.
  rewrite /ZInterval.lub_gammab; unfold_set; lia.
Qed.

Lemma strictly_negative_part_high_le_mem (h : WithTop.with_top Z) (n : Z) :
  n <= strictly_negative_part_high h -> n ∈ γ[lubtop] h.
Proof.
  case: h => [|z] //=. rewrite /ZInterval.lub_gammab; unfold_set; lia.
Qed.

Lemma glbtop_ge_mem (l : WithTop.with_top Z) (n y : Z) :
  y <= n -> y ∈ γ[glbtop] l -> n ∈ γ[glbtop] l.
Proof.
  case: l => [|z] //=. rewrite /ZInterval.glb_gammab; unfold_set; lia.
Qed.

Lemma mul_neg_lo_mem (m : Z) (l h : WithTop.with_top Z) (k : Z) :
  k <= strictly_negative_part_high h -> k ∈ γ[glbtop] l ->
  mul_neg_lo m (strictly_negative_part_high h) l ∈ γ[glbtop] l.
Proof.
  move=> Hk; case: l => [|lz] //=.
  rewrite /ZInterval.glb_gammab; unfold_set; lia.
Qed.

(** [γ i0] is everything exactly when the clamp has nothing finite to clamp
    to, which is the branch where the solve step answers ⊤. *)
Lemma mul_clamp_mag_none_top (i0 : interval) (c : Z) :
  mul_clamp_mag i0 = None -> c ∈ γ[itv] i0.
Proof. move: i0 => [[|a] [|b]] Hm; by move: Hm. Qed.

(** ** The positive solve step is α of its block union.

    Over-approximation is the covering lemma. What is new is *attainment*: the
    hull's two bounds have to be members of the set, and they are, because the
    snap stopped each scan on a feasible magnitude — whose block is therefore
    non-empty, so its own bounds are its own members. That is the whole reason
    the snap exists, and it is why this lemma, unlike soundness, needs a fuel
    that covers the half.

    The bridge from "the two endpoint blocks" to "every block" is
    [is_alpha_same_abstraction]: any interval containing both endpoint blocks
    contains their join, hence every block between them, by the covering lemma
    again. So no monotonicity of the block bounds in the multiplier is needed
    anywhere. *)
Lemma mul_scan_hull_pos_is_alpha (fuel : nat) (i0 P ip : interval) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] ip -> 0 < k) ->
  (exists k, k ∈ mul_feasible_set i0 P ip) ->
  IsAlpha (A:=itv) (mul_scan_hull_pos fuel i0 P ip) (mul_solve_set i0 P ip).
Proof.
  (* [γ[itv]] only takes a hypothesis apart on an explicit pair. *)
  move: ip => [ipl iph] Hfuel Hpos [k0 [Hk0ip Hk0d]].
  have Hk0p : 0 < k0 := Hpos k0 Hk0ip.
  case Hm: (mul_clamp_mag i0) => [m|]; last first.
  { (* Every [c] is a partner of the feasible [k0], so the set is all of ℤ. *)
    have Hall : forall c, c ∈ mul_solve_set i0 P (ipl, iph).
    { move=> c. exists k0. split; first by split.
      exact: (mul_clamp_mag_none_top i0 _ Hm). }
    rewrite /mul_scan_hull_pos Hm.
    apply: (is_alpha_set_equiv _ (γ[itv] (itv_top : interval))).
    - by split=> z Hz //; apply: Hall.
    - apply: non_bottom_is_alpha_gamma.
      apply/non_bottom_non_empty. by exists 0; split. }
  (* The scan range, and a feasible magnitude inside it. *)
  set pl := strictly_positive_part_low ipl.
  set y := mul_pos_hi m pl iph.
  set Hxp := (strictly_positive_part_low_pos ipl).
  set Hthr := (mul_snap_threshold i0).
  set Hyp := (mul_pos_hi_pos m pl iph Hxp).
  move: (Hk0ip) => [Hk0lo Hk0hi].
  have Hplk0 : pl <= k0 := strictly_positive_part_low_le ipl k0 Hk0p Hk0lo.
  have [k1 [Hplk1 [Hk1y [Hk1p Hk1d]]]] :=
    mul_pos_feasible_in_range i0 P m pl k0 iph Hm Hxp Hplk0 Hk0hi Hk0d.
  have Hk1nz : k1 <> 0 by lia.
  have Hk1f : mul_feasibleb i0 P k1 Hk1nz.
  { move: Hk1d => [d [HdP Hdk]]. exact: (mul_feasibleb_witness i0 P k1 d _ HdP Hdk). }
  (* The fuel covers the range, so both scans stop on a feasible magnitude. *)
  have Hrange : y - pl < Z.of_nat fuel.
  { have Hcov := mul_snap_fuel_for_pos i0 m pl iph Hm Hxp.
    have Hle := proj1 (Nat2Z.inj_le _ _) Hfuel. rewrite /y. lia. }
  set x' := mul_snap_out fuel i0 P Hthr pl y Hxp.
  set y' := mul_snap_in fuel i0 P Hthr y pl Hxp Hyp.
  set Hx'p := (mul_snap_out_pos fuel i0 P Hthr pl y Hxp).
  set Hy'p := (mul_snap_in_pos fuel i0 P Hthr y pl Hxp Hyp).
  have Hx'f := mul_snap_out_complete fuel i0 P Hthr pl y k1 Hxp Hk1nz
                 Hrange Hplk1 Hk1y Hk1f (strictly_positive_non_zero _ Hx'p).
  have Hy'f := mul_snap_in_complete fuel i0 P Hthr y pl k1 Hxp Hyp Hk1nz
                 Hrange Hplk1 Hk1y Hk1f (strictly_positive_non_zero _ Hy'p).
  (* They have not crossed: both are on the same side of [k1]. *)
  have Hx'le := mul_snap_out_le_feasible fuel i0 P Hthr pl y k1 Hxp Hk1nz Hplk1 Hk1f.
  have Hy'ge := mul_snap_in_ge_feasible fuel i0 P Hthr y pl k1 Hxp Hyp Hk1nz Hk1y Hk1f.
  have Hxy' : x' <= y' by rewrite /x' /y'; lia.
  set Bx := mul_block i0 x' (strictly_positive_non_zero x' Hx'p).
  set By := mul_block i0 y' (strictly_positive_non_zero y' Hy'p).
  have HBx : non_bottom Bx := mul_feasibleb_non_bottom i0 P x' _ Hx'f.
  have HBy : non_bottom By := mul_feasibleb_non_bottom i0 P y' _ Hy'f.
  have Heq : mul_scan_hull_pos fuel i0 P (ipl, iph) = ZInterval.join Bx By.
  { rewrite /mul_scan_hull_pos Hm /mul_hull2_or_bot.
    have -> : (x' <=? y') = true by apply/Z.leb_le.
    by rewrite /mul_hull2. }
  (* Both snapped endpoints are legal multipliers of [ip]. *)
  have Hyiph : y ∈ γ[lubtop] iph := mul_pos_hi_mem m ipl iph k0 Hplk0 Hk0hi.
  have Hin : forall n, pl <= n -> n <= y -> n ∈ γ[itv] ((ipl, iph) : interval).
  { move=> n Hn1 Hn2; split;
      [exact: strictly_positive_part_low_ge_mem | exact: (lubtop_le_mem iph n y Hn2 Hyiph)]. }
  have Hx'max := mul_snap_out_le_max fuel i0 P Hthr pl y Hxp.
  have Hx'ge := mul_snap_out_ge fuel i0 P Hthr pl y Hxp.
  have Hy'le := mul_snap_in_le fuel i0 P Hthr y pl Hxp Hyp.
  have Hy'min := mul_snap_in_ge_min fuel i0 P Hthr y pl Hxp Hyp.
  have Hply : pl <= y by rewrite /y; have := mul_pos_hi_ge m pl iph; lia.
  have Hx'ip : x' ∈ γ[itv] ((ipl, iph) : interval) by apply: Hin; rewrite /x'; lia.
  have Hy'ip : y' ∈ γ[itv] ((ipl, iph) : interval) by apply: Hin; rewrite /y'; lia.
  (* Each endpoint block is a block of the union, so its members are in it. *)
  have Hblock : forall n (H : n <> 0) c,
      n ∈ γ[itv] ((ipl, iph) : interval) -> mul_feasibleb i0 P n H ->
      c ∈ γ[itv] (mul_block i0 n H) -> c ∈ mul_solve_set i0 P (ipl, iph).
  { move=> n H c Hnip Hnf /mul_block_iff Hc.
    exists n; split=> //; split=> //. exact: (mul_feasibleb_inv i0 P n H Hnf). }
  rewrite Heq.
  apply: (proj1 (is_alpha_same_abstraction (A:=itv) (ZInterval.join Bx By)
                   (mul_solve_set i0 P (ipl, iph)) (γ[itv] Bx ∪ γ[itv] By) _ _)).
  - (* the two endpoint blocks are blocks of the union *)
    move=> c [Hc|Hc]; [exact: (Hblock x' _ c Hx'ip Hx'f Hc)
                      |exact: (Hblock y' _ c Hy'ip Hy'f Hc)].
  - (* every block sits inside anything containing the two endpoint blocks *)
    move=> b Hb c [k [[Hkip Hkd] Hck]].
    have Hc := mul_scan_hull_pos_covers_feasible fuel i0 P (ipl, iph) k c
                 (Hpos k Hkip) Hkip Hkd Hck.
    move: Hc; rewrite Heq => Hc.
    have HBxb : γ[itv] Bx ⊆ γ[itv] b by move=> z Hz; apply: Hb; by left.
    have HByb : γ[itv] By ⊆ γ[itv] b by move=> z Hz; apply: Hb; by right.
    exact: (itv_join_gamma_lub Bx By b HBx HBy HBxb HByb c Hc).
  - exact: itv_join_is_alpha_union.
Qed.

(** ** The negative solve step is α of its block union.

    Mirror of the positive one. The asymmetry that makes it a separate proof
    rather than a corollary is the partner half: emptiness of a block is
    magnitude-invariant ([B(-c) = -B(c)]) but *meeting [P]* is not, so the
    scans of this half run against [interval_opp P] and every partner has to
    be negated on the way in and out. *)
Lemma mul_scan_hull_neg_is_alpha (fuel : nat) (i0 P im : interval) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] im -> k < 0) ->
  (exists k, k ∈ mul_feasible_set i0 P im) ->
  IsAlpha (A:=itv) (mul_scan_hull_neg fuel i0 P im) (mul_solve_set i0 P im).
Proof.
  move: im => [iml imh] Hfuel Hneg [k0 [Hk0im Hk0d]].
  have Hk0n : k0 < 0 := Hneg k0 Hk0im.
  case Hm: (mul_clamp_mag i0) => [m|]; last first.
  { have Hall : forall c, c ∈ mul_solve_set i0 P (iml, imh).
    { move=> c. exists k0. split; first by split.
      exact: (mul_clamp_mag_none_top i0 _ Hm). }
    rewrite /mul_scan_hull_neg Hm.
    apply: (is_alpha_set_equiv _ (γ[itv] (itv_top : interval))).
    - by split=> z Hz //; apply: Hall.
    - apply: non_bottom_is_alpha_gamma.
      apply/non_bottom_non_empty. by exists 0; split. }
  (* The scan range, on magnitudes: the near endpoint is [nh], the far one
     the clamped [lo], and the scans walk [- nh] up to [- lo]. *)
  set nh := strictly_negative_part_high imh.
  set lo := mul_neg_lo m nh iml.
  set HnX := (strictly_negative_part_high_mag_pos imh).
  set Hthr := (mul_snap_threshold i0).
  set HnY := (mul_neg_lo_mag_pos m imh iml).
  have Hnhn : nh < 0 := strictly_negative_part_high_neg imh.
  have Hlonh : lo <= nh := mul_neg_lo_le m nh iml.
  move: (Hk0im) => [Hk0lo Hk0hi].
  have Hk0nh : k0 <= nh := strictly_negative_part_high_ge imh k0 Hk0n Hk0hi.
  have [k1 [Hlok1 [Hk1nh [Hk1n Hk1d]]]] :=
    mul_neg_feasible_in_range i0 P m nh k0 iml Hm Hnhn Hk0nh Hk0lo Hk0d.
  have Hk1mnz : - k1 <> 0 by lia.
  have Hk1f : mul_feasibleb i0 (interval_opp P) (- k1) Hk1mnz.
  { move: Hk1d => [d [HdP Hdk]].
    exact: (mul_feasibleb_witness_mag i0 P k1 d Hk1mnz HdP Hdk). }
  have Hrange : - lo - - nh < Z.of_nat fuel.
  { have Hcov := mul_snap_fuel_for_neg i0 m nh iml Hm Hnhn.
    have Hle := proj1 (Nat2Z.inj_le _ _) Hfuel. rewrite /lo. lia. }
  set x' := mul_snap_out fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX.
  set y' := mul_snap_in fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY.
  set Hx'p := (mul_snap_out_pos fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX).
  set Hy'p := (mul_snap_in_pos fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY).
  have Hnhk1 : - nh <= - k1 by lia.
  have Hk1lo : - k1 <= - lo by lia.
  have Hx'f := mul_snap_out_complete fuel i0 (interval_opp P) Hthr (- nh) (- lo) (- k1)
                 HnX Hk1mnz Hrange Hnhk1 Hk1lo Hk1f (strictly_positive_non_zero _ Hx'p).
  have Hy'f := mul_snap_in_complete fuel i0 (interval_opp P) Hthr (- lo) (- nh) (- k1)
                 HnX HnY Hk1mnz Hrange Hnhk1 Hk1lo Hk1f (strictly_positive_non_zero _ Hy'p).
  (* They have not crossed: both are on the same side of the magnitude [- k1]. *)
  have Hx'le := mul_snap_out_le_feasible fuel i0 (interval_opp P) Hthr (- nh) (- lo)
                  (- k1) HnX Hk1mnz Hnhk1 Hk1f.
  have Hy'ge := mul_snap_in_ge_feasible fuel i0 (interval_opp P) Hthr (- lo) (- nh)
                  (- k1) HnX HnY Hk1mnz Hk1lo Hk1f.
  have Hxy' : x' <= y' by rewrite /x' /y'; lia.
  set Bx := mul_block i0 (- x') (strictly_negative_non_zero x' Hx'p).
  set By := mul_block i0 (- y') (strictly_negative_non_zero y' Hy'p).
  have HBx : non_bottom Bx.
  { have [d [_ Hd]] := mul_feasibleb_inv_mag i0 P x' (strictly_positive_non_zero _ Hx'p) Hx'f.
    apply/non_bottom_non_empty. exists d. by apply/mul_block_iff. }
  have HBy : non_bottom By.
  { have [d [_ Hd]] := mul_feasibleb_inv_mag i0 P y' (strictly_positive_non_zero _ Hy'p) Hy'f.
    apply/non_bottom_non_empty. exists d. by apply/mul_block_iff. }
  have Heq : mul_scan_hull_neg fuel i0 P (iml, imh) = ZInterval.join Bx By.
  { rewrite /mul_scan_hull_neg Hm /mul_hull2_or_bot_neg.
    have -> : (x' <=? y') = true by apply/Z.leb_le.
    by rewrite /mul_hull2. }
  (* Both snapped endpoints, negated back, are legal multipliers of [im]. *)
  have Hloiml : lo ∈ γ[glbtop] iml := mul_neg_lo_mem m iml imh k0 Hk0nh Hk0lo.
  have Hin : forall n, lo <= n -> n <= nh -> n ∈ γ[itv] ((iml, imh) : interval).
  { move=> n Hn1 Hn2; split;
      [exact: (glbtop_ge_mem iml n lo Hn1 Hloiml) | exact: strictly_negative_part_high_le_mem]. }
  have Hx'max := mul_snap_out_le_max fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX.
  have Hx'ge := mul_snap_out_ge fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX.
  have Hy'le := mul_snap_in_le fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY.
  have Hy'min := mul_snap_in_ge_min fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY.
  have Hx'im : (- x') ∈ γ[itv] ((iml, imh) : interval)
    by apply: Hin; rewrite /x'; lia.
  have Hy'im : (- y') ∈ γ[itv] ((iml, imh) : interval)
    by apply: Hin; rewrite /y'; lia.
  (* Each endpoint block is a block of the union, so its members are in it. *)
  have Hblock : forall n (Hp : 0 < n) c,
      (- n) ∈ γ[itv] ((iml, imh) : interval) ->
      mul_feasibleb i0 (interval_opp P) n (strictly_positive_non_zero n Hp) ->
      c ∈ γ[itv] (mul_block i0 (- n) (strictly_negative_non_zero n Hp)) ->
      c ∈ mul_solve_set i0 P (iml, imh).
  { move=> n Hp c Hnim Hnf /mul_block_iff Hc.
    exists (- n); split=> //; split=> //.
    exact: (mul_feasibleb_inv_mag i0 P n (strictly_positive_non_zero n Hp) Hnf). }
  rewrite Heq.
  apply: (proj1 (is_alpha_same_abstraction (A:=itv) (ZInterval.join Bx By)
                   (mul_solve_set i0 P (iml, imh)) (γ[itv] Bx ∪ γ[itv] By) _ _)).
  - move=> c [Hc|Hc]; [exact: (Hblock x' Hx'p c Hx'im Hx'f Hc)
                      |exact: (Hblock y' Hy'p c Hy'im Hy'f Hc)].
  - move=> b Hb c [k [[Hkim Hkd] Hck]].
    have Hc := mul_scan_hull_neg_covers_feasible fuel i0 P (iml, imh) k c
                 (Hneg k Hkim) Hkim Hkd Hck.
    move: Hc; rewrite Heq => Hc.
    have HBxb : γ[itv] Bx ⊆ γ[itv] b by move=> z Hz; apply: Hb; by left.
    have HByb : γ[itv] By ⊆ γ[itv] b by move=> z Hz; apply: Hb; by right.
    exact: (itv_join_gamma_lub Bx By b HBx HBy HBxb HByb c Hc).
  - exact: itv_join_is_alpha_union.
Qed.

(** ** …and it reports ⊥ exactly.

    [IsAlpha] cannot state this: an empty set has no best abstraction in raw
    [itv], which has no least element. So the empty case is carried separately
    and handed to [is_alpha_canon_of_bottom] at the join, where the domain is
    [itv_canon_ad] and ⊥ *is* least.

    Two cases, and the interesting one is the second. When the scan range holds
    more than one candidate the scans exhaust it and cross, and the crossing
    branch is ⊥ outright. When it holds exactly one the scans do not cross —
    they stop on the same magnitude — but then the hull is that one block
    ([itv_join_idem]), which the meet with [P] empties because the candidate is
    infeasible. *)
Lemma mul_scan_hull_pos_bottom (fuel : nat) (i0 P ip : interval) (c : Z) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] ip -> 0 < k) ->
  (exists k, k ∈ γ[itv] ip) ->
  (forall k, k ∈ mul_feasible_set i0 P ip -> False) ->
  c ∈ γ[itv] (ZInterval.meet P (mul_scan_hull_pos fuel i0 P ip)) -> False.
Proof.
  move: ip => [ipl iph] Hfuel Hpos [k0 Hk0] Hinf /itv_meetE [HcP Hcs].
  have Hk0p : 0 < k0 := Hpos k0 Hk0.
  case Hm: (mul_clamp_mag i0) => [m|]; last first.
  { apply: (Hinf k0). split=> //. exists c; split=> //.
    exact: (mul_clamp_mag_none_top i0 _ Hm). }
  set pl := strictly_positive_part_low ipl.
  set y := mul_pos_hi m pl iph.
  set Hxp := (strictly_positive_part_low_pos ipl).
  set Hthr := (mul_snap_threshold i0).
  set Hyp := (mul_pos_hi_pos m pl iph Hxp).
  move: (Hk0) => [Hk0lo Hk0hi].
  have Hplk0 : pl <= k0 := strictly_positive_part_low_le ipl k0 Hk0p Hk0lo.
  have Hyiph : y ∈ γ[lubtop] iph := mul_pos_hi_mem m ipl iph k0 Hplk0 Hk0hi.
  have Hin : forall n, pl <= n -> n <= y -> n ∈ γ[itv] ((ipl, iph) : interval).
  { move=> n Hn1 Hn2; split;
      [exact: strictly_positive_part_low_ge_mem | exact: (lubtop_le_mem iph n y Hn2 Hyiph)]. }
  have Hply : pl <= y by rewrite /y; have := mul_pos_hi_ge m pl iph; lia.
  have Hallinf : forall d (Hd : d <> 0), pl <= d -> d <= y ->
                   mul_feasibleb i0 P d Hd = false.
  { move=> d Hd H1 H2. case Hf: (mul_feasibleb i0 P d Hd) => //. exfalso.
    apply: (Hinf d). split; first exact: Hin.
    exact: (mul_feasibleb_inv i0 P d Hd Hf). }
  have Hrange : y - pl < Z.of_nat fuel.
  { have Hcov := mul_snap_fuel_for_pos i0 m pl iph Hm Hxp.
    have Hle := proj1 (Nat2Z.inj_le _ _) Hfuel. rewrite /y. lia. }
  have Hx'v : mul_snap_out fuel i0 P Hthr pl y Hxp = y
    := mul_snap_out_exhausts fuel i0 P Hthr pl y Hxp Hrange Hply Hallinf.
  have Hy'v : mul_snap_in fuel i0 P Hthr y pl Hxp Hyp = pl.
  { apply: (mul_snap_in_exhausts fuel i0 P Hthr y pl Hxp Hyp); [lia|lia|].
    move=> d Hd H1 H2. exact: (Hallinf d Hd H1 H2). }
  move: Hcs; rewrite /mul_scan_hull_pos Hm /mul_hull2_or_bot.
  case: (Z.eq_dec pl y) => Hpy.
  - (* a single candidate: the hull is that one block, which misses [P] *)
    have -> : (mul_snap_out fuel i0 P Hthr pl y Hxp
               <=? mul_snap_in fuel i0 P Hthr y pl Hxp Hyp) = true
      by apply/Z.leb_le; rewrite Hx'v Hy'v; lia.
    rewrite /mul_hull2 !mul_block_eq_at Hx'v Hy'v -Hpy itv_join_idem => Hc.
    apply: (Hinf pl). split; first by apply: Hin; lia.
    exists c; split=> //.
    by apply/(mul_block_at_iff i0 pl c (ltac:(lia) : pl <> 0)).
  - (* the scans crossed, and the crossing branch is ⊥ *)
    have -> : (mul_snap_out fuel i0 P Hthr pl y Hxp
               <=? mul_snap_in fuel i0 P Hthr y pl Hxp Hyp) = false
      by apply/Z.leb_gt; rewrite Hx'v Hy'v; lia.
    exact: itv_gamma_bottom.
Qed.

Lemma mul_scan_hull_neg_bottom (fuel : nat) (i0 P im : interval) (c : Z) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] im -> k < 0) ->
  (exists k, k ∈ γ[itv] im) ->
  (forall k, k ∈ mul_feasible_set i0 P im -> False) ->
  c ∈ γ[itv] (ZInterval.meet P (mul_scan_hull_neg fuel i0 P im)) -> False.
Proof.
  move: im => [iml imh] Hfuel Hneg [k0 Hk0] Hinf /itv_meetE [HcP Hcs].
  have Hk0n : k0 < 0 := Hneg k0 Hk0.
  case Hm: (mul_clamp_mag i0) => [m|]; last first.
  { apply: (Hinf k0). split=> //. exists c; split=> //.
    exact: (mul_clamp_mag_none_top i0 _ Hm). }
  set nh := strictly_negative_part_high imh.
  set lo := mul_neg_lo m nh iml.
  set HnX := (strictly_negative_part_high_mag_pos imh).
  set Hthr := (mul_snap_threshold i0).
  set HnY := (mul_neg_lo_mag_pos m imh iml).
  have Hnhn : nh < 0 := strictly_negative_part_high_neg imh.
  have Hlonh : lo <= nh := mul_neg_lo_le m nh iml.
  move: (Hk0) => [Hk0lo Hk0hi].
  have Hk0nh : k0 <= nh := strictly_negative_part_high_ge imh k0 Hk0n Hk0hi.
  have Hloiml : lo ∈ γ[glbtop] iml := mul_neg_lo_mem m iml imh k0 Hk0nh Hk0lo.
  have Hin : forall n, lo <= n -> n <= nh -> n ∈ γ[itv] ((iml, imh) : interval).
  { move=> n Hn1 Hn2; split;
      [exact: (glbtop_ge_mem iml n lo Hn1 Hloiml) | exact: strictly_negative_part_high_le_mem]. }
  have Hallinf : forall d (Hd : d <> 0), - nh <= d -> d <= - lo ->
                   mul_feasibleb i0 (interval_opp P) d Hd = false.
  { move=> d Hd H1 H2. case Hf: (mul_feasibleb i0 (interval_opp P) d Hd) => //.
    exfalso. apply: (Hinf (- d)). split; first by apply: Hin; lia.
    exact: (mul_feasibleb_inv_mag i0 P d Hd Hf). }
  have Hrange : - lo - - nh < Z.of_nat fuel.
  { have Hcov := mul_snap_fuel_for_neg i0 m nh iml Hm Hnhn.
    have Hle := proj1 (Nat2Z.inj_le _ _) Hfuel. rewrite /lo. lia. }
  have Hnhlo : - nh <= - lo by lia.
  have Hx'v : mul_snap_out fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX = - lo
    := mul_snap_out_exhausts fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX
         Hrange Hnhlo Hallinf.
  have Hy'v : mul_snap_in fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY = - nh.
  { apply: (mul_snap_in_exhausts fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY);
      [lia|lia|].
    move=> d Hd H1 H2. exact: (Hallinf d Hd H1 H2). }
  move: Hcs; rewrite /mul_scan_hull_neg Hm /mul_hull2_or_bot_neg.
  case: (Z.eq_dec lo nh) => Hpy.
  - have -> : (mul_snap_out fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX
               <=? mul_snap_in fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY) = true
      by apply/Z.leb_le; rewrite Hx'v Hy'v; lia.
    rewrite /mul_hull2 !mul_block_eq_at Hx'v Hy'v !Z.opp_involutive Hpy
            itv_join_idem => Hc.
    apply: (Hinf nh). split; first by apply: Hin; lia.
    exists c; split=> //.
    by apply/(mul_block_at_iff i0 nh c (ltac:(lia) : nh <> 0)).
  - have -> : (mul_snap_out fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX
               <=? mul_snap_in fuel i0 (interval_opp P) Hthr (- lo) (- nh) HnX HnY) = false
      by apply/Z.leb_gt; rewrite Hx'v Hy'v; lia.
    exact: itv_gamma_bottom.
Qed.

(** ** One quadrant, best.

    This is the step route 1 exists for. [itv_meet_is_alpha_covered] asks that
    *every* indexed block meet the operand half (its hypothesis 3), and here
    the index set is [mul_feasible_set i0 H1 F] — the multipliers of [γ F] that
    have a partner in [γ H1] — so the hypothesis is the *definition* of the
    index set. Under the old [i0]-only feasibility test there was no such set
    to hand it, and no way to build one.

    Abstracted over the two solve steps so that all four quadrants are one
    proof. [sH] refines the multiplier and only has to *cover*; [sF] solves for
    the operand being refined and is the one that has to be α — which is why
    the fuel hypothesis appears exactly once, inside [HsF]. *)
Lemma mul_refine_quadrant_is_alpha
      (U : interval)
      (sH sF : interval -> interval -> interval -> interval)
      (H2 H1 i0 : interval) :
  (forall k, k ∈ γ[itv] H2 -> k <> 0) ->
  (forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] H1 -> c1 * c2 ∈ γ[itv] i0 ->
                 c1 ∈ γ[itv] (U)) ->
  (forall G, (forall k, k ∈ γ[itv] G -> k ∈ γ[itv] H1) ->
             forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] G -> c1 * c2 ∈ γ[itv] i0 ->
                           c2 ∈ γ[itv] (sH i0 H2 G)) ->
  (forall F, (forall k, k ∈ γ[itv] F -> k ∈ γ[itv] H2) ->
             (exists k, k ∈ mul_feasible_set i0 H1 F) ->
             IsAlpha (A:=itv) (sF i0 H1 F) (mul_solve_set i0 H1 F)) ->
  (exists c1 c2, c1 ∈ γ[itv] H1 /\ c2 ∈ γ[itv] H2 /\ c1 * c2 ∈ γ[itv] i0) ->
  IsAlpha (A:=itv) (mul_refine_quadrant U sH sF H2 H1 i0)
    {[ c1 | c1 ∈ γ[itv] H1 /\ exists c2, c2 ∈ γ[itv] H2 /\ c1 * c2 ∈ γ[itv] i0 ]}.
Proof.
  move=> Hnz2 HuF HsH HsF [w1 [w2 [Hw1 [Hw2 Hw]]]].
  (* The clip drops only multipliers with no partner at all, so the witness
     survives it — which is all the rest of the proof needs from [H1']. *)
  set H1' := ZInterval.meet H1 (U).
  have HH1'1 : forall k, k ∈ γ[itv] H1' -> k ∈ γ[itv] H1
    by move=> k /itv_meetE [].
  have Hw1' : w1 ∈ γ[itv] H1'
    by apply/itv_meetE; split=> //; exact: (HuF w2 w1 Hw2 Hw1 Hw).
  have HnbH1' : ZInterval.non_bottomb H1'
    by apply/non_bottombP; apply/non_bottom_non_empty; exists w1.
  set F := ZInterval.meet H2 (sH i0 H2 H1').
  have HFH2 : forall k, k ∈ γ[itv] F -> k ∈ γ[itv] H2
    by move=> k /itv_meetE [].
  (* [F] keeps the witness, so the emptiness guard cannot fire. *)
  have Hw2F : w2 ∈ γ[itv] F
    by apply/itv_meetE; split=> //; exact: (HsH H1' HH1'1 w2 w1 Hw2 Hw1' Hw).
  have HwK : w2 ∈ mul_feasible_set i0 H1 F by split=> //; exists w1.
  have HnbF : ZInterval.non_bottomb F
    by apply/non_bottombP; apply/non_bottom_non_empty; exists w2.
  have Hguard : andb (ZInterval.non_bottomb H2) (ZInterval.non_bottomb H1)
    by apply/andP; split; apply/non_bottombP; apply/non_bottom_non_empty;
       [exists w2|exists w1].
  have Hunf : mul_refine_quadrant U sH sF H2 H1 i0
            = ZInterval.meet H1 (sF i0 H1 F)
    by rewrite /mul_refine_quadrant Hguard -/H1' HnbH1' -/F HnbF.
  rewrite Hunf.
  have Hb := HsF F HFH2 (ex_intro _ w2 HwK).
  apply: (is_alpha_set_equiv _ {[ c | c ∈ γ[itv] H1 /\ c ∈ mul_solve_set i0 H1 F ]}).
  { (* the covered-meet set is the quadrant set *)
    split=> c Hc; unfold_set in Hc; unfold_set.
    - move: Hc => [HcH1 [k [[HkF Hkd] Hck]]].
      split=> //. exists k. by split; [exact: HFH2|].
    - move: Hc => [HcH1 [c2 [Hc2 Hcc2]]].
      split=> //. exists c2. split; last exact: Hcc2.
      split; last by exists c.
      apply/itv_meetE; split=> //.
      apply: (HsH H1' HH1'1 c2 c Hc2 _ Hcc2).
      by apply/itv_meetE; split=> //; exact: (HuF c2 c Hc2 HcH1 Hcc2). }
  apply: (itv_meet_is_alpha_covered H1 (sF i0 H1 F)
            (mul_solve_set i0 H1 F) (mul_feasible_set i0 H1 F)
            (mul_block_at i0) Hb).
  - (* the solve set is the union of the blocks it indexes *)
    split=> c Hc; unfold_set in Hc; unfold_set.
    + move: Hc => [k [Hk Hck]]. exists k; split=> //.
      by apply/(mul_block_at_iff i0 k c (Hnz2 k (HFH2 k (proj1 Hk)))).
    + move: Hc => [k [Hk Hck]]. exists k; split=> //.
      by apply/(mul_block_at_iff i0 k c (Hnz2 k (HFH2 k (proj1 Hk)))).
  - (* every indexed block meets [H1] — route 1, by construction *)
    move=> k [HkF [d [HdH1 Hdk]]]. exists d; split=> //.
    by apply/(mul_block_at_iff i0 k d (Hnz2 k (HFH2 k HkF))).
  - (* non-empty *) exists w1; split=> //. by exists w2.
Qed.

(** …and the same quadrant reports ⊥ exactly. Three ways to be empty: the
    refined multiplier [F] is γ-empty and the guard returns ⊥; [γ H1] is empty
    and the outer meet is; or [F] is inhabited but none of its multipliers has
    a partner, which is the case the two lemmas above settle. *)
Lemma mul_refine_quadrant_bottom
      (U : interval)
      (sH sF : interval -> interval -> interval -> interval)
      (H2 H1 i0 : interval) :
  (forall F, (forall k, k ∈ γ[itv] F -> k ∈ γ[itv] H2) ->
             (exists k, k ∈ γ[itv] F) ->
             (forall k, k ∈ mul_feasible_set i0 H1 F -> False) ->
             forall c, c ∈ γ[itv] (ZInterval.meet H1 (sF i0 H1 F)) -> False) ->
  (forall c1 c2, c1 ∈ γ[itv] H1 -> c2 ∈ γ[itv] H2 -> c1 * c2 ∈ γ[itv] i0 -> False) ->
  ZInterval.non_bottomb (mul_refine_quadrant U sH sF H2 H1 i0) = false.
Proof.
  move=> HsF Hempty.
  set H1' := ZInterval.meet H1 (U).
  set F := ZInterval.meet H2 (sH i0 H2 H1').
  apply/negbTE; apply/negP => /non_bottombP /non_bottom_non_empty [c Hc].
  move: Hc; rewrite /mul_refine_quadrant -/H1' -/F.
  case Hg: (andb (ZInterval.non_bottomb H2) (ZInterval.non_bottomb H1)).
  - case HnbH1': (ZInterval.non_bottomb H1').
    + case HnbF: (ZInterval.non_bottomb F).
      * move=> Hc. apply: (HsF F _ _ _ c Hc).
        -- by move=> k /itv_meetE [].
        -- by apply/non_bottom_non_empty; apply/non_bottombP.
        -- move=> k [HkF [d [HdH1 Hdk]]].
           apply: (Hempty d k HdH1 _ Hdk). by move: HkF => /itv_meetE [].
      * by move=> /itv_meetE [_ Hb]; exact: itv_gamma_bottom Hb.
    + by move=> /itv_meetE [_ Hb]; exact: itv_gamma_bottom Hb.
  - by move=> /itv_meetE [_ Hb]; exact: itv_gamma_bottom Hb.
Qed.

(** ** Which of the two it is, decided by the scan.

    [_is_alpha] wants a feasible multiplier and [_bottom] wants none, and the
    join has to pick one *constructively* — there is no excluded middle in this
    development, and inhabitation of the feasible set is not a decidable
    proposition on the face of it. The scan decides it anyway: at a covering
    fuel it stops on a feasible magnitude whenever one exists
    ([mul_snap_out_complete]), so testing its stopping point settles the
    question with a boolean. *)
Lemma mul_scan_hull_pos_dec (fuel : nat) (i0 P ip : interval) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] ip -> 0 < k) ->
  (exists k, k ∈ γ[itv] ip) ->
  (exists k, k ∈ mul_feasible_set i0 P ip)
  \/ (forall k, k ∈ mul_feasible_set i0 P ip -> False).
Proof.
  move: ip => [ipl iph] Hfuel Hpos [k0 Hk0].
  have Hk0p : 0 < k0 := Hpos k0 Hk0.
  case HnbP: (ZInterval.non_bottomb P); last first.
  { right => k [_ [d [HdP _]]].
    have : ZInterval.non_bottomb P
      by apply/non_bottombP; apply/non_bottom_non_empty; exists d.
    by rewrite HnbP. }
  have [d0 Hd0] : exists c, c ∈ γ[itv] P
    by apply/non_bottom_non_empty; apply/non_bottombP.
  case Hm: (mul_clamp_mag i0) => [m|]; last first.
  { left. exists k0. split=> //. exists d0; split=> //.
    exact: (mul_clamp_mag_none_top i0 _ Hm). }
  set pl := strictly_positive_part_low ipl.
  set y := mul_pos_hi m pl iph.
  set Hxp := (strictly_positive_part_low_pos ipl).
  set Hthr := (mul_snap_threshold i0).
  move: (Hk0) => [Hk0lo Hk0hi].
  have Hplk0 : pl <= k0 := strictly_positive_part_low_le ipl k0 Hk0p Hk0lo.
  have Hyiph : y ∈ γ[lubtop] iph := mul_pos_hi_mem m ipl iph k0 Hplk0 Hk0hi.
  have Hin : forall n, pl <= n -> n <= y -> n ∈ γ[itv] ((ipl, iph) : interval).
  { move=> n Hn1 Hn2; split;
      [exact: strictly_positive_part_low_ge_mem | exact: (lubtop_le_mem iph n y Hn2 Hyiph)]. }
  have Hply : pl <= y by rewrite /y; have := mul_pos_hi_ge m pl iph; lia.
  have Hrange : y - pl < Z.of_nat fuel.
  { have Hcov := mul_snap_fuel_for_pos i0 m pl iph Hm Hxp.
    have Hle := proj1 (Nat2Z.inj_le _ _) Hfuel. rewrite /y. lia. }
  set x' := mul_snap_out fuel i0 P Hthr pl y Hxp.
  set Hx'p := (mul_snap_out_pos fuel i0 P Hthr pl y Hxp).
  have Hx'ge := mul_snap_out_ge fuel i0 P Hthr pl y Hxp.
  have Hx'max := mul_snap_out_le_max fuel i0 P Hthr pl y Hxp.
  have Hx'ip : x' ∈ γ[itv] ((ipl, iph) : interval) by apply: Hin; rewrite /x'; lia.
  case Hf: (mul_feasibleb i0 P x' (strictly_positive_non_zero x' Hx'p)).
  - left. exists x'. split=> //.
    exact: (mul_feasibleb_inv i0 P x' (strictly_positive_non_zero x' Hx'p) Hf).
  - right => k [Hkip Hkd].
    have Hkp : 0 < k := Hpos k Hkip.
    move: (Hkip) => [Hklo Hkhi].
    have Hplk : pl <= k := strictly_positive_part_low_le ipl k Hkp Hklo.
    have [k1 [Hplk1 [Hk1y [Hk1p Hk1d]]]] :=
      mul_pos_feasible_in_range i0 P m pl k iph Hm Hxp Hplk Hkhi Hkd.
    have Hk1nz : k1 <> 0 by lia.
    have Hk1f : mul_feasibleb i0 P k1 Hk1nz.
    { move: Hk1d => [d [HdP Hdk]].
      exact: (mul_feasibleb_witness i0 P k1 d _ HdP Hdk). }
    have Hx'f := mul_snap_out_complete fuel i0 P Hthr pl y k1 Hxp Hk1nz
                   Hrange Hplk1 Hk1y Hk1f (strictly_positive_non_zero _ Hx'p).
    by move: Hx'f; rewrite Hf.
Qed.

Lemma mul_scan_hull_neg_dec (fuel : nat) (i0 P im : interval) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] im -> k < 0) ->
  (exists k, k ∈ γ[itv] im) ->
  (exists k, k ∈ mul_feasible_set i0 P im)
  \/ (forall k, k ∈ mul_feasible_set i0 P im -> False).
Proof.
  move: im => [iml imh] Hfuel Hneg [k0 Hk0].
  have Hk0n : k0 < 0 := Hneg k0 Hk0.
  case HnbP: (ZInterval.non_bottomb P); last first.
  { right => k [_ [d [HdP _]]].
    have : ZInterval.non_bottomb P
      by apply/non_bottombP; apply/non_bottom_non_empty; exists d.
    by rewrite HnbP. }
  have [d0 Hd0] : exists c, c ∈ γ[itv] P
    by apply/non_bottom_non_empty; apply/non_bottombP.
  case Hm: (mul_clamp_mag i0) => [m|]; last first.
  { left. exists k0. split=> //. exists d0; split=> //.
    exact: (mul_clamp_mag_none_top i0 _ Hm). }
  set nh := strictly_negative_part_high imh.
  set lo := mul_neg_lo m nh iml.
  set HnX := (strictly_negative_part_high_mag_pos imh).
  set Hthr := (mul_snap_threshold i0).
  have Hnhn : nh < 0 := strictly_negative_part_high_neg imh.
  have Hlonh : lo <= nh := mul_neg_lo_le m nh iml.
  move: (Hk0) => [Hk0lo Hk0hi].
  have Hk0nh : k0 <= nh := strictly_negative_part_high_ge imh k0 Hk0n Hk0hi.
  have Hloiml : lo ∈ γ[glbtop] iml := mul_neg_lo_mem m iml imh k0 Hk0nh Hk0lo.
  have Hin : forall n, lo <= n -> n <= nh -> n ∈ γ[itv] ((iml, imh) : interval).
  { move=> n Hn1 Hn2; split;
      [exact: (glbtop_ge_mem iml n lo Hn1 Hloiml) | exact: strictly_negative_part_high_le_mem]. }
  have Hrange : - lo - - nh < Z.of_nat fuel.
  { have Hcov := mul_snap_fuel_for_neg i0 m nh iml Hm Hnhn.
    have Hle := proj1 (Nat2Z.inj_le _ _) Hfuel. rewrite /lo. lia. }
  set x' := mul_snap_out fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX.
  set Hx'p := (mul_snap_out_pos fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX).
  have Hx'ge := mul_snap_out_ge fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX.
  have Hx'max := mul_snap_out_le_max fuel i0 (interval_opp P) Hthr (- nh) (- lo) HnX.
  have Hx'im : (- x') ∈ γ[itv] ((iml, imh) : interval)
    by apply: Hin; rewrite /x'; lia.
  case Hf: (mul_feasibleb i0 (interval_opp P) x' (strictly_positive_non_zero x' Hx'p)).
  - left. exists (- x'). split=> //.
    exact: (mul_feasibleb_inv_mag i0 P x' (strictly_positive_non_zero x' Hx'p) Hf).
  - right => k [Hkim Hkd].
    have Hkn : k < 0 := Hneg k Hkim.
    move: (Hkim) => [Hklo Hkhi].
    have Hknh : k <= nh := strictly_negative_part_high_ge imh k Hkn Hkhi.
    have [k1 [Hlok1 [Hk1nh [Hk1n Hk1d]]]] :=
      mul_neg_feasible_in_range i0 P m nh k iml Hm Hnhn Hknh Hklo Hkd.
    have Hk1mnz : - k1 <> 0 by lia.
    have Hk1f : mul_feasibleb i0 (interval_opp P) (- k1) Hk1mnz.
    { move: Hk1d => [d [HdP Hdk]].
      exact: (mul_feasibleb_witness_mag i0 P k1 d Hk1mnz HdP Hdk). }
    have Hnhk1 : - nh <= - k1 by lia.
    have Hk1lo : - k1 <= - lo by lia.
    have Hx'f := mul_snap_out_complete fuel i0 (interval_opp P) Hthr (- nh) (- lo) (- k1)
                   HnX Hk1mnz Hrange Hnhk1 Hk1lo Hk1f (strictly_positive_non_zero _ Hx'p).
    by move: Hx'f; rewrite Hf.
Qed.

(** ** The quadrant, on the canonical domain.

    [itv_canon_ad] is where an empty set has a best abstraction, so this is the
    form the join consumes. The three [forall F] hypotheses are the three facts
    about the inner solve step — decide, α, ⊥ — which
    [mul_solve_{pos,neg}_snap_{dec,is_alpha,bottom}] supply. *)
Lemma mul_refine_quadrant_is_alpha_canon
      (U : interval)
      (sH sF : interval -> interval -> interval -> interval)
      (H2 H1 i0 : interval) :
  (forall k, k ∈ γ[itv] H2 -> k <> 0) ->
  (forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] H1 -> c1 * c2 ∈ γ[itv] i0 ->
                 c1 ∈ γ[itv] (U)) ->
  (forall G, (forall k, k ∈ γ[itv] G -> k ∈ γ[itv] H1) ->
             forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] G -> c1 * c2 ∈ γ[itv] i0 ->
                           c2 ∈ γ[itv] (sH i0 H2 G)) ->
  (forall F, (forall k, k ∈ γ[itv] F -> k ∈ γ[itv] H2) ->
             (exists k, k ∈ γ[itv] F) ->
             (exists k, k ∈ mul_feasible_set i0 H1 F)
             \/ (forall k, k ∈ mul_feasible_set i0 H1 F -> False)) ->
  (forall F, (forall k, k ∈ γ[itv] F -> k ∈ γ[itv] H2) ->
             (exists k, k ∈ mul_feasible_set i0 H1 F) ->
             IsAlpha (A:=itv) (sF i0 H1 F) (mul_solve_set i0 H1 F)) ->
  (forall F, (forall k, k ∈ γ[itv] F -> k ∈ γ[itv] H2) ->
             (exists k, k ∈ γ[itv] F) ->
             (forall k, k ∈ mul_feasible_set i0 H1 F -> False) ->
             forall c, c ∈ γ[itv] (ZInterval.meet H1 (sF i0 H1 F)) -> False) ->
  IsAlpha (A:=itv_canon_ad) (mul_refine_quadrant U sH sF H2 H1 i0)
    {[ c1 | c1 ∈ γ[itv] H1 /\ exists c2, c2 ∈ γ[itv] H2 /\ c1 * c2 ∈ γ[itv] i0 ]}.
Proof.
  move=> Hnz2 HuF HsH Hdec Halpha Hbot.
  set H1' := ZInterval.meet H1 (U).
  have HH1'1 : forall k, k ∈ γ[itv] H1' -> k ∈ γ[itv] H1
    by move=> k /itv_meetE [].
  have Hclip : forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] H1 ->
                             c1 * c2 ∈ γ[itv] i0 -> c1 ∈ γ[itv] H1'
    by move=> c2 c1 Hc2 Hc1 Hprod; apply/itv_meetE; split=> //;
       exact: (HuF c2 c1 Hc2 Hc1 Hprod).
  set F := ZInterval.meet H2 (sH i0 H2 H1').
  have HFH2 : forall k, k ∈ γ[itv] F -> k ∈ γ[itv] H2 by move=> k /itv_meetE [].
  (* The quadrant set is inhabited, or provably not — decided by the scan. *)
  have Hfin : (exists c1 c2, c1 ∈ γ[itv] H1 /\ c2 ∈ γ[itv] H2 /\ c1 * c2 ∈ γ[itv] i0)
              \/ (forall c1 c2, c1 ∈ γ[itv] H1 -> c2 ∈ γ[itv] H2 ->
                                c1 * c2 ∈ γ[itv] i0 -> False).
  { case HnbF: (ZInterval.non_bottomb F).
    - have HexF : exists k, k ∈ γ[itv] F
        by apply/non_bottom_non_empty; apply/non_bottombP.
      case: (Hdec F HFH2 HexF) => [[k [HkF [d [HdH1 Hdk]]]]|Hno].
      + left. exists d, k. split=> //. split; [exact: HFH2|exact: Hdk].
      + right => c1 c2 Hc1 Hc2 Hprod. apply: (Hno c2). split; last by exists c1.
        apply/itv_meetE; split=> //.
        exact: (HsH H1' HH1'1 c2 c1 Hc2 (Hclip c2 c1 Hc2 Hc1 Hprod) Hprod).
    - right => c1 c2 Hc1 Hc2 Hprod.
      have : ZInterval.non_bottomb F.
      { apply/non_bottombP; apply/non_bottom_non_empty; exists c2.
        apply/itv_meetE; split=> //.
        exact: (HsH H1' HH1'1 c2 c1 Hc2 (Hclip c2 c1 Hc2 Hc1 Hprod) Hprod). }
      by rewrite HnbF. }
  case: Hfin => [Hex|Hno].
  - apply: is_alpha_itv_to_canon.
    exact: (mul_refine_quadrant_is_alpha U sH sF H2 H1 i0 Hnz2 HuF HsH Halpha Hex).
  - apply: is_alpha_canon_of_bottom.
    + apply: (mul_refine_quadrant_bottom U sH sF H2 H1 i0 Hbot Hno).
    + by move=> c [Hc1 [c2 [Hc2 Hprod]]]; exact: (Hno c c2 Hc1 Hc2 Hprod).
Qed.

(** *** The four instantiations.

    [sH] refines the multiplier, so it is picked by [H1]'s sign; [sF] solves
    over the refined multiplier [F ⊑ H2], so it is picked by [H2]'s. That is
    why the two below are indexed by [H2] and take [sH] as a parameter. *)
Lemma mul_quadrant_sH_pos (fuel : nat) (H2 H1 i0 : interval) :
  (forall k, k ∈ γ[itv] H1 -> 0 < k) ->
  forall G, (forall k, k ∈ γ[itv] G -> k ∈ γ[itv] H1) ->
  forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] G -> c1 * c2 ∈ γ[itv] i0 ->
    c2 ∈ γ[itv] (mul_scan_hull_pos fuel i0 H2 G).
Proof.
  move=> Hsgn G HG c2 c1 Hc2 Hc1 Hprod.
  apply: (mul_scan_hull_pos_covers fuel i0 H2 G c1 c2 (Hsgn c1 (HG c1 Hc1)) Hc1 Hc2).
  by rewrite Z.mul_comm.
Qed.

Lemma mul_quadrant_sH_neg (fuel : nat) (H2 H1 i0 : interval) :
  (forall k, k ∈ γ[itv] H1 -> k < 0) ->
  forall G, (forall k, k ∈ γ[itv] G -> k ∈ γ[itv] H1) ->
  forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] G -> c1 * c2 ∈ γ[itv] i0 ->
    c2 ∈ γ[itv] (mul_scan_hull_neg fuel i0 H2 G).
Proof.
  move=> Hsgn G HG c2 c1 Hc2 Hc1 Hprod.
  apply: (mul_scan_hull_neg_covers fuel i0 H2 G c1 c2 (Hsgn c1 (HG c1 Hc1)) Hc1 Hc2).
  by rewrite Z.mul_comm.
Qed.

Lemma mul_quadrant_pos2_is_alpha_canon (fuel : nat)
      (sH : interval -> interval -> interval -> interval) (H2 H1 i0 : interval) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] H2 -> 0 < k) ->
  (forall G, (forall k, k ∈ γ[itv] G -> k ∈ γ[itv] H1) ->
             forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] G -> c1 * c2 ∈ γ[itv] i0 ->
                           c2 ∈ γ[itv] (sH i0 H2 G)) ->
  IsAlpha (A:=itv_canon_ad)
    (mul_refine_quadrant (mul_div_hull_pos i0 H2) sH (mul_scan_hull_pos fuel) H2 H1 i0)
    {[ c1 | c1 ∈ γ[itv] H1 /\ exists c2, c2 ∈ γ[itv] H2 /\ c1 * c2 ∈ γ[itv] i0 ]}.
Proof.
  move=> Hfuel Hsgn HsH.
  apply: (mul_refine_quadrant_is_alpha_canon (mul_div_hull_pos i0 H2) sH
            (mul_scan_hull_pos fuel) H2 H1 i0
            (fun k Hk => ltac:(have := Hsgn k Hk; lia))
            (fun c2 c1 Hc2 _ Hprod =>
               mul_div_hull_pos_covers i0 H2 c2 c1 (Hsgn c2 Hc2) Hc2 Hprod)
            HsH).
  - move=> F HF HexF.
    exact: (mul_scan_hull_pos_dec fuel i0 H1 F Hfuel
              (fun k Hk => Hsgn k (HF k Hk)) HexF).
  - move=> F HF Hex.
    exact: (mul_scan_hull_pos_is_alpha fuel i0 H1 F Hfuel
              (fun k Hk => Hsgn k (HF k Hk)) Hex).
  - move=> F HF HexF Hno c Hc.
    exact: (mul_scan_hull_pos_bottom fuel i0 H1 F c Hfuel
              (fun k Hk => Hsgn k (HF k Hk)) HexF Hno Hc).
Qed.

Lemma mul_quadrant_neg2_is_alpha_canon (fuel : nat)
      (sH : interval -> interval -> interval -> interval) (H2 H1 i0 : interval) :
  (mul_snap_fuel_for i0 <= fuel)%nat ->
  (forall k, k ∈ γ[itv] H2 -> k < 0) ->
  (forall G, (forall k, k ∈ γ[itv] G -> k ∈ γ[itv] H1) ->
             forall c2 c1, c2 ∈ γ[itv] H2 -> c1 ∈ γ[itv] G -> c1 * c2 ∈ γ[itv] i0 ->
                           c2 ∈ γ[itv] (sH i0 H2 G)) ->
  IsAlpha (A:=itv_canon_ad)
    (mul_refine_quadrant (mul_div_hull_neg i0 H2) sH (mul_scan_hull_neg fuel) H2 H1 i0)
    {[ c1 | c1 ∈ γ[itv] H1 /\ exists c2, c2 ∈ γ[itv] H2 /\ c1 * c2 ∈ γ[itv] i0 ]}.
Proof.
  move=> Hfuel Hsgn HsH.
  apply: (mul_refine_quadrant_is_alpha_canon (mul_div_hull_neg i0 H2) sH
            (mul_scan_hull_neg fuel) H2 H1 i0
            (fun k Hk => ltac:(have := Hsgn k Hk; lia))
            (fun c2 c1 Hc2 _ Hprod =>
               mul_div_hull_neg_covers i0 H2 c2 c1 (Hsgn c2 Hc2) Hc2 Hprod)
            HsH).
  - move=> F HF HexF.
    exact: (mul_scan_hull_neg_dec fuel i0 H1 F Hfuel
              (fun k Hk => Hsgn k (HF k Hk)) HexF).
  - move=> F HF Hex.
    exact: (mul_scan_hull_neg_is_alpha fuel i0 H1 F Hfuel
              (fun k Hk => Hsgn k (HF k Hk)) Hex).
  - move=> F HF HexF Hno c Hc.
    exact: (mul_scan_hull_neg_bottom fuel i0 H1 F c Hfuel
              (fun k Hk => Hsgn k (HF k Hk)) HexF Hno Hc).
Qed.

(** ** The backward set, and the two small facts the join needs about it. *)
Lemma backward_mul_right_memE (S2 S1 S0 : ℘ Z) (c1 : Z) :
  c1 ∈ collecting_binary_backward_right Z.mul S2 S1 S0 <->
  c1 ∈ S1 /\ exists c2, c2 ∈ S2 /\ c2 * c1 ∈ S0.
Proof.
  split.
  - move=> H; unfold_set in H. move: H => [c2 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
    split=> //. exists c2; split=> //. by rewrite Heq.
  - move=> [Hc1 [c2 [Hc2 Hprod]]]. unfold_set.
    by exists c2, (c2 * c1); do 3 (split=> //).
Qed.

Lemma itv_singleton_memE (k c : Z) :
  c ∈ γ[itv] (ZInterval.singleton k) <-> c = k.
Proof.
  rewrite /ZInterval.singleton; split.
  - move=> [H1 H2]; move: H1 H2;
      rewrite /ZInterval.glb_gammab /ZInterval.lub_gammab; unfold_set; lia.
  - move=> ->; exact: gamma_itv_singleton.
Qed.

Lemma itv_singleton_is_alpha (k : Z) :
  IsAlpha (A:=itv) (ZInterval.singleton k) {[ c | c = k ]}.
Proof.
  apply: (is_alpha_set_equiv _ (γ[itv] (ZInterval.singleton k))).
  - split=> z Hz.
    + move: Hz => /itv_singleton_memE Hz. by unfold_set.
    + unfold_set in Hz. by apply/itv_singleton_memE.
  - apply: non_bottom_is_alpha_gamma. apply/non_bottom_non_empty.
    exists k. exact: gamma_itv_singleton.
Qed.

(** ** The four quadrants and the [c1 = 0] point, joined.

    The five pieces partition the backward set once the [mul_solve_is_top]
    guard is known false: [c1 = 0] is a solution exactly when [0 ∈ γ i1] and
    [0 ∈ γ i0] (some [c2] always exists, since [γ i2] is inhabited), and for
    [c1 ≠ 0] the partner is non-zero too — otherwise [c2 = 0] would put [0] in
    both [γ i2] and [γ i0] and fire the guard — so the two signs pick a
    quadrant. This is the soundness proof's case split, read backwards. *)
Lemma mul_quadrant_join_is_alpha (fuel : nat) (i2 i1 i0 : interval) :
  (mul_snap_fuel_for i0 <= fuel)%nat -> non_bottom i2 ->
  mul_solve_is_top i2 i0 = false ->
  IsAlpha (A:=itv_canon_ad) (mul_quadrant_join fuel i2 i1 i0)
    (collecting_binary_backward_right Z.mul (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hfuel Hnb2 Hguard.
  have [w2 Hw2] : exists c, c ∈ γ[itv] i2 by apply/non_bottom_non_empty.
  have Hn2s : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_negative_part i2) -> k < 0
    by move=> k /itv_strictly_negative_partE [_ H]; lia.
  have Hp2s : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_positive_part i2) -> 0 < k
    by move=> k /itv_strictly_positive_partE [_ H]; lia.
  have Hn1s : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) -> k < 0
    by move=> k /itv_strictly_negative_partE [_ H]; lia.
  have Hp1s : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1) -> 0 < k
    by move=> k /itv_strictly_positive_partE [_ H]; lia.
  have Hin1n : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) ->
                         k ∈ γ[itv] i1
    by move=> k /itv_strictly_negative_partE [].
  have Hin1p : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1) ->
                         k ∈ γ[itv] i1
    by move=> k /itv_strictly_positive_partE [].
  have Hin2n : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_negative_part i2) ->
                         k ∈ γ[itv] i2
    by move=> k /itv_strictly_negative_partE [].
  have Hin2p : forall k, k ∈ γ[itv] (ZInterval.itv_strictly_positive_part i2) ->
                         k ∈ γ[itv] i2
    by move=> k /itv_strictly_positive_partE [].
  (* the five sets, in the order the joins take them *)
  pose SZ : ℘ Z := {[ c | c = 0 /\ 0 ∈ γ[itv] i1 /\ 0 ∈ γ[itv] i0 ]}.
  pose SA : ℘ Z := {[ c1 | c1 ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) /\
        exists c2, c2 ∈ γ[itv] (ZInterval.itv_strictly_negative_part i2) /\
                   c1 * c2 ∈ γ[itv] i0 ]}.
  pose SB : ℘ Z := {[ c1 | c1 ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1) /\
        exists c2, c2 ∈ γ[itv] (ZInterval.itv_strictly_negative_part i2) /\
                   c1 * c2 ∈ γ[itv] i0 ]}.
  pose SC : ℘ Z := {[ c1 | c1 ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) /\
        exists c2, c2 ∈ γ[itv] (ZInterval.itv_strictly_positive_part i2) /\
                   c1 * c2 ∈ γ[itv] i0 ]}.
  pose SD : ℘ Z := {[ c1 | c1 ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1) /\
        exists c2, c2 ∈ γ[itv] (ZInterval.itv_strictly_positive_part i2) /\
                   c1 * c2 ∈ γ[itv] i0 ]}.
  rewrite /mul_quadrant_join.
  apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ SZ ((SA ∪ SB) ∪ (SC ∪ SD))).
  - (* the five pieces are the backward set *)
    split=> c Hc.
    + move: Hc => /backward_mul_right_memE [Hc1 [c2 [Hc2 Hprod]]].
      case: (Z.eq_dec c 0) => Hc0.
      * left. rewrite /SZ. unfold_set. split=> //. split; first by rewrite -Hc0.
        by move: Hprod; rewrite Hc0 Z.mul_0_r.
      * have Hc2n0 : c2 <> 0.
        { move=> Hz. move: Hguard. rewrite /mul_solve_is_top.
          have -> : itv_gammab i2 0 = true by apply/itv_gammaP; rewrite -Hz.
          have -> : itv_gammab i0 0 = true
            by apply/itv_gammaP; move: Hprod; rewrite Hz Z.mul_0_l.
          done. }
        right.
        have Hprod' : c * c2 ∈ γ[itv] i0 by rewrite Z.mul_comm.
        case: (Z_lt_dec 0 c2) => Hs2; case: (Z_lt_dec 0 c) => Hs1.
        -- right; right; rewrite /SD; unfold_set; split.
           ++ by apply/itv_strictly_positive_partE; split=> //; lia.
           ++ exists c2; split=> //.
              by apply/itv_strictly_positive_partE; split=> //; lia.
        -- right; left; rewrite /SC; unfold_set; split.
           ++ by apply/itv_strictly_negative_partE; split=> //; lia.
           ++ exists c2; split=> //.
              by apply/itv_strictly_positive_partE; split=> //; lia.
        -- left; right; rewrite /SB; unfold_set; split.
           ++ by apply/itv_strictly_positive_partE; split=> //; lia.
           ++ exists c2; split=> //.
              by apply/itv_strictly_negative_partE; split=> //; lia.
        -- left; left; rewrite /SA; unfold_set; split.
           ++ by apply/itv_strictly_negative_partE; split=> //; lia.
           ++ exists c2; split=> //.
              by apply/itv_strictly_negative_partE; split=> //; lia.
    + apply/backward_mul_right_memE.
      have Hq : forall (H2 H1 : interval),
          (forall k, k ∈ γ[itv] H1 -> k ∈ γ[itv] i1) ->
          (forall k, k ∈ γ[itv] H2 -> k ∈ γ[itv] i2) ->
          c ∈ {[ c1 | c1 ∈ γ[itv] H1 /\
                  exists c2, c2 ∈ γ[itv] H2 /\ c1 * c2 ∈ γ[itv] i0 ]} ->
          c ∈ γ[itv] i1 /\ exists c2, c2 ∈ γ[itv] i2 /\ c2 * c ∈ γ[itv] i0.
      { move=> H2 H1 Hs1 Hs2 Hcq. unfold_set in Hcq.
        move: Hcq => [Hc1 [c2 [Hc2 Hprod]]].
        split; first exact: Hs1. exists c2; split; first exact: Hs2.
        by rewrite Z.mul_comm. }
      case: Hc => [Hc|[[Hc|Hc]|[Hc|Hc]]].
      * rewrite /SZ in Hc. unfold_set in Hc. move: Hc => [Hc0 [Hi1 Hi0]].
        split; first by rewrite Hc0.
        exists w2; split=> //. by rewrite Hc0 Z.mul_0_r.
      * exact: (Hq _ _ Hin1n Hin2n Hc).
      * exact: (Hq _ _ Hin1p Hin2n Hc).
      * exact: (Hq _ _ Hin1n Hin2p Hc).
      * exact: (Hq _ _ Hin1p Hin2p Hc).
  - (* the [c1 = 0] point *)
    case Hz: (itv_gammab i1 0 && itv_gammab i0 0).
    + move: Hz => /andP [Hz1 Hz0].
      move: (Hz1) => /itv_gammaP Hz1'. move: (Hz0) => /itv_gammaP Hz0'.
      apply: is_alpha_itv_to_canon.
      apply: (is_alpha_set_equiv _ {[ c | c = 0 ]}).
      * split=> z Hz'; rewrite /SZ; unfold_set in Hz'; unfold_set;
          first by split.
        by move: Hz' => [H _].
      * exact: itv_singleton_is_alpha.
    + apply: is_alpha_canon_of_bottom; first by [].
      move=> c Hc. rewrite /SZ in Hc. unfold_set in Hc.
      move: Hc => [_ [Hi1 Hi0]].
      move: Hz.
      have -> : itv_gammab i1 0 = true by apply/itv_gammaP.
      have -> : itv_gammab i0 0 = true by apply/itv_gammaP.
      done.
  - (* the four quadrants *)
    apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ (SA ∪ SB) (SC ∪ SD));
      first by split=> z Hz.
    + apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ SA SB);
        first by split=> z Hz.
      * apply: (mul_quadrant_neg2_is_alpha_canon fuel _ _ _ i0 Hfuel Hn2s).
        exact: (mul_quadrant_sH_neg fuel _ _ i0 Hn1s).
      * apply: (mul_quadrant_neg2_is_alpha_canon fuel _ _ _ i0 Hfuel Hn2s).
        exact: (mul_quadrant_sH_pos fuel _ _ i0 Hp1s).
    + apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ SC SD);
        first by split=> z Hz.
      * apply: (mul_quadrant_pos2_is_alpha_canon fuel _ _ _ i0 Hfuel Hp2s).
        exact: (mul_quadrant_sH_neg fuel _ _ i0 Hn1s).
      * apply: (mul_quadrant_pos2_is_alpha_canon fuel _ _ _ i0 Hfuel Hp2s).
        exact: (mul_quadrant_sH_pos fuel _ _ i0 Hp1s).
Qed.

(** ** Best, at any fuel that covers the scan ranges.

    The [⊤] branch is exact for a reason that has nothing to do with the snap:
    when [0 ∈ γ i2] and [0 ∈ γ i0] every [c1] has the partner [c2 = 0], so the
    backward set is all of [γ i1] and returning [i1] is best.

    The other branch is the join above, read on [itv_canon_ad] — legitimate
    because the two domains share the carrier *and* γ, so [MostPrecise] is
    literally the same proposition on both. *)
Lemma backward_interval_mul_right_unopt_at_most_precise
      (fuel : nat) (i2 i1 i0 : nb_interval) :
  (mul_snap_fuel_for (`i0) <= fuel)%nat ->
  MostPrecise (A:=itv) (backward_interval_mul_right_unopt_at fuel i2 i1 i0)
    (collecting_binary_backward_right Z.mul
       (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)).
Proof.
  move: i2 i1 i0 => [i2 Hn2] [i1 Hn1] [i0 Hn0] Hfuel.
  rewrite /backward_interval_mul_right_unopt_at.
  cbn [proj1_sig] in Hfuel. cbn [proj1_sig].
  case Hg: (mul_solve_is_top i2 i0).
  - (* [c2 = 0] admits every [c1]: nothing is learned, and that is exact *)
    move: Hg; rewrite /mul_solve_is_top => /andP [Hz2 Hz0].
    move: (Hz2) => /itv_gammaP Hz2'. move: (Hz0) => /itv_gammaP Hz0'.
    apply: (is_alpha_is_most_precise (A:=itv)).
    rewrite /refine_by; cbn [proj1_sig].
    apply: (is_alpha_set_equiv _ (γ[itv] (ZInterval.meet i1 itv_top))).
    + split=> c Hc.
      * apply/backward_mul_right_memE.
        move: Hc => /itv_meetE [Hc1 _]. split=> //.
        by exists 0; split.
      * move: Hc => /backward_mul_right_memE [Hc1 _].
        by apply/itv_meetE; split.
    + apply: non_bottom_is_alpha_gamma.
      apply/non_bottom_non_empty.
      have [c Hc] : exists c, c ∈ γ[itv] i1 by apply/non_bottom_non_empty.
      exists c. by apply/itv_meetE; split.
  - apply: (is_alpha_is_most_precise (A:=itv_canon_ad)).
    exact: (mul_quadrant_join_is_alpha fuel i2 i1 i0 Hfuel Hn2 Hg).
Qed.


(** Sound at *every* fuel, which is the point of the snap's design: the scans
    only ever step over a magnitude they have just found infeasible, so
    stopping early can lose precision but never soundness. Nothing below
    mentions the fuel except to pass it along. *)
Lemma backward_interval_mul_right_unopt_at_sound (fuel : nat) :
  ternary_overapproximation nbitv nbitv nbitv itv
    (backward_interval_mul_right_unopt_at fuel)
    (collecting_binary_backward_right Z.mul).
Proof.
  (* [γ[nbitv]] only reduces to [γ[itv]] on an explicit pair. *)
  move=> [i2 Hn2] [i1 Hn1] [i0 Hn0] c1 Hc1.
  rewrite /backward_interval_mul_right_unopt_at; cbn [proj1_sig].
  unfold_set in Hc1.
  move: Hc1 => [c2 [c0 [Hc2 [Hin1 [Hc0 Heq]]]]].
  case Hg: (mul_solve_is_top i2 i0).
  (* [c2 = 0] admits every [c1], so nothing is learned and the operand
     survives untouched. *)
  { rewrite /refine_by; cbn [proj1_sig]. apply/itv_meetE; by split. }
  move: Hg; rewrite /mul_solve_is_top => Hg.
  have Hprod : c1 * c2 ∈ γ[itv] i0 by rewrite Z.mul_comm Heq.
  rewrite /mul_quadrant_join.
  case: (Z.eq_dec c1 0) => Hc10.
  (* The [c1 = 0] point, which the four quadrants cannot reach. *)
  { apply: itv_join_pb_memI; left.
    have -> : itv_gammab i1 0 = true by apply/itv_gammaP; rewrite -Hc10.
    have -> : itv_gammab i0 0 = true
      by apply/itv_gammaP; move: Hc0; rewrite -Heq Hc10 Z.mul_0_r.
    rewrite Hc10 /=. exact: gamma_itv_singleton. }
  (* Otherwise [c2 <> 0] too: [c2 = 0] would force [c0 = 0], putting [0] in
     both [γ i2] and [γ i0] and firing the guard. *)
  have Hc2n0 : c2 <> 0.
  { move=> Hz. move: Heq. rewrite Hz Z.mul_0_l => Hc00. move: Hg.
    have -> : itv_gammab i2 0 = true by apply/itv_gammaP; rewrite -Hz.
    have -> : itv_gammab i0 0 = true by apply/itv_gammaP; rewrite Hc00.
    done. }
  (* Each operand lands in the half of its own sign; the quadrant they pick
     out is the one that has to cover [c1]. *)
  have Hp2 := mem_strictly_positive_part i2 c2 Hc2.
  have Hn2' := mem_strictly_negative_part i2 c2 Hc2.
  have Hp1 := mem_strictly_positive_part i1 c1 Hin1.
  have Hn1' := mem_strictly_negative_part i1 c1 Hin1.
  (* [Heq] read the other way round: [c2] is a partner of [c1]. *)
  have Hprod' : c2 * c1 ∈ γ[itv] i0 by rewrite Heq.
  apply: itv_join_pb_memI; right.
  case: (Z_lt_dec 0 c2) => Hs2; case: (Z_lt_dec 0 c1) => Hs1.
  - apply: itv_join_pb_memI; right. apply: itv_join_pb_memI; right.
    apply: (mul_refine_quadrant_sound _ _ _ _ _ _ c2 c1 (Hp2 Hs2) (Hp1 Hs1)).
    + exact: (mul_div_hull_pos_covers _ _ c2 c1 Hs2 (Hp2 Hs2) Hprod).
    + move=> G HG.
      exact: (mul_scan_hull_pos_covers _ _ _ G c1 c2 Hs1 HG (Hp2 Hs2) Hprod').
    + move=> F HF.
      exact: (mul_scan_hull_pos_covers _ _ _ _ c2 c1 Hs2 HF (Hp1 Hs1) Hprod).
  - have Hs1' : c1 < 0 by lia.
    apply: itv_join_pb_memI; right. apply: itv_join_pb_memI; left.
    apply: (mul_refine_quadrant_sound _ _ _ _ _ _ c2 c1 (Hp2 Hs2) (Hn1' Hs1')).
    + exact: (mul_div_hull_pos_covers _ _ c2 c1 Hs2 (Hp2 Hs2) Hprod).
    + move=> G HG.
      exact: (mul_scan_hull_neg_covers _ _ _ G c1 c2 Hs1' HG (Hp2 Hs2) Hprod').
    + move=> F HF.
      exact: (mul_scan_hull_pos_covers _ _ _ _ c2 c1 Hs2 HF (Hn1' Hs1') Hprod).
  - have Hs2' : c2 < 0 by lia.
    apply: itv_join_pb_memI; left. apply: itv_join_pb_memI; right.
    apply: (mul_refine_quadrant_sound _ _ _ _ _ _ c2 c1 (Hn2' Hs2') (Hp1 Hs1)).
    + exact: (mul_div_hull_neg_covers _ _ c2 c1 Hs2' (Hn2' Hs2') Hprod).
    + move=> G HG.
      exact: (mul_scan_hull_pos_covers _ _ _ G c1 c2 Hs1 HG (Hn2' Hs2') Hprod').
    + move=> F HF.
      exact: (mul_scan_hull_neg_covers _ _ _ _ c2 c1 Hs2' HF (Hp1 Hs1) Hprod).
  - have Hs2' : c2 < 0 by lia. have Hs1' : c1 < 0 by lia.
    apply: itv_join_pb_memI; left. apply: itv_join_pb_memI; left.
    apply: (mul_refine_quadrant_sound _ _ _ _ _ _ c2 c1 (Hn2' Hs2') (Hn1' Hs1')).
    + exact: (mul_div_hull_neg_covers _ _ c2 c1 Hs2' (Hn2' Hs2') Hprod).
    + move=> G HG.
      exact: (mul_scan_hull_neg_covers _ _ _ G c1 c2 Hs1' HG (Hn2' Hs2') Hprod').
    + move=> F HF.
      exact: (mul_scan_hull_neg_covers _ _ _ _ c2 c1 Hs2' HF (Hn1' Hs1') Hprod).
Qed.

Lemma backward_interval_mul_right_unopt_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_mul_right_unopt
    (collecting_binary_backward_right Z.mul).
Proof. exact: (backward_interval_mul_right_unopt_at_sound mul_snap_fuel). Qed.

(** The left refinement is the right one on the swapped operands; the
    only thing to check is that the two collecting semantics agree,
    which is [collecting_binary_backward_left_comm] at [Z.mul_comm]. *)
Lemma backward_interval_mul_left_unopt_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_mul_left_unopt
    (collecting_binary_backward_left Z.mul).
Proof.
  move=> i2 i1 i0.
  rewrite /Overapproximates (collecting_binary_backward_left_comm Z.mul Z.mul_comm).
  exact: (backward_interval_mul_right_unopt_sound i1 i2 i0).
Qed.


(** * The optimized transfer functions equal the unoptimized ones.

    [backward_interval_mul_right] skips the meet when the solve set is
    [⊤] (returning the incoming operand unchanged); the unoptimized
    [backward_interval_mul_right_unopt] performs that meet, which is the
    identity on [⊤]. The two are thus equal by case on the guard, and
    the soundness lemmas above carry over directly. *)

Lemma backward_interval_mul_right_eq (i2 i1 i0 : nb_interval) :
  backward_interval_mul_right i2 i1 i0 = backward_interval_mul_right_unopt i2 i1 i0.
Proof.
  move: i1 => [[i1l i1h] Hi1].
  destruct i1l as [|i1l]; destruct i1h as [|i1h].
  all: rewrite /backward_interval_mul_right /backward_interval_mul_right_unopt
              /backward_interval_mul_right_unopt_at /refine_by;
        case: (mul_solve_is_top (`i2) (`i0));
        [by rewrite /ZInterval.meet /= | by []].
Qed.

Lemma backward_interval_mul_left_eq (i2 i1 i0 : nb_interval) :
  backward_interval_mul_left i2 i1 i0 = backward_interval_mul_left_unopt i2 i1 i0.
Proof.
  rewrite /backward_interval_mul_left /backward_interval_mul_left_unopt
          backward_interval_mul_right_eq. done.
Qed.

(** Soundness of the optimized versions, by equality with the unoptimized
    ones. *)
Lemma backward_interval_mul_right_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_mul_right
    (collecting_binary_backward_right Z.mul).
Proof.
  move=> i2 i1 i0. rewrite /Overapproximates
    (backward_interval_mul_right_eq i2 i1 i0).
  exact: (backward_interval_mul_right_unopt_sound i2 i1 i0).
Qed.

Lemma backward_interval_mul_left_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_mul_left
    (collecting_binary_backward_left Z.mul).
Proof.
  move=> i2 i1 i0. rewrite /Overapproximates
    (backward_interval_mul_left_eq i2 i1 i0).
  exact: (backward_interval_mul_left_unopt_sound i2 i1 i0).
Qed.


(** * Precision: sound, not exact, and best only relative to a budget.

    There *was* a divisibility loss here, and there is not any more. It was
    an artefact of the solve step, which returned the truncated-quotient set
    rather than the solve set
    [T = {c1 | ∃ c2 ∈ γi2, c0 ∈ γi0, c2·c1 = c0}]. Inward rounding returns
    [T]'s hull, so [2 * c1 = 1] reports ⊥
    ([backward_interval_mul_divisibility_reported]) and finite bounds tighten
    ([backward_interval_mul_inward_low_bound]).

    One source of loss survives, and it is structural rather than
    arithmetic. [T] is a union of blocks; its hull is exact; but refining by
    [meet i1] re-admits hull-only points, since
    [hull(γi1 ∩ hull(T)) ≠ hull(γi1 ∩ T)] when [T] is non-convex —
    [i2 = [2,4]], [i0 = [8,8]] give [T = {2,4}] ([3 ∤ 8]), and with
    [i1 = [3,5]] the meet yields [[3,4]] while the true best is [[4,4]].
    [backward_interval_mul_not_best] is that box.

    Measured, the change takes backward mul from 133 860 loose boxes to
    50 052 over the 753 571 boxes in [[-6,6]³], with 0 unsound; refining the
    other operand first — the quot dividend's repair, which drops exactly the
    blocks that miss [γ i1] — takes it to 4 224, and snapping the endpoint
    multipliers to ones that actually have a multiple in [γ i0] takes it to
    0. *)

(** The operands' non-bottomness is now part of their type, so the
    examples below have to supply it. [nb i] is [i] with that proof found
    by [lia] (or by [done], for the [Top] bounds where [non_bottom] is
    [True]). *)
Local Definition nbI (i : interval) (H : non_bottom i) : nb_interval := exist _ i H.
Local Notation nb i := (nbI i ltac:(by simpl; try lia)) (only parsing).

(** The divisibility loss is gone, and this pins it. [2 * c1 = 1] has no
    solution, and the block says so on the nose: [[⌈1/2⌉, ⌊1/2⌋] = [1,0]], a
    γ-empty interval, so the refinement reports the contradiction. The old
    [backward_interval_mul_not_exact] lived here, with the answer [[0,0]].

    Nothing about divisibility had to be *expressed* to get this. The
    backward solve set is [{c1 | c1 * c2 ∈ γ i0}] and the existential over
    [c0] absorbs the divisibility; it was [interval_quot] — the hull of
    [{c0 ÷ c2}], rounded *outward* — that could not see it. *)
Example backward_interval_mul_divisibility_reported :
  backward_interval_mul_right_unopt
    (nb (WithTop.NotTop 2, WithTop.NotTop 2)) (nb itv_top)
    (nb (WithTop.NotTop 1, WithTop.NotTop 1))
  = ZInterval.bottom.
Proof. reflexivity. Qed.

(** And the systematic off-by-one at every finite bound, which is the same
    change seen away from any divisibility question: [c1 * 3 ∈ [10,20]]
    forces [c1 >= 4], where [interval_quot] answered [10 ÷ 3 = 3]. *)
Example backward_interval_mul_inward_low_bound :
  backward_interval_mul_right_unopt
    (nb (WithTop.NotTop 3, WithTop.NotTop 3)) (nb itv_top)
    (nb (WithTop.NotTop 10, WithTop.NotTop 20))
  = (WithTop.NotTop 4, WithTop.NotTop 6).
Proof. reflexivity. Qed.

(** The two "not best" examples that used to sit here have moved below
    [backward_interval_mul_right_best], as
    [backward_interval_mul_not_best_at_fuel_0] and
    [backward_interval_mul_not_best_at_default_fuel]. They now measure the
    shipped function against the *exhaustive* one, which the theorem says is
    best, so they no longer carry a hand-rolled divisibility argument — and
    they need the theorem to be in scope. *)

(** "Never grows the operand" is no longer one meet away. Under the quadrant
    split the result is a nest of [join_possibly_bottom]s over four
    [mul_refine_quadrant]s, and each of those meets with a *sign half* of the
    operand rather than with the operand itself. So the bound is assembled:
    every quadrant is [⊑] its half, every half is [⊑] the operand, and the
    join of things below the operand stays below it.

    The one place care is needed is the γ-empty branches. [⊑[itv]] is
    componentwise and never notices γ-emptiness, so [ZInterval.bottom ⊑ i1]
    is plainly *false* — at [i1 = [5,5]] it asks [5 <= 1]. It is never needed:
    [join_possibly_bottom] discards a γ-empty left argument outright, so the
    left obligation only has to hold when that side is non-bottom. Hence the
    asymmetry in [itv_join_pb_lower_bound] — guarded on the left, plain on the
    right. The four quadrants meet the plain form anyway (a meet is
    componentwise below its left argument whether or not it is γ-empty); it is
    the [c1 = 0] point, [ZInterval.bottom] when its guard fails, that needs
    the guard. *)

(** Generic, and duplicated: [join_possibly_bottom_lower_bound] in
    [ZIntervalTheory.v] is the unguarded form of this, and this one belongs
    there too. Kept local for now, as [itv_join_pb_memI] above already is. *)
Lemma itv_join_pb_lower_bound (A B C : interval) :
  (ZInterval.non_bottomb A -> A ⊑[itv] C) -> B ⊑[itv] C ->
  ZInterval.join_possibly_bottom A B ⊑[itv] C.
Proof.
  move=> HA HB. rewrite /ZInterval.join_possibly_bottom.
  case HnA: (ZInterval.non_bottomb A); last exact: HB.
  case: (ZInterval.non_bottomb B); last exact: (HA HnA).
  rewrite itv_join_eq_al_join. by apply: join_lub; [exact: (HA HnA)|exact: HB].
Qed.

(** A singleton sits below every interval containing its point: the two
    inclusion tests and the two membership tests are the same [Z.leb]s. *)
Lemma itv_singleton_lower_bound (i : interval) (k : Z) :
  itv_gammab i k -> ZInterval.singleton k ⊑[itv] i.
Proof.
  move: i => [l h] H. apply/is_includedP. move: H.
  rewrite /itv_gammab /ZInterval.is_included /ZInterval.singleton
          /ZInterval.glb_gammab /ZInterval.lub_gammab.
  by case: l; case: h.
Qed.

(** Each sign half is a meet against a fixed side, so it never grows. *)
Lemma itv_strictly_positive_part_lower_bound (i : interval) :
  ZInterval.itv_strictly_positive_part i ⊑[itv] i.
Proof. rewrite itv_strictly_positive_part_meetE. exact: itv_meet_lower_bound_l. Qed.

Lemma itv_strictly_negative_part_lower_bound (i : interval) :
  ZInterval.itv_strictly_negative_part i ⊑[itv] i.
Proof. rewrite itv_strictly_negative_part_meetE. exact: itv_meet_lower_bound_l. Qed.

(** A quadrant is a meet with [H1] on the outside — deliberately outside the
    [non_bottomb F] guard, which is exactly what makes this hold with no
    hypothesis on the solve steps. *)
Lemma mul_refine_quadrant_lower_bound
    (U : interval)
    (sH sF : interval -> interval -> interval -> interval)
    (H2 H1 i0 : interval) :
  mul_refine_quadrant U sH sF H2 H1 i0 ⊑[itv] H1.
Proof. rewrite /mul_refine_quadrant. exact: itv_meet_lower_bound_l. Qed.

(** …and composing with the half gives the bound against the whole operand,
    which is the form the join needs. *)
Lemma mul_refine_quadrant_lower_bound_pos
    (U : interval)
    (sH sF : interval -> interval -> interval -> interval)
    (H2 i1 i0 : interval) :
  mul_refine_quadrant U sH sF H2 (ZInterval.itv_strictly_positive_part i1) i0
    ⊑[itv] i1.
Proof.
  etransitivity; first exact: mul_refine_quadrant_lower_bound.
  exact: itv_strictly_positive_part_lower_bound.
Qed.

Lemma mul_refine_quadrant_lower_bound_neg
    (U : interval)
    (sH sF : interval -> interval -> interval -> interval)
    (H2 i1 i0 : interval) :
  mul_refine_quadrant U sH sF H2 (ZInterval.itv_strictly_negative_part i1) i0
    ⊑[itv] i1.
Proof.
  etransitivity; first exact: mul_refine_quadrant_lower_bound.
  exact: itv_strictly_negative_part_lower_bound.
Qed.

Lemma mul_quadrant_join_lower_bound (fuel : nat) (i2 i1 i0 : interval) :
  mul_quadrant_join fuel i2 i1 i0 ⊑[itv] i1.
Proof.
  rewrite /mul_quadrant_join.
  apply: itv_join_pb_lower_bound.
  (* The [c1 = 0] point. When its guard fails the branch is [bottom], which
     the join discards, so the guard hypothesis is vacuous. *)
  - case Hz: (itv_gammab i1 0 && itv_gammab i0 0); last by [].
    move=> _. move: Hz => /andP [Hz1 _]. exact: itv_singleton_lower_bound.
  (* The four quadrants, each below the half it meets with. *)
  - apply: itv_join_pb_lower_bound.
    + move=> _. apply: itv_join_pb_lower_bound; last first.
      * exact: mul_refine_quadrant_lower_bound_pos.
      * move=> _. exact: mul_refine_quadrant_lower_bound_neg.
    + apply: itv_join_pb_lower_bound; last first.
      * exact: mul_refine_quadrant_lower_bound_pos.
      * move=> _. exact: mul_refine_quadrant_lower_bound_neg.
Qed.

(** The optimized right refinement returns the incoming operand unchanged in
    the [mul_solve_is_top] branch (still a lower bound of itself), and the
    quadrant join in the other. The left refinement is the right one on the
    swapped operands, so it meets with [i2] and needs nothing new. *)
Lemma backward_interval_mul_right_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_mul_right i2 i1 i0 ⊑[itv] (`i1).
Proof.
  rewrite /backward_interval_mul_right.
  case: (mul_solve_is_top (`i2) (`i0)); first by reflexivity.
  exact: mul_quadrant_join_lower_bound.
Qed.

Lemma backward_interval_mul_left_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_mul_left i2 i1 i0 ⊑[itv] (`i2).
Proof.
  rewrite /backward_interval_mul_left.
  exact: backward_interval_mul_right_lower_bound.
Qed.

(** The same for the [_unopt] pair, which the generic calculus below is
    instantiated at. It used to be one [itv_meet_lower_bound_l] — the whole
    function was a meet — and now differs from the optimized form only in the
    [mul_solve_is_top] branch, where the meet against [itv_top] survives. *)
Lemma backward_interval_mul_right_unopt_at_lower_bound
    (fuel : nat) (i2 i1 i0 : nb_interval) :
  backward_interval_mul_right_unopt_at fuel i2 i1 i0 ⊑[itv] (`i1).
Proof.
  rewrite /backward_interval_mul_right_unopt_at.
  case: (mul_solve_is_top (`i2) (`i0));
    last exact: mul_quadrant_join_lower_bound.
  rewrite /refine_by. exact: itv_meet_lower_bound_l.
Qed.

Lemma backward_interval_mul_right_unopt_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_mul_right_unopt i2 i1 i0 ⊑[itv] (`i1).
Proof. exact: backward_interval_mul_right_unopt_at_lower_bound. Qed.

Lemma backward_interval_mul_left_unopt_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_mul_left_unopt i2 i1 i0 ⊑[itv] (`i2).
Proof.
  rewrite /backward_interval_mul_left_unopt.
  exact: backward_interval_mul_right_unopt_lower_bound.
Qed.

(** The optimized interface equals the unoptimized one: both are
    [impl_backward_itv] of a pair of component functions, and the pairs agree
    ([backward_interval_mul_{left,right}_eq]). The packaging itself no longer
    differs between the two — the guard used to bypass it and can no longer
    ([ZIntervalBackwardOps.v] says why). *)
Lemma impl_backward_interval_mul_eq (i2 i1 i0 : nb_interval) :
  impl_backward_interval_mul i2 i1 i0 = impl_backward_interval_mul_unopt i2 i1 i0.
Proof.
  rewrite /impl_backward_interval_mul /impl_backward_interval_mul_unopt
          /impl_backward_itv
          (backward_interval_mul_left_eq i2 i1 i0)
          (backward_interval_mul_right_eq i2 i1 i0).
  by [].
Qed.

(** Backward mul is sound and provably not best ([backward_interval_mul_not_best]
    above), so [_overapproximation] is the strongest form available — and its
    being the strongest is now visible in the statement rather than only in the
    surrounding prose. *)
Lemma impl_backward_interval_mul_unopt_overapproximation :
  backward_itv_overapproximation
    (collecting_binary_backward_left Z.mul) (collecting_binary_backward_right Z.mul)
    impl_backward_interval_mul_unopt.
Proof.
  apply: (impl_backward_itv_overapproximation nbitv
            backward_interval_mul_left_unopt backward_interval_mul_right_unopt _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.mul)).
  - exact: backward_interval_mul_left_unopt_lower_bound.
  - exact: backward_interval_mul_right_unopt_lower_bound.
  - exact: backward_interval_mul_left_unopt_sound.
  - exact: backward_interval_mul_right_unopt_sound.
Qed.

Lemma impl_backward_interval_mul_overapproximation :
  backward_itv_overapproximation
    (collecting_binary_backward_left Z.mul) (collecting_binary_backward_right Z.mul)
    impl_backward_interval_mul.
Proof.
  apply: (impl_backward_itv_overapproximation nbitv
            backward_interval_mul_left backward_interval_mul_right _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.mul)).
  - exact: backward_interval_mul_left_lower_bound.
  - exact: backward_interval_mul_right_lower_bound.
  - exact: backward_interval_mul_left_sound.
  - exact: backward_interval_mul_right_sound.
Qed.

(** * Best.

    [backward_interval_mul_not_best_at_default_fuel] above rules out stating
    this on the shipped three-ary function, so it is stated two ways instead:
    unconditionally on the *exhaustive* form, whose fuel is computed from the
    operand, and conditionally on the shipped one.

    [_exhaustive] is theorem-land only and **must not be extracted**:
    [mul_snap_fuel_for] is a [Z.to_nat] of an operand magnitude, which is
    exactly the value position [ocaml/extraction/PrimitiveExtraction.v] keeps
    [nat = int] out of. It is not a second algorithm — it is
    [backward_interval_mul_right_unopt_at] at a fuel that always covers, so the
    "sufficient fuel and the two agree" bridge is the same lemma instantiated
    twice rather than a separate proof. *)
Definition backward_interval_mul_right_exhaustive (i2 i1 i0 : nb_interval) : interval :=
  backward_interval_mul_right_unopt_at (mul_snap_fuel_for (`i0)) i2 i1 i0.

Definition backward_interval_mul_left_exhaustive (i2 i1 i0 : nb_interval) : interval :=
  backward_interval_mul_right_exhaustive i1 i2 i0.

Theorem backward_interval_mul_right_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_mul_right_exhaustive
    (collecting_binary_backward_right Z.mul).
Proof.
  move=> i2 i1 i0.
  exact: (backward_interval_mul_right_unopt_at_most_precise _ i2 i1 i0
            (Nat.le_refl _)).
Qed.

(** [Z.mul] is commutative, so the left refinement is the right one on the
    swapped operands — and the fuel is computed from [i0], which does not
    move. *)
Theorem backward_interval_mul_left_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_mul_left_exhaustive
    (collecting_binary_backward_left Z.mul).
Proof.
  move=> i2 i1 i0.
  apply: (most_precise_set_equiv _ _ _
            (symmetry (collecting_binary_backward_left_comm Z.mul Z.mul_comm _ _ _))).
  exact: (backward_interval_mul_right_best i1 i2 i0).
Qed.

(** …and the shipped function, whenever its budget happens to cover. The side
    condition is not vacuous — [backward_interval_mul_not_best_at_default_fuel]
    is a box that violates it — but it holds on everything the sweep measures,
    which is why that sweep reports 0 loose. *)
Corollary backward_interval_mul_right_most_precise_at_default_fuel
      (i2 i1 i0 : nb_interval) :
  (mul_snap_fuel_for (`i0) <= mul_snap_fuel)%nat ->
  MostPrecise (A:=itv) (backward_interval_mul_right i2 i1 i0)
    (collecting_binary_backward_right Z.mul
       (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)).
Proof.
  move=> Hfuel.
  rewrite (backward_interval_mul_right_eq i2 i1 i0)
          /backward_interval_mul_right_unopt.
  exact: (backward_interval_mul_right_unopt_at_most_precise mul_snap_fuel i2 i1 i0
            Hfuel).
Qed.

(** ** The fuel is a policy, and these two boxes are why the side condition
    above is not vacuous.

    Both are stated against [backward_interval_mul_right_exhaustive], which
    [backward_interval_mul_right_best] says *is* the best abstraction. So
    "not best at this budget" costs no divisibility argument of its own: were
    the budgeted answer best too, its own optimality would force
    [γ budgeted ⊆ γ exhaustive], and one point refutes that.

    Both witnesses have had to be replaced, and by the same mechanism twice.
    Presizing the scan range in [mul_refine_quadrant] closed
    [[2,5] × [1,6] = [5,5]] at fuel [0] and
    [[129,1024] × [1,2000] = [1024,1024]] at [mul_snap_fuel]; quotient
    blocking then closed the replacement for the second,
    [[0,139] × [-2,138] = [139,139]], which now needs about [23] jumps where
    it used to need [139] unit steps. Each improvement to the scan pushes the
    boundary out, and a witness needs a [γ i0] whose divisors are sparse over
    a window *wider* than the budget can cross — which is why the surviving
    one puts a prime singleton in [i0]. Feasibility is not monotone in [c2]: an
    unconditionally exact backward [Z.mul] would factor integers, and so the
    budget is a policy and "best" is relative to it. *)
Local Lemma not_most_precise_of_point (a b : interval) (S : ℘ Z) (k : Z) :
  MostPrecise (A:=itv) b S -> k ∈ γ[itv] a -> ~ (k ∈ γ[itv] b) ->
  ~ MostPrecise (A:=itv) a S.
Proof.
  move=> [HbO _] Hka Hkb [_ HaU].
  apply: Hkb. exact: (HaU b HbO k Hka).
Qed.

Local Definition mul_nb0_i2 : nb_interval :=
  nb (WithTop.NotTop (-5), WithTop.NotTop 0).
Local Definition mul_nb0_i1 : nb_interval :=
  nb (WithTop.NotTop (-3), WithTop.NotTop 0).
Local Definition mul_nb0_i0 : nb_interval :=
  nb (WithTop.NotTop 5, WithTop.NotTop 5).

(** Evaluate into named facts and let the proofs [rewrite] syntactically:
    asking *unification* to reconcile a computed scan term with a literal
    does not return at [mul_snap_fuel]. *)
Local Fact mul_nb0_budgeted :
  backward_interval_mul_right_unopt_at 0 mul_nb0_i2 mul_nb0_i1 mul_nb0_i0
  = (WithTop.NotTop (-2), WithTop.NotTop (-1)).
Proof. vm_compute. reflexivity. Qed.

Local Fact mul_nb0_exhaustive :
  backward_interval_mul_right_exhaustive mul_nb0_i2 mul_nb0_i1 mul_nb0_i0
  = (WithTop.NotTop (-1), WithTop.NotTop (-1)).
Proof. vm_compute. reflexivity. Qed.

(** At fuel [0] both scans are the identity, so this is the unsnapped
    function: the multiplier half [[-5,-1]] has [B(-2) = [-2,-3]] γ-empty
    ([2 ∤ 5]) and its ends still leak into the hull. *)
Example backward_interval_mul_not_best_at_fuel_0 :
  ~ MostPrecise (A:=itv)
      (backward_interval_mul_right_unopt_at 0 mul_nb0_i2 mul_nb0_i1 mul_nb0_i0)
      (collecting_binary_backward_right Z.mul
         (γ[nbitv] mul_nb0_i2) (γ[nbitv] mul_nb0_i1) (γ[nbitv] mul_nb0_i0)).
Proof.
  apply: (not_most_precise_of_point _
            (backward_interval_mul_right_exhaustive mul_nb0_i2 mul_nb0_i1 mul_nb0_i0)
            _ (-2)).
  - exact: (backward_interval_mul_right_best mul_nb0_i2 mul_nb0_i1 mul_nb0_i0).
  - rewrite mul_nb0_budgeted. by apply/itv_gammaP.
  - rewrite mul_nb0_exhaustive. by move=> /itv_gammaP.
Qed.

Local Definition mul_nbf_i2 : nb_interval :=
  nb (WithTop.NotTop 0, WithTop.NotTop 53406121).
Local Definition mul_nbf_i1 : nb_interval :=
  nb (WithTop.NotTop (-2), WithTop.NotTop 53406120).
Local Definition mul_nbf_i0 : nb_interval :=
  nb (WithTop.NotTop 53406121, WithTop.NotTop 53406121).

Local Fact mul_nbf_budgeted :
  backward_interval_mul_right mul_nbf_i2 mul_nbf_i1 mul_nbf_i0
  = (WithTop.NotTop 1, WithTop.NotTop 3259).
Proof. vm_compute. reflexivity. Qed.

(** ** Why the exhaustive value is not computed here.

    The obvious proof runs [backward_interval_mul_right_exhaustive] and reads
    off [[1,1]]. That call carries [mul_snap_fuel_for i0 = Z.to_nat (n+1)] — a
    **unary** [nat] of 53 million constructors — which [vm_compute] builds and
    [Qed] then builds again: together 4.8 s and 3 GB, on a file that otherwise
    compiles in 3.4 s.

    None of it is needed. [MostPrecise] carries [UpperBoundInPrecision]: a most
    precise abstraction is below *every* sound one. So it is enough to exhibit
    one sound interval that misses the leaked point, and [[1,1]] is sound
    because [n] is prime — which trial division to [√n] settles in 7 307 steps
    instead of 53 million. Nothing here mentions the exhaustive scan at all. *)

(** No divisor of [n] at or above [d], up to [√n]. Stops as soon as [d²]
    passes [n], so the [fuel] only has to cover [√n - d]. *)
Fixpoint nodiv (fuel : nat) (d n : Z) : bool :=
  match fuel with
  | O => true
  | S k =>
      if n <? d * d then true
      else if Z.eqb (Z.modulo n d) 0 then false
      else nodiv k (d + 1) n
  end.

Lemma nodiv_sound (fuel : nat) (d n e : Z) :
  0 < d -> d <= e -> e * e <= n -> e - d < Z.of_nat fuel ->
  nodiv fuel d n = true -> Z.modulo n e <> 0.
Proof.
  move: d e. elim: fuel => [|k IH] d e Hd Hde Hen Hf; first by move: Hf => /=; lia.
  rewrite /=; case Hsq: (n <? d * d).
  { move/Z.ltb_lt in Hsq. nia. }
  case Hm: (Z.eqb (Z.modulo n d) 0) => // Hrec.
  case: (Z.eq_dec e d) => [->|Hne]; first by move/Z.eqb_neq in Hm.
  apply: (IH (d + 1) e); [lia|lia|lia| |exact: Hrec].
  move: Hf; rewrite Nat2Z.inj_succ; lia.
Qed.

Local Fact mul_nbf_nodiv : nodiv 7400 2 53406121 = true.
Proof. vm_compute. reflexivity. Qed.

(** [53 406 121] is prime, so the only partner-carrying [c1] is [1]: the
    product is positive and [c2] is non-negative, so both factors are
    positive; a second factor would put a divisor at or below [√n]. *)
Local Fact mul_nbf_only_one (c2 c1 : Z) :
  0 <= c2 <= 53406121 -> -2 <= c1 <= 53406120 ->
  c2 * c1 = 53406121 -> c1 = 1.
Proof.
  move=> [Hc2l Hc2h] [Hc1l Hc1h] Hmul.
  have Hc1p : 0 < c1 by nia.
  have Hc2p : 0 < c2 by nia.
  case: (Z.eq_dec c1 1) => [//|Hne].
  have Hc1ge : 2 <= c1 by lia.
  have Hc2ge : 2 <= c2 by nia.
  set e := Z.min c1 c2.
  have Hege : 2 <= e by rewrite /e; lia.
  have Hesq : e * e <= 53406121 by rewrite /e; nia.
  have Hebound : e < 7402 by nia.
  have Hmod : Z.modulo 53406121 e = 0.
  { rewrite -Hmul /e; case: (Z.min_spec c1 c2) => [[_ ->]|[_ ->]].
    - by rewrite Z.mod_mul; lia.
    - by rewrite Z.mul_comm Z.mod_mul; lia. }
  by have := nodiv_sound 7400 2 53406121 e ltac:(lia) Hege Hesq
                ltac:(rewrite /=; lia) mul_nbf_nodiv.
Qed.

(** [[1,1]] is sound for the solve set: every [c1] with a partner is [1]. *)
Local Fact mul_nbf_one_sound :
  Overapproximates (A:=itv) (WithTop.NotTop 1, WithTop.NotTop 1)
    (collecting_binary_backward_right Z.mul
       (γ[nbitv] mul_nbf_i2) (γ[nbitv] mul_nbf_i1) (γ[nbitv] mul_nbf_i0)).
Proof.
  move=> c1 [c2 [c0 [Hc2 [Hc1 [Hc0 Hmul]]]]].
  rewrite gamma_nbitv_gamma_itv in Hc2 Hc1 Hc0.
  rewrite /mul_nbf_i2 /mul_nbf_i1 /mul_nbf_i0 in Hc2 Hc1 Hc0.
  have Hc2l := gamma_itv_low _ _ _ Hc2.
  have Hc2h := gamma_itv_high _ _ _ Hc2.
  have Hc1l := gamma_itv_low _ _ _ Hc1.
  have Hc1h := gamma_itv_high _ _ _ Hc1.
  have Hc0l := gamma_itv_low _ _ _ Hc0.
  have Hc0h := gamma_itv_high _ _ _ Hc0.
  have Hc1eq : c1 = 1.
  { apply: (mul_nbf_only_one c2 c1); [lia|lia|]. by rewrite Hmul; lia. }
  by apply/itv_gammaP; rewrite Hc1eq.
Qed.

(** And the shipped function, at [mul_snap_fuel]. [53 406 121] is prime, so
    the only [c1] with a partner is [1] ([c2 = 53 406 121]); the clip narrows
    the multiplier half to a window of that many candidates, and the scan
    crosses a window of magnitude [m] in about [2.12√m] steps — here about
    [15 500], more than the budget of [8192], so it stops inside the run of
    non-divisors and leaks a [3].

    It is the smallest box of its family: [i0 = [n,n]], [i2 = [0,n]],
    [i1 = [-2,n-1]], found by driving the extracted function over every prime
    below it (nothing in [[2, 53 406 121)] is loose). The family has moved three
    times now, each because the scans got stronger: [n = 139] (unit stepping,
    fuel 64), [n = 4357] (quotient blocking, fuel 64), [n = 3 343 699] (block
    length gating, fuel 2048), and now here (fuel 8192). The move used to cost
    compile time too — the witness grows as fuel² and the exhaustive value was
    read off by running the scan at [Z.to_nat (n+1)] — but nothing here
    evaluates that any more; see [mul_nbf_one_sound]. *)
Example backward_interval_mul_not_best_at_default_fuel :
  ~ MostPrecise (A:=itv)
      (backward_interval_mul_right mul_nbf_i2 mul_nbf_i1 mul_nbf_i0)
      (collecting_binary_backward_right Z.mul
         (γ[nbitv] mul_nbf_i2) (γ[nbitv] mul_nbf_i1) (γ[nbitv] mul_nbf_i0)).
(** The whole proof is [UpperBoundInPrecision]: a most precise abstraction is
    below *every* sound one, [[1,1]] is sound ([mul_nbf_one_sound]), and the
    shipped answer holds [3]. So [MostPrecise] of the shipped answer would put
    [3] inside [[1,1]].

    **No scan term reaches [apply:] or the kernel**, which is what keeps this
    cheap: [mul_nbf_budgeted] turns the shipped answer into a pair of bounds
    before it is used, and the exhaustive scan never appears. Two traps here,
    both measured. Handing [apply:] a scan term makes it evaluate by
    conversion — 13.8 s of this file's 16.5, at a witness twelve times smaller
    than today's. And closing with a [/itv_gammaP] view on a hypothesis whose
    type still mentions the scan costs 33.8 s, where [gamma_itv_high] on the
    same hypothesis is free. Same lesson as [mul_nb0_budgeted] above. *)
Proof.
  move=> [_ Hopt].
  have Hsub := Hopt _ mul_nbf_one_sound.
  have H3 : (3 : Z) ∈ γ[itv] (backward_interval_mul_right
                                mul_nbf_i2 mul_nbf_i1 mul_nbf_i0).
  { rewrite mul_nbf_budgeted; by apply/itv_gammaP. }
  have H1 : (3 : Z) ∈ γ[itv] (WithTop.NotTop 1, WithTop.NotTop 1) := Hsub _ H3.
  have := gamma_itv_high _ _ _ H1. lia.
Qed.

Lemma backward_interval_mul_right_exhaustive_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_mul_right_exhaustive i2 i1 i0 ⊑[itv] (`i1).
Proof. exact: backward_interval_mul_right_unopt_at_lower_bound. Qed.

Lemma backward_interval_mul_left_exhaustive_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_mul_left_exhaustive i2 i1 i0 ⊑[itv] (`i2).
Proof. exact: backward_interval_mul_right_exhaustive_lower_bound. Qed.

(** The packaged pair, at the strongest of the three interface statements.
    [most_precise2] pins ⊥-detection down exactly: [nbitv] has no bottom
    element, so no [NotBot] answer can be [MostPrecise] of an empty backward
    set, and reaching it therefore says that [Bot] comes back **exactly** when
    [x * y = z] is unsatisfiable. The guard is the total one — [Z.mul] is
    defined everywhere, so [collecting_binary_backward_empty_iff] applies
    where quot needs its partial variant. *)
Definition impl_backward_interval_mul_exhaustive :=
  impl_backward_itv backward_interval_mul_left_exhaustive
                    backward_interval_mul_right_exhaustive.

Lemma impl_backward_interval_mul_exhaustive_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.mul) (collecting_binary_backward_right Z.mul)
    impl_backward_interval_mul_exhaustive.
Proof.
  apply: (impl_backward_itv_most_precise nbitv
            backward_interval_mul_left_exhaustive backward_interval_mul_right_exhaustive
            _ _ (@collecting_binary_backward_empty_iff _ _ _ Z.mul)).
  - exact: backward_interval_mul_left_exhaustive_lower_bound.
  - exact: backward_interval_mul_right_exhaustive_lower_bound.
  - exact: backward_interval_mul_left_best.
  - exact: backward_interval_mul_right_best.
Qed.


(** * The interface at work. *)

Local Notation N := WithTop.NotTop.

(** [[3,3] * x = [7,9]] pins [x] down to [[3,3]] — only [3 * 3 = 9] lands in
    the window, and [3 * 2 = 6] does not. The outward-rounded solve step used
    to answer [[2,3]] here. *)
Example backward_mul_refines :
  view (impl_backward_interval_mul (nb (N 3, N 3)) (nb itv_top) (nb (N 7, N 9)))
  = Some (None, Some (N 3, N 3)).
Proof. reflexivity. Qed.

(** The zero guard. [0 * x] can be [0] for any [x], so nothing at all is
    learned — and in particular the result is *not* [interval_quot],
    which would have answered [ZInterval.bottom] here and been unsound. *)
Example backward_mul_zero_learns_nothing :
  view (impl_backward_interval_mul (nb (N 0, N 0)) (nb (N 3, N 8)) (nb (N 0, N 0)))
  = Some (None, None).
Proof. reflexivity. Qed.

(** With [0] excluded from the result, [c2 = 0] becomes impossible, the
    divisor is sanitized, and the left operand loses its zero.

    Both components are now *exactly* best. The right one is [[2,3]]:
    [1 * c2 = 12] needs [c2 = 12], which [[0,10]] does not contain. The block
    at the far endpoint [c2 = 10] is [[⌈12/10⌉, ⌊12/10⌋] = [2,1]], γ-empty,
    and it is dropping out of the hull that raises the low bound. The left one
    is [[4,6]]: the true set is [{4,6}] — [y = 3] gives [x = 4], [y = 2] gives
    [x = 6], and [y = 1] would need [x = 12]. Getting [6] rather than [10] for
    the high bound is the quadrant refinement, which cuts [y] to [[2,3]]
    *before* solving for [x], so the hull is taken over [B(2) = [6,6]] and
    [B(3) = [4,4]] and never sees [y = 1]. Outward rounding answered [None]
    here — nothing learned — and inward rounding alone answered [[4,10]]. *)
Example backward_mul_excludes_zero :
  view (impl_backward_interval_mul (nb (N 0, N 10)) (nb (N 1, N 3)) (nb (N 12, N 12)))
  = Some (Some (N 4, N 6), Some (N 2, N 3)).
Proof. reflexivity. Qed.

(** Hoisting ⊥ at work. [2 * x = 1] has no solution, and now *both*
    refinements say so: the right one is the γ-empty [[1,0]], where outward
    rounding used to answer [[0,0]] and a caller reading only that component
    would have come away believing [x = 0]. The hoisting is still what makes
    the step [Bot], but it is no longer repairing a one-sided blind spot. *)
Example backward_mul_one_sided_emptiness_is_hoisted :
  backward_interval_mul_right (nb (N 2, N 2)) (nb itv_top) (nb (N 1, N 1))
  = (N 1, N 0)
  /\ impl_backward_interval_mul (nb (N 2, N 2)) (nb itv_top) (nb (N 1, N 1))
     = WithBottom.Bot.
Proof. split; reflexivity. Qed.
