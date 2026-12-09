(* ShiftBackwardTheory.v - backward (refinement) transfer functions for
   [Z.shiftl] and [Z.shiftr] on the ZInterval single-value abstraction. The
   computational side is [BackwardShiftOps.v]; the forward direction is
   [ShiftTheory.v].

   STATUS: backward shiftl, shiftr, both operands: **best**, and with no fuel
   and no scan -- the one backward operation here that is closed form on both
   sides ([backward_interval_shift{l,r}_{value,count}_best],
   [impl_backward_interval_shift{l,r}_most_precise]).

   The *capped* pair -- what is extracted, and what [ZIntervalTransferAPI.Backward.shiftl]/[shiftr]
   are -- is sound on both operands unconditionally
   ([impl_backward_interval_shift{l,r}_capped_over]) and equal to the pair
   above, hence best, when each sign half's count interval is within the
   limit for its direction ([count_in_shiftl_range];
   [impl_backward_interval_shift{l,r}_capped_uncapped]).
   Last section of this file.

   Both refinements meet inside each sign half of the count and join
   afterwards, the way [interval_quot_solve_divisor_split] does. That is
   load-bearing: within a half the count interval is *exact*, so the count
   side is [join_possibly_bottom_most_precise] and nothing more, and the value
   side -- whose solve set is a union of preimage blocks with gaps, exactly
   the [Z.quot] dividend situation -- gets [itv_meet_is_alpha_covered]
   directly. Meeting after the join would instead need the feasible-count set
   proved convex across the sign boundary.

   α-completeness is not on the table, and that is a ceiling rather than a
   missing proof: see [backward_shiftl_not_alpha_complete] at the end, whose
   three-element witness turns on [(-3) >> 2 = -1]. *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
From FastExtraction Require Import ZPrimitives.
Require Import Quadrivalent.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.ZIntervalOps.
Require Import Transfer_function.ZInterval.BackwardShiftOps.
Require Import Transfer_function.ZInterval.BackwardInterfaceTheory.
Require Import Transfer_function.ZInterval.OppTheory.
Require Import Transfer_function.ZInterval.ShiftTheory.
(* For [join_possibly_bottom_{is_alpha_canon,most_precise}]. Both are generic
   -- nothing about division enters -- and both want promoting to
   [ZIntervalTheory.v] next to [join_possibly_bottom_is_alpha_canon_gen],
   which proves them, and [join_possibly_bottom_lower_bound], which is already
   there. [MulBackwardTheory.v:2968] records the same complaint about its own
   copy. *)
Require Import Transfer_function.ZInterval.QuotBackwardTheory.
Open Scope Z_scope.

(** * Division, as the two inequalities the preimage needs.

    Both are the [iff] strengthening of a stdlib one-way lemma; the converse
    is [Z.mul_div_le] resp. its companion, and neither is worth a case split
    at the use site. *)
Lemma Z_le_div_iff (a b q : Z) : 0 < b -> (q <= a / b <-> b * q <= a).
Proof.
  move=> Hb; split=> H.
  - have := Z.mul_div_le a b Hb. nia.
  - exact: Z.div_le_lower_bound.
Qed.

Lemma Z_div_lt_iff (a b q : Z) : 0 < b -> (a / b < q <-> a < b * q).
Proof.
  move=> Hb; split=> H.
  - have := Z.mul_succ_div_gt a b Hb. nia.
  - exact: Z.div_lt_upper_bound.
Qed.

(** * The preimage endpoints.

    [shiftl_pre_lo l n] is [ceil (l / 2^n)] when [0 <= n] and [l * 2^(-n)]
    when [n < 0] — one expression at both signs, which is what
    [- Z.shiftr (- l) n] buys. The high end has no such collapse. *)
Lemma shiftl_pre_lo_iff (l n c : Z) : shiftl_pre_lo l n <= c <-> l <= Z.shiftl c n.
Proof.
  rewrite /shiftl_pre_lo.
  case: (Z_le_gt_dec 0 n) => Hn.
  - have Hp : 0 < 2 ^ n by apply: Z.pow_pos_nonneg; lia.
    rewrite (Z.shiftr_div_pow2 _ n Hn) (Z.shiftl_mul_pow2 c n Hn).
    have := Z_le_div_iff (- l) (2 ^ n) (- c) Hp. lia.
  - have Hn' : n <= 0 by lia.
    have Hp : 0 < 2 ^ (- n) by apply: Z.pow_pos_nonneg; lia.
    rewrite -Z.shiftl_opp_r (Z.shiftl_mul_pow2 (- l) (- n) ltac:(lia))
            (Z.shiftl_div_pow2 c n Hn').
    have := Z_le_div_iff c (2 ^ (- n)) l Hp. lia.
Qed.

Lemma shiftl_pre_hi_iff (h n c : Z) : c <= shiftl_pre_hi h n <-> Z.shiftl c n <= h.
Proof.
  rewrite /shiftl_pre_hi.
  case: Z.leb_spec => Hn.
  - have Hp : 0 < 2 ^ n by apply: Z.pow_pos_nonneg; lia.
    rewrite (Z.shiftr_div_pow2 _ n Hn) (Z.shiftl_mul_pow2 c n Hn).
    have := Z_le_div_iff h (2 ^ n) c Hp. lia.
  - have Hn' : n <= 0 by lia.
    have Hp : 0 < 2 ^ (- n) by apply: Z.pow_pos_nonneg; lia.
    rewrite (Z.shiftl_mul_pow2 (h + 1) (- n) ltac:(lia)) (Z.shiftl_div_pow2 c n Hn').
    have := Z_div_lt_iff c (2 ^ (- n)) (h + 1) Hp. lia.
Qed.

(** * Division by a negative, as the same two inequalities.

    [Z.div] floors at either sign, so a negative divisor is the positive case
    with both arguments negated ([Z.div_opp_opp]); stating that once keeps the
    sign dispatch in the region lemmas free of division reasoning. *)
Lemma Z_div_neg (a b : Z) : a / b = (- a) / (- b).
Proof. by rewrite Zdiv_opp_opp. Qed.

Lemma Z_le_div_neg_iff (a b q : Z) : b < 0 -> (q <= a / b <-> a <= b * q).
Proof.
  move=> Hb. rewrite Z_div_neg.
  have := Z_le_div_iff (- a) (- b) q ltac:(lia). lia.
Qed.

(** [log2_ge b] is the least [e >= 0] with [b <= 2^e]. *)
Lemma log2_ge_spec (b e : Z) : 0 <= e -> (b <= 2 ^ e <-> log2_ge b <= e).
Proof.
  move=> He. rewrite /log2_ge.
  case: (Z_lt_le_dec 1 b) => Hb.
  - rewrite /log2_positive.
    have H1 : 0 < b - 1 by lia.
    have := Z.log2_lt_pow2 (b - 1) e H1. lia.
  - have H2 := Z.pow_le_mono_r 2 0 e ltac:(lia) He.
    rewrite Z.pow_0_r in H2. lia.
Qed.

Lemma log2_le_spec (a e : Z) : 0 < a -> (2 ^ e <= a <-> e <= Z.log2 a).
Proof. move=> Ha. exact: Z.log2_le_pow2. Qed.

(** * The three exponent regions.

    Each says: at a non-negative exponent [e], membership in the computed
    region is exactly the constraint. The [Top] cases are separate and
    unconditional — an infinite bound makes its constraint vacuous. *)
Lemma pow_le_region_fin (x y e : Z) : 0 <= e ->
  (e ∈ γ[itv] (pow_le_region (WithTop.NotTop x) (WithTop.NotTop y))
   <-> x * 2 ^ e <= y).
Proof.
  move=> He.
  have Hp : 0 < 2 ^ e by apply: Z.pow_pos_nonneg; lia.
  rewrite /pow_le_region.
  case: (Z_lt_le_dec 0 x) => Hx.
  - case: (Z_lt_le_dec y x) => Hyx.
    + split; first by unfold_set; simpl; lia.
      have : x <= x * 2 ^ e by nia. lia.
    + rewrite /= /log2_positive /fdiv_non_zero.
      have Hd : 0 < y / x by apply: Z.div_str_pos; lia.
      have E := log2_le_spec (y / x) e Hd.
      have F := Z_le_div_iff y x (2 ^ e) ltac:(lia).
      split.
      * move=> Hm. have He' : e <= Z.log2 (y / x) by move: Hm; unfold_set; simpl; lia.
        have : 2 ^ e <= y / x by apply/E. lia.
      * move=> Hle. unfold_set; simpl.
        have : 2 ^ e <= y / x by apply/F; lia.
        move/E. lia.
  - case: (Z_lt_le_dec x 0) => Hx'.
    + case: Z.leb_spec => Hxy.
      * split=> [_|_]; last by unfold_set.
        have : x * 2 ^ e <= x by nia. lia.
      * rewrite /= /cdiv_non_zero.
        have E := log2_ge_spec (- ((- y) / x)) e He.
        have F : (- ((- y) / x) <= 2 ^ e) <-> x * 2 ^ e <= y.
        { have := Z_le_div_neg_iff (- y) x (- (2 ^ e)) ltac:(lia). lia. }
        split.
        -- move=> Hm. apply/F. apply/E. by move: Hm; unfold_set; simpl; lia.
        -- move=> Hle. unfold_set; simpl. have := (proj1 E ((proj2 F) Hle)). lia.
    + have Hx0 : x = 0 by lia.
      rewrite Hx0. case: Z.ltb_spec => Hy.
      * split; first by unfold_set; simpl; lia.
        lia.
      * split=> [_|_]; last by unfold_set.
        lia.
Qed.

Lemma pow_le_region_topl (Y : WithTop.with_top Z) (e : Z) :
  e ∈ γ[itv] (pow_le_region WithTop.Top Y).
Proof. by rewrite /pow_le_region; case: Y => [|y]; unfold_set. Qed.

Lemma pow_le_region_topr (X : WithTop.with_top Z) (e : Z) :
  e ∈ γ[itv] (pow_le_region X WithTop.Top).
Proof. by rewrite /pow_le_region; case: X => [|x]; unfold_set. Qed.

Lemma pow_ge_region_topl (Y : WithTop.with_top Z) (e : Z) :
  e ∈ γ[itv] (pow_ge_region WithTop.Top Y).
Proof. by rewrite /pow_ge_region; case: Y => [|y]; unfold_set. Qed.

Lemma pow_ge_region_topr (X : WithTop.with_top Z) (e : Z) :
  e ∈ γ[itv] (pow_ge_region X WithTop.Top).
Proof. by rewrite /pow_ge_region; case: X => [|x]; unfold_set. Qed.

Lemma pow_ge_region_fin (x y e : Z) : 0 <= e ->
  (e ∈ γ[itv] (pow_ge_region (WithTop.NotTop x) (WithTop.NotTop y))
   <-> y <= x * 2 ^ e).
Proof.
  move=> He.
  have Hp : 0 < 2 ^ e by apply: Z.pow_pos_nonneg; lia.
  rewrite /pow_ge_region.
  case: (Z_lt_le_dec 0 x) => Hx.
  - case: Z.leb_spec => Hy.
    + split=> [_|_]; last by unfold_set.
      have : 0 < x * 2 ^ e by nia. lia.
    + rewrite /= /cdiv_non_zero.
      have E := log2_ge_spec (- ((- y) / x)) e He.
      have F : (- ((- y) / x) <= 2 ^ e) <-> y <= x * 2 ^ e.
      { have := Z_le_div_iff (- y) x (- (2 ^ e)) ltac:(lia). lia. }
      split.
      * move=> Hm. apply/F. apply/E. by move: Hm; unfold_set; simpl; lia.
      * move=> Hle. unfold_set; simpl. have := (proj1 E ((proj2 F) Hle)). lia.
  - case: (Z_lt_le_dec x 0) => Hx'.
    + have G := Z_le_div_neg_iff y x (2 ^ e) Hx'.
      rewrite /= /fdiv_non_zero.
      case: (Z_lt_le_dec _ 1) => Hd.
      * split; first by unfold_set; simpl; lia.
        move=> Hle. exfalso. have : 2 ^ e <= y / x by apply/G. lia.
      * rewrite /log2_positive.
        have Hd0 : 0 < y / x by lia.
        have E := log2_le_spec (y / x) e Hd0.
        split.
        -- move=> Hm. apply/G. apply/E. by move: Hm; unfold_set; simpl; lia.
        -- move=> Hle. unfold_set; simpl. have := (proj1 E ((proj2 G) Hle)). lia.
    + have Hx0 : x = 0 by lia.
      rewrite Hx0. case: Z.ltb_spec => Hy.
      * split; first by unfold_set; simpl; lia.
        lia.
      * split=> [_|_]; last by unfold_set.
        lia.
Qed.

(** The spec form. The [right] branch's [0] *is* [Z.log2] there
    ([Z.log2_nonpos]), so the sumbool collapses; [BackwardShiftOps.v] says why
    it cannot be dropped from the executable version. *)
Lemma pow_dvd_region_E (L0 H0 : WithTop.with_top Z) :
  pow_dvd_region L0 H0 =
  match L0, H0 with
  | WithTop.Top, _ | _, WithTop.Top => itv_top
  | WithTop.NotTop l, WithTop.NotTop h =>
      if andb (l <=? 0) (0 <=? h) then itv_top
      else (WithTop.Top, WithTop.NotTop (Z.log2 (Z.lxor (l - 1) h)))
  end.
Proof.
  case: L0 => [|l]; case: H0 => [|h] //.
  rewrite /pow_dvd_region. case: (andb (l <=? 0) (0 <=? h)) => //.
  case: (Z_lt_le_dec 0 (Z.lxor (l - 1) h)) => H //.
  by rewrite (Z.log2_nonpos _ H).
Qed.

(** * The divisibility region.

    [[l,h]] contains a multiple of [2^e] iff [floor (h / 2^e)] exceeds
    [floor ((l-1) / 2^e)] — iff [l-1] and [h] differ in some bit at index [e]
    or above, which is [2^e <= Z.lxor (l-1) h]. Taking [Z.log2] of both sides
    is the closed form, and it is the same highest-differing-bit idiom
    [max_lor_free] uses.

    The sign condition is what keeps that [Z.lxor] non-negative, and it costs
    nothing: an interval straddling zero contains [0], which is a multiple of
    every [2^e], so the constraint is vacuous there and never reaches here. *)
Lemma dvd_xor_iff (l h e : Z) : 0 <= e -> l <= h -> (0 < l \/ h < 0) ->
  ((l - 1) / 2 ^ e < h / 2 ^ e <-> e <= Z.log2 (Z.lxor (l - 1) h)).
Proof.
  move=> He Hlh Hsign.
  have Hp : 0 < 2 ^ e by apply: Z.pow_pos_nonneg; lia.
  have Hnn : 0 <= Z.lxor (l - 1) h.
  { apply/Z.lxor_nonneg. case: Hsign => H; split=> ?; lia. }
  have Hpos : 0 < Z.lxor (l - 1) h.
  { have Hne : Z.lxor (l - 1) h <> 0.
    { move=> /Z.lxor_eq_0_iff. lia. }
    lia. }
  have E := Z.log2_le_pow2 (Z.lxor (l - 1) h) e Hpos.
  rewrite -E.
  have Hshift : Z.lxor (l - 1) h / 2 ^ e = Z.lxor ((l - 1) / 2 ^ e) (h / 2 ^ e).
  { by rewrite -!(Z.shiftr_div_pow2 _ e He) Z.shiftr_lxor. }
  have Hfl : (l - 1) / 2 ^ e <= h / 2 ^ e by apply: Z.div_le_mono; lia.
  split.
  - move=> Hlt.
    have Hq : Z.lxor (l - 1) h / 2 ^ e <> 0.
    { rewrite Hshift => /Z.lxor_eq_0_iff. lia. }
    case: (Z_lt_le_dec (Z.lxor (l - 1) h) (2 ^ e)) => HX //.
    exfalso. apply: Hq. apply: Z.div_small. lia.
  - move=> Hle.
    have Hq : 1 <= Z.lxor (l - 1) h / 2 ^ e by apply/Z_le_div_iff; lia.
    have Hq' : Z.lxor ((l - 1) / 2 ^ e) (h / 2 ^ e) <> 0 by rewrite -Hshift; lia.
    have : (l - 1) / 2 ^ e <> h / 2 ^ e.
    { move=> Eq. apply: Hq'. by apply/Z.lxor_eq_0_iff. }
    lia.
Qed.

Lemma pow_dvd_region_fin (l h e : Z) : 0 <= e -> l <= h ->
  (e ∈ γ[itv] (pow_dvd_region (WithTop.NotTop l) (WithTop.NotTop h))
   <-> exists m, l <= m * 2 ^ e <= h).
Proof.
  move=> He Hlh.
  have Hp : 0 < 2 ^ e by apply: Z.pow_pos_nonneg; lia.
  (* The existential is a comparison of two floors. *)
  have Hex : (exists m, l <= m * 2 ^ e <= h) <-> (l - 1) / 2 ^ e < h / 2 ^ e.
  { split.
    - move=> [m [Hm1 Hm2]].
      have H1 : (l - 1) / 2 ^ e < m by apply/Z_div_lt_iff; lia.
      have H2 : m <= h / 2 ^ e by apply/Z_le_div_iff; lia.
      lia.
    - move=> Hlt. exists (h / 2 ^ e).
      have H1 := Z_div_lt_iff (l - 1) (2 ^ e) (h / 2 ^ e) Hp.
      have H2 := Z_le_div_iff h (2 ^ e) (h / 2 ^ e) Hp.
      lia. }
  rewrite pow_dvd_region_E Hex.
  case: (Z.leb_spec l 0) => Hl; case: (Z.leb_spec 0 h) => Hh; cbn [andb].
  - split=> [_|_]; last by unfold_set.
    have H1 : (l - 1) / 2 ^ e < 0 by apply/Z_div_lt_iff; lia.
    have H2 : 0 <= h / 2 ^ e by apply/Z_le_div_iff; lia.
    lia.
  - rewrite (dvd_xor_iff l h e He Hlh ltac:(by right; lia)).
    by split; unfold_set; simpl; lia.
  - rewrite (dvd_xor_iff l h e He Hlh ltac:(by left; lia)).
    by split; unfold_set; simpl; lia.
  - lia.
Qed.

(** * The preimage as an interval, and the three bound comparisons.

    At a fixed count the preimage of [i0] is an interval and the two endpoint
    lemmas make it exact, so feasibility of a count is non-emptiness of one
    meet. The three bridges below are that meet's three non-trivial bound
    comparisons, each rewritten into the form its region lemma proves. *)
Definition shiftl_pre_lob (L0 : WithTop.with_top Z) (n : Z) : WithTop.with_top Z :=
  match L0 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop l => WithTop.NotTop (shiftl_pre_lo l n)
  end.

Definition shiftl_pre_hib (H0 : WithTop.with_top Z) (n : Z) : WithTop.with_top Z :=
  match H0 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop h => WithTop.NotTop (shiftl_pre_hi h n)
  end.

Definition shiftl_preimage_itv (i0 : interval) (n : Z) : interval :=
  (shiftl_pre_lob (fst i0) n, shiftl_pre_hib (snd i0) n).

Lemma shiftl_preimage_itvE (i0 : interval) (n c : Z) :
  c ∈ γ[itv] (shiftl_preimage_itv i0 n) <-> Z.shiftl c n ∈ γ[itv] i0.
Proof.
  have Hlo := shiftl_pre_lo_iff; have Hhi := shiftl_pre_hi_iff.
  case: i0 => [[|l] [|h]]; rewrite /shiftl_preimage_itv /shiftl_pre_lob /shiftl_pre_hib /=;
    split; unfold_set; simpl; try tauto.
  all: by rewrite ?Hlo ?Hhi; tauto.
Qed.

Lemma shiftl_feasible_meet (i2 i0 : interval) (n : Z) :
  (exists c, c ∈ γ[itv] i2 /\ Z.shiftl c n ∈ γ[itv] i0)
  <-> non_bottom (ZInterval.meet i2 (shiftl_preimage_itv i0 n)).
Proof.
  split.
  - move=> [c [H2 H0]]. apply/non_bottom_non_empty. exists c.
    apply/itv_meetE. split=> //. by apply/shiftl_preimage_itvE.
  - move=> /non_bottom_non_empty [c /itv_meetE [H2 H0]].
    exists c; split=> //. by apply/shiftl_preimage_itvE.
Qed.

Lemma shiftl_pre_lo_le (l c e : Z) : 0 <= e ->
  (shiftl_pre_lo l e <= c <-> l <= c * 2 ^ e).
Proof. by move=> He; rewrite shiftl_pre_lo_iff (Z.shiftl_mul_pow2 c e He). Qed.

Lemma shiftl_pre_hi_ge (h c e : Z) : 0 <= e ->
  (c <= shiftl_pre_hi h e <-> c * 2 ^ e <= h).
Proof. by move=> He; rewrite shiftl_pre_hi_iff (Z.shiftl_mul_pow2 c e He). Qed.

Lemma shiftl_pre_lo_le_hi (l h e : Z) : 0 <= e ->
  (shiftl_pre_lo l e <= shiftl_pre_hi h e <-> exists m, l <= m * 2 ^ e <= h).
Proof.
  move=> He; split.
  - move=> Hle. exists (shiftl_pre_hi h e). split.
    + apply/(shiftl_pre_lo_le l _ e He). exact: Hle.
    + apply/(shiftl_pre_hi_ge h _ e He). lia.
  - move=> [m [H1 H2]].
    have Ha : shiftl_pre_lo l e <= m by apply/(shiftl_pre_lo_le l m e He).
    have Hb : m <= shiftl_pre_hi h e by apply/(shiftl_pre_hi_ge h m e He).
    lia.
Qed.

(** * The meet, one bound comparison at a time.

    [non_bottom (meet A B)] is four comparisons, and three of them are exactly
    the three regions. Decomposing here is what keeps the feasibility proof to
    three four-case lemmas rather than one sixteen-case bash. *)
Definition bnd_le (l h : WithTop.with_top Z) : Prop :=
  match l, h with
  | WithTop.Top, _ | _, WithTop.Top => True
  | WithTop.NotTop a, WithTop.NotTop b => a <= b
  end.

Lemma non_bottom_bnd_le (i : interval) : non_bottom i <-> bnd_le (fst i) (snd i).
Proof. by case: i => [[|l] [|h]]. Qed.

Lemma meet_non_bottomE (A B : interval) :
  non_bottom (ZInterval.meet A B)
  <-> bnd_le (fst A) (snd A) /\ bnd_le (fst B) (snd B)
      /\ bnd_le (fst A) (snd B) /\ bnd_le (fst B) (snd A).
Proof.
  case: A => [[|a1] [|a2]]; case: B => [[|b1] [|b2]]; rewrite /=; intuition lia.
Qed.

Lemma bnd_le_preimage_hi (X H0 : WithTop.with_top Z) (e : Z) : 0 <= e ->
  (bnd_le X (shiftl_pre_hib H0 e) <-> e ∈ γ[itv] (pow_le_region X H0)).
Proof.
  move=> He; case: X => [|x]; case: H0 => [|y] /=.
  - by split=> // _; exact: pow_le_region_topl.
  - by split=> // _; exact: pow_le_region_topl.
  - by split=> // _; exact: pow_le_region_topr.
  - by rewrite (shiftl_pre_hi_ge y x e He) (pow_le_region_fin x y e He).
Qed.

Lemma bnd_le_preimage_lo (L0 Y : WithTop.with_top Z) (e : Z) : 0 <= e ->
  (bnd_le (shiftl_pre_lob L0 e) Y <-> e ∈ γ[itv] (pow_ge_region Y L0)).
Proof.
  move=> He; case: L0 => [|x]; case: Y => [|y] /=.
  - by split=> // _; exact: pow_ge_region_topr.
  - by split=> // _; exact: pow_ge_region_topr.
  - by split=> // _; exact: pow_ge_region_topl.
  - by rewrite (shiftl_pre_lo_le x y e He) (pow_ge_region_fin y x e He).
Qed.

Lemma bnd_le_preimage_lohi (L0 H0 : WithTop.with_top Z) (e : Z) :
  0 <= e -> bnd_le L0 H0 ->
  (bnd_le (shiftl_pre_lob L0 e) (shiftl_pre_hib H0 e)
   <-> e ∈ γ[itv] (pow_dvd_region L0 H0)).
Proof.
  move=> He Hnb; case: L0 Hnb => [|l] Hnb; case: H0 Hnb => [|h] Hnb /=.
  - by split=> // _; unfold_set.
  - by split=> // _; unfold_set.
  - by split=> // _; unfold_set.
  - by rewrite (shiftl_pre_lo_le_hi l h e He) (pow_dvd_region_fin l h e He Hnb).
Qed.

(** * Feasibility of a single count.

    A count is feasible exactly when the preimage meets [i2], and that meet's
    four bound comparisons are: [i2] non-bottom (free), and the three
    regions. *)
Lemma shiftl_count_nonneg_iff (i2 i0 : interval) (e : Z) : 0 <= e ->
  non_bottom i2 -> non_bottom i0 ->
  ((exists c, c ∈ γ[itv] i2 /\ Z.shiftl c e ∈ γ[itv] i0)
   <-> e ∈ γ[itv] (shiftl_count_nonneg i2 i0)).
Proof.
  move=> He Hnb2 Hnb0.
  have H2 := proj1 (non_bottom_bnd_le i2) Hnb2.
  have H0 := proj1 (non_bottom_bnd_le i0) Hnb0.
  have He0 : e ∈ γ[itv] (WithTop.NotTop 0, WithTop.Top) by unfold_set; simpl; lia.
  rewrite shiftl_feasible_meet meet_non_bottomE /shiftl_count_nonneg !itv_meetE
          /shiftl_preimage_itv; cbn [fst snd].
  rewrite (bnd_le_preimage_hi (fst i2) (snd i0) e He)
          (bnd_le_preimage_lo (fst i0) (snd i2) e He)
          (bnd_le_preimage_lohi (fst i0) (snd i0) e He H0).
  tauto.
Qed.

(** The right-shift half. [Z.shiftl c (- k)] is a floor division, whose
    preimage blocks tile the line — so the [lo <= hi] comparison is free and
    there is no divisibility region here. *)
Lemma shiftl_pre_lo_neg (l k : Z) : 0 <= k -> shiftl_pre_lo l (- k) = l * 2 ^ k.
Proof.
  move=> Hk. rewrite /shiftl_pre_lo -Z.shiftl_opp_r Z.opp_involutive.
  rewrite (Z.shiftl_mul_pow2 (- l) k Hk). lia.
Qed.

Lemma shiftl_pre_hi_neg (h k : Z) : 0 < k -> shiftl_pre_hi h (- k) = (h + 1) * 2 ^ k - 1.
Proof.
  move=> Hk. rewrite /shiftl_pre_hi.
  case: Z.leb_spec => H; first lia.
  by rewrite Z.opp_involutive (Z.shiftl_mul_pow2 (h + 1) k ltac:(lia)).
Qed.

Lemma bnd_le_preimage_neg_lo (L0 Y : WithTop.with_top Z) (k : Z) : 0 < k ->
  (bnd_le (shiftl_pre_lob L0 (- k)) Y <-> k ∈ γ[itv] (pow_le_region L0 Y)).
Proof.
  move=> Hk; case: L0 => [|x]; case: Y => [|y] /=.
  - by split=> // _; exact: pow_le_region_topl.
  - by split=> // _; exact: pow_le_region_topl.
  - by split=> // _; exact: pow_le_region_topr.
  - rewrite (shiftl_pre_lo_neg x k ltac:(lia)).
    by rewrite (pow_le_region_fin x y k ltac:(lia)).
Qed.

Lemma bnd_le_preimage_neg_hi (X H0 : WithTop.with_top Z) (k : Z) : 0 < k ->
  (bnd_le X (shiftl_pre_hib H0 (- k))
   <-> k ∈ γ[itv] (pow_ge_region (bound_succ H0) (bound_succ X))).
Proof.
  move=> Hk; case: X => [|x]; case: H0 => [|y] /=.
  - by split=> // _; exact: pow_ge_region_topr.
  - by split=> // _; exact: pow_ge_region_topr.
  - by split=> // _; exact: pow_ge_region_topl.
  - rewrite (shiftl_pre_hi_neg y k Hk).
    rewrite (pow_ge_region_fin (y + 1) (x + 1) k ltac:(lia)). lia.
Qed.

Lemma bnd_le_preimage_neg_lohi (L0 H0 : WithTop.with_top Z) (k : Z) :
  0 < k -> bnd_le L0 H0 ->
  bnd_le (shiftl_pre_lob L0 (- k)) (shiftl_pre_hib H0 (- k)).
Proof.
  move=> Hk Hnb; case: L0 Hnb => [|l] Hnb; case: H0 Hnb => [|h] Hnb //=.
  rewrite (shiftl_pre_lo_neg l k ltac:(lia)) (shiftl_pre_hi_neg h k Hk).
  have Hp : 0 < 2 ^ k by apply: Z.pow_pos_nonneg; lia.
  (* [bnd_le] is [l <= h] by conversion, which [nia] cannot see; re-expose it.
     [2 ^ k] then has to be opaque too. *)
  have Hlh : l <= h := Hnb.
  set t := 2 ^ k in Hp *. clearbody t. nia.
Qed.

Lemma shiftl_count_neg_iff (i2 i0 : interval) (k : Z) : 0 < k ->
  non_bottom i2 -> non_bottom i0 ->
  ((exists c, c ∈ γ[itv] i2 /\ Z.shiftl c (- k) ∈ γ[itv] i0)
   <-> k ∈ γ[itv] (shiftl_count_neg_k i2 i0)).
Proof.
  move=> Hk Hnb2 Hnb0.
  have H2 := proj1 (non_bottom_bnd_le i2) Hnb2.
  have H0 := proj1 (non_bottom_bnd_le i0) Hnb0.
  have Hk1 : k ∈ γ[itv] (WithTop.NotTop 1, WithTop.Top) by unfold_set; simpl; lia.
  have Hlohi := bnd_le_preimage_neg_lohi (fst i0) (snd i0) k Hk H0.
  rewrite shiftl_feasible_meet meet_non_bottomE /shiftl_count_neg_k !itv_meetE
          /shiftl_preimage_itv; cbn [fst snd].
  rewrite (bnd_le_preimage_neg_lo (fst i0) (snd i2) k Hk)
          (bnd_le_preimage_neg_hi (fst i2) (snd i0) k Hk).
  tauto.
Qed.

(** * Each sign half, exactly.

    [shiftl_count_pos_side] is γ-exactly the feasible non-negative counts and
    [shiftl_count_neg_side] the feasible negative ones. Exactness (not merely
    bestness) is what lets the refinement meet inside each half and join
    afterwards. The one-member view of [interval_opp] is [gamma_interval_opp]
    ([OppTheory.v], imported above). *)
Lemma shiftl_count_nonneg_lower (i2 i0 : interval) (n : Z) :
  n ∈ γ[itv] (shiftl_count_nonneg i2 i0) -> 0 <= n.
Proof.
  rewrite /shiftl_count_nonneg => /itv_meetE [H _].
  by unfold_set in H; simpl in H; lia.
Qed.

Lemma shiftl_count_neg_k_lower (i2 i0 : interval) (k : Z) :
  k ∈ γ[itv] (shiftl_count_neg_k i2 i0) -> 0 < k.
Proof.
  rewrite /shiftl_count_neg_k => /itv_meetE [H _].
  by unfold_set in H; simpl in H; lia.
Qed.

Lemma shiftl_count_pos_sideE (i2 i0 : interval) (n : Z) :
  non_bottom i2 -> non_bottom i0 ->
  (n ∈ γ[itv] (shiftl_count_pos_side i2 i0)
   <-> 0 <= n /\ exists c, c ∈ γ[itv] i2 /\ Z.shiftl c n ∈ γ[itv] i0).
Proof.
  move=> Hnb2 Hnb0. rewrite /shiftl_count_pos_side; split.
  - move=> Hm. have Hn := shiftl_count_nonneg_lower _ _ _ Hm.
    split=> //. by apply/(shiftl_count_nonneg_iff i2 i0 n Hn Hnb2 Hnb0).
  - move=> [Hn Hex]. by apply/(shiftl_count_nonneg_iff i2 i0 n Hn Hnb2 Hnb0).
Qed.

Lemma shiftl_count_neg_sideE (i2 i0 : interval) (n : Z) :
  non_bottom i2 -> non_bottom i0 ->
  (n ∈ γ[itv] (shiftl_count_neg_side i2 i0)
   <-> n < 0 /\ exists c, c ∈ γ[itv] i2 /\ Z.shiftl c n ∈ γ[itv] i0).
Proof.
  move=> Hnb2 Hnb0. rewrite /shiftl_count_neg_side gamma_interval_opp; split.
  - move=> Hm. have Hk := shiftl_count_neg_k_lower _ _ _ Hm.
    have H := shiftl_count_neg_iff i2 i0 (- n) ltac:(lia) Hnb2 Hnb0.
    rewrite Z.opp_involutive in H.
    split; [lia | by apply/H].
  - move=> [Hn Hex].
    have H := shiftl_count_neg_iff i2 i0 (- n) ltac:(lia) Hnb2 Hnb0.
    rewrite Z.opp_involutive in H.
    by apply/H.
Qed.

(** * The count refinement is best.

    The backward count set, with the [nbitv] wrappers peeled off. *)
Lemma shiftl_backward_rightE (i2 i1 i0 : nb_interval) (n : Z) :
  n ∈ collecting_binary_backward_right Z.shiftl
        (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)
  <-> n ∈ γ[itv] (`i1)
      /\ exists c, c ∈ γ[itv] (`i2) /\ Z.shiftl c n ∈ γ[itv] (`i0).
Proof.
  unfold_set; split.
  - move=> [c2 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
    rewrite gamma_nbitv_gamma_itv in Hc1.
    rewrite gamma_nbitv_gamma_itv in Hc2.
    rewrite gamma_nbitv_gamma_itv in Hc0.
    split=> //. exists c2; split=> //. by rewrite Heq.
  - move=> [Hc1 [c [Hc Hshl]]].
    exists c, (Z.shiftl c n).
    rewrite !gamma_nbitv_gamma_itv. by repeat split.
Qed.

Theorem backward_interval_shiftl_count_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_shiftl_count
    (collecting_binary_backward_right Z.shiftl).
Proof.
  move=> i2 i1 i0.
  have Hnb2 : non_bottom (`i2) := proj2_sig i2.
  have Hnb0 : non_bottom (`i0) := proj2_sig i0.
  rewrite /backward_interval_shiftl_count /shiftl_count_refine.
  apply: (join_possibly_bottom_most_precise _ _ _
            {[ n | n ∈ γ[itv] (`i1)
                   /\ 0 <= n
                   /\ exists c, c ∈ γ[itv] (`i2) /\ Z.shiftl c n ∈ γ[itv] (`i0) ]}
            {[ n | n ∈ γ[itv] (`i1)
                   /\ n < 0
                   /\ exists c, c ∈ γ[itv] (`i2) /\ Z.shiftl c n ∈ γ[itv] (`i0) ]}).
  - (* the split: every count is non-negative or negative, and nothing else
       about the set matters *)
    apply/propset_equiv_iff => n.
    rewrite (shiftl_backward_rightE i2 i1 i0 n). unfold_set.
    split.
    + move=> [H1 H2]. case: (Z_lt_le_dec n 0) => Hs; [right | left]; by repeat split.
    + by move=> [[H1 [_ H2]]|[H1 [_ H2]]]; split.
  - apply/propset_equiv_iff => n. rewrite itv_meetE
      (shiftl_count_pos_sideE (`i2) (`i0) n Hnb2 Hnb0). unfold_set. tauto.
  - apply/propset_equiv_iff => n. rewrite itv_meetE
      (shiftl_count_neg_sideE (`i2) (`i0) n Hnb2 Hnb0). unfold_set. tauto.
Qed.

(** * The preimage endpoints are monotone in the count.

    Direction by sign, as everywhere in this development: the low endpoint
    falls with a rising count when [i0]'s low bound is positive and rises when
    it is non-positive, and dually for the high endpoint. Each is one
    application of the characterising [iff] plus the matching count
    monotonicity from [ShiftTheory.v] — the sign of the *endpoint itself* is
    what selects which, and it is forced by the sign of the bound. *)
Lemma shiftl_pre_lo_nonpos (l n : Z) : l <= 0 -> shiftl_pre_lo l n <= 0.
Proof.
  move=> Hl. apply/shiftl_pre_lo_iff. by rewrite Z.shiftl_0_l.
Qed.

Lemma shiftl_pre_hi_nonneg (h n : Z) : 0 <= h -> 0 <= shiftl_pre_hi h n.
Proof.
  move=> Hh. apply/shiftl_pre_hi_iff. by rewrite Z.shiftl_0_l.
Qed.

Lemma shiftl_pre_lo_mono (l m n : Z) : 0 < l -> m <= n ->
  shiftl_pre_lo l n <= shiftl_pre_lo l m.
Proof.
  move=> Hl Hmn.
  have Hm : l <= Z.shiftl (shiftl_pre_lo l m) m by apply/shiftl_pre_lo_iff; lia.
  have Hpos : 0 <= shiftl_pre_lo l m.
  { case: (Z_lt_le_dec (shiftl_pre_lo l m) 0) => // Hneg.
    have := shiftl_nonpos (shiftl_pre_lo l m) m ltac:(lia). lia. }
  apply/shiftl_pre_lo_iff.
  have := shiftl_mono_count_nonneg (shiftl_pre_lo l m) m n Hpos Hmn. lia.
Qed.

Lemma shiftl_pre_lo_anti (l m n : Z) : l <= 0 -> m <= n ->
  shiftl_pre_lo l m <= shiftl_pre_lo l n.
Proof.
  move=> Hl Hmn.
  have Hn : l <= Z.shiftl (shiftl_pre_lo l n) n by apply/shiftl_pre_lo_iff; lia.
  have Hnp := shiftl_pre_lo_nonpos l n Hl.
  apply/shiftl_pre_lo_iff.
  have := shiftl_mono_count_nonpos (shiftl_pre_lo l n) m n Hnp Hmn. lia.
Qed.

Lemma shiftl_pre_hi_mono (h m n : Z) : 0 <= h -> m <= n ->
  shiftl_pre_hi h n <= shiftl_pre_hi h m.
Proof.
  move=> Hh Hmn.
  have Hn : Z.shiftl (shiftl_pre_hi h n) n <= h by apply/shiftl_pre_hi_iff; lia.
  have Hnn := shiftl_pre_hi_nonneg h n Hh.
  apply/shiftl_pre_hi_iff.
  have := shiftl_mono_count_nonneg (shiftl_pre_hi h n) m n Hnn Hmn. lia.
Qed.

Lemma shiftl_pre_hi_anti (h m n : Z) : h < 0 -> m <= n ->
  shiftl_pre_hi h m <= shiftl_pre_hi h n.
Proof.
  move=> Hh Hmn.
  have Hm : Z.shiftl (shiftl_pre_hi h m) m <= h by apply/shiftl_pre_hi_iff; lia.
  have Hneg : shiftl_pre_hi h m <= 0.
  { case: (Z_lt_le_dec 0 (shiftl_pre_hi h m)) => Hpos; last exact: Hpos.
    have := shiftl_positive_or_zero (shiftl_pre_hi h m) m ltac:(lia). lia. }
  apply/shiftl_pre_hi_iff.
  have := shiftl_mono_count_nonpos (shiftl_pre_hi h m) m n Hneg Hmn. lia.
Qed.

(** * Limits of the preimage endpoints.

    The two-corner value formula reads a corner of the count interval, and
    when that corner is infinite it reads a *limit* instead. These are those
    limits — and they are the replicated sign bits [1] and [-1] again, the
    same constants the forward direction's infinite-count cases produce. *)
Lemma shiftl_pre_lo_ge1 (l n : Z) : 0 < l -> 1 <= shiftl_pre_lo l n.
Proof.
  move=> Hl.
  case: (Z_lt_le_dec (shiftl_pre_lo l n) 1) => // Hlt.
  have : shiftl_pre_lo l n <= 0 by lia.
  move/shiftl_pre_lo_iff. rewrite Z.shiftl_0_l. lia.
Qed.

Lemma shiftl_pre_hi_le_m1 (h n : Z) : h < 0 -> shiftl_pre_hi h n <= -1.
Proof.
  move=> Hh.
  case: (Z_lt_le_dec (-1) (shiftl_pre_hi h n)) => // Hlt.
  have : 0 <= shiftl_pre_hi h n by lia.
  move/shiftl_pre_hi_iff. rewrite Z.shiftl_0_l. lia.
Qed.

Lemma shiftl_pre_lo_far (l n : Z) : 0 < l -> 0 <= n -> l <= 2 ^ n ->
  shiftl_pre_lo l n = 1.
Proof.
  move=> Hl Hn Hle.
  have H1 := shiftl_pre_lo_ge1 l n Hl.
  have H2 : shiftl_pre_lo l n <= 1.
  { apply/shiftl_pre_lo_iff. by rewrite Z.shiftl_1_l. }
  lia.
Qed.

Lemma shiftl_pre_hi_far (h n : Z) : h < 0 -> 0 <= n -> - h <= 2 ^ n ->
  shiftl_pre_hi h n = -1.
Proof.
  move=> Hh Hn Hle.
  have H1 := shiftl_pre_hi_le_m1 h n Hh.
  have H2 : -1 <= shiftl_pre_hi h n.
  { apply/shiftl_pre_hi_iff. rewrite (Z.shiftl_mul_pow2 (-1) n Hn). lia. }
  lia.
Qed.

Lemma shiftl_pre_lo_far_neg (l M : Z) : l < 0 -> exists n, shiftl_pre_lo l n < M.
Proof.
  move=> Hl. exists (- (Z.max 0 (- M))).
  have Hk : 0 <= Z.max 0 (- M) by lia.
  have Hlt : Z.max 0 (- M) < 2 ^ Z.max 0 (- M) by apply: Z.pow_gt_lin_r; lia.
  rewrite (shiftl_pre_lo_neg l _ Hk). nia.
Qed.

Lemma shiftl_pre_hi_far_pos (h M : Z) : 0 <= h -> exists n, M < shiftl_pre_hi h n.
Proof.
  (* [Z.max 1 (M+1)] rather than [Z.max 0 M]: it keeps the count strictly
     negative, so [shiftl_pre_hi_neg] applies with no case split, and it makes
     the final comparison strict. *)
  move=> Hh.
  set k := Z.max 1 (M + 1).
  have Hk : 1 <= k by rewrite /k; lia.
  have HkM : M + 1 <= k by rewrite /k; lia.
  have Hlt : k < 2 ^ k by apply: Z.pow_gt_lin_r; lia.
  exists (- k). rewrite (shiftl_pre_hi_neg h k ltac:(lia)).
  set t := 2 ^ k in Hlt *. clearbody t k. nia.
Qed.

(** Reaching far enough along an unbounded side of an interval. *)
Lemma itv_top_above (C : interval) (N : Z) :
  snd C = WithTop.Top -> exists n, n ∈ γ[itv] C /\ N <= n.
Proof.
  case: C => [[|a] h] /= Hh; rewrite Hh.
  - by exists N; split; [unfold_set | lia].
  - by exists (Z.max a N); split; [unfold_set; simpl; lia | lia].
Qed.

Lemma itv_top_below (C : interval) (N : Z) :
  fst C = WithTop.Top -> exists n, n ∈ γ[itv] C /\ n <= N.
Proof.
  case: C => [l [|b]] /= Hl; rewrite Hl.
  - by exists N; split; [unfold_set | lia].
  - by exists (Z.min b N); split; [unfold_set; simpl; lia | lia].
Qed.

(** * The value bounds are the glb and lub of the reachable set. *)
Definition shiftl_value_set (i0 C : interval) : ℘ Z :=
  {[ c | exists n, n ∈ γ[itv] C /\ Z.shiftl c n ∈ γ[itv] i0 ]}.

Lemma gamma_itv_top_lo (s : WithTop.with_top Z) (x y : Z) :
  y ∈ γ[itv] (WithTop.Top, s) -> x <= y -> x ∈ γ[itv] (WithTop.Top, s).
Proof. case: s => [|h]; unfold_set; simpl; lia. Qed.

Lemma gamma_itv_top_hi (f : WithTop.with_top Z) (x y : Z) :
  y ∈ γ[itv] (f, WithTop.Top) -> y <= x -> x ∈ γ[itv] (f, WithTop.Top).
Proof. case: f => [|l]; unfold_set; simpl; lia. Qed.

(** The low endpoint of a non-empty preimage is itself in the preimage: it
    clears [i0]'s low bound by construction, and its image is below that of
    any witness, so it clears the high bound too. *)
Lemma shiftl_pre_lo_mem (l : Z) (s : WithTop.with_top Z) (n c0 : Z) :
  Z.shiftl c0 n ∈ γ[itv] (WithTop.NotTop l, s) ->
  Z.shiftl (shiftl_pre_lo l n) n ∈ γ[itv] (WithTop.NotTop l, s).
Proof.
  move=> Hc0.
  have Hlo : l <= Z.shiftl c0 n by apply: gamma_itv_low; exact: Hc0.
  have Hle : shiftl_pre_lo l n <= c0 by apply/shiftl_pre_lo_iff.
  have Hmono := shiftl_mono_val n _ _ Hle.
  have Hself : l <= Z.shiftl (shiftl_pre_lo l n) n by apply/shiftl_pre_lo_iff; lia.
  move: Hc0. case: s => [|h]; unfold_set; simpl; lia.
Qed.

Lemma shiftl_pre_hi_mem (f : WithTop.with_top Z) (h : Z) (n c0 : Z) :
  Z.shiftl c0 n ∈ γ[itv] (f, WithTop.NotTop h) ->
  Z.shiftl (shiftl_pre_hi h n) n ∈ γ[itv] (f, WithTop.NotTop h).
Proof.
  move=> Hc0.
  have Hhi : Z.shiftl c0 n <= h by apply: gamma_itv_high; exact: Hc0.
  have Hle : c0 <= shiftl_pre_hi h n by apply/shiftl_pre_hi_iff.
  have Hmono := shiftl_mono_val n _ _ Hle.
  have Hself : Z.shiftl (shiftl_pre_hi h n) n <= h by apply/shiftl_pre_hi_iff; lia.
  move: Hc0. case: f => [|l]; unfold_set; simpl; lia.
Qed.

Lemma itv_fst_mem (C : interval) (n : Z) :
  non_bottom C -> fst C = WithTop.NotTop n -> n ∈ γ[itv] C.
Proof.
  case: C => [cl ch]; cbn [fst] => Hnb Ecl.
  rewrite Ecl in Hnb *.
  case: ch Hnb => [|b] Hnb.
  - by unfold_set; simpl; split; [lia | done].
  - (* [non_bottom] is [n <= b] by conversion only; re-expose it for [lia]. *)
    have Hb : n <= b := Hnb. by unfold_set; simpl; lia.
Qed.

Lemma itv_snd_mem (C : interval) (n : Z) :
  non_bottom C -> snd C = WithTop.NotTop n -> n ∈ γ[itv] C.
Proof.
  case: C => [cl ch]; cbn [snd] => Hnb Ech.
  rewrite Ech in Hnb *.
  case: cl Hnb => [|a] Hnb.
  - by unfold_set; simpl; split; [done | lia].
  - have Ha : a <= n := Hnb. by unfold_set; simpl; lia.
Qed.

Lemma itv_mem_snd (C : interval) (n n1 : Z) :
  n ∈ γ[itv] C -> snd C = WithTop.NotTop n1 -> n <= n1.
Proof.
  case: C => [cl ch]; cbn [snd] => Hn Ech.
  rewrite Ech in Hn. exact: gamma_itv_high Hn.
Qed.

Lemma itv_mem_fst (C : interval) (n n0 : Z) :
  n ∈ γ[itv] C -> fst C = WithTop.NotTop n0 -> n0 <= n.
Proof.
  case: C => [cl ch]; cbn [fst] => Hn Ecl.
  rewrite Ecl in Hn. exact: gamma_itv_low Hn.
Qed.

(** The low value bound is the glb of the reachable set. Which corner of [C]
    is extremal is decided by the sign of [i0]'s low bound, and each infinite
    corner is replaced by the limit the preceding lemmas compute. *)
Lemma shiftl_value_lo_glb (f s : WithTop.with_top Z) (C : interval) :
  non_bottom (f, s) -> non_bottom C ->
  (forall n, n ∈ γ[itv] C -> exists c, Z.shiftl c n ∈ γ[itv] (f, s)) ->
  IsAlpha (A:=glbtop) (shiftl_value_lo f C) (shiftl_value_set (f, s) C).
Proof.
  move=> Hnb0 HnbC Hfeas.
  have [n0 Hn0] := (proj1 (non_bottom_non_empty C) HnbC).
  rewrite /shiftl_value_lo /shiftl_value_set.
  case: f Hnb0 Hfeas => [|l] Hnb0 Hfeas.
  - (* i0 unbounded below: so is the reachable set, at any count *)
    apply: glbtop_top_of_unbounded => M.
    have [c0 Hc0] := Hfeas n0 Hn0.
    exists (Z.min (M - 1) c0); split; last lia.
    unfold_set. exists n0; split=> //.
    apply: (gamma_itv_top_lo s _ (Z.shiftl c0 n0)) => //.
    apply: shiftl_mono_val. lia.
  - case: Z.eqb_spec => [Hl0|Hl0].
    + (* [i0]'s low bound is 0: so is the glb, attained by the value 0 *)
      apply: glbtop_of_min.
      * unfold_set. exists n0; split=> //. rewrite Z.shiftl_0_l.
        (* [case: s] needs [s] out of [Hfeas]; it is not wanted here. *)
        clear Hfeas. move: Hnb0. rewrite Hl0.
        case: s => [|h] Hnb0;
          [ by unfold_set; simpl; split; [lia | done]
          | have Hh : 0 <= h := Hnb0; by unfold_set; simpl; lia ].
      * move=> c. unfold_set => -[n [Hn Hc]].
        have Hge : l <= Z.shiftl c n by apply: gamma_itv_low; exact: Hc.
        case: (Z_lt_le_dec c 0) => // Hneg.
        have : Z.shiftl c n < 0 by apply/Z.shiftl_neg.
        lia.
    + case: Z.ltb_spec => Hls.
      * (* positive low bound: the largest count is extremal *)
        case Ech : (snd C) => [|n1].
        -- apply: glbtop_of_min.
           ++ have [n [Hn HnN]] := itv_top_above C (Z.max 0 l) Ech.
              have Hn0' : 0 <= n by lia.
              have Hpow : l <= 2 ^ n.
              { have := Z.pow_gt_lin_r 2 n ltac:(lia) Hn0'. lia. }
              have Hone := shiftl_pre_lo_far l n ltac:(lia) Hn0' Hpow.
              have [c0 Hc0] := Hfeas n Hn.
              have := shiftl_pre_lo_mem l s n c0 Hc0. rewrite Hone => Hmem.
              unfold_set. by exists n.
           ++ move=> c. unfold_set => -[n [Hn Hc]].
              have Hge : l <= Z.shiftl c n by apply: gamma_itv_low; exact: Hc.
              have H1 := shiftl_pre_lo_ge1 l n ltac:(lia).
              have H2 : shiftl_pre_lo l n <= c by apply/shiftl_pre_lo_iff.
              lia.
        -- apply: glbtop_of_min.
           ++ have Hn1 := itv_snd_mem C n1 HnbC Ech.
              have [c0 Hc0] := Hfeas n1 Hn1.
              have := shiftl_pre_lo_mem l s n1 c0 Hc0 => Hmem.
              unfold_set. by exists n1.
           ++ move=> c. unfold_set => -[n [Hn Hc]].
              have Hge : l <= Z.shiftl c n by apply: gamma_itv_low; exact: Hc.
              have H2 : shiftl_pre_lo l n <= c by apply/shiftl_pre_lo_iff.
              have Hle : n <= n1 := itv_mem_snd C n n1 Hn Ech.
              have := shiftl_pre_lo_mono l n n1 ltac:(lia) Hle. lia.
      * (* non-positive low bound: the smallest count is extremal *)
        case Ecl : (fst C) => [|n0'].
        -- apply: glbtop_top_of_unbounded => M.
           have [n' Hn'] := shiftl_pre_lo_far_neg l M ltac:(lia).
           have [n [Hn Hle]] := itv_top_below C n' Ecl.
           have [c0 Hc0] := Hfeas n Hn.
           have Hmem := shiftl_pre_lo_mem l s n c0 Hc0.
           have := shiftl_pre_lo_anti l n n' ltac:(lia) Hle.
           exists (shiftl_pre_lo l n); split; last lia.
           unfold_set. by exists n.
        -- apply: glbtop_of_min.
           ++ have Hn0' := itv_fst_mem C n0' HnbC Ecl.
              have [c0 Hc0] := Hfeas n0' Hn0'.
              have := shiftl_pre_lo_mem l s n0' c0 Hc0 => Hmem.
              unfold_set. by exists n0'.
           ++ move=> c. unfold_set => -[n [Hn Hc]].
              have Hge : l <= Z.shiftl c n by apply: gamma_itv_low; exact: Hc.
              have H2 : shiftl_pre_lo l n <= c by apply/shiftl_pre_lo_iff.
              have Hle : n0' <= n := itv_mem_fst C n n0' Hn Ecl.
              have := shiftl_pre_lo_anti l n0' n ltac:(lia) Hle. lia.
Qed.

(** The high value bound is the lub, dual in every case. There is no [h = 0]
    special case here: [h = 0] belongs with the non-negative branch, whose
    infinite-count limit is [Top] and therefore already right. *)
Lemma shiftl_value_hi_lub (f s : WithTop.with_top Z) (C : interval) :
  non_bottom (f, s) -> non_bottom C ->
  (forall n, n ∈ γ[itv] C -> exists c, Z.shiftl c n ∈ γ[itv] (f, s)) ->
  IsAlpha (A:=lubtop) (shiftl_value_hi s C) (shiftl_value_set (f, s) C).
Proof.
  move=> Hnb0 HnbC Hfeas.
  have [n0 Hn0] := (proj1 (non_bottom_non_empty C) HnbC).
  rewrite /shiftl_value_hi /shiftl_value_set.
  case: s Hnb0 Hfeas => [|h] Hnb0 Hfeas.
  - apply: lubtop_top_of_unbounded => M.
    have [c0 Hc0] := Hfeas n0 Hn0.
    exists (Z.max (M + 1) c0); split; last lia.
    unfold_set. exists n0; split=> //.
    apply: (gamma_itv_top_hi f _ (Z.shiftl c0 n0)) => //.
    apply: shiftl_mono_val. lia.
  - case: Z.leb_spec => Hh.
    + (* non-negative high bound: the smallest count is extremal *)
      case Ecl : (fst C) => [|n0'].
      * apply: lubtop_top_of_unbounded => M.
        have [n' Hn'] := shiftl_pre_hi_far_pos h M Hh.
        have [n [Hn Hle]] := itv_top_below C n' Ecl.
        have [c0 Hc0] := Hfeas n Hn.
        have Hmem := shiftl_pre_hi_mem f h n c0 Hc0.
        have := shiftl_pre_hi_mono h n n' Hh Hle.
        exists (shiftl_pre_hi h n); split; last lia.
        unfold_set. by exists n.
      * apply: lubtop_of_max.
        -- have Hn0' := itv_fst_mem C n0' HnbC Ecl.
           have [c0 Hc0] := Hfeas n0' Hn0'.
           have := shiftl_pre_hi_mem f h n0' c0 Hc0 => Hmem.
           unfold_set. by exists n0'.
        -- move=> c. unfold_set => -[n [Hn Hc]].
           have Hle0 : Z.shiftl c n <= h by apply: gamma_itv_high; exact: Hc.
           have H2 : c <= shiftl_pre_hi h n by apply/shiftl_pre_hi_iff.
           have Hle : n0' <= n := itv_mem_fst C n n0' Hn Ecl.
           have := shiftl_pre_hi_mono h n0' n Hh Hle. lia.
    + (* negative high bound: the largest count is extremal, and an unbounded
         one lands exactly on [-1] *)
      case Ech : (snd C) => [|n1].
      * apply: lubtop_of_max.
        -- have [n [Hn HnN]] := itv_top_above C (Z.max 0 (- h)) Ech.
           have Hn0' : 0 <= n by lia.
           have Hpow : - h <= 2 ^ n.
           { have := Z.pow_gt_lin_r 2 n ltac:(lia) Hn0'. lia. }
           have Hone := shiftl_pre_hi_far h n ltac:(lia) Hn0' Hpow.
           have [c0 Hc0] := Hfeas n Hn.
           have := shiftl_pre_hi_mem f h n c0 Hc0. rewrite Hone => Hmem.
           unfold_set. by exists n.
        -- move=> c. unfold_set => -[n [Hn Hc]].
           have Hle0 : Z.shiftl c n <= h by apply: gamma_itv_high; exact: Hc.
           have H1 := shiftl_pre_hi_le_m1 h n ltac:(lia).
           have H2 : c <= shiftl_pre_hi h n by apply/shiftl_pre_hi_iff.
           lia.
      * apply: lubtop_of_max.
        -- have Hn1 := itv_snd_mem C n1 HnbC Ech.
           have [c0 Hc0] := Hfeas n1 Hn1.
           have := shiftl_pre_hi_mem f h n1 c0 Hc0 => Hmem.
           unfold_set. by exists n1.
        -- move=> c. unfold_set => -[n [Hn Hc]].
           have Hle0 : Z.shiftl c n <= h by apply: gamma_itv_high; exact: Hc.
           have H2 : c <= shiftl_pre_hi h n by apply/shiftl_pre_hi_iff.
           have Hle : n <= n1 := itv_mem_snd C n n1 Hn Ech.
           have := shiftl_pre_hi_anti h n n1 ltac:(lia) Hle. lia.
Qed.

(** Both bounds at once: the two-corner formula is the best abstraction of
    the reachable set. *)
Lemma shiftl_value_bounds_is_alpha (i0 C : interval) :
  non_bottom i0 -> non_bottom C ->
  (forall n, n ∈ γ[itv] C -> exists c, Z.shiftl c n ∈ γ[itv] i0) ->
  IsAlpha (A:=itv)
    (shiftl_value_lo (fst i0) C, shiftl_value_hi (snd i0) C)
    (shiftl_value_set i0 C).
Proof.
  case: i0 => [f s] Hnb0 HnbC Hfeas.
  apply/Conjunction.is_alpha_pair_iff; split.
  - exact: (shiftl_value_lo_glb f s C).
  - exact: (shiftl_value_hi_lub f s C).
Qed.

Lemma meet_bottom_non_bottomb (i : interval) :
  ZInterval.non_bottomb (ZInterval.meet i ZInterval.bottom) = false.
Proof. case: i => [[|l] [|h]] //=; apply/Z.leb_gt; lia. Qed.

(** * One sign half of the value refinement.

    This is the [quot] *dividend* situation exactly, and
    [ZIntervalTheory.v]'s comment on [is_alpha_itv_to_canon] names it: the
    solve set is a union of preimage blocks with gaps, so only [IsAlpha] is
    available, not exactness. [itv_meet_is_alpha_covered] is what makes the
    meet best anyway — every block is indexed by a count that is feasible
    *against [i2]*, so every block meets [i2]. *)
Lemma shiftl_value_half_is_alpha (i2 i0 C : interval) :
  non_bottom i2 -> non_bottom i0 ->
  (forall n, n ∈ γ[itv] C -> exists c, c ∈ γ[itv] i2 /\ Z.shiftl c n ∈ γ[itv] i0) ->
  IsAlpha (A:=itv_canon_ad) (shiftl_value_half i2 i0 C)
    {[ c | c ∈ γ[itv] i2 /\ exists n, n ∈ γ[itv] C /\ Z.shiftl c n ∈ γ[itv] i0 ]}.
Proof.
  move=> Hnb2 Hnb0 Hfeas.
  rewrite /shiftl_value_half.
  case Ec : (ZInterval.non_bottomb C).
  - have HnbC : non_bottom C by apply/non_bottombP; rewrite Ec.
    apply: is_alpha_itv_to_canon.
    have Hfeas' : forall n, n ∈ γ[itv] C -> exists c, Z.shiftl c n ∈ γ[itv] i0.
    { move=> n Hn. have [c [_ Hc]] := Hfeas n Hn. by exists c. }
    have Hb := shiftl_value_bounds_is_alpha i0 C Hnb0 HnbC Hfeas'.
    have [n0 Hn0] := (proj1 (non_bottom_non_empty C) HnbC).
    have [c0 [Hc0i2 Hc0]] := Hfeas n0 Hn0.
    apply: (itv_meet_is_alpha_covered i2 _ (shiftl_value_set i0 C) (γ[itv] C)
              (shiftl_preimage_itv i0) Hb).
    + apply/propset_equiv_iff => c. rewrite /shiftl_value_set. unfold_set.
      split; move=> [n [Hn Hc]]; exists n; split=> //.
      * by apply/shiftl_preimage_itvE.
      * by move: Hc => /shiftl_preimage_itvE.
    + move=> k Hk. have [c [Hci2 Hc]] := Hfeas k Hk.
      exists c; split=> //. by apply/shiftl_preimage_itvE.
    + exists c0; split=> //. rewrite /shiftl_value_set. unfold_set. by exists n0.
  - apply: is_alpha_canon_of_bottom; first exact: meet_bottom_non_bottomb.
    move=> c. unfold_set => -[_ [n [Hn _]]].
    have HnbC : non_bottom C by apply/non_bottom_non_empty; exists n.
    by move/non_bottombP: HnbC; rewrite Ec.
Qed.

(** The backward value set, with the [nbitv] wrappers peeled off. *)
Lemma shiftl_backward_leftE (i2 i1 i0 : nb_interval) (c : Z) :
  c ∈ collecting_binary_backward_left Z.shiftl
        (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)
  <-> c ∈ γ[itv] (`i2)
      /\ exists n, n ∈ γ[itv] (`i1) /\ Z.shiftl c n ∈ γ[itv] (`i0).
Proof.
  unfold_set; split.
  - move=> [c1 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
    rewrite gamma_nbitv_gamma_itv in Hc1.
    rewrite gamma_nbitv_gamma_itv in Hc2.
    rewrite gamma_nbitv_gamma_itv in Hc0.
    split=> //. exists c1; split=> //. by rewrite Heq.
  - move=> [Hc2 [n [Hn Hshl]]].
    exists n, (Z.shiftl c n).
    rewrite !gamma_nbitv_gamma_itv. by repeat split.
Qed.

Theorem backward_interval_shiftl_value_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_shiftl_value
    (collecting_binary_backward_left Z.shiftl).
Proof.
  move=> i2 i1 i0.
  have Hnb2 : non_bottom (`i2) := proj2_sig i2.
  have Hnb0 : non_bottom (`i0) := proj2_sig i0.
  (* Each half's count interval is exact, so each half's feasibility
     obligation is just its own characterisation. *)
  have Hhalf : forall Cs : interval,
      (forall n, n ∈ γ[itv] Cs -> exists c, c ∈ γ[itv] (`i2) /\ Z.shiftl c n ∈ γ[itv] (`i0)) ->
      IsAlpha (A:=itv_canon_ad) (shiftl_value_half (`i2) (`i0) Cs)
        {[ c | c ∈ γ[itv] (`i2)
               /\ exists n, n ∈ γ[itv] Cs /\ Z.shiftl c n ∈ γ[itv] (`i0) ]}
    by move=> Cs HC; exact: shiftl_value_half_is_alpha.
  rewrite /backward_interval_shiftl_value /shiftl_value_refine.
  apply: (is_alpha_is_most_precise (A:=itv_canon_ad)).
  apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _
            {[ c | c ∈ γ[itv] (`i2)
                   /\ exists n, n ∈ γ[itv] (ZInterval.meet (`i1)
                                   (shiftl_count_pos_side (`i2) (`i0)))
                                /\ Z.shiftl c n ∈ γ[itv] (`i0) ]}
            {[ c | c ∈ γ[itv] (`i2)
                   /\ exists n, n ∈ γ[itv] (ZInterval.meet (`i1)
                                   (shiftl_count_neg_side (`i2) (`i0)))
                                /\ Z.shiftl c n ∈ γ[itv] (`i0) ]}).
  - apply/propset_equiv_iff => c.
    rewrite (shiftl_backward_leftE i2 i1 i0 c). unfold_set.
    split.
    + move=> [Hc2 [n [Hn Hc0]]].
      have Hfe : exists c', c' ∈ γ[itv] (`i2) /\ Z.shiftl c' n ∈ γ[itv] (`i0)
        by exists c.
      case: (Z_lt_le_dec n 0) => Hs; [right | left]; split=> //; exists n;
        split=> //; apply/itv_meetE; split=> //.
      * apply/(shiftl_count_neg_sideE _ _ n Hnb2 Hnb0). by split.
      * apply/(shiftl_count_pos_sideE _ _ n Hnb2 Hnb0). by split.
    + by move=> [[Hc2 [n [/itv_meetE [Hn1 _] Hc0]]]
                |[Hc2 [n [/itv_meetE [Hn1 _] Hc0]]]];
        split=> //; exists n.
  - apply: Hhalf => n /itv_meetE [_ Hn].
    by have [Hge Hex] := (proj1 (shiftl_count_pos_sideE _ _ n Hnb2 Hnb0) Hn).
  - apply: Hhalf => n /itv_meetE [_ Hn].
    by have [Hlt Hex] := (proj1 (shiftl_count_neg_sideE _ _ n Hnb2 Hnb0) Hn).
Qed.

(** * Backward [Z.shiftr], by transport through [interval_opp].

    [MostPrecise] moves across [interval_opp] because the map is an exact
    involution on both sides: γ commutes with it ([gamma_interval_opp]), so an
    over-approximation of one set is an over-approximation of the other's
    image, in both directions. *)
Lemma most_precise_opp (a : interval) (S : ℘ Z) :
  MostPrecise (A:=itv) a {[ z | (- z) ∈ S ]} ->
  MostPrecise (A:=itv) (interval_opp a) S.
Proof.
  move=> [Hover Hopt]; split.
  - move=> c Hc. apply/gamma_interval_opp. apply: Hover. by unfold_set; rewrite Z.opp_involutive.
  - move=> b Hb c Hc.
    have Hb' : Overapproximates (A:=itv) (interval_opp b) {[ z | (- z) ∈ S ]}.
    { move=> z Hz. apply/gamma_interval_opp. apply: Hb. by unfold_set in Hz. }
    have := Hopt _ Hb' (- c) (proj1 (gamma_interval_opp a c) Hc).
    by move/gamma_interval_opp; rewrite Z.opp_involutive.
Qed.

(** The backward-right set of [Z.shiftr] at [-n], as the left-shift one at
    [n] on the negated count. *)
Lemma shiftr_right_setE (i2 i1 i0 : nb_interval) (n : Z) :
  n ∈ {[ z | (- z) ∈ collecting_binary_backward_right Z.shiftr
                       (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0) ]}
  <-> n ∈ γ[itv] (interval_opp (`i1))
      /\ exists c, c ∈ γ[itv] (`i2) /\ Z.shiftl c n ∈ γ[itv] (`i0).
Proof.
  unfold_set; split.
  - move=> [c2 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
    rewrite gamma_nbitv_gamma_itv in Hc1.
    rewrite gamma_nbitv_gamma_itv in Hc2.
    rewrite gamma_nbitv_gamma_itv in Hc0.
    split; first by apply/gamma_interval_opp.
    exists c2; split=> //.
    have E : Z.shiftl c2 n = c0 by rewrite -Z.shiftr_opp_r; exact: Heq.
    by rewrite E.
  - move=> [/gamma_interval_opp Hn1 [c [Hc Hshl]]].
    have E : Z.shiftr c (- n) = Z.shiftl c n by rewrite Z.shiftr_opp_r.
    exists c, (Z.shiftl c n).
    rewrite !gamma_nbitv_gamma_itv. by repeat split.
Qed.

Theorem backward_interval_shiftr_count_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_shiftr_count
    (collecting_binary_backward_right Z.shiftr).
Proof.
  move=> i2 i1 i0.
  rewrite /backward_interval_shiftr_count.
  apply: most_precise_opp.
  have H := backward_interval_shiftl_count_best i2 (nb_interval_opp i1) i0.
  apply: (most_precise_set_equiv _ _ _ _ H).
  apply/propset_equiv_iff => n.
  by rewrite (shiftl_backward_rightE i2 (nb_interval_opp i1) i0 n)
             (shiftr_right_setE i2 i1 i0 n).
Qed.

Lemma shiftr_left_setE (i2 i1 i0 : nb_interval) (c : Z) :
  c ∈ collecting_binary_backward_left Z.shiftr
        (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)
  <-> c ∈ γ[itv] (`i2)
      /\ exists n, n ∈ γ[itv] (interval_opp (`i1)) /\ Z.shiftl c n ∈ γ[itv] (`i0).
Proof.
  unfold_set; split.
  - move=> [c1 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
    rewrite gamma_nbitv_gamma_itv in Hc1.
    rewrite gamma_nbitv_gamma_itv in Hc2.
    rewrite gamma_nbitv_gamma_itv in Hc0.
    split=> //. exists (- c1); split.
    + by apply/gamma_interval_opp; rewrite Z.opp_involutive.
    + have E : Z.shiftl c (- c1) = c0 by rewrite Z.shiftl_opp_r; exact: Heq.
      by rewrite E.
  - move=> [Hc2 [n [/gamma_interval_opp Hn Hshl]]].
    exists (- n), (Z.shiftl c n).
    rewrite !gamma_nbitv_gamma_itv. repeat split=> //.
    by rewrite -Z.shiftl_opp_r Z.opp_involutive.
Qed.

Theorem backward_interval_shiftr_value_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_shiftr_value
    (collecting_binary_backward_left Z.shiftr).
Proof.
  move=> i2 i1 i0.
  rewrite /backward_interval_shiftr_value.
  have H := backward_interval_shiftl_value_best i2 (nb_interval_opp i1) i0.
  apply: (most_precise_set_equiv _ _ _ _ H).
  apply/propset_equiv_iff => c.
  by rewrite (shiftl_backward_leftE i2 (nb_interval_opp i1) i0 c)
             (shiftr_left_setE i2 i1 i0 c).
Qed.

(** * Neither refinement grows its operand.

    Each answer is a join of meets with that operand, so
    [join_possibly_bottom_lower_bound] plus [itv_meet_lower_bound_l] is the
    whole proof; [shiftr]'s count adds one [interval_opp] round trip, which is
    monotone and involutive.

    [HleL] is the obligation [shiftl_value_half]'s empty branch is shaped for
    ([BackwardShiftOps.v]). The collapsed-bottom domain is what makes its two
    γ-empty answers interchangeable, and it is used -- but on the α side
    ([is_alpha_itv_to_canon], [join_possibly_bottom_is_alpha_canon_gen]), not
    here. [interval_quot_dividend_from_divisor_half] takes the same shape for
    the same reason. *)
Lemma backward_interval_shiftl_value_le (i2 i1 i0 : nb_interval) :
  backward_interval_shiftl_value i2 i1 i0 ⊑[itv] (`i2).
Proof.
  rewrite /backward_interval_shiftl_value /shiftl_value_refine.
  by apply: join_possibly_bottom_lower_bound; rewrite /shiftl_value_half; exact: itv_meet_lower_bound_l.
Qed.

Lemma backward_interval_shiftl_count_le (i2 i1 i0 : nb_interval) :
  backward_interval_shiftl_count i2 i1 i0 ⊑[itv] (`i1).
Proof.
  rewrite /backward_interval_shiftl_count /shiftl_count_refine.
  by apply: join_possibly_bottom_lower_bound; exact: itv_meet_lower_bound_l.
Qed.

Lemma backward_interval_shiftr_value_le (i2 i1 i0 : nb_interval) :
  backward_interval_shiftr_value i2 i1 i0 ⊑[itv] (`i2).
Proof.
  rewrite /backward_interval_shiftr_value.
  exact: (backward_interval_shiftl_value_le i2 (nb_interval_opp i1) i0).
Qed.

Lemma backward_interval_shiftr_count_le (i2 i1 i0 : nb_interval) :
  backward_interval_shiftr_count i2 i1 i0 ⊑[itv] (`i1).
Proof.
  rewrite /backward_interval_shiftr_count.
  have H := backward_interval_shiftl_count_le i2 (nb_interval_opp i1) i0.
  have := interval_opp_monotone _ _ H.
  by rewrite interval_opp_involutive.
Qed.

(** * The packaged pair.

    Both sides are [ternary_best], so the pair is [most_precise2] — the
    strongest of the three interface statements. [Z.shiftl] is total, so the
    "empty together" ingredient is the plain
    [collecting_binary_backward_empty_iff] and not the [_partial] twin
    [Z.quot] needs. *)
(** The extracted pair shares the two count halves between the two
    refinements; the [_unopt] one computes each side independently, which is
    the shape [impl_backward_itv_most_precise] is stated on. Equal on the nose:
    there is no dispatch to line up, only two [let]s. *)
Lemma impl_backward_interval_shiftl_eq (i2 i1 i0 : nb_interval) :
  impl_backward_interval_shiftl i2 i1 i0
  = impl_backward_interval_shiftl_unopt i2 i1 i0.
Proof. by []. Qed.

Lemma impl_backward_interval_shiftr_eq (i2 i1 i0 : nb_interval) :
  impl_backward_interval_shiftr i2 i1 i0
  = impl_backward_interval_shiftr_unopt i2 i1 i0.
Proof. by []. Qed.

Lemma impl_backward_interval_shiftl_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.shiftl)
    (collecting_binary_backward_right Z.shiftl)
    impl_backward_interval_shiftl.
Proof.
  have H : backward_itv_most_precise
             (collecting_binary_backward_left Z.shiftl)
             (collecting_binary_backward_right Z.shiftl)
             impl_backward_interval_shiftl_unopt.
  { apply: (impl_backward_itv_most_precise nbitv
            backward_interval_shiftl_value backward_interval_shiftl_count _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.shiftl)).
    - exact: backward_interval_shiftl_value_le.
    - exact: backward_interval_shiftl_count_le.
    - exact: backward_interval_shiftl_value_best.
    - exact: backward_interval_shiftl_count_best. }
  move=> i2 i1 i0. rewrite impl_backward_interval_shiftl_eq. exact: H.
Qed.

Lemma impl_backward_interval_shiftr_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.shiftr)
    (collecting_binary_backward_right Z.shiftr)
    impl_backward_interval_shiftr.
Proof.
  have H : backward_itv_most_precise
             (collecting_binary_backward_left Z.shiftr)
             (collecting_binary_backward_right Z.shiftr)
             impl_backward_interval_shiftr_unopt.
  { apply: (impl_backward_itv_most_precise nbitv
            backward_interval_shiftr_value backward_interval_shiftr_count _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.shiftr)).
    - exact: backward_interval_shiftr_value_le.
    - exact: backward_interval_shiftr_count_le.
    - exact: backward_interval_shiftr_value_best.
    - exact: backward_interval_shiftr_count_best. }
  move=> i2 i1 i0. rewrite impl_backward_interval_shiftr_eq. exact: H.
Qed.

(** * α-completeness is out of reach, and the witness is three elements.

    Bestness at γ is the ceiling for every backward transfer function on
    intervals; the shifts make the reason
    unusually visible. The obstruction is *divisibility in the interior of the
    result set*, which is the same fact that turns the count threshold into a
    [Z.log2 (Z.lxor ...)] rather than a plain ratio: α records only the
    extremes of a set, and divisibility does not live there.

    The witness below is smaller than the backward-[Z.add] one and kills both
    operands at once. Two result sets with the *same hull* [[-3,0]]:

      [S0 = {-3, 0}]      -- no pair works: [(-3) >> 2] is [-1], not in [S0]
      [S0' = {-3, -1, 0}] -- the value [-3] and the count [-2] both survive

    so no interval-valued function of the three αs can return both answers. *)

Local Definition nbI (i : interval) (H : non_bottom i) : nb_interval := exist _ i H.
Local Notation nb i := (nbI i ltac:(by simpl; try lia)) (only parsing).

Section Alpha_incompleteness.

Local Definition A2 : ℘ Z := {[ z | z = -3 ]}.
Local Definition A1 : ℘ Z := {[ z | z = -2 ]}.
Local Definition A0 : ℘ Z := {[ z | z = -3 \/ z = 0 ]}.

Local Lemma alpha_A2 : IsAlpha (A:=itv) (WithTop.NotTop (-3), WithTop.NotTop (-3)) A2.
Proof. apply: is_alpha_itv_attained; rewrite /A2; unfold_set; lia. Qed.

Local Lemma alpha_A1 : IsAlpha (A:=itv) (WithTop.NotTop (-2), WithTop.NotTop (-2)) A1.
Proof. apply: is_alpha_itv_attained; rewrite /A1; unfold_set; lia. Qed.

Local Lemma alpha_A0 : IsAlpha (A:=itv) (WithTop.NotTop (-3), WithTop.NotTop 0) A0.
Proof. apply: is_alpha_itv_attained; rewrite /A0; unfold_set; lia. Qed.

(** The only candidate pair is [(-3, -2)], and [Z.shiftl (-3) (-2)] is [-1],
    which [A0] does not contain. *)
Local Lemma shiftl_backward_set_empty :
  collecting_binary_backward_right Z.shiftl A2 A1 A0 ⊆⊇ ∅.
Proof.
  unfold_set_equiv => c1; unfold_set; split => //.
  move=> [c2 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
  move: Hc2 Hc1 Hc0 Heq. rewrite /A2 /A1 /A0. unfold_set.
  move=> -> -> Hc0 Heq. move: Hc0. rewrite -Heq. by compute; lia.
Qed.

Example backward_shiftl_not_alpha_complete :
  ~ (forall (i2 i1 i0 : nb_interval) (T2 T1 T0 : ℘ Z),
        IsAlpha (A:=itv) (`i2) T2 -> IsAlpha (A:=itv) (`i1) T1 ->
        IsAlpha (A:=itv) (`i0) T0 ->
        IsAlpha (A:=itv) (backward_interval_shiftl_count i2 i1 i0)
          (collecting_binary_backward_right Z.shiftl T2 T1 T0)).
Proof.
  move=> Hac.
  have H := Hac (nb (WithTop.NotTop (-3), WithTop.NotTop (-3)))
                (nb (WithTop.NotTop (-2), WithTop.NotTop (-2)))
                (nb (WithTop.NotTop (-3), WithTop.NotTop 0))
                _ _ _ alpha_A2 alpha_A1 alpha_A0.
  rewrite shiftl_backward_set_empty in H.
  (* [IsAlpha a ∅] would force [a ⊑ b] for *every* [b]; [[5,4]] refutes it. *)
  have := proj1 (H (WithTop.NotTop 5, WithTop.NotTop 4)) (fun c Hc => match Hc with end).
  by move=> /is_includedP.
Qed.

End Alpha_incompleteness.

(** * The capped refinements: what is extracted.

    [BackwardShiftOps.v]'s [shiftl_pre_{lo,hi}_capped] replace [Z.shiftl] /
    [Z.shiftr] at a count bound with [ZPrimitives]' two bounded primitives,
    falling back outside the limit: to the branch's unbounded-count answer for
    a left shift, to the endpoint at [z_to_int_limit] for a right one. That
    file's comment says why; this section is what it costs.

    STATUS: capped backward shiftl, shiftr: **sound** on both operands
      ([impl_backward_interval_shift{l,r}_capped_over]), unconditionally; and
      *equal* to the uncapped pair, hence best, whenever each sign half's
      count interval has both finite bounds within the limit for their
      direction ([count_in_shiftl_range];
      [impl_backward_interval_shift{l,r}_capped_uncapped]).

    The soundness proof does not redo the two-corner argument. It reuses
    [shiftl_value_half_is_alpha] for each half exactly as
    [backward_interval_shiftl_value_best] does, and adds only that capping
    widens ([shiftl_value_half_capped_widens]) -- one fact per finite
    fallback and nothing else. Widening survives the outer
    [ZInterval.meet i2] because a meet is an intersection ([itv_meetE]); it is
    *not* pushed through [join_possibly_bottom], whose answer is a hull rather
    than a union, so the join is re-entered from the feasible side with
    [join_possibly_bottom_sound_{l,r}] instead. *)
(* The sign-fixpoint fallbacks need nothing new: [shiftl_pre_lo_ge1] and
   [shiftl_pre_hi_le_m1] above are their facts, already proved to justify the
   [Top]-count arms of the uncapped functions -- capping reuses answers these
   functions contained. Only the right-shift fallbacks, whose value is an arm
   of nothing, need lemmas of their own ([_at_limit_{le,ge}] below). *)

(** Each capped endpoint is the exact endpoint or one of its two direction
    fallbacks; every proof below is that case split. *)
Lemma shiftl_pre_lo_capped_cases (l n : Z) (fl fr : WithTop.with_top Z) :
  shiftl_pre_lo_capped l n fl fr = WithTop.NotTop (shiftl_pre_lo l n) \/
  shiftl_pre_lo_capped l n fl fr = fl \/
  shiftl_pre_lo_capped l n fl fr = fr.
Proof.
  rewrite /shiftl_pre_lo_capped /shiftl_pre_lo.
  case: (Z_le_dec 0 n) => Hnn.
  - case: (Z_le_dec n z_to_int_limit) => Hlim; last by right; right.
    left. by rewrite /ZPrimitives.shiftr_positive_or_zero.
  - case: (Z_le_dec (- n) shiftl_alloc_limit) => Hlim; last by right; left.
    left. by rewrite /ZPrimitives.shiftl_positive_or_zero Z.shiftl_opp_r.
Qed.

Lemma shiftl_pre_hi_capped_cases (h n : Z) (fl fr : WithTop.with_top Z) :
  shiftl_pre_hi_capped h n fl fr = WithTop.NotTop (shiftl_pre_hi h n) \/
  shiftl_pre_hi_capped h n fl fr = fl \/
  shiftl_pre_hi_capped h n fl fr = fr.
Proof.
  rewrite /shiftl_pre_hi_capped /shiftl_pre_hi.
  case: (Z_le_dec 0 n) => Hnn.
  - case: (Z_le_dec n z_to_int_limit) => Hlim; last by right; right.
    left. rewrite /ZPrimitives.shiftr_positive_or_zero.
    by have -> : (0 <=? n) = true by apply/Z.leb_spec0.
  - case: (Z_le_dec (- n) shiftl_alloc_limit) => Hlim; last by right; left.
    left. rewrite /ZPrimitives.shiftl_positive_or_zero.
    by have -> : (0 <=? n) = false by apply/Z.leb_spec0; lia.
Qed.

(** The two right-shift fallbacks. Past [z_to_int_limit] the endpoint *at* the
    limit is on the correct side of the true one: both are the same value
    shifted right, and [ShiftTheory.shiftl_mono_count_nonneg] orders them by
    count. Sharper than the [Top] the left-shift direction has to use, which
    is the whole point of splitting the limit in two.

    [z_to_int_limit] stays symbolic here: it is [2 ^ 62 - 1], and any tactic
    that normalises [2 ^ z_to_int_limit] does not return. Nothing below builds
    that power. *)
Lemma shiftl_pre_lo_at_limit_le (l n : Z) :
  l <= 0 -> z_to_int_limit <= n ->
  shiftl_pre_lo_at_limit l <= shiftl_pre_lo l n.
Proof.
  move=> Hl Hn.
  rewrite /shiftl_pre_lo_at_limit /shiftl_pre_lo /ZPrimitives.shiftr_positive_or_zero.
  have H := shiftl_mono_count_nonneg (- l) (- n) (- z_to_int_limit)
              ltac:(lia) ltac:(lia).
  rewrite !Z.shiftl_opp_r in H. lia.
Qed.

Lemma shiftl_pre_hi_at_limit_ge (h n : Z) :
  0 <= h -> z_to_int_limit <= n ->
  shiftl_pre_hi h n <= shiftl_pre_hi_at_limit h.
Proof.
  move=> Hh Hn.
  have Hn0 : 0 <= n by have := z_to_int_limit_pos; lia.
  rewrite /shiftl_pre_hi_at_limit /shiftl_pre_hi /ZPrimitives.shiftr_positive_or_zero.
  have -> : (0 <=? n) = true by apply/Z.leb_spec0.
  have H := shiftl_mono_count_nonneg h (- n) (- z_to_int_limit)
              Hh ltac:(lia).
  rewrite !Z.shiftl_opp_r in H. lia.
Qed.

Lemma shiftl_value_lo_capped_widens (L0 : WithTop.with_top Z) (C : interval) (z : Z) :
  z ∈ γ[glbtop] (shiftl_value_lo L0 C) -> z ∈ γ[glbtop] (shiftl_value_lo_capped L0 C).
Proof.
  rewrite /shiftl_value_lo /shiftl_value_lo_capped.
  case: L0 => [|l] //=.
  case: Z.eqb_spec => [Hl0|Hl0] //.
  case: Z.ltb_spec => Hls.
  - case: (snd C) => [|n] //=.
    case: (shiftl_pre_lo_capped_cases l n (WithTop.NotTop 1) (WithTop.NotTop 1))
      => [->|[->|->]] // Hz;
      have := shiftl_pre_lo_ge1 l n ltac:(lia); unfold_set in Hz; unfold_set; lia.
  - case: (fst C) => [|n] //=.
    rewrite /shiftl_pre_lo_capped.
    case: (Z_le_dec 0 n) => Hnn.
    + case: (Z_le_dec n z_to_int_limit) => Hlim.
      * by rewrite /shiftl_pre_lo /ZPrimitives.shiftr_positive_or_zero.
      * have Hn : z_to_int_limit <= n by lia.
        have := shiftl_pre_lo_at_limit_le l n ltac:(lia) Hn.
        unfold_set. lia.
    + case: (Z_le_dec (- n) shiftl_alloc_limit) => Hlim; last by unfold_set.
      by rewrite /shiftl_pre_lo /ZPrimitives.shiftl_positive_or_zero Z.shiftl_opp_r.
Qed.

Lemma shiftl_value_hi_capped_widens (H0 : WithTop.with_top Z) (C : interval) (z : Z) :
  z ∈ γ[lubtop] (shiftl_value_hi H0 C) -> z ∈ γ[lubtop] (shiftl_value_hi_capped H0 C).
Proof.
  rewrite /shiftl_value_hi /shiftl_value_hi_capped.
  case: H0 => [|h] //=.
  case: Z.leb_spec => Hhs.
  - case: (fst C) => [|n] //=.
    rewrite /shiftl_pre_hi_capped.
    case: (Z_le_dec 0 n) => Hnn.
    + case: (Z_le_dec n z_to_int_limit) => Hlim.
      * rewrite /shiftl_pre_hi /ZPrimitives.shiftr_positive_or_zero.
        by have -> : (0 <=? n) = true by apply/Z.leb_spec0.
      * have Hn : z_to_int_limit <= n by lia.
        have := shiftl_pre_hi_at_limit_ge h n Hhs Hn.
        unfold_set. lia.
    + case: (Z_le_dec (- n) shiftl_alloc_limit) => Hlim; last by unfold_set.
      rewrite /shiftl_pre_hi /ZPrimitives.shiftl_positive_or_zero.
      by have -> : (0 <=? n) = false by apply/Z.leb_spec0; lia.
  - case: (snd C) => [|n] //=.
    case: (shiftl_pre_hi_capped_cases h n (WithTop.NotTop (-1)) (WithTop.NotTop (-1)))
      => [->|[->|->]] // Hz;
      have := shiftl_pre_hi_le_m1 h n ltac:(lia); unfold_set in Hz; unfold_set; lia.
Qed.

Lemma shiftl_value_half_capped_widens (i2 i0 C : interval) (z : Z) :
  z ∈ γ[itv] (shiftl_value_half i2 i0 C) ->
  z ∈ γ[itv] (shiftl_value_half_capped i2 i0 C).
Proof.
  rewrite /shiftl_value_half /shiftl_value_half_capped.
  move=> /itv_meetE [H2 HX]. apply/itv_meetE. split=> //.
  move: HX. case: (ZInterval.non_bottomb C) => //= [[Hlo Hhi]].
  split.
  - exact: shiftl_value_lo_capped_widens.
  - exact: shiftl_value_hi_capped_widens.
Qed.

Lemma is_alpha_gamma_sub (x : interval) (S : propset Z) :
  IsAlpha (A:=itv_canon_ad) x S -> forall z, z ∈ S -> z ∈ γ[itv] x.
Proof.
  move=> HA z Hz. have Hr : x ⊑[itv_canon_ad] x by reflexivity.
  by apply: (proj2 (HA x) Hr).
Qed.

Theorem backward_interval_shiftl_value_capped_over :
  ternary_overapproximation nbitv nbitv nbitv itv
    backward_interval_shiftl_value_capped
    (collecting_binary_backward_left Z.shiftl).
Proof.
  move=> i2 i1 i0.
  have Hnb2 : non_bottom (`i2) := proj2_sig i2.
  have Hnb0 : non_bottom (`i0) := proj2_sig i0.
  move=> c Hc. rewrite (shiftl_backward_leftE i2 i1 i0 c) in Hc.
  move: Hc. unfold_set. move=> [Hc2 [n [Hn Hc0]]].
  rewrite /backward_interval_shiftl_value_capped /shiftl_value_refine_capped.
  have Hfe : exists c', c' ∈ γ[itv] (`i2) /\ Z.shiftl c' n ∈ γ[itv] (`i0) by exists c.
  case: (Z_lt_le_dec n 0) => Hs.
  - apply: join_possibly_bottom_sound_r.
    apply: shiftl_value_half_capped_widens.
    apply: (is_alpha_gamma_sub _ _ (shiftl_value_half_is_alpha (`i2) (`i0) _ Hnb2 Hnb0 _)).
    + move=> m /itv_meetE [_ Hm].
      by have [Hlt Hex] := (proj1 (shiftl_count_neg_sideE _ _ m Hnb2 Hnb0) Hm).
    + unfold_set. split=> //. exists n. split=> //. apply/itv_meetE. split=> //.
      apply/(shiftl_count_neg_sideE _ _ n Hnb2 Hnb0). by split.
  - apply: join_possibly_bottom_sound_l.
    apply: shiftl_value_half_capped_widens.
    apply: (is_alpha_gamma_sub _ _ (shiftl_value_half_is_alpha (`i2) (`i0) _ Hnb2 Hnb0 _)).
    + move=> m /itv_meetE [_ Hm].
      by have [Hge Hex] := (proj1 (shiftl_count_pos_sideE _ _ m Hnb2 Hnb0) Hm).
    + unfold_set. split=> //. exists n. split=> //. apply/itv_meetE. split=> //.
      apply/(shiftl_count_pos_sideE _ _ n Hnb2 Hnb0). by split.
Qed.

Theorem backward_interval_shiftr_value_capped_over :
  ternary_overapproximation nbitv nbitv nbitv itv
    backward_interval_shiftr_value_capped
    (collecting_binary_backward_left Z.shiftr).
Proof.
  move=> i2 i1 i0 c Hc.
  have H := backward_interval_shiftl_value_capped_over i2 (nb_interval_opp i1) i0.
  rewrite /backward_interval_shiftr_value_capped. apply: H.
  rewrite (shiftl_backward_leftE i2 (nb_interval_opp i1) i0 c)
          -(shiftr_left_setE i2 i1 i0 c). exact: Hc.
Qed.

Lemma backward_interval_shiftl_value_capped_le (i2 i1 i0 : nb_interval) :
  backward_interval_shiftl_value_capped i2 i1 i0 ⊑[itv] (`i2).
Proof.
  rewrite /backward_interval_shiftl_value_capped /shiftl_value_refine_capped.
  by apply: join_possibly_bottom_lower_bound;
     rewrite /shiftl_value_half_capped; exact: itv_meet_lower_bound_l.
Qed.

Lemma backward_interval_shiftr_value_capped_le (i2 i1 i0 : nb_interval) :
  backward_interval_shiftr_value_capped i2 i1 i0 ⊑[itv] (`i2).
Proof.
  rewrite /backward_interval_shiftr_value_capped.
  exact: (backward_interval_shiftl_value_capped_le i2 (nb_interval_opp i1) i0).
Qed.

Lemma impl_backward_interval_shiftl_capped_eq (i2 i1 i0 : nb_interval) :
  impl_backward_interval_shiftl_capped i2 i1 i0
  = impl_backward_interval_shiftl_capped_unopt i2 i1 i0.
Proof. by []. Qed.

Lemma impl_backward_interval_shiftr_capped_eq (i2 i1 i0 : nb_interval) :
  impl_backward_interval_shiftr_capped i2 i1 i0
  = impl_backward_interval_shiftr_capped_unopt i2 i1 i0.
Proof. by []. Qed.

Lemma impl_backward_interval_shiftl_capped_over :
  backward_itv_overapproximation
    (collecting_binary_backward_left Z.shiftl)
    (collecting_binary_backward_right Z.shiftl)
    impl_backward_interval_shiftl_capped.
Proof.
  have H : backward_itv_overapproximation
             (collecting_binary_backward_left Z.shiftl)
             (collecting_binary_backward_right Z.shiftl)
             impl_backward_interval_shiftl_capped_unopt.
  { apply: (impl_backward_itv_overapproximation nbitv
            backward_interval_shiftl_value_capped backward_interval_shiftl_count _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.shiftl)).
    - exact: backward_interval_shiftl_value_capped_le.
    - exact: backward_interval_shiftl_count_le.
    - exact: backward_interval_shiftl_value_capped_over.
    - move=> i2 i1 i0. have Hb := backward_interval_shiftl_count_best i2 i1 i0.
      by apply: most_precise_overapproximates. }
  move=> i2 i1 i0. rewrite impl_backward_interval_shiftl_capped_eq. exact: H.
Qed.

Lemma impl_backward_interval_shiftr_capped_over :
  backward_itv_overapproximation
    (collecting_binary_backward_left Z.shiftr)
    (collecting_binary_backward_right Z.shiftr)
    impl_backward_interval_shiftr_capped.
Proof.
  have H : backward_itv_overapproximation
             (collecting_binary_backward_left Z.shiftr)
             (collecting_binary_backward_right Z.shiftr)
             impl_backward_interval_shiftr_capped_unopt.
  { apply: (impl_backward_itv_overapproximation nbitv
            backward_interval_shiftr_value_capped backward_interval_shiftr_count _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.shiftr)).
    - exact: backward_interval_shiftr_value_capped_le.
    - exact: backward_interval_shiftr_count_le.
    - exact: backward_interval_shiftr_value_capped_over.
    - move=> i2 i1 i0. have Hb := backward_interval_shiftr_count_best i2 i1 i0.
      by apply: most_precise_overapproximates. }
  move=> i2 i1 i0. rewrite impl_backward_interval_shiftr_capped_eq. exact: H.
Qed.

(** The count of a backward left shift is used as a *right* shift count -- to
    invert [x << n] you shift back by [n] -- so the limits are the other way
    round from the forward direction, and the condition is
    [ShiftTheory.bound_in_shiftr_range] rather than [bound_in_shiftl_range]. *)
Lemma shiftl_pre_lo_capped_eq (l n : Z) (fl fr : WithTop.with_top Z) :
  bound_in_shiftr_range (WithTop.NotTop n) ->
  shiftl_pre_lo_capped l n fl fr = WithTop.NotTop (shiftl_pre_lo l n).
Proof.
  move=> [Hr Hl]. rewrite /shiftl_pre_lo_capped /shiftl_pre_lo.
  case: (Z_le_dec 0 n) => Hnn.
  - case: (Z_le_dec n z_to_int_limit) => Hlim; last by exfalso; apply: Hlim; apply: Hr.
    by rewrite /ZPrimitives.shiftr_positive_or_zero.
  - case: (Z_le_dec (- n) shiftl_alloc_limit) => Hlim;
      last by exfalso; apply: Hlim; apply: Hl; lia.
    by rewrite /ZPrimitives.shiftl_positive_or_zero Z.shiftl_opp_r.
Qed.

Lemma shiftl_pre_hi_capped_eq (h n : Z) (fl fr : WithTop.with_top Z) :
  bound_in_shiftr_range (WithTop.NotTop n) ->
  shiftl_pre_hi_capped h n fl fr = WithTop.NotTop (shiftl_pre_hi h n).
Proof.
  move=> [Hr Hl]. rewrite /shiftl_pre_hi_capped /shiftl_pre_hi.
  case: (Z_le_dec 0 n) => Hnn.
  - case: (Z_le_dec n z_to_int_limit) => Hlim; last by exfalso; apply: Hlim; apply: Hr.
    rewrite /ZPrimitives.shiftr_positive_or_zero.
    by have -> : (0 <=? n) = true by apply/Z.leb_spec0.
  - case: (Z_le_dec (- n) shiftl_alloc_limit) => Hlim;
      last by exfalso; apply: Hlim; apply: Hl; lia.
    rewrite /ZPrimitives.shiftl_positive_or_zero.
    by have -> : (0 <=? n) = false by apply/Z.leb_spec0; lia.
Qed.

Definition count_in_shiftl_range (C : interval) : Prop :=
  bound_in_shiftr_range (fst C) /\ bound_in_shiftr_range (snd C).

Lemma shiftl_value_lo_capped_eq (L0 : WithTop.with_top Z) (C : interval) :
  count_in_shiftl_range C ->
  shiftl_value_lo_capped L0 C = shiftl_value_lo L0 C.
Proof.
  move=> [Hf Hs]. rewrite /shiftl_value_lo_capped /shiftl_value_lo.
  case: L0 => [|l] //=.
  case: Z.eqb_spec => // Hl0.
  case: Z.ltb_spec => Hls.
  - case: (snd C) Hs => [|n] Hs //=. by rewrite (shiftl_pre_lo_capped_eq _ _ _ _ Hs).
  - case: (fst C) Hf => [|n] Hf //=. by rewrite (shiftl_pre_lo_capped_eq _ _ _ _ Hf).
Qed.

Lemma shiftl_value_hi_capped_eq (H0 : WithTop.with_top Z) (C : interval) :
  count_in_shiftl_range C ->
  shiftl_value_hi_capped H0 C = shiftl_value_hi H0 C.
Proof.
  move=> [Hf Hs]. rewrite /shiftl_value_hi_capped /shiftl_value_hi.
  case: H0 => [|h] //=.
  case: Z.leb_spec => Hhs.
  - case: (fst C) Hf => [|n] Hf //=. by rewrite (shiftl_pre_hi_capped_eq _ _ _ _ Hf).
  - case: (snd C) Hs => [|n] Hs //=. by rewrite (shiftl_pre_hi_capped_eq _ _ _ _ Hs).
Qed.

Lemma shiftl_value_half_capped_eq (i2 i0 C : interval) :
  count_in_shiftl_range C ->
  shiftl_value_half_capped i2 i0 C = shiftl_value_half i2 i0 C.
Proof.
  move=> HC. rewrite /shiftl_value_half_capped /shiftl_value_half.
  case: (ZInterval.non_bottomb C) => //.
  by rewrite shiftl_value_lo_capped_eq // shiftl_value_hi_capped_eq.
Qed.


(** The top-level agreement. The condition is on each sign half's count
    interval rather than on [i1] directly, which is the honest place for it:
    when [fst i1] is [Top] the half's low bound comes from the feasible-count
    side ([shiftl_count_{pos,neg}_side], a [Z.log2] of the [i2]/[i0] bounds),
    not from [i1] at all. When both halves are in range the two functions are
    equal on the nose, so every result proved of the uncapped pair --
    [impl_backward_interval_shift{l,r}_most_precise] above included --
    transfers by rewriting. *)
Lemma impl_backward_interval_shiftl_capped_uncapped (i2 i1 i0 : nb_interval) :
  count_in_shiftl_range (ZInterval.meet (`i1) (shiftl_count_pos_side (`i2) (`i0))) ->
  count_in_shiftl_range (ZInterval.meet (`i1) (shiftl_count_neg_side (`i2) (`i0))) ->
  impl_backward_interval_shiftl_capped i2 i1 i0
  = impl_backward_interval_shiftl i2 i1 i0.
Proof.
  move=> Hp Hn.
  rewrite /impl_backward_interval_shiftl_capped /impl_backward_interval_shiftl.
  by rewrite (shiftl_value_half_capped_eq _ _ _ Hp)
             (shiftl_value_half_capped_eq _ _ _ Hn).
Qed.

Lemma impl_backward_interval_shiftr_capped_uncapped (i2 i1 i0 : nb_interval) :
  count_in_shiftl_range
    (ZInterval.meet (interval_opp (`i1)) (shiftl_count_pos_side (`i2) (`i0))) ->
  count_in_shiftl_range
    (ZInterval.meet (interval_opp (`i1)) (shiftl_count_neg_side (`i2) (`i0))) ->
  impl_backward_interval_shiftr_capped i2 i1 i0
  = impl_backward_interval_shiftr i2 i1 i0.
Proof.
  move=> Hp Hn.
  rewrite /impl_backward_interval_shiftr_capped /impl_backward_interval_shiftr.
  by rewrite (shiftl_value_half_capped_eq _ _ _ Hp)
             (shiftl_value_half_capped_eq _ _ _ Hn).
Qed.
