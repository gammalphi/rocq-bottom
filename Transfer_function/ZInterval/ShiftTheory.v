(* ShiftTheory.v - [Z.shiftl] and [Z.shiftr] transfer functions for the
   ZInterval single-value abstraction: [interval_shiftl] / [interval_shiftr]
   on two intervals, the value and the shift count. *)

(* STATUS: shiftl, shiftr: sound + best + α-complete
     ([interval_shift{l,r}_{sound,best,alpha_complete}],
      [nb_interval_shift{l,r}_best]); provably not exact
     ([interval_shiftl_not_exact]).

     capped shiftl, shiftr -- the forms that are extracted, and what
     [ZIntervalTransferAPI.Forward.shiftl]/[shiftr] are: sound ([interval_shift{l,r}_capped_sound]),
     and equal to the uncapped ones, hence best and α-complete, whenever
     the count interval's finite bounds are within the limit for their
     direction ([bound_in_shift{l,r}_range])
     ([interval_shift{l,r}_capped_{eq,best}]). The last section of this
     file; [ZIntervalOps.v] says why the cap exists.

   [ZIntervalOps.v]'s section header records why the concrete semantics is the
   total [Z.shiftl] rather than a partial one guarded by [0 <= n], and what
   makes the transfer function a two-corner formula. This file proves it: the
   first section is the arithmetic of [Z.shiftl] over the whole of [Z] — two
   monotonicity laws, the two right-shift fixpoints, and unboundedness in each
   argument (value and count) — and the second turns each into one bound of
   the image. *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Quadrivalent.
Require Import Primitives. (* the two shift limits, for the capped shifts *)
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.ZIntervalOps.
Require Import Transfer_function.ZInterval.OppTheory.
Open Scope Z_scope.

(** * Arithmetic of [Z.shiftl] over the whole of [Z].

    [Local] because [BitOpBackwardTheory.v] has a [nat]-indexed twin of the
    same name; neither belongs in a transfer-function file. *)
Local Lemma pow2_pos (k : Z) : 0 <= k -> 0 < 2 ^ k.
Proof. move=> Hk. apply: Z.pow_pos_nonneg; lia. Qed.

Lemma shiftl_mono_val (n x y : Z) : x <= y -> Z.shiftl x n <= Z.shiftl y n.
Proof.
  move=> Hxy. case: (Z_le_gt_dec 0 n) => Hn.
  - rewrite !(Z.shiftl_mul_pow2 _ n) //. have := pow2_pos n Hn. nia.
  - have Hn' : n <= 0 by lia.
    rewrite !(Z.shiftl_div_pow2 _ n Hn').
    apply: Z.div_le_mono => //. apply: pow2_pos; lia.
Qed.

Lemma shiftl_nonpos (x n : Z) : x <= 0 -> Z.shiftl x n <= 0.
Proof. move=> Hx. have := shiftl_mono_val n x 0 Hx. by rewrite Z.shiftl_0_l. Qed.

Lemma shiftl_positive_or_zero (x n : Z) : 0 <= x -> 0 <= Z.shiftl x n.
Proof. move=> Hx. have := shiftl_mono_val n 0 x Hx. by rewrite Z.shiftl_0_l. Qed.

(** Sharper than [shiftl_nonpos] at a strictly negative value, and the sharp
    form is what the capped transfer function needs: [-1] is a sound upper
    bound of [Z.shiftl x ·] at *every* count, not only in the right-shift
    limit. *)
Lemma shiftl_neg_le_m1 (x n : Z) : x < 0 -> Z.shiftl x n <= -1.
Proof. move=> Hx. have : Z.shiftl x n < 0 by apply/Z.shiftl_neg; lia. lia. Qed.

(** Two right shifts compose: [x >> (-m)] is [x >> (-n)] shifted a further
    [n - m].  This is [Z.div_div], and it is what makes the count-monotonicity
    proof below a single [Z.div_le_{lower,upper}_bound] rather than a
    case analysis on the sign of the quotient. *)
Lemma shiftl_split_right (x m n : Z) :
  m <= n -> n <= 0 -> Z.shiftl x m = Z.shiftl x n / 2 ^ (n - m).
Proof.
  move=> Hmn Hn.
  have Hp : 0 < 2 ^ (- n) by apply: pow2_pos; lia.
  have Hq : 0 < 2 ^ (n - m) by apply: pow2_pos; lia.
  have E : Z.shiftl x n / 2 ^ (n - m) = x / (2 ^ (- n) * 2 ^ (n - m)).
  { rewrite (Z.shiftl_div_pow2 x n Hn). apply: Z.div_div; lia. }
  have E2 : 2 ^ (- n) * 2 ^ (n - m) = 2 ^ (- m).
  { have := Z.pow_add_r 2 (- n) (n - m) ltac:(lia) ltac:(lia).
    have -> : - n + (n - m) = - m by lia. by move=> ->. }
  by rewrite E E2 (Z.shiftl_div_pow2 x m ltac:(lia)).
Qed.

Lemma shiftl_mono_count_nonneg (x m n : Z) :
  0 <= x -> m <= n -> Z.shiftl x m <= Z.shiftl x n.
Proof.
  move=> Hx Hmn.
  case: (Z_le_gt_dec 0 m) => Hm; case: (Z_le_gt_dec 0 n) => Hn; try lia.
  - rewrite !(Z.shiftl_mul_pow2 x) //.
    have := Z.pow_le_mono_r 2 m n ltac:(lia) Hmn.
    have := pow2_pos m Hm. nia.
  - (* m < 0 <= n: shrink to [x], then grow from it. *)
    rewrite (Z.shiftl_div_pow2 x m ltac:(lia)) (Z.shiftl_mul_pow2 x n Hn).
    have Hp : 0 < 2 ^ (- m) by apply: pow2_pos; lia.
    have H1 : x / 2 ^ (- m) <= x.
    { apply: Z.div_le_upper_bound => //.
      have := Z.pow_le_mono_r 2 0 (- m) ltac:(lia) ltac:(lia). simpl. nia. }
    have := Z.pow_le_mono_r 2 0 n ltac:(lia) Hn. simpl. nia.
  - rewrite (shiftl_split_right x m n Hmn ltac:(lia)).
    have Hq : 0 < 2 ^ (n - m) by apply: pow2_pos; lia.
    apply: Z.div_le_upper_bound => //.
    have := shiftl_positive_or_zero x n Hx. nia.
Qed.

Lemma shiftl_mono_count_nonpos (x m n : Z) :
  x <= 0 -> m <= n -> Z.shiftl x n <= Z.shiftl x m.
Proof.
  move=> Hx Hmn.
  case: (Z_le_gt_dec 0 m) => Hm; case: (Z_le_gt_dec 0 n) => Hn; try lia.
  - rewrite !(Z.shiftl_mul_pow2 x) //.
    have := Z.pow_le_mono_r 2 m n ltac:(lia) Hmn.
    have := pow2_pos m Hm. nia.
  - rewrite (Z.shiftl_div_pow2 x m ltac:(lia)) (Z.shiftl_mul_pow2 x n Hn).
    have Hp : 0 < 2 ^ (- m) by apply: pow2_pos; lia.
    have H1 : x <= x / 2 ^ (- m).
    { apply: Z.div_le_lower_bound => //.
      have := Z.pow_le_mono_r 2 0 (- m) ltac:(lia) ltac:(lia). simpl. nia. }
    have := Z.pow_le_mono_r 2 0 n ltac:(lia) Hn. simpl. nia.
  - rewrite (shiftl_split_right x m n Hmn ltac:(lia)).
    have Hq : 0 < 2 ^ (n - m) by apply: pow2_pos; lia.
    apply: Z.div_le_lower_bound => //.
    have := shiftl_nonpos x n Hx. nia.
Qed.

(** Shifting right past the value's own width is a fixpoint: the sign bit,
    replicated.  Stated with a *sufficient* count rather than an existential,
    so the α proofs can feed it whatever witness the unbounded-shift set
    hands back. *)
Lemma shiftl_far_right_zero (x n : Z) : 0 <= x -> n <= - x -> Z.shiftl x n = 0.
Proof.
  move=> Hx Hn.
  have Hlt : x < 2 ^ x by apply: Z.pow_gt_lin_r; lia.
  have E : Z.shiftl x (- x) = 0.
  { rewrite (Z.shiftl_div_pow2 x (- x) ltac:(lia)) Z.opp_involutive.
    apply: Z.div_small; lia. }
  have := shiftl_mono_count_nonneg x n (- x) Hx Hn.
  have := shiftl_positive_or_zero x n Hx. lia.
Qed.

Lemma shiftl_far_right_m1 (x n : Z) : x < 0 -> n <= x -> Z.shiftl x n = -1.
Proof.
  move=> Hx Hn.
  have Hlt : - x < 2 ^ (- x) by apply: Z.pow_gt_lin_r; lia.
  have Hp : 0 < 2 ^ (- x) by apply: pow2_pos; lia.
  have E : Z.shiftl x x = -1.
  { rewrite (Z.shiftl_div_pow2 x x ltac:(lia)).
    have Hlo : -1 <= x / 2 ^ (- x) by apply: Z.div_le_lower_bound; lia.
    have Hhi : x / 2 ^ (- x) < 0 by apply: Z.div_lt_upper_bound; lia.
    lia. }
  have := shiftl_mono_count_nonpos x n x ltac:(lia) Hn.
  have Hneg : Z.shiftl x n < 0 by apply/Z.shiftl_neg.
  lia.
Qed.

(** Unboundedness in the count, for a value of either strict sign. *)
Lemma shiftl_unbounded_above (x M : Z) : 0 < x -> exists n, M < Z.shiftl x n.
Proof.
  move=> Hx. exists (Z.max 0 M).
  have Hk : 0 <= Z.max 0 M by lia.
  have Hlt : Z.max 0 M < 2 ^ Z.max 0 M by apply: Z.pow_gt_lin_r; lia.
  rewrite (Z.shiftl_mul_pow2 x _ Hk). nia.
Qed.

Lemma shiftl_unbounded_below (x M : Z) : x < 0 -> exists n, Z.shiftl x n < M.
Proof.
  move=> Hx. exists (Z.max 0 (- M)).
  have Hk : 0 <= Z.max 0 (- M) by lia.
  have Hlt : Z.max 0 (- M) < 2 ^ Z.max 0 (- M) by apply: Z.pow_gt_lin_r; lia.
  rewrite (Z.shiftl_mul_pow2 x _ Hk). nia.
Qed.

(** Unboundedness in the *value*, at a fixed count: needed where the value
    operand is unbounded and the count is an arbitrary member of its set.
    [(|M|+1) * 2^k] with [k] the right-shift amount survives the shift
    exactly, so one witness serves both signs of the count. *)
Lemma shiftl_val_unbounded_above (n M : Z) : exists x, M < Z.shiftl x n.
Proof.
  set k := Z.max 0 (- n).
  have Hk : 0 <= k by lia.
  have Hp : 0 < 2 ^ k by apply: pow2_pos.
  exists ((Z.abs M + 1) * 2 ^ k).
  case: (Z_le_gt_dec 0 n) => Hn.
  - have Hk0 : k = 0 by rewrite /k; lia.
    rewrite Hk0 Z.pow_0_r Z.mul_1_r (Z.shiftl_mul_pow2 _ n Hn).
    have := pow2_pos n ltac:(lia). nia.
  - have Hkn : k = - n by rewrite /k; lia.
    rewrite (Z.shiftl_div_pow2 _ n ltac:(lia)) -Hkn Z.div_mul; lia.
Qed.

Lemma shiftl_val_unbounded_below (n M : Z) : exists x, Z.shiftl x n < M.
Proof.
  set k := Z.max 0 (- n).
  have Hk : 0 <= k by lia.
  have Hp : 0 < 2 ^ k by apply: pow2_pos.
  exists ((- (Z.abs M) - 1) * 2 ^ k).
  case: (Z_le_gt_dec 0 n) => Hn.
  - have Hk0 : k = 0 by rewrite /k; lia.
    rewrite Hk0 Z.pow_0_r Z.mul_1_r (Z.shiftl_mul_pow2 _ n Hn).
    have := pow2_pos n ltac:(lia). nia.
  - have Hkn : k = - n by rewrite /k; lia.
    rewrite (Z.shiftl_div_pow2 _ n ltac:(lia)) -Hkn Z.div_mul; lia.
Qed.


Section Interval_shiftl.

  Local Notation shl_set := (collecting_binary_forward Z.shiftl).

  (** The upper bound of the image.  The largest value [h2] is extremal
      whatever the count, so only the *count* that maximises [Z.shiftl h2 ·]
      has to be chosen, and its sign decides: [h1] when [h2] is positive,
      [l1] when it is negative. *)
  Lemma shiftl_lub (l2 h2 l1 h1 : WithTop.with_top Z) (S2 S1 : ℘ Z) :
    IsAlpha (A:=itv) (l2, h2) S2 -> IsAlpha (A:=itv) (l1, h1) S1 ->
    (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
    IsAlpha (A:=lubtop) (bound_shiftl_hi h2 l1 h1) (shl_set S2 S1).
  Proof.
    move=> Ha2 Ha1 Hex2 Hex1.
    have HS2 := gamma_alpha_extensive itv _ _ Ha2.
    have HS1 := gamma_alpha_extensive itv _ _ Ha1.
    move: (Ha2) => /Conjunction.is_alpha_pair_iff [_ Hlub2].
    move: (Ha1) => /Conjunction.is_alpha_pair_iff [Hglb1 Hlub1].
    apply: (itv_attained_high_witness l2 h2 S2 Ha2 Hex2) => Hath2.
    apply: (itv_attained_low_witness l1 h1 S1 Ha1 Hex1) => Hatl1.
    apply: (itv_attained_high_witness l1 h1 S1 Ha1 Hex1) => Hath1.
    clear Ha2 Ha1.
    case: h2 Hlub2 Hath2 HS2 => [|x] Hlub2 Hath2 HS2 /=.
    - (* value unbounded above: so is the image, at any count. *)
      move: Hex1 => [c1 Hc1].
      apply: lubtop_top_of_unbounded_nn => M.
      have [t Ht] := shiftl_val_unbounded_above c1 M.
      apply: (is_alpha_lubtop_top_witness S2 t Hlub2) => -[c2 [Hc2 Hlt]].
      move=> Hn; apply: Hn. exists (Z.shiftl c2 c1); split.
      + by exists c2, c1.
      + have := shiftl_mono_val c1 t c2 ltac:(lia). lia.
    - case: Z.eqb_spec => [Hxz|Hx0].
      + (* the value collapses to {0}: so does the image. *)
        move: Hex1 => [c1 Hc1].
        apply: lubtop_of_max.
        * exists x, c1. repeat split=> //. by rewrite Hxz Z.shiftl_0_l.
        * move=> z [c2 [c1' [Hc2 [Hc1' <-]]]].
          have /gamma_itv_high Hle := HS2 _ Hc2.
          apply: shiftl_nonpos. lia.
      + case: Z.ltb_spec => Hxs.
        * (* positive value: the largest count is extremal. *)
          case: h1 Hlub1 Hath1 HS1 => [|n] Hlub1 Hath1 HS1 /=.
          -- apply: lubtop_top_of_unbounded_nn => M.
             have [n0 Hn0] := shiftl_unbounded_above x M Hxs.
             apply: (is_alpha_lubtop_top_witness S1 n0 Hlub1) => -[c1 [Hc1 Hlt]].
             move=> Hn; apply: Hn. exists (Z.shiftl x c1); split.
             ++ by exists x, c1.
             ++ have := shiftl_mono_count_nonneg x n0 c1 ltac:(lia) ltac:(lia). lia.
          -- apply: lubtop_of_max; first by exists x, n.
             move=> z [c2 [c1 [Hc2 [Hc1 <-]]]].
             have /gamma_itv_high Hle2 := HS2 _ Hc2.
             have /gamma_itv_high Hle1 := HS1 _ Hc1.
             have := shiftl_mono_val c1 c2 x Hle2.
             have := shiftl_mono_count_nonneg x c1 n ltac:(lia) Hle1. lia.
        * (* negative value: the smallest count is extremal, and an
             unbounded one lands exactly on [-1]. *)
          case: l1 Hglb1 Hatl1 HS1 => [|n] Hglb1 Hatl1 HS1 /=.
          -- apply: (is_alpha_glbtop_top_witness S1 x Hglb1) => -[c1 [Hc1 Hlt]].
             apply: lubtop_of_max.
             ++ exists x, c1. repeat split=> //. apply: shiftl_far_right_m1; lia.
             ++ move=> z [c2 [c1' [Hc2 [Hc1' <-]]]].
                have /gamma_itv_high Hle2 := HS2 _ Hc2.
                have : Z.shiftl c2 c1' < 0 by apply/Z.shiftl_neg; lia.
                lia.
          -- apply: lubtop_of_max; first by exists x, n.
             move=> z [c2 [c1 [Hc2 [Hc1 <-]]]].
             have /gamma_itv_high Hle2 := HS2 _ Hc2.
             have /gamma_itv_low Hge1 := HS1 _ Hc1.
             have := shiftl_mono_val c1 c2 x Hle2.
             have := shiftl_mono_count_nonpos x n c1 ltac:(lia) Hge1. lia.
  Qed.

  (** The lower bound, dual in every case: the smallest value [l2] is
      extremal, and the count that minimises [Z.shiftl l2 ·] is [l1] when
      [l2] is positive, [h1] when it is negative. *)
  Lemma shiftl_glb (l2 h2 l1 h1 : WithTop.with_top Z) (S2 S1 : ℘ Z) :
    IsAlpha (A:=itv) (l2, h2) S2 -> IsAlpha (A:=itv) (l1, h1) S1 ->
    (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
    IsAlpha (A:=glbtop) (bound_shiftl_lo l2 l1 h1) (shl_set S2 S1).
  Proof.
    move=> Ha2 Ha1 Hex2 Hex1.
    have HS2 := gamma_alpha_extensive itv _ _ Ha2.
    have HS1 := gamma_alpha_extensive itv _ _ Ha1.
    move: (Ha2) => /Conjunction.is_alpha_pair_iff [Hglb2 _].
    move: (Ha1) => /Conjunction.is_alpha_pair_iff [Hglb1 Hlub1].
    apply: (itv_attained_low_witness l2 h2 S2 Ha2 Hex2) => Hatl2.
    apply: (itv_attained_low_witness l1 h1 S1 Ha1 Hex1) => Hatl1.
    apply: (itv_attained_high_witness l1 h1 S1 Ha1 Hex1) => Hath1.
    clear Ha2 Ha1.
    case: l2 Hglb2 Hatl2 HS2 => [|x] Hglb2 Hatl2 HS2 /=.
    - (* value unbounded below: so is the image, at any count. *)
      move: Hex1 => [c1 Hc1].
      apply: glbtop_top_of_unbounded_nn => M.
      have [t Ht] := shiftl_val_unbounded_below c1 M.
      apply: (is_alpha_glbtop_top_witness S2 t Hglb2) => -[c2 [Hc2 Hlt]].
      move=> Hn; apply: Hn. exists (Z.shiftl c2 c1); split.
      + by exists c2, c1.
      + have := shiftl_mono_val c1 c2 t ltac:(lia). lia.
    - case: Z.eqb_spec => [Hxz|Hx0].
      + move: Hex1 => [c1 Hc1].
        apply: glbtop_of_min.
        * exists x, c1. repeat split=> //. by rewrite Hxz Z.shiftl_0_l.
        * move=> z [c2 [c1' [Hc2 [Hc1' <-]]]].
          have /gamma_itv_low Hge := HS2 _ Hc2.
          apply: shiftl_positive_or_zero. lia.
      + case: Z.ltb_spec => Hxs.
        * (* positive value: the smallest count is extremal, and an
             unbounded one lands exactly on [0]. *)
          case: l1 Hglb1 Hatl1 HS1 => [|n] Hglb1 Hatl1 HS1 /=.
          -- apply: (is_alpha_glbtop_top_witness S1 (- x) Hglb1) => -[c1 [Hc1 Hlt]].
             apply: glbtop_of_min.
             ++ exists x, c1. repeat split=> //. apply: shiftl_far_right_zero; lia.
             ++ move=> z [c2 [c1' [Hc2 [Hc1' <-]]]].
                have /gamma_itv_low Hge2 := HS2 _ Hc2.
                apply: shiftl_positive_or_zero. lia.
          -- apply: glbtop_of_min; first by exists x, n.
             move=> z [c2 [c1 [Hc2 [Hc1 <-]]]].
             have /gamma_itv_low Hge2 := HS2 _ Hc2.
             have /gamma_itv_low Hge1 := HS1 _ Hc1.
             have := shiftl_mono_val c1 x c2 Hge2.
             have := shiftl_mono_count_nonneg x n c1 ltac:(lia) Hge1. lia.
        * (* negative value: the largest count is extremal. *)
          case: h1 Hlub1 Hath1 HS1 => [|n] Hlub1 Hath1 HS1 /=.
          -- apply: glbtop_top_of_unbounded_nn => M.
             have [n0 Hn0] := shiftl_unbounded_below x M ltac:(lia).
             apply: (is_alpha_lubtop_top_witness S1 n0 Hlub1) => -[c1 [Hc1 Hlt]].
             move=> Hn; apply: Hn. exists (Z.shiftl x c1); split.
             ++ by exists x, c1.
             ++ have := shiftl_mono_count_nonpos x n0 c1 ltac:(lia) ltac:(lia). lia.
          -- apply: glbtop_of_min; first by exists x, n.
             move=> z [c2 [c1 [Hc2 [Hc1 <-]]]].
             have /gamma_itv_low Hge2 := HS2 _ Hc2.
             have /gamma_itv_high Hle1 := HS1 _ Hc1.
             have := shiftl_mono_val c1 x c2 Hge2.
             have := shiftl_mono_count_nonpos x c1 n ltac:(lia) Hle1. lia.
  Qed.
  (** Both bounds at once. No side condition beyond non-emptiness of the two
      operand sets: unlike [Z.mul], no bound configuration is inspected — each
      half reads one bound of the value and both of the count. *)
  Lemma interval_shiftl_alpha_complete (i2 i1 : interval) (S2 S1 : ℘ Z) :
    (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
    binary_alpha_complete itv itv itv interval_shiftl
      (collecting_binary_forward Z.shiftl) i2 i1 S2 S1.
  Proof.
    move: i2 i1 => [l2 h2] [l1 h1] Hex2 Hex1 Ha2 Ha1.
    apply/Conjunction.is_alpha_pair_iff; split.
    - exact: (shiftl_glb l2 h2 l1 h1 S2 S1).
    - exact: (shiftl_lub l2 h2 l1 h1 S2 S1).
  Qed.

  Theorem interval_shiftl_best (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    BestAbstraction (A:=itv) (interval_shiftl i2 i1)
      (collecting_binary_forward Z.shiftl (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    have MR2 := non_bottom_MaximallyReduced _ Hnb2.
    have MR1 := non_bottom_MaximallyReduced _ Hnb1.
    have /non_bottom_non_empty Hex2 := Hnb2.
    have /non_bottom_non_empty Hex1 := Hnb1.
    exact: (binary_alpha_complete_to_best itv itv itv interval_shiftl
              _ _ _ (interval_shiftl_alpha_complete i2 i1 _ _ Hex2 Hex1)).
  Qed.

  (** Soundness on the raw carrier: the two concrete witnesses
      [binary_overapproximation] hands us establish the side conditions of
      [interval_shiftl_best]. *)
  Lemma interval_shiftl_sound :
    binary_overapproximation itv itv itv interval_shiftl
      (collecting_binary_forward Z.shiftl).
  Proof.
    overapproximation_proof.
    have Hnb2 : non_bottom a2 by apply/non_bottom_non_empty; exists c2.
    have Hnb1 : non_bottom a1 by apply/non_bottom_non_empty; exists c1.
    have HB := interval_shiftl_best a2 a1 Hnb2 Hnb1.
    apply: best_abstraction_overapproximates.
    unfold_set. by exists c2, c1.
  Qed.

  Definition nb_interval_shiftl :=
    non_bottom_lift_total_binary interval_shiftl Z.shiftl (Hsound:=interval_shiftl_sound).

  Theorem nb_interval_shiftl_best :
    binary_best nbitv nbitv nbitv nb_interval_shiftl (collecting_binary_forward Z.shiftl).
  Proof.
    move=> [j2 P2] [j1 P1].
    have [Hover Hopt] :=
      proj1 (best_abstraction_iff _ _) (interval_shiftl_best j2 j1 P2 P1).
    apply/best_abstraction_iff. split; first exact: Hover.
    by move=> [a' Pa'] Ha'; apply: (Hopt a').
  Qed.

  (** Best is the ceiling: the image has holes. [1 << [0,2]] is [{1,2,4}],
      whose hull [[1,4]] contains [3]. *)
  Example interval_shiftl_not_exact :
    ~ (binary_exact itv itv itv interval_shiftl (collecting_binary_forward Z.shiftl)).
  Proof.
    move=> Hex.
    have H3 : 3 ∈ γ[itv] (interval_shiftl (WithTop.NotTop 1, WithTop.NotTop 1)
                                          (WithTop.NotTop 0, WithTop.NotTop 2)).
    { by unfold_set. }
    move: (Hex (WithTop.NotTop 1, WithTop.NotTop 1)
               (WithTop.NotTop 0, WithTop.NotTop 2)).
    rewrite /ExactlyRepresents propset_equiv_iff => Heq.
    have HU := unfold_set_equiv.
    move: (proj1 (Heq 3) H3) => -[c2 [c1 [Hc2 [Hc1 Hshl]]]].
    have /gamma_itv_low Hl2 := Hc2. have /gamma_itv_high Hh2 := Hc2.
    have /gamma_itv_low Hl1 := Hc1. have /gamma_itv_high Hh1 := Hc1.
    have Hc2e : c2 = 1 by lia.
    move: Hshl; rewrite Hc2e Z.shiftl_1_l => Hpow.
    have Hcase : c1 = 0 \/ c1 = 1 \/ c1 = 2 by lia.
    move: Hpow. by case: Hcase => [->|[->|->]] => H; discriminate H.
  Qed.

End Interval_shiftl.


Section Interval_shiftr.

  (** [Z.shiftr x n] *is* [Z.shiftl x (- n)] — that is Rocq's definition, not
      a lemma — and [interval_opp] is exact, so the right shift needs no
      development of its own. Everything below is the left-shift result
      transported through the negated count. *)
  Lemma collecting_shiftr_shiftl_opp (S2 S1 : ℘ Z) :
    collecting_binary_forward Z.shiftr S2 S1 ⊆⊇
    collecting_binary_forward Z.shiftl S2 {[ z | -z ∈ S1 ]}.
  Proof.
    unfold_set_equiv => c; split.
    - move=> [c2 [c1 [Hc2 [Hc1 Heq]]]].
      have Hm : (- c1) ∈ {[ z : Z | -z ∈ S1 ]}
        by unfold_set; rewrite Z.opp_involutive.
      have He : Z.shiftl c2 (- c1) = c by rewrite Z.shiftl_opp_r.
      by exists c2, (- c1).
    - move=> [c2 [c1 [Hc2 [Hc1 Heq]]]]; unfold_set in Hc1.
      have He : Z.shiftr c2 (- c1) = c by rewrite Z.shiftr_opp_r.
      by exists c2, (- c1).
  Qed.

  Lemma interval_shiftr_alpha_complete (i2 i1 : interval) (S2 S1 : ℘ Z) :
    (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
    binary_alpha_complete itv itv itv interval_shiftr
      (collecting_binary_forward Z.shiftr) i2 i1 S2 S1.
  Proof.
    move=> Hex2 Hex1 Ha2 Ha1.
    apply (is_alpha_opp_iff i1 S1).1 in Ha1.
    apply: (is_alpha_set_equiv _ _ _ (symmetry (collecting_shiftr_shiftl_opp S2 S1))).
    exact: (interval_shiftl_alpha_complete i2 (interval_opp i1) S2 _
              Hex2 (opp_nonempty _ Hex1) Ha2 Ha1).
  Qed.

  Theorem interval_shiftr_best (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    BestAbstraction (A:=itv) (interval_shiftr i2 i1)
      (collecting_binary_forward Z.shiftr (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    have MR2 := non_bottom_MaximallyReduced _ Hnb2.
    have MR1 := non_bottom_MaximallyReduced _ Hnb1.
    have /non_bottom_non_empty Hex2 := Hnb2.
    have /non_bottom_non_empty Hex1 := Hnb1.
    exact: (binary_alpha_complete_to_best itv itv itv interval_shiftr
              _ _ _ (interval_shiftr_alpha_complete i2 i1 _ _ Hex2 Hex1)).
  Qed.

  Lemma interval_shiftr_sound :
    binary_overapproximation itv itv itv interval_shiftr
      (collecting_binary_forward Z.shiftr).
  Proof.
    overapproximation_proof.
    have Hnb2 : non_bottom a2 by apply/non_bottom_non_empty; exists c2.
    have Hnb1 : non_bottom a1 by apply/non_bottom_non_empty; exists c1.
    have HB := interval_shiftr_best a2 a1 Hnb2 Hnb1.
    apply: best_abstraction_overapproximates.
    unfold_set. by exists c2, c1.
  Qed.

  Definition nb_interval_shiftr :=
    non_bottom_lift_total_binary interval_shiftr Z.shiftr (Hsound:=interval_shiftr_sound).

  Theorem nb_interval_shiftr_best :
    binary_best nbitv nbitv nbitv nb_interval_shiftr (collecting_binary_forward Z.shiftr).
  Proof.
    move=> [j2 P2] [j1 P1].
    have [Hover Hopt] :=
      proj1 (best_abstraction_iff _ _) (interval_shiftr_best j2 j1 P2 P1).
    apply/best_abstraction_iff. split; first exact: Hover.
    by move=> [a' Pa'] Ha'; apply: (Hopt a').
  Qed.

End Interval_shiftr.


(** * The capped shifts.

    [interval_shiftl_capped] and [interval_shiftr_capped] ([ZIntervalOps.v])
    are the extracted forms: the same two-corner formula with each
    [Z.shiftl x n] replaced by [shiftl_capped_bound x n fl fr] — that shift
    while the count is within its direction's limit, and outside it the
    fallback [fl] (the branch's unbounded-count answer) or the sharper [fr]
    (the branch at [z_to_int_limit]). [Primitives.v] says why the uncapped
    form cannot be run, and why the limits differ.

    STATUS: capped shiftl, shiftr: sound
      ([interval_shift{l,r}_capped_sound]); best whenever the count
      interval's finite bounds are within the limit
      ([interval_shift{l,r}_capped_best]), which is where they coincide with
      the uncapped functions ([interval_shift{l,r}_capped_eq]).

    The proofs are all of one shape, and it is the point of the design: the
    capped bound is the exact shift or one of its two fallbacks
    ([shiftl_capped_bound_cases]), so soundness needs only that each fallback
    bounds its branch over the counts it answers. [Top] bounds anything; the
    fixpoints [0] and [-1] bound theirs at *every* count ([shiftl_positive_or_zero],
    [shiftl_neg_le_m1]); the right-shift fallback bounds its own past the
    limit ([shiftr_at_limit_{hi,lo}], the only two proved here). Nothing
    re-does the two-corner argument; [interval_shiftl_sound] is used as it
    stands. *)

Section Interval_shiftl_capped.

  (** [shiftr_positive_or_zero] is applied to [- n], and that is [Z.shiftl x n] again:
      Rocq's [Z.shiftr a n] is [Z.shiftl a (- n)], so the negation cancels.
      This is the only place the two primitives have to be reconciled. *)
  Lemma shiftr_opp_shiftl (x n : Z) : Z.shiftr x (- n) = Z.shiftl x n.
  Proof. by rewrite -Z.shiftl_opp_r Z.opp_involutive. Qed.

  (** The capped bound is one of exactly three things: the exact shift, or one
      of the two direction fallbacks. Every proof below is this case split. *)
  Lemma shiftl_capped_bound_cases (x n : Z) (fl fr : WithTop.with_top Z) :
    shiftl_capped_bound x n fl fr = WithTop.NotTop (Z.shiftl x n) \/
    shiftl_capped_bound x n fl fr = fl \/
    shiftl_capped_bound x n fl fr = fr.
  Proof.
    rewrite /shiftl_capped_bound.
    case: (Z_le_dec 0 n) => Hnn.
    - case: (Z_le_dec n shiftl_alloc_limit) => Hlim; last by right; left.
      left. by rewrite /Primitives.shiftl_positive_or_zero.
    - case: (Z_le_dec (- n) z_to_int_limit) => Hlim; last by right; right.
      left. by rewrite /Primitives.shiftr_positive_or_zero shiftr_opp_shiftl.
  Qed.

  (** A count bound is *in range* when it is [Top] — an unbounded count was
      already answered by the fallback — or a finite value within the limit
      for its direction: a left shift within [shiftl_alloc_limit], a right
      shift within [z_to_int_limit]. *)
  Definition bound_in_shiftl_range (b : WithTop.with_top Z) : Prop :=
    match b with
    | WithTop.Top => True
    | WithTop.NotTop n => (0 <= n -> n <= shiftl_alloc_limit)
                          /\ (n < 0 -> - n <= z_to_int_limit)
    end.

  (** The same predicate for a count read as a *right* shift: the two limits
      swap, since it is the negated count that is a left shift. [Z.shiftr] is
      [Z.shiftl] on the negated count, so this is exactly the image of
      [bound_in_shiftl_range] under [bound_opp] ([bound_in_shiftr_range_opp]
      below) -- with the two limits equal the two predicates coincided, and
      the [shiftr] results reused the [shiftl] one directly. *)
  Definition bound_in_shiftr_range (b : WithTop.with_top Z) : Prop :=
    match b with
    | WithTop.Top => True
    | WithTop.NotTop n => (0 <= n -> n <= z_to_int_limit)
                          /\ (n < 0 -> - n <= shiftl_alloc_limit)
    end.

  Lemma shiftl_capped_bound_eq (x n : Z) (fl fr : WithTop.with_top Z) :
    bound_in_shiftl_range (WithTop.NotTop n) ->
    shiftl_capped_bound x n fl fr = WithTop.NotTop (Z.shiftl x n).
  Proof.
    move=> [Hl Hr]. rewrite /shiftl_capped_bound.
    case: (Z_le_dec 0 n) => Hnn.
    - case: (Z_le_dec n shiftl_alloc_limit) => Hlim; last by exfalso; apply: Hlim; apply: Hl; lia.
      by rewrite /Primitives.shiftl_positive_or_zero.
    - case: (Z_le_dec (- n) z_to_int_limit) => Hlim; last by exfalso; apply: Hlim; apply: Hr; lia.
      by rewrite /Primitives.shiftr_positive_or_zero shiftr_opp_shiftl.
  Qed.

  (** The right-shift fallback [x >> z_to_int_limit] is a sound bound of
      [Z.shiftl x n] at every out-of-range right-shift count
      [n <= -z_to_int_limit]: [Z.shiftr x z_to_int_limit] *is*
      [Z.shiftl x (- z_to_int_limit)], so both are instances of count
      monotonicity, one per sign of the value.

      The count stays symbolic throughout: [2 ^ z_to_int_limit] must never
      reach the goal, since [z_to_int_limit] is [2 ^ 62 - 1] and any tactic
      that normalises that power does not return. Going through
      [shiftl_mono_count_*], whose own proof is over abstract counts, keeps
      the power out of every proof here. *)
  Lemma shiftr_at_limit_hi (x n : Z) : 0 <= x -> n <= - z_to_int_limit ->
    Z.shiftl x n <= shiftr_at_limit x.
  Proof.
    move=> Hx Hn.
    rewrite /shiftr_at_limit /Primitives.shiftr_positive_or_zero -Z.shiftl_opp_r.
    exact: (shiftl_mono_count_nonneg x n (- z_to_int_limit) Hx Hn).
  Qed.

  Lemma shiftr_at_limit_lo (x n : Z) : x <= 0 -> n <= - z_to_int_limit ->
    shiftr_at_limit x <= Z.shiftl x n.
  Proof.
    move=> Hx Hn.
    rewrite /shiftr_at_limit /Primitives.shiftr_positive_or_zero -Z.shiftl_opp_r.
    exact: (shiftl_mono_count_nonpos x n (- z_to_int_limit) Hx Hn).
  Qed.

  (** ** Soundness, one bound at a time.

      The [Top] fallbacks are sound for nothing; the finite ones need the sign
      fact of the branch they sit in — the right-shift fallback [x >> z_to_int_limit]
      via the two monotonicity facts above, the sign fixpoints via
      [shiftl_neg_le_m1] / [shiftl_positive_or_zero]. *)
  Lemma bound_shiftl_hi_capped_widens (h2 l1 h1 : WithTop.with_top Z) (z : Z) :
    z ∈ γ[lubtop] (bound_shiftl_hi h2 l1 h1) ->
    z ∈ γ[lubtop] (bound_shiftl_hi_capped h2 l1 h1).
  Proof.
    rewrite /bound_shiftl_hi /bound_shiftl_hi_capped.
    case: h2 => [|x] //=.
    case: Z.eqb_spec => [Hxz|Hx0] //.
    case: Z.ltb_spec => Hxs.
    - case: h1 => [|n] //=.
      rewrite /shiftl_capped_bound.
      case: (Z_le_dec 0 n) => Hnn.
      + case: (Z_le_dec n shiftl_alloc_limit) => Hlim; last by unfold_set.
        by rewrite /Primitives.shiftl_positive_or_zero.
      + case: (Z_le_dec (- n) z_to_int_limit) => Hlim.
        * by rewrite /Primitives.shiftr_positive_or_zero shiftr_opp_shiftl.
        * have Hn : n <= - z_to_int_limit by lia.
          have := shiftr_at_limit_hi x n ltac:(lia) Hn.
          unfold_set. lia.
    - case: l1 => [|n] //=.
      case: (shiftl_capped_bound_cases x n (WithTop.NotTop (-1)) (WithTop.NotTop (-1)))
        => [->|[->|->]] // Hz;
        have := shiftl_neg_le_m1 x n ltac:(lia); unfold_set in Hz; unfold_set; lia.
  Qed.

  Lemma bound_shiftl_lo_capped_widens (l2 l1 h1 : WithTop.with_top Z) (z : Z) :
    z ∈ γ[glbtop] (bound_shiftl_lo l2 l1 h1) ->
    z ∈ γ[glbtop] (bound_shiftl_lo_capped l2 l1 h1).
  Proof.
    rewrite /bound_shiftl_lo /bound_shiftl_lo_capped.
    case: l2 => [|x] //=.
    case: Z.eqb_spec => [Hxz|Hx0] //.
    case: Z.ltb_spec => Hxs.
    - case: l1 => [|n] //=.
      case: (shiftl_capped_bound_cases x n (WithTop.NotTop 0) (WithTop.NotTop 0))
        => [->|[->|->]] // Hz;
        have := shiftl_positive_or_zero x n ltac:(lia); unfold_set in Hz; unfold_set; lia.
    - case: h1 => [|n] //=.
      rewrite /shiftl_capped_bound.
      case: (Z_le_dec 0 n) => Hnn.
      + case: (Z_le_dec n shiftl_alloc_limit) => Hlim; last by unfold_set.
        by rewrite /Primitives.shiftl_positive_or_zero.
      + case: (Z_le_dec (- n) z_to_int_limit) => Hlim.
        * by rewrite /Primitives.shiftr_positive_or_zero shiftr_opp_shiftl.
        * have Hn : n <= - z_to_int_limit by lia.
          have := shiftr_at_limit_lo x n ltac:(lia) Hn.
          unfold_set. lia.
  Qed.

  Lemma interval_shiftl_capped_widens (i2 i1 : interval) (z : Z) :
    z ∈ γ[itv] (interval_shiftl i2 i1) ->
    z ∈ γ[itv] (interval_shiftl_capped i2 i1).
  Proof.
    move: i2 i1 => [l2 h2] [l1 h1] [Hlo Hhi]. split.
    - exact: bound_shiftl_lo_capped_widens.
    - exact: bound_shiftl_hi_capped_widens.
  Qed.

  Lemma interval_shiftl_capped_sound :
    binary_overapproximation itv itv itv interval_shiftl_capped
      (collecting_binary_forward Z.shiftl).
  Proof.
    move=> a2 a1 z Hz. apply: interval_shiftl_capped_widens.
    exact: (interval_shiftl_sound a2 a1 z Hz).
  Qed.

  (** [interval_shiftr] is [interval_shiftl] on the negated count, and so is
      the capped one, so this is the same statement. *)
  Lemma interval_shiftr_capped_widens (i2 i1 : interval) (z : Z) :
    z ∈ γ[itv] (interval_shiftr i2 i1) ->
    z ∈ γ[itv] (interval_shiftr_capped i2 i1).
  Proof. exact: interval_shiftl_capped_widens. Qed.

  Lemma interval_shiftr_capped_sound :
    binary_overapproximation itv itv itv interval_shiftr_capped
      (collecting_binary_forward Z.shiftr).
  Proof.
    move=> a2 a1 z Hz. apply: interval_shiftr_capped_widens.
    exact: (interval_shiftr_sound a2 a1 z Hz).
  Qed.

  Definition nb_interval_shiftl_capped :=
    non_bottom_lift_total_binary interval_shiftl_capped Z.shiftl
      (Hsound:=interval_shiftl_capped_sound).

  Definition nb_interval_shiftr_capped :=
    non_bottom_lift_total_binary interval_shiftr_capped Z.shiftr
      (Hsound:=interval_shiftr_capped_sound).

  (** ** Where the cap costs nothing.

      When both bounds of the count interval are in range, the capped function
      is the uncapped one on the nose, so every result proved of the latter
      transfers verbatim; [interval_shift{l,r}_capped_best] is that transfer
      for the one that matters. *)
  Lemma bound_shiftl_lo_capped_eq (l2 l1 h1 : WithTop.with_top Z) :
    bound_in_shiftl_range l1 -> bound_in_shiftl_range h1 ->
    bound_shiftl_lo_capped l2 l1 h1 = bound_shiftl_lo l2 l1 h1.
  Proof.
    move=> Hl Hh. rewrite /bound_shiftl_lo_capped /bound_shiftl_lo.
    case: l2 => [|x] //=.
    case: Z.eqb_spec => // Hx0.
    case: Z.ltb_spec => Hxs.
    - case: l1 Hl => [|n] Hl //=. by rewrite (shiftl_capped_bound_eq _ _ _ _ Hl).
    - case: h1 Hh => [|n] Hh //=. by rewrite (shiftl_capped_bound_eq _ _ _ _ Hh).
  Qed.

  Lemma bound_shiftl_hi_capped_eq (h2 l1 h1 : WithTop.with_top Z) :
    bound_in_shiftl_range l1 -> bound_in_shiftl_range h1 ->
    bound_shiftl_hi_capped h2 l1 h1 = bound_shiftl_hi h2 l1 h1.
  Proof.
    move=> Hl Hh. rewrite /bound_shiftl_hi_capped /bound_shiftl_hi.
    case: h2 => [|x] //=.
    case: Z.eqb_spec => // Hx0.
    case: Z.ltb_spec => Hxs.
    - case: h1 Hh => [|n] Hh //=. by rewrite (shiftl_capped_bound_eq _ _ _ _ Hh).
    - case: l1 Hl => [|n] Hl //=. by rewrite (shiftl_capped_bound_eq _ _ _ _ Hl).
  Qed.

  Lemma interval_shiftl_capped_eq (i2 i1 : interval) :
    bound_in_shiftl_range (fst i1) -> bound_in_shiftl_range (snd i1) ->
    interval_shiftl_capped i2 i1 = interval_shiftl i2 i1.
  Proof.
    move: i2 i1 => [l2 h2] [l1 h1] /= Hl Hh.
    by rewrite /interval_shiftl_capped /interval_shiftl
               bound_shiftl_lo_capped_eq // bound_shiftl_hi_capped_eq.
  Qed.

  (** Negating a count exchanges the two directions, hence the two
      predicates. This is what lets the [shiftr] twin reuse the [shiftl]
      result across [interval_opp]. *)
  Lemma bound_in_shiftr_range_opp (b : WithTop.with_top Z) :
    bound_in_shiftr_range b -> bound_in_shiftl_range (bound_opp b).
  Proof.
    rewrite /bound_in_shiftr_range /bound_in_shiftl_range. case: b => [|n] //=.
    have := shiftl_alloc_limit_pos. move=> Hpos [Hl Hr]. split; move=> H; lia.
  Qed.

  Lemma interval_shiftr_capped_eq (i2 i1 : interval) :
    bound_in_shiftr_range (fst i1) -> bound_in_shiftr_range (snd i1) ->
    interval_shiftr_capped i2 i1 = interval_shiftr i2 i1.
  Proof.
    move: i1 => [l1 h1] /= Hl Hh.
    rewrite /interval_shiftr_capped /interval_shiftr.
    apply: interval_shiftl_capped_eq => /=; exact: bound_in_shiftr_range_opp.
  Qed.

  Theorem interval_shiftl_capped_best (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    bound_in_shiftl_range (fst i1) -> bound_in_shiftl_range (snd i1) ->
    BestAbstraction (A:=itv) (interval_shiftl_capped i2 i1)
      (collecting_binary_forward Z.shiftl (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1 Hl Hh. rewrite (interval_shiftl_capped_eq i2 i1 Hl Hh).
    exact: interval_shiftl_best.
  Qed.

  Theorem interval_shiftr_capped_best (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    bound_in_shiftr_range (fst i1) -> bound_in_shiftr_range (snd i1) ->
    BestAbstraction (A:=itv) (interval_shiftr_capped i2 i1)
      (collecting_binary_forward Z.shiftr (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1 Hl Hh. rewrite (interval_shiftr_capped_eq i2 i1 Hl Hh).
    exact: interval_shiftr_best.
  Qed.

End Interval_shiftl_capped.
