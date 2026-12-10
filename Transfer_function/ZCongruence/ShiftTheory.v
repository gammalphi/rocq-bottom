(* ShiftTheory.v - the congruence half of [Z.shiftl] / [Z.shiftr].

   Split out of [Transfer_function/ZIntervalCongruence/ShiftTheory.v] so
   that each theory file imports one Ops file's [Private]: this one proves
   the [cong_shiftl_at] / [cong_shiftr_at] rules of [ZCongruenceOps.v],
   the pair-level operation staying in the ZIntervalCongruence file. *)
From Stdlib Require Import ZArith Lia Znumtheory.
Require Import ssreflect ssrbool.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice AbstractionCombination ZTheory
  ZCongruence ZCongruenceTheory
  Transfer_function.ZCongruence.ZCongruenceOps.

Import ZCongruenceOps.Private.

Open Scope Z_scope.

(** * The congruence half. *)

Section Cong_shift.

Lemma cong_shiftl_at_E (c2 : zcongruence) (k m1 : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) (Hm1 : 0 <= m1 <= shiftl_alloc_limit) :
  ` (cong_shiftl_at c2 k m1 Hk Hm1)
  = (fst (`c2) * 2 ^ k,
     Z.gcd (snd (`c2)) (fst (`c2) * (2 ^ m1 - 1)) * 2 ^ k).
Proof.
  case: c2 => [[r2 m2] Hm2].
  rewrite /cong_shiftl_at /= ZInBits.ones_of_Z !ZInBits.shiftl_of_Z.
  have Hr : Z.shiftl r2 k = r2 * 2 ^ k by apply: Z.shiftl_mul_pow2; lia.
  have Hg : Z.shiftl (Z.gcd m2 (r2 * (2 ^ m1 - 1))) k
            = Z.gcd m2 (r2 * (2 ^ m1 - 1)) * 2 ^ k
    by apply: Z.shiftl_mul_pow2; lia.
  by rewrite Hr Hg.
Qed.

(** The rule of [cong_shiftl_at], as a soundness statement about one element
    and one count. The count hypotheses are all it needs: [k] below the
    count and [m1] dividing its distance to it — so *any* divisor of the
    count's modulus is sound, and any non-negative class point below it
    serves as [k].

    [2^m1 - 1 | 2^(s-k) - 1] ([pow2_ones_divide]) is the whole arithmetic
    content: it is what turns the count's congruence into the result's. *)
Lemma cong_shiftl_at_sound (c2 : zcongruence) (k m1 : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) (Hm1 : 0 <= m1 <= shiftl_alloc_limit)
      (x s : Z) :
  x ∈ γ[cong] c2 -> k <= s -> (m1 | s - k) ->
  Z.shiftl x s ∈ γ[cong] (cong_shiftl_at c2 k m1 Hk Hm1).
Proof.
  case: c2 => [[r2 m2] Hm2] Hx Hks Hdvd.
  move: Hx => /cong_gammaE Hxr. apply/cong_gammaE.
  rewrite ZInBits.ones_of_Z !ZInBits.shiftl_of_Z.
  have Hgs : Z.shiftl (Z.gcd m2 (r2 * (2 ^ m1 - 1))) k
             = Z.gcd m2 (r2 * (2 ^ m1 - 1)) * 2 ^ k
    by apply: Z.shiftl_mul_pow2; lia.
  have Hrs : Z.shiftl r2 k = r2 * 2 ^ k by apply: Z.shiftl_mul_pow2; lia.
  have Hxs : Z.shiftl x s = x * 2 ^ s by apply: Z.shiftl_mul_pow2; lia.
  rewrite Hgs Hrs Hxs.
  set G := Z.gcd m2 (r2 * (2 ^ m1 - 1)).
  have Hsplit : x * 2 ^ s - r2 * 2 ^ k
                = ((x - r2) * 2 ^ (s - k) + r2 * (2 ^ (s - k) - 1)) * 2 ^ k.
  { have Hpow := Z.pow_add_r 2 (s - k) k ltac:(lia) ltac:(lia).
    have Hsk : s - k + k = s by lia.
    rewrite Hsk in Hpow. rewrite Hpow. ring. }
  rewrite Hsplit. apply: Z.mul_divide_mono_r. apply: Z.divide_add_r.
  - apply: Z.divide_mul_l. apply: (Z.divide_trans _ m2) => //.
    exact: Z.gcd_divide_l.
  - apply: (Z.divide_trans _ (r2 * (2 ^ m1 - 1))); first exact: Z.gcd_divide_r.
    apply: Z.mul_divide_mono_l. apply: pow2_ones_divide => //; lia.
Qed.

(** The [m1] cap, at the carrier: [ZInBits.ones] at 1 is 1, so the rule at
    [m1 = 1] and [cong_shiftl_at_coarse] are the same pair. *)
Lemma cong_shiftl_at_coarse_E (c2 : zcongruence) (k : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) :
  ` (cong_shiftl_at_coarse c2 k Hk)
  = (fst (`c2) * 2 ^ k, Z.gcd (snd (`c2)) (fst (`c2)) * 2 ^ k).
Proof.
  case: c2 => [[r2 m2] Hm2].
  rewrite /cong_shiftl_at_coarse /= !ZInBits.shiftl_of_Z.
  have Hr : Z.shiftl r2 k = r2 * 2 ^ k by apply: Z.shiftl_mul_pow2; lia.
  have Hg : Z.shiftl (Z.gcd m2 r2) k = Z.gcd m2 r2 * 2 ^ k
    by apply: Z.shiftl_mul_pow2; lia.
  by rewrite Hr Hg.
Qed.

(** Sound at *every* count modulus, [1] dividing all of them, so the count
    contributes nothing beyond [k <= s]. *)
Lemma cong_shiftl_at_coarse_sound (c2 : zcongruence) (k : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) (x s : Z) :
  x ∈ γ[cong] c2 -> k <= s ->
  Z.shiftl x s ∈ γ[cong] (cong_shiftl_at_coarse c2 k Hk).
Proof.
  case: c2 => [[r2 m2] Hm2] Hx Hks.
  move: Hx => /cong_gammaE Hxr. apply/cong_gammaE.
  rewrite !ZInBits.shiftl_of_Z.
  have Hgs : Z.shiftl (Z.gcd m2 r2) k = Z.gcd m2 r2 * 2 ^ k
    by apply: Z.shiftl_mul_pow2; lia.
  have Hrs : Z.shiftl r2 k = r2 * 2 ^ k by apply: Z.shiftl_mul_pow2; lia.
  have Hxs : Z.shiftl x s = x * 2 ^ s by apply: Z.shiftl_mul_pow2; lia.
  rewrite Hgs Hrs Hxs.
  have Hsplit : x * 2 ^ s - r2 * 2 ^ k
                = ((x - r2) * 2 ^ (s - k) + r2 * (2 ^ (s - k) - 1)) * 2 ^ k.
  { have Hpow := Z.pow_add_r 2 (s - k) k ltac:(lia) ltac:(lia).
    have Hsk : s - k + k = s by lia.
    rewrite Hsk in Hpow. rewrite Hpow. ring. }
  rewrite Hsplit. apply: Z.mul_divide_mono_r. apply: Z.divide_add_r.
  - apply: Z.divide_mul_l. apply: (Z.divide_trans _ m2) => //.
    exact: Z.gcd_divide_l.
  - apply: Z.divide_mul_l. exact: Z.gcd_divide_r.
Qed.

(** The [k] cap: [gcd(r2, m2)] divides every class point, and a
    non-negative shift multiplies by a power of two, which cannot lose a
    divisor. No count fact beyond [0 <= s]. *)
Lemma cong_shiftl_gcd_sound (c2 : zcongruence) (x s : Z) :
  x ∈ γ[cong] c2 -> 0 <= s ->
  Z.shiftl x s ∈ γ[cong] (cong_shiftl_gcd c2).
Proof.
  case: c2 => [[r2 m2] Hm2] /cong_gammaE Hx Hs. apply/cong_gammaE => /=.
  rewrite Z.sub_0_r Z.shiftl_mul_pow2 //. apply: Z.divide_mul_l.
  have -> : x = r2 + (x - r2) by ring.
  apply: Z.divide_add_r; first exact: Z.gcd_divide_l.
  apply: (Z.divide_trans _ m2); [exact: Z.gcd_divide_r | exact: Hx].
Qed.

(** [cong_shiftr_at]'s guard, read as divisibility: the round trip through
    the two shifts returns [m2] exactly when [2^k] divides it. *)
Lemma cong_shiftr_guard (m2 k : Z) (Hk : 0 <= k <= shiftl_alloc_limit) :
  Z.eqb (ZInBits.shiftl (ZInBits.shiftr m2 (ZInBits.of_Z k (shift_count_to_int k Hk)))
                        (ZInBits.of_Z k (shift_count_to_int k Hk))) m2
  = true ->
  (2 ^ k | m2) /\ Z.shiftr m2 k = m2 / 2 ^ k.
Proof.
  rewrite !ZInBits.shiftl_of_Z !ZInBits.shiftr_of_Z.
  move=> /Z.eqb_eq H.
  have Hd : Z.shiftr m2 k = m2 / 2 ^ k by apply: Z.shiftr_div_pow2; lia.
  split; last exact: Hd.
  exists (m2 / 2 ^ k). rewrite -{1}H Hd Z.shiftl_mul_pow2 //. lia.
Qed.

(** The right shift at a single count, the first of the two exact regimes:
    the class is a progression of step [m2/2^k] once [2^k] divides [m2],
    and [2^k] dividing [r2] is not needed. *)
Lemma cong_shiftr_at_sound_point (c2 : zcongruence) (k : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) (x : Z) :
  x ∈ γ[cong] c2 -> Z.shiftr x k ∈ γ[cong] (cong_shiftr_at c2 k Hk).
Proof.
  case: c2 => [[r2 m2] Hm2] Hx.
  move: Hx => /cong_gammaE Hxr.
  rewrite /cong_shiftr_at. case E: (Z.eqb _ _); last exact: cong_gamma_top.
  have [Hdvd Hm2d] := cong_shiftr_guard m2 k Hk E.
  apply/cong_gammaE. rewrite !ZInBits.shiftr_of_Z.
  have Hpk : 0 < 2 ^ k by apply: Z.pow_pos_nonneg; lia.
  have Hxd : Z.shiftr x k = x / 2 ^ k by apply: Z.shiftr_div_pow2; lia.
  have Hrd : Z.shiftr r2 k = r2 / 2 ^ k by apply: Z.shiftr_div_pow2; lia.
  rewrite Hxd Hrd Hm2d.
  have [t Ht] := Hxr. have [q Hq] := Hdvd.
  have Hqe : m2 / 2 ^ k = q by rewrite Hq; apply: Z.div_mul; lia.
  have Hxe : x = r2 + t * q * 2 ^ k by rewrite Hq in Ht; lia.
  rewrite Hxe Hqe Z.div_add; [lia | exists t; ring].
Qed.

(** The second regime: a class containing zero is [m2·Z], whose shifted
    images are nested, so the whole count range collapses onto the class at
    the largest count. *)
Lemma cong_shiftr_at_sound_zero (c2 : zcongruence) (h : Z)
      (Hh : 0 <= h <= shiftl_alloc_limit) (x s : Z) :
  0 ∈ γ[cong] c2 -> x ∈ γ[cong] c2 -> 0 <= s <= h ->
  Z.shiftr x s ∈ γ[cong] (cong_shiftr_at c2 h Hh).
Proof.
  case: c2 => [[r2 m2] Hm2] H0 Hx Hsh.
  move: H0 => /cong_gammaE H0. move: Hx => /cong_gammaE Hxr.
  rewrite /cong_shiftr_at. case E: (Z.eqb _ _); last exact: cong_gamma_top.
  have [Hdvd Hm2d] := cong_shiftr_guard m2 h Hh E.
  apply/cong_gammaE. rewrite !ZInBits.shiftr_of_Z Hm2d.
  have Hps : 0 < 2 ^ s by apply: Z.pow_pos_nonneg; lia.
  have Hph : 0 < 2 ^ h by apply: Z.pow_pos_nonneg; lia.
  have Hxd : Z.shiftr x s = x / 2 ^ s by apply: Z.shiftr_div_pow2; lia.
  have Hrd : Z.shiftr r2 h = r2 / 2 ^ h by apply: Z.shiftr_div_pow2; lia.
  rewrite Hxd Hrd.
  have [w Hw] := H0. have [t Ht] := Hxr. have [q Hq] := Hdvd.
  have Hqe : m2 / 2 ^ h = q by rewrite Hq; apply: Z.div_mul; lia.
  have Hpsh : 2 ^ h = 2 ^ (h - s) * 2 ^ s.
  { have Hpow := Z.pow_add_r 2 (h - s) s ltac:(lia) ltac:(lia).
    have Hhs : h - s + s = h by lia.
    rewrite Hhs in Hpow. exact: Hpow. }
  have Hre : r2 = - w * q * 2 ^ h by rewrite Hq in Hw; lia.
  have Hxe : x = (t - w) * q * 2 ^ (h - s) * 2 ^ s.
  { rewrite Hq Hre in Ht.
    have Hxv : x = (t - w) * (q * 2 ^ h) by nia.
    rewrite Hxv Hpsh. ring. }
  rewrite Hqe Hxe Hre !Z.div_mul; [lia | lia |].
  exists ((t - w) * 2 ^ (h - s) + w). ring.
Qed.

End Cong_shift.

(** * α-completeness of the congruence half.

    The rule is exact, not merely sound: the modulus it computes is the gcd
    of the differences of the image, for arbitrary operand sets. *)

Section Cong_alpha.

(** The count set's whole contribution, and the only place in the
    development where a least element is taken: a [d] dividing
    [2^(s−k) − 1] at every count of the set divides [2^m1 − 1], [m1] being
    the count's modulus. The exponents [d] divides through are the
    multiples of one generator ([pow2_ones_least]); that generator divides
    every [s − k], hence [m1] by α-completeness of the count
    ([cong_alpha_modulus_iff]); and [2^_ − 1] is monotone for divisibility.

    Starting the search needs a count other than [k], which exists as soon
    as the modulus is nonzero — the goal is decidable, so ¬¬ produces it. *)
Lemma cong_alpha_pow2_ones (c1 : zcongruence) (S1 : ℘ Z) (k d : Z) :
  IsAlpha (A:=cong) c1 S1 -> k ∈ S1 -> (forall s, s ∈ S1 -> k <= s) ->
  (forall s, s ∈ S1 -> (d | 2 ^ (s - k) - 1)) ->
  (d | 2 ^ (snd (` c1)) - 1).
Proof.
  case: c1 => [[r1 m1] Hm1] Ha Hk Hlow Hd. cbn [snd proj1_sig].
  case: (Z.eq_dec m1 0) => [->|Hnz];
    first by rewrite Z.pow_0_r Z.sub_diag; exact: Z.divide_0_r.
  apply: (dec_stable (Zdivide_dec d (2 ^ m1 - 1))) => Hng.
  have Hex : ~ ~ (exists s, s ∈ S1 /\ s <> k).
  { move=> Hno.
    have Hall : forall s, s ∈ S1 -> s = k.
    { move=> s Hs. case: (Z.eq_dec s k) => // Hne.
      exfalso. by apply: Hno; exists s. }
    have Hsub : S1 ⊆ γ[cong] (ZCongruence.singleton k).
    { move=> s Hs. apply/cong_gammaE.
      rewrite (Hall s Hs) Z.sub_diag. exact: Z.divide_0_r. }
    have := proj1 (Ha (ZCongruence.singleton k)) Hsub.
    move=> [/Z.divide_0_l Hm0 _]. by apply: Hnz. }
  apply: Hex => [[s [Hs Hsk]]].
  have Hpos : 0 < s - k by have := Hlow s Hs; lia.
  have [e [He [Hde Hemin]]] := pow2_ones_least d (s - k) Hpos (Hd s Hs).
  have Hediv : forall s', s' ∈ S1 -> (e | s' - k).
  { move=> s' Hs'. apply: Hemin; last exact: Hd s' Hs'.
    have := Hlow s' Hs'. lia. }
  have Hem1 : (e | m1).
  { apply/(cong_alpha_modulus_iff r1 m1 k e Hm1 ltac:(lia) S1 Ha Hk).
    move=> s' Hs'. apply/cong_gammaE. exact: Hediv. }
  apply: Hng. apply: (Z.divide_trans _ (2 ^ e - 1)) => //.
  apply: pow2_ones_divide => //; lia.
Qed.

(** The rule is α-complete: the modulus it computes is the gcd of the
    image's differences, for arbitrary [S2] and [S1]. Only two things are
    asked of the count set — that its minimum is [k] and that [k] belongs
    to it — and nothing at all of the value set. *)
Lemma cong_shiftl_at_alpha_complete (c2 c1 : zcongruence) (S2 S1 : ℘ Z) (k : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit)
      (Hm1 : 0 <= snd (` c1) <= shiftl_alloc_limit) :
  IsAlpha (A:=cong) c2 S2 -> IsAlpha (A:=cong) c1 S1 ->
  k ∈ S1 -> (forall s, s ∈ S1 -> k <= s) ->
  IsAlpha (A:=cong) (cong_shiftl_at c2 k (snd (` c1)) Hk Hm1)
    (collecting_binary_forward Z.shiftl S2 S1).
Proof.
  move=> Ha2 Ha1 Hk1 Hlow.
  have Hcong : forall s, s ∈ S1 -> (snd (` c1) | s - k).
  { move=> s Hs. case: c1 Ha1 Hm1 Hk1 Hlow => [[r1 m1] Hm1c] Ha1 Hm1 Hk1 Hlow.
    have Hs' := is_alpha_overapproximates _ _ Ha1 s Hs.
    have Hk' := is_alpha_overapproximates _ _ Ha1 k Hk1.
    move: Hs' Hk' => /cong_gammaE Hs' /cong_gammaE Hk'. cbn [snd proj1_sig].
    have -> : s - k = (s - r1) - (k - r1) by ring.
    exact: Z.divide_sub_r. }
  apply/is_alpha_iff_best_abstraction. apply/best_abstraction_iff. split.
  - move=> c0 [x [s [Hx [Hs Hc0]]]]. rewrite -Hc0.
    apply: cong_shiftl_at_sound;
      [exact: is_alpha_overapproximates _ _ Ha2 x Hx | exact: Hlow
      | exact: Hcong].
  - move=> a' Hover.
    (* the base point of the image is [x0 * 2^k]; [order] is decidable, so
       the witness reaches this goal through ¬¬ *)
    apply: (alpha_non_empty_witness c2 S2 Ha2) => [[x0 Hx0]].
    have Hin : forall x s, x ∈ S2 -> s ∈ S1 ->
                           (snd (` a') | x * 2 ^ s - fst (` a')).
    { move=> x s Hx Hs.
      have Hks := Hlow s Hs.
      have Hmem : x * 2 ^ s ∈ collecting_binary_forward Z.shiftl S2 S1.
      { exists x, s. split; [exact: Hx | split; [exact: Hs |]].
        apply: Z.shiftl_mul_pow2. lia. }
      have := Hover _ Hmem. case: a' Hover => [[r' m'] Hm'] Hover /=.
      by move=> /cong_gammaE. }
    case: c2 Ha2 Hx0 => [[r2 m2] Hm2] Ha2 Hx0.
    case: a' Hover Hin => [[r' m'] Hm'] Hover Hin.
    rewrite /sqsubseteq /=. move: Hin => /= Hin.
    have Hk0 : 0 <= k by lia.
    have Hpk : 0 < 2 ^ k by apply: Z.pow_pos_nonneg; lia.
    have Hx0c := is_alpha_overapproximates _ _ Ha2 x0 Hx0.
    move: Hx0c => /cong_gammaE Hx0c.
    have Hbase : (m' | x0 * 2 ^ k - r') by apply: Hin.
    have Hshift : forall x, x ∈ S2 -> (m' | (x - x0) * 2 ^ k).
    { move=> x Hx. have H1 : (m' | x * 2 ^ k - r') by apply: Hin.
      have -> : (x - x0) * 2 ^ k = (x * 2 ^ k - r') - (x0 * 2 ^ k - r') by ring.
      exact: Z.divide_sub_r. }
    (* the value operand contributes [m2 * 2^k] *)
    have HA : (m' | m2 * 2 ^ k)
      by apply/(cong_alpha_modulus_divide r2 m2 x0 (2 ^ k) m' Hm2 Hm' S2 Ha2 Hx0).
    have HR2 : (m' | (r2 - x0) * 2 ^ k).
    { apply: (Z.divide_trans _ (m2 * 2 ^ k)) => //.
      have [c Hc] := Hx0c. exists (- c). nia. }
    (* the count operand contributes [2^m1 - 1], through the generator *)
    have HB : (m' | x0 * 2 ^ k * (2 ^ (snd (` c1)) - 1)).
    { case: (Z.eq_dec x0 0) => [->|Hx00];
        first by rewrite Z.mul_0_l Z.mul_0_l; exact: Z.divide_0_r.
      have Ht : x0 * 2 ^ k <> 0 by nia.
      have Hd : forall s, s ∈ S1 -> (m' / Z.gcd m' (x0 * 2 ^ k) | 2 ^ (s - k) - 1).
      { move=> s Hs. apply/(Z_divide_mul_iff_div_gcd m' (x0 * 2 ^ k) _ Ht).
        have Hks := Hlow s Hs.
        have Hps : 2 ^ s = 2 ^ (s - k) * 2 ^ k.
        { have Hpow := Z.pow_add_r 2 (s - k) k ltac:(lia) ltac:(lia).
          have Hsk : s - k + k = s by lia. by rewrite Hsk in Hpow. }
        have -> : (2 ^ (s - k) - 1) * (x0 * 2 ^ k) = x0 * 2 ^ s - x0 * 2 ^ k
          by rewrite Hps; ring.
        have H1 : (m' | x0 * 2 ^ s - r') by apply: Hin.
        have -> : x0 * 2 ^ s - x0 * 2 ^ k
                  = (x0 * 2 ^ s - r') - (x0 * 2 ^ k - r') by ring.
        exact: Z.divide_sub_r. }
      have Hres := cong_alpha_pow2_ones c1 S1 k _ Ha1 Hk1 Hlow Hd.
      have H2 := proj2 (Z_divide_mul_iff_div_gcd m' (x0 * 2 ^ k)
                          (2 ^ (snd (` c1)) - 1) Ht) Hres.
      by rewrite Z.mul_comm. }
    have HC : (m' | r2 * (2 ^ (snd (` c1)) - 1) * 2 ^ k).
    { have -> : r2 * (2 ^ (snd (` c1)) - 1) * 2 ^ k
                = x0 * 2 ^ k * (2 ^ (snd (` c1)) - 1)
                  + (r2 - x0) * 2 ^ k * (2 ^ (snd (` c1)) - 1) by ring.
      apply: Z.divide_add_r => //. exact: Z.divide_mul_l. }
    rewrite /order cong_shiftl_at_E /=. split.
    + have -> : Z.gcd m2 (r2 * (2 ^ snd (` c1) - 1)) * 2 ^ k
                = Z.gcd (m2 * 2 ^ k) (r2 * (2 ^ snd (` c1) - 1) * 2 ^ k).
      { rewrite Z.gcd_mul_mono_r Z.abs_eq //. lia. }
      exact: Z.gcd_greatest.
    + have -> : r2 * 2 ^ k - r' = (r2 - x0) * 2 ^ k + (x0 * 2 ^ k - r') by ring.
      exact: Z.divide_add_r.
Qed.

End Cong_alpha.
