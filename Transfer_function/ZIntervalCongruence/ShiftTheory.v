(* ShiftTheory.v - [Z.shiftl] / [Z.shiftr] on the ZIntervalCongruence
   single-value abstraction. The interval half is
   [Transfer_function/ZInterval/ShiftTheory.v]; what is proved here is the
   congruence half, which is *not* componentwise — it reads an extreme of
   the count set off the count's interval — and the raw pair.

   That bound is the count set's extreme only because the operand is
   maximally reduced, [nbzic] being the only entry point, so the hypothesis
   is free. [shiftl] carries it, needing the bound to lie *on the class*;
   [shiftr] does not, needing only that the bounds bound.

   STATUS: shiftl: sound ([shiftl_raw_sound]); α-complete wherever the
     operation's own guard fires ([shiftl_raw_alpha_complete]), hence best on
     the product ([shiftl_reduced_best]) — the congruence half is exact for
     every operand ([cong_shiftl_at_alpha_complete]). Outside the guard it
     degrades rather than tops, soundly only
     ([cong_shiftl_at_coarse_sound], [cong_shiftl_gcd_sound]).
   shiftr: sound ([shiftr_raw_sound]), and exact in the two regimes
     [cong_shiftr_at] covers. No α-complete rule exists at all
     ([shiftr_no_alpha_complete]), so it ships *at* the reduced-product
     baseline where [shiftl] exceeds it.

   Rocq's [Z.shiftl] is total, a negative count shifting the other way, so
   the two operations share their operand shapes: the count's minimum drives
   a left shift and its maximum a right one. *)
From Stdlib Require Import ZArith Lia Znumtheory.
Require Import ssreflect ssrbool.
Require Import
  base Primitives Abstraction AbstractLattice AbstractionCombination ZTheory
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.ShiftTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.

Open Scope Z_scope.

(** * The congruence half.

    [Primitives.shiftl_positive_or_zero] is shadowed here by the *lemma* of
    the same name in the interval [ShiftTheory], so every unfolding below
    names it qualified. *)

Section Cong_shift.

(** Everything in γ, top included, in the divisibility vocabulary. *)
Lemma cong_gamma_top (z : Z) : z ∈ γ[cong_ad] top_cong.
Proof. apply/cong_gammaE. exact: Z.divide_1_l. Qed.

Lemma cong_shiftl_at_E (c2 : zcongruence) (k m1 : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) (Hm1 : 0 <= m1 <= shiftl_alloc_limit) :
  ` (cong_shiftl_at c2 k m1 Hk Hm1)
  = (fst (`c2) * 2 ^ k,
     Z.gcd (snd (`c2)) (fst (`c2) * (2 ^ m1 - 1)) * 2 ^ k).
Proof.
  case: c2 => [[r2 m2] Hm2].
  rewrite /cong_shiftl_at (ones_capped_E m1 Hm1)
          /Primitives.shiftl_positive_or_zero /=.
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
  x ∈ γ[cong_ad] c2 -> k <= s -> (m1 | s - k) ->
  Z.shiftl x s ∈ γ[cong_ad] (cong_shiftl_at c2 k m1 Hk Hm1).
Proof.
  case: c2 => [[r2 m2] Hm2] Hx Hks Hdvd.
  move: Hx => /cong_gammaE Hxr. apply/cong_gammaE.
  rewrite (ones_capped_E m1 Hm1) /Primitives.shiftl_positive_or_zero.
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

(** The [m1] cap, at the carrier: [ones_capped 1] is 1, so the rule at
    [m1 = 1] and [cong_shiftl_at_coarse] are the same pair. *)
Lemma cong_shiftl_at_coarse_E (c2 : zcongruence) (k : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) :
  ` (cong_shiftl_at_coarse c2 k Hk)
  = (fst (`c2) * 2 ^ k, Z.gcd (snd (`c2)) (fst (`c2)) * 2 ^ k).
Proof.
  case: c2 => [[r2 m2] Hm2].
  rewrite /cong_shiftl_at_coarse /Primitives.shiftl_positive_or_zero /=.
  have Hr : Z.shiftl r2 k = r2 * 2 ^ k by apply: Z.shiftl_mul_pow2; lia.
  have Hg : Z.shiftl (Z.gcd m2 r2) k = Z.gcd m2 r2 * 2 ^ k
    by apply: Z.shiftl_mul_pow2; lia.
  by rewrite Hr Hg.
Qed.

(** Sound at *every* count modulus, [1] dividing all of them, so the count
    contributes nothing beyond [k <= s]. *)
Lemma cong_shiftl_at_coarse_sound (c2 : zcongruence) (k : Z)
      (Hk : 0 <= k <= shiftl_alloc_limit) (x s : Z) :
  x ∈ γ[cong_ad] c2 -> k <= s ->
  Z.shiftl x s ∈ γ[cong_ad] (cong_shiftl_at_coarse c2 k Hk).
Proof.
  case: c2 => [[r2 m2] Hm2] Hx Hks.
  move: Hx => /cong_gammaE Hxr. apply/cong_gammaE.
  rewrite /Primitives.shiftl_positive_or_zero.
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
  x ∈ γ[cong_ad] c2 -> 0 <= s ->
  Z.shiftl x s ∈ γ[cong_ad] (cong_shiftl_gcd c2).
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
  Z.eqb (Primitives.shiftl_positive_or_zero
           (Primitives.shiftr_positive_or_zero m2 k (shift_count_to_int k Hk)) k Hk) m2
  = true ->
  (2 ^ k | m2) /\ Z.shiftr m2 k = m2 / 2 ^ k.
Proof.
  rewrite /Primitives.shiftl_positive_or_zero /Primitives.shiftr_positive_or_zero.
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
  x ∈ γ[cong_ad] c2 -> Z.shiftr x k ∈ γ[cong_ad] (cong_shiftr_at c2 k Hk).
Proof.
  case: c2 => [[r2 m2] Hm2] Hx.
  move: Hx => /cong_gammaE Hxr.
  rewrite /cong_shiftr_at. case E: (Z.eqb _ _); last exact: cong_gamma_top.
  have [Hdvd Hm2d] := cong_shiftr_guard m2 k Hk E.
  apply/cong_gammaE. rewrite /shiftr_positive_or_zero.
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
  0 ∈ γ[cong_ad] c2 -> x ∈ γ[cong_ad] c2 -> 0 <= s <= h ->
  Z.shiftr x s ∈ γ[cong_ad] (cong_shiftr_at c2 h Hh).
Proof.
  case: c2 => [[r2 m2] Hm2] H0 Hx Hsh.
  move: H0 => /cong_gammaE H0. move: Hx => /cong_gammaE Hxr.
  rewrite /cong_shiftr_at. case E: (Z.eqb _ _); last exact: cong_gamma_top.
  have [Hdvd Hm2d] := cong_shiftr_guard m2 h Hh E.
  apply/cong_gammaE. rewrite /shiftr_positive_or_zero Hm2d.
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

(** * The count witnesses.

    Two facts each, and they are exactly the hypotheses of
    [cong_shiftl_at_sound]: the witness bounds the count set, and it sits in
    the count's class. Neither needs the operand reduced or non-empty. *)

Section Count_witness.

Lemma count_min_witness_lower (a1 : rawzic) (k s : Z) :
  count_min_witness a1 = Some k -> s ∈ γ[rawzic] a1 -> k <= s.
Proof.
  case: a1 => [i c]. rewrite /count_min_witness.
  case Ei: (fst i) => [|lz] // [<-] /rawzic_gammaE [Hi _].
  exact: (itv_low_bound _ _ _ Hi Ei).
Qed.

(** The one place the operand's reducedness is spent: the bound is on the
    class only because an unattained bound would not be best
    ([maximally_reduced_low_member]). The goal is a decidable divisibility,
    so the witness's ¬¬ costs nothing. *)
Lemma count_min_witness_cong (a1 : rawzic) (k s : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  count_min_witness a1 = Some k -> s ∈ γ[rawzic] a1 ->
  (snd (` (snd a1)) | s - k).
Proof.
  move=> Hmr Hw Hs.
  have Hl : fst (fst a1) = WithTop.NotTop k
    by move: Hw; rewrite /count_min_witness; case: (fst (fst a1)) => // lz [->].
  apply: (dec_stable (Zdivide_dec (snd (` (snd a1))) (s - k))) => Hng.
  apply: (maximally_reduced_low_member a1 k Hmr Hl) => Hk. apply: Hng.
  move: (gamma_snd_cong a1 k Hk) (gamma_snd_cong a1 s Hs).
  case: a1 {Hmr Hl Hk Hs Hw} => [i [[r m] Hmge]] /= /cong_gammaE Hkc /cong_gammaE Hsc.
  have -> : s - k = (s - r) - (k - r) by ring.
  exact: Z.divide_sub_r.
Qed.

Lemma count_max_witness_upper (a1 : rawzic) (h s : Z) :
  count_max_witness a1 = Some h -> s ∈ γ[rawzic] a1 -> s <= h.
Proof.
  case: a1 => [i c]. rewrite /count_max_witness.
  case Ei: (snd i) => [|hz] // [<-] /rawzic_gammaE [Hi _].
  exact: (itv_high_bound _ _ _ Hi Ei).
Qed.

End Count_witness.

(** * The raw operations are sound. *)

Section Raw_sound.

Lemma shiftl_cong_sound (a2 a1 : rawzic) (x s : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  x ∈ γ[rawzic] a2 -> s ∈ γ[rawzic] a1 ->
  Z.shiftl x s ∈ γ[cong_ad] (shiftl_cong a2 a1).
Proof.
  move=> Hmr Hx Hs. rewrite /shiftl_cong.
  case Ek: (count_min_witness a1) => [k|]; last exact: cong_gamma_top.
  have Hks := count_min_witness_lower a1 k s Ek Hs.
  case: (Sumbool.sumbool_of_bool _) => [Hk|_].
  - case: (Sumbool.sumbool_of_bool _) => [Hm|_].
    + apply: cong_shiftl_at_sound;
        [exact: gamma_snd_cong | exact: Hks
        | exact: (count_min_witness_cong a1 k s Hmr Ek Hs)].
    + apply: cong_shiftl_at_coarse_sound; [exact: gamma_snd_cong | exact: Hks].
  - case E0: (0 <=? k); last exact: cong_gamma_top.
    apply: cong_shiftl_gcd_sound; first exact: gamma_snd_cong.
    move: E0 => /Z.leb_le. lia.
Qed.

Lemma shiftr_cong_sound (a2 a1 : rawzic) (x s : Z) :
  x ∈ γ[rawzic] a2 -> s ∈ γ[rawzic] a1 ->
  Z.shiftr x s ∈ γ[cong_ad] (shiftr_cong a2 a1).
Proof.
  move=> Hx Hs. rewrite /shiftr_cong.
  case Ek: (count_min_witness a1) => [k|]; last exact: cong_gamma_top.
  case Eh: (count_max_witness a1) => [h|]; last exact: cong_gamma_top.
  case: (Sumbool.sumbool_of_bool _) => [Hh|_]; last exact: cong_gamma_top.
  have Hk := count_min_witness_lower a1 k s Ek Hs.
  have Hsh := count_max_witness_upper a1 h s Eh Hs.
  case Eg: ((0 <=? k) && ((k =? h) || ZCongruence.gammab (snd a2) 0));
    last exact: cong_gamma_top.
  move: Eg => /andP [/Z.leb_le Hk0 /orP [/Z.eqb_eq Hkh|/cong_gammaP H0]].
  - have -> : s = h by lia.
    apply: cong_shiftr_at_sound_point. exact: gamma_snd_cong.
  - apply: cong_shiftr_at_sound_zero => //; first exact: gamma_snd_cong.
    lia.
Qed.

(** Not a [binary_overapproximation]: the count operand must be maximally
    reduced, which every caller's is, [nbzic] being the only entry point.
    [shiftr] needs no such thing — it reads both bounds but no class fact. *)
Lemma shiftl_raw_sound (a2 a1 : rawzic) (c0 : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  c0 ∈ collecting_binary_forward Z.shiftl (γ[rawzic] a2) (γ[rawzic] a1) ->
  c0 ∈ γ[rawzic] (shiftl_raw a2 a1).
Proof.
  move=> Hmr [d2 [d1 [Hd2 [Hd1 Hc0]]]].
  apply/rawzic_gammaE. split.
  - rewrite -Hc0. apply: (interval_shiftl_capped_sound (fst a2) (fst a1)).
    exists d2, d1. by split; [exact: gamma_fst_itv | split; [exact: gamma_fst_itv|]].
  - rewrite -Hc0. exact: shiftl_cong_sound.
Qed.


Lemma shiftr_raw_sound :
  binary_overapproximation rawzic rawzic rawzic shiftr_raw
    (collecting_binary_forward Z.shiftr).
Proof.
  move=> a2 a1 c0 [d2 [d1 [Hd2 [Hd1 Hc0]]]].
  apply/rawzic_gammaE. split.
  - rewrite -Hc0. apply: (interval_shiftr_capped_sound (fst a2) (fst a1)).
    exists d2, d1. by split; [exact: gamma_fst_itv | split; [exact: gamma_fst_itv|]].
  - rewrite -Hc0. exact: shiftr_cong_sound.
Qed.

End Raw_sound.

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
  IsAlpha (A:=cong_ad) c1 S1 -> k ∈ S1 -> (forall s, s ∈ S1 -> k <= s) ->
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
    have Hsub : S1 ⊆ γ[cong_ad] (ZCongruence.singleton k).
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
  IsAlpha (A:=cong_ad) c2 S2 -> IsAlpha (A:=cong_ad) c1 S1 ->
  k ∈ S1 -> (forall s, s ∈ S1 -> k <= s) ->
  IsAlpha (A:=cong_ad) (cong_shiftl_at c2 k (snd (` c1)) Hk Hm1)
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

(** * The product operation.

    Both halves are α-complete under the guard the operation already tests,
    so the pair is best with no argument of its own — the [add] pattern,
    except that the congruence half reads the count's interval and so does
    not fit [componentwise_raw_alpha_complete]. *)

Section Raw_alpha.

(** The capped interval half is the uncapped one wherever the count bounds
    are in range, so its α-completeness transfers verbatim. *)
Lemma interval_shiftl_capped_alpha_complete (i2 i1 : interval) (S2 S1 : ℘ Z) :
  bound_in_shiftl_range (fst i1) -> bound_in_shiftl_range (snd i1) ->
  binary_alpha_complete itv itv itv interval_shiftl_capped
    (collecting_binary_forward Z.shiftl) i2 i1 S2 S1.
Proof.
  move=> Hl Hh.
  rewrite /binary_alpha_complete (interval_shiftl_capped_eq i2 i1 Hl Hh).
  move=> Ha2 Ha1.
  apply: (itv_is_alpha_nonempty_witness i2 S2 Ha2) => Hne2.
  apply: (itv_is_alpha_nonempty_witness i1 S1 Ha1) => Hne1.
  exact: interval_shiftl_alpha_complete.
Qed.

(** The count's minimum is *attained*: on an α-abstracted operand the
    witness is a member of the count set, not merely a lower bound. The
    bound is the witness now, so this is [itv_attained_low_witness] on the
    interval component, and the goal must be ¬¬-stable. *)
Lemma count_min_witness_member {G : Prop} `{Stable G}
      (a1 : rawzic) (S1 : ℘ Z) (k : Z) :
  IsAlpha (A:=rawzic) a1 S1 -> count_min_witness a1 = Some k ->
  (k ∈ S1 -> G) -> G.
Proof.
  case: a1 => [[l h] c] Ha Hw Hk.
  have [Hi Hc] := proj1 (rawzic_is_alpha_split (l, h) c S1) Ha.
  apply: (alpha_non_empty_witness _ S1 Hc) => Hne.
  apply: (BoundAbstraction.itv_attained_low_witness l h S1 Hi Hne) => Hat.
  apply: Hk. move: Hat Hw. clear Ha Hi Hne.
  rewrite /count_min_witness /BoundAbstraction.attained.
  case: l => [|lz]; first by move=> _ [].
  by move=> Hlz [<-].
Qed.

(** The congruence half is α-complete exactly where its guard fires. *)
Lemma shiftl_cong_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) (k : Z) :
  IsAlpha (A:=rawzic) a2 S2 -> IsAlpha (A:=rawzic) a1 S1 ->
  count_min_witness a1 = Some k -> k ∈ S1 ->
  0 <= k <= shiftl_alloc_limit ->
  snd (` (snd a1)) <= shiftl_alloc_limit ->
  IsAlpha (A:=cong_ad) (shiftl_cong a2 a1)
    (collecting_binary_forward Z.shiftl S2 S1).
Proof.
  move=> Ha2 Ha1 Hw Hk1 Hk Hm1.
  have Hlow : forall s, s ∈ S1 -> k <= s.
  { move=> s Hs. apply: (count_min_witness_lower a1 k s Hw).
    exact: is_alpha_overapproximates _ _ Ha1 s Hs. }
  case: a2 Ha2 => [i2 c2] Ha2. case: a1 Ha1 Hw Hm1 Hlow => [i1 c1] Ha1 Hw Hm1 Hlow.
  have [_ Hc2] := proj1 (rawzic_is_alpha_split i2 c2 S2) Ha2.
  have [_ Hc1] := proj1 (rawzic_is_alpha_split i1 c1 S1) Ha1.
  rewrite /shiftl_cong Hw.
  have Hgk : ((0 <=? k) && (k <=? shiftl_alloc_limit)) = true
    by apply/andP; split; apply/Z.leb_le; lia.
  have Hgm : (snd (` (snd (i1, c1))) <=? shiftl_alloc_limit) = true
    by apply/Z.leb_le; lia.
  case: (Sumbool.sumbool_of_bool _) => [Hk'|Hk']; last by rewrite Hgk in Hk'.
  case: (Sumbool.sumbool_of_bool _) => [Hm'|Hm']; last by rewrite Hgm in Hm'.
  exact: (cong_shiftl_at_alpha_complete (snd (i2, c2)) (snd (i1, c1)) S2 S1 k
            _ _ Hc2 Hc1 Hk1 Hlow).
Qed.

(** The raw pair is α-complete under the guard: the interval half is
    ([interval_shiftl_capped_alpha_complete]), the congruence half is
    ([shiftl_cong_alpha_complete]), and [rawzic_is_alpha_split] puts them
    together — the split is on [IsAlpha], which is why component
    α-completeness rather than component bestness is what this step
    needs. *)
Lemma shiftl_raw_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) (k : Z) :
  count_min_witness a1 = Some k ->
  0 <= k <= shiftl_alloc_limit ->
  snd (` (snd a1)) <= shiftl_alloc_limit ->
  bound_in_shiftl_range (fst (fst a1)) ->
  bound_in_shiftl_range (snd (fst a1)) ->
  binary_alpha_complete rawzic rawzic rawzic shiftl_raw
    (collecting_binary_forward Z.shiftl) a2 a1 S2 S1.
Proof.
  move=> Hw Hk Hm1 Hbl Hbh Ha2 Ha1.
  apply: (count_min_witness_member a1 S1 k Ha1 Hw) => Hk1.
  have Hc := shiftl_cong_alpha_complete a2 a1 S2 S1 k Ha2 Ha1 Hw Hk1 Hk Hm1.
  case: a2 Ha2 Hc => [i2 c2] Ha2 Hc.
  case: a1 Ha1 Hw Hm1 Hbl Hbh Hc Hk1 => [i1 c1] Ha1 Hw Hm1 Hbl Hbh Hc Hk1.
  have [Hi2 _] := proj1 (rawzic_is_alpha_split i2 c2 S2) Ha2.
  have [Hi1 _] := proj1 (rawzic_is_alpha_split i1 c1 S1) Ha1.
  rewrite /shiftl_raw. apply/rawzic_is_alpha_split. split; last exact: Hc.
  exact: (interval_shiftl_capped_alpha_complete i2 i1 S2 S1 Hbl Hbh).
Qed.

End Raw_alpha.

(** * The typed operations.

    They live here rather than in the API for the usual reason: landing in
    [nbzic] means supplying a non-emptiness proof, and the theory is what
    discharges it. [reduce_nb] rather than a skip — the guarded branch is
    already maximally reduced, being α of the collecting set, but the ⊤
    fallback is not once the result interval has collapsed to a point. *)

Section Typed.

(** By hand rather than through [NonEmpty.nonempty_lift_binary_sound],
    which wants soundness on all of [rawzic]: shift a witness of each
    operand and the image is inhabited. *)
Lemma shiftl_raw_nonempty (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a1 ->
  nonempty_pred a2 -> nonempty_pred a1 -> nonempty_pred (shiftl_raw a2 a1).
Proof.
  move=> Hmr [c2 Hc2] [c1 Hc1]. exists (Z.shiftl c2 c1).
  apply: (shiftl_raw_sound a2 a1 _ Hmr). by exists c2, c1.
Qed.

Lemma shiftr_raw_nonempty (a2 a1 : rawzic) :
  nonempty_pred a2 -> nonempty_pred a1 -> nonempty_pred (shiftr_raw a2 a1).
Proof.
  exact: (NonEmpty.nonempty_lift_binary_sound rawzic nonempty_pred
            (fun a => iff_refl _) shiftr_raw Z.shiftr (Hsound:=shiftr_raw_sound)).
Qed.

Definition shiftl_reduced (x y : nbzic) : nbzic :=
  reduce_nb (shiftl_raw (rd_car x) (rd_car y))
    (shiftl_raw_nonempty _ _ (nb_maximally_reduced y)
       (nb_nonempty x) (nb_nonempty y)).

Definition shiftr_reduced (x y : nbzic) : nbzic :=
  reduce_nb (shiftr_raw (rd_car x) (rd_car y))
    (shiftr_raw_nonempty _ _ (nb_nonempty x) (nb_nonempty y)).

(** An operand is α of its own concretization: that is what maximal
    reduction says, and it is the operand hypothesis every α-completeness
    lemma above asks for. *)
Lemma nbzic_rawzic_is_alpha (x : nbzic) :
  IsAlpha (A:=rawzic) (rd_car x) (γ[rawzic] (rd_car x)).
Proof. case: x => [a Hma]. by apply/is_alpha_iff_best_abstraction. Qed.

(** Best on the product, under the guard the operation itself tests. The
    optimality hop is [quot_final_best_const]'s: an over-approximating
    [nbzic] element is an over-approximating [rawzic] element, the raw
    result's optimality applies there, and [sound_order] turns the ⊑ back
    into the γ-inclusion [reduce_nb_best] wants. *)
Lemma shiftl_reduced_best (x y : nbzic) (k : Z) :
  count_min_witness (rd_car y) = Some k ->
  0 <= k <= shiftl_alloc_limit ->
  snd (` (snd (rd_car y))) <= shiftl_alloc_limit ->
  bound_in_shiftl_range (fst (fst (rd_car y))) ->
  bound_in_shiftl_range (snd (fst (rd_car y))) ->
  BestAbstraction (A:=nbzic) (shiftl_reduced x y)
    (collecting_binary_forward Z.shiftl (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> Hw Hk Hm1 Hbl Hbh.
  rewrite !nb_gamma_car /shiftl_reduced.
  have Hraw := shiftl_raw_alpha_complete (rd_car x) (rd_car y) _ _ k
                 Hw Hk Hm1 Hbl Hbh (nbzic_rawzic_is_alpha x) (nbzic_rawzic_is_alpha y).
  have [Hover Hopt] := proj1 (best_abstraction_iff _ _)
                         (reduce_nb_best (shiftl_raw (rd_car x) (rd_car y))
                            (shiftl_raw_nonempty _ _ (nb_maximally_reduced y)
                               (nb_nonempty x) (nb_nonempty y))).
  apply/best_abstraction_iff; split.
  - move=> c Hc. apply: Hover. exact: (is_alpha_overapproximates _ _ Hraw c Hc).
  - move=> a' Ha'.
    have Hsub : collecting_binary_forward Z.shiftl
                  (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))
                ⊆ γ[rawzic] (nb_car a').
    { move=> w Hw'. rewrite -(nb_gamma_car a'). exact: Ha' w Hw'. }
    have Hle := proj1 (Hraw (nb_car a')) Hsub.
    have Hγ : γ[rawzic] (shiftl_raw (rd_car x) (rd_car y))
              ⊆ γ[rawzic] (nb_car a') := sound_order _ _ Hle.
    apply: Hopt => c Hc. rewrite (nb_gamma_car a'). exact: Hγ c Hc.
Qed.

End Typed.

(** * The right shift has no α-complete rule at all.

    [{0,3,9}] and [{0,6,9}] have the same box — hull [[0,9]], class [3ℤ] —
    and [>> 2] separates them: [{0,2}], whose class is [2ℤ], against
    [{0,1,2}], whose class is ⊤. So no function of the abstraction can be α
    of the image, and [shiftr] ships *at* the reduced-product baseline where
    [shiftl] exceeds it. The two sets are α of the same element for the
    reason [eqb_S2] is: every enclosure of either contains the third class
    point, so the abstraction cannot tell them apart. *)

Section ShiftrNotAlphaComplete.

Definition shr_S : ℘ Z := {[ x | x = 0 \/ x = 3 \/ x = 9 ]}.
Definition shr_S' : ℘ Z := {[ x | x = 0 \/ x = 6 \/ x = 9 ]}.
(** The modulus proof is named: an inline [ltac:(lia)] elaborates to a
    [ZTautoChecker] term, which fills the goal in every proof below. *)
Lemma shr_le_0_3 : 0 <= 3. Proof. lia. Qed.
Lemma shr_le_0_2 : 0 <= 2. Proof. lia. Qed.

Definition shr_box : rawzic :=
  ((WithTop.NotTop 0, WithTop.NotTop 9), mk_cong 0 3 shr_le_0_3).
Definition shr_count : rawzic :=
  ((WithTop.NotTop 2, WithTop.NotTop 2), mk_cong 2 0 (Z.le_refl 0)).
Definition shr_S1 : ℘ Z := {[ x | x = 2 ]}.

Lemma shr_box_alpha_gen (S : ℘ Z) :
  (forall z, z ∈ S -> z = 0 \/ z = 3 \/ z = 6 \/ z = 9) ->
  0 ∈ S -> 3 ∈ S \/ 6 ∈ S -> 9 ∈ S ->
  IsAlpha (A:=rawzic) shr_box S.
Proof.
  move=> Hin H0 H36 H9.
  apply/rawzic_is_alpha_split. split.
  - apply: is_alpha_itv_attained => // c Hc.
    by case: (Hin c Hc) => [->|[->|[->|->]]]; lia.
  - move=> [[r m] Hm]. rewrite /shr_box /=. split.
    + move=> Hsub.
      have Hc0 : (m | 0 - r) by have := Hsub 0 H0; move=> /cong_gammaE.
      have Hc9 : (m | 9 - r) by have := Hsub 9 H9.
      have Hm3 : (m | 3).
      { case: H36 => H3.
        - have Hc3 : (m | 3 - r) by have := Hsub 3 H3.
          have H := Z.divide_sub_r m (3 - r) (0 - r) Hc3 Hc0.
          by replace (3 - r - (0 - r)) with 3 in H by lia.
        - have Hc6 : (m | 6 - r) by have := Hsub 6 H3.
          have H6 := Z.divide_sub_r m (6 - r) (0 - r) Hc6 Hc0.
          replace (6 - r - (0 - r)) with 6 in H6 by lia.
          have H9' := Z.divide_sub_r m (9 - r) (0 - r) Hc9 Hc0.
          replace (9 - r - (0 - r)) with 9 in H9' by lia.
          have := Z.divide_sub_r m 9 6 H9' H6.
          by replace (9 - 6) with 3 by lia. }
      by split; [exact: Hm3 | exact: Hc0].
    + move=> [Hm3 Hcr] z Hz. apply/cong_gammaE; first exact: Hm.
      have [c Hc] := Hm3. have [d Hd] := Hcr.
      by case: (Hin z Hz) => [->|[->|[->|->]]];
        [exists d | exists (c + d) | exists (2 * c + d) | exists (3 * c + d)]; lia.
Qed.

Lemma shr_S_is_alpha : IsAlpha (A:=rawzic) shr_box shr_S.
Proof.
  apply: shr_box_alpha_gen; rewrite /shr_S.
  - by move=> z /propset_elem_of_iff [->|[->|->]]; tauto.
  - by apply/propset_elem_of_iff; left.
  - by left; apply/propset_elem_of_iff; right; left.
  - by apply/propset_elem_of_iff; right; right.
Qed.

Lemma shr_S'_is_alpha : IsAlpha (A:=rawzic) shr_box shr_S'.
Proof.
  apply: shr_box_alpha_gen; rewrite /shr_S'.
  - by move=> z /propset_elem_of_iff [->|[->|->]]; tauto.
  - by apply/propset_elem_of_iff; left.
  - by right; apply/propset_elem_of_iff; right; left.
  - by apply/propset_elem_of_iff; right; right.
Qed.

Lemma shr_count_is_alpha : IsAlpha (A:=rawzic) shr_count shr_S1.
Proof.
  apply/rawzic_is_alpha_split. split.
  - apply: is_alpha_itv_attained.
    + by apply/propset_elem_of_iff.
    + by apply/propset_elem_of_iff.
    + by move=> c /propset_elem_of_iff ->; lia.
  - move=> [[r m] Hm]. rewrite /shr_count /=. split.
    + move=> Hsub. have H2 : (m | 2 - r).
      { have := Hsub 2 ltac:(by apply/propset_elem_of_iff). by move=> /cong_gammaE. }
      by split; [exact: Z.divide_0_r | exact: H2].
    + move=> [_ Hcr] z /propset_elem_of_iff ->. apply/cong_gammaE; first exact: Hm.
      exact: Hcr.
Qed.

Lemma shiftr_no_alpha_complete :
  ~ (exists f : rawzic -> rawzic -> zcongruence,
       forall (a2 a1 : rawzic) (S2 S1 : ℘ Z),
         IsAlpha (A:=rawzic) a2 S2 -> IsAlpha (A:=rawzic) a1 S1 ->
         IsAlpha (A:=cong_ad) (f a2 a1)
           (collecting_binary_forward Z.shiftr S2 S1)).
Proof.
  move=> [f Hf].
  have Ha := Hf shr_box shr_count shr_S shr_S1 shr_S_is_alpha shr_count_is_alpha.
  have Ha' := Hf shr_box shr_count shr_S' shr_S1 shr_S'_is_alpha shr_count_is_alpha.
  (* the first image is [{0,2}], so the answer is at most the class [2ℤ] *)
  have Hsub : collecting_binary_forward Z.shiftr shr_S shr_S1
              ⊆ γ[cong_ad] (mk_cong 0 2 shr_le_0_2).
  { move=> z [x [s [/propset_elem_of_iff Hx [/propset_elem_of_iff -> <-]]]].
    apply/cong_gammaE.
    by case: Hx => [->|[->|->]]; [exists 0 | exists 0 | exists 1]. }
  have Hle := proj1 (Ha _) Hsub.
  have Hγ := sound_order _ _ Hle.
  (* the second contains [1], which that class does not *)
  have H1 : 1 ∈ collecting_binary_forward Z.shiftr shr_S' shr_S1.
  { exists 6, 2. split; first by apply/propset_elem_of_iff; right; left.
    by split; [apply/propset_elem_of_iff |]. }
  have Hg : γ[cong_ad] (f shr_box shr_count)
            ⊆ γ[cong_ad] (mk_cong 0 2 shr_le_0_2) := Hγ _.
  have Hmem := is_alpha_overapproximates _ _ Ha' 1 H1.
  have Hinst : SoundOrder cong_ad by apply _.
  have := Hg Hinst 1 Hmem. move=> /cong_gammaE [c Hc]. lia.
Qed.

End ShiftrNotAlphaComplete.
