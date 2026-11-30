(* ZCongruenceKnownBitsTheory.v - the congruence <-> known-bits correspondence,
   proved.

   Three statements about [cong_kg]: soudnness ([cong_kb_sound]); bestness
   ([cong_kb_best]); equality of concretizations when the modulus is zero or a
   power of two ([cong_kb_gamma_pow2]).

   A modulus with an odd factor contributes *no mask bit at all* — the
   correspondence is not merely lossy there, it brings no information
   ([cong_kb_not_exact_odd]).

   Best and exact are independent, and [kb_from_cong (0, 3) = kb_top] is both at
   once: the worst possible mask, and still the best one available.  *)

From Stdlib Require Import ZArith Lia Bool.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  Primitives ZTheory
  Quadrivalent QuadrivalentTheory KnownBits KnownBitsTheory
  ZCongruence ZCongruenceTheory
  ZCongruenceKnownBits.

Open Scope Z_scope.

(** [KnownBits.testbit] and [Primitives.testbit_nat] are the same function
    under two names; this is the bridge, and it is a conversion. *)
Lemma testbitE (v : Z) (i : nat) : testbit v i = testbit_nat v i.
Proof. by []. Qed.

Lemma testbit_nat_lnot (x : Z) (p : nat) :
  testbit_nat (Z.lnot x) p = negb (testbit_nat x p).
Proof. by rewrite -!testbitE testbit_lnot. Qed.

(** * How much of a class is bit information. *)

(** A set bit of [cong_must1] is a bit the operand both knows and has
    set, and conversely. Both directions at once because neither is the
    expensive one: [testbit_pred_low_mask] already settles the mask, uniformly
    in [0 <= m], and "knows bit [p]" is the divisibility the [cong_ad]
    membership proof consumes rather than a comparison against a width. *)
Lemma cong_must1_bit (r m : Z) (p : nat) : 0 <= m ->
  testbit_nat (cong_must1 r m) p = true
  <-> ((pow2_nat (S p) | m) /\ testbit_nat r p = true).
Proof.
  move=> Hm. rewrite /cong_must1 /testbit_nat Z.land_spec.
  rewrite -!/(testbit_nat _ p) andb_true_iff.
  by rewrite (testbit_pred_low_mask m p Hm) and_comm.
Qed.

(** Two values that agree on every bit below [n] are congruent mod [2^n].
    Stated as an equality of remainders because that is what the [cong_ad]
    membership proof consumes. *)
Lemma mod_pow2_eq_of_bits (n : nat) (x y : Z) :
  (forall p : nat, (p < n)%nat -> testbit_nat x p = testbit_nat y p) ->
  x mod pow2_nat n = y mod pow2_nat n.
Proof.
  move=> H. apply: Z.bits_inj' => i Hi.
  rewrite /pow2_nat.
  case: (Z_lt_le_dec i (Z.of_nat n)) => Hin.
  - rewrite !Z.mod_pow2_bits_low //.
    have := H (Z.to_nat i) ltac:(lia).
    by rewrite /testbit_nat Z2Nat.id.
  - by rewrite !Z.mod_pow2_bits_high //; lia.
Qed.

(** Agreement with the residue below any [n] whose [2^n] divides the modulus,
    read off the congruence by [Z.mod_pow2_bits_low]. *)
Lemma testbit_of_cong (r m d : Z) (n : nat) :
  (pow2_nat n | m) -> (exists z, d - r = z * m) ->
  forall p : nat, (p < n)%nat -> testbit_nat d p = testbit_nat r p.
Proof.
  move=> [q Hq] [z Hz] p Hp.
  have Hmod : d mod pow2_nat n = r mod pow2_nat n.
  { have Hpos : 0 < pow2_nat n := pow2_nat_pos n.
    have -> : d = r + (z * q) * pow2_nat n by rewrite Hq in Hz; lia.
    by rewrite Z_mod_plus_full. }
  have := f_equal (fun w => Z.testbit w (Z.of_nat p)) Hmod.
  rewrite /pow2_nat !Z.mod_pow2_bits_low; try lia.
  by rewrite /testbit_nat.
Qed.

(** Agreement on the low bits below a width [n] is congruence mod [2^n], on the
    power-of-two fragment: the hypothesis [pow2_nat n = m] turns the width into
    the modulus. The [m = 0] case cannot satisfy it, since no [n] has
    [pow2_nat n = 0], which is why the divisibility [Z.mod_divide] needs is
    available. *)
Lemma cong_divides_of_bits_below (n : nat) (r m d : Z) :
  pow2_nat n = m ->
  (forall k, (k < n)%nat -> testbit_nat d k = testbit_nat r k) ->
  (m | d - r).
Proof.
  move=> Hpow Hbits.
  have Hm0 : m <> 0 by rewrite -Hpow; have := pow2_nat_pos n; lia.
  have Hmod := mod_pow2_eq_of_bits n d r Hbits.
  apply: (proj1 (Z.mod_divide (d - r) m Hm0)).
  by rewrite -Hpow Zminus_mod Hmod Z.sub_diag Zmod_0_l.
Qed.

(** * The two known-bit values, against a class. *)

Lemma cong_must1_bit_cong (r m : Z) (d : Z) (p : nat) (Hm : 0 <= m) :
  d ∈ γ[cong_ad] (mk_cong r m Hm) ->
  testbit_nat (cong_must1 r m) p = true -> testbit_nat d p = true.
Proof.
  move=> Hd E. have [Hdvd Hr] := proj1 (cong_must1_bit r m p Hm) E.
  have Hz : exists z, d - r = z * m := Hd.
  by rewrite (testbit_of_cong r m d (S p) Hdvd Hz p (Nat.lt_succ_diag_r p)) Hr.
Qed.

(** [Z.lnot] carries the class of [r] to the class of [Z.lnot r] with the
    modulus unchanged, so the known-0 position mask is the known-1 one read
    through the complement. *)
Lemma cong_must0_position_mask_bit_cong (r m : Z) (d : Z) (p : nat) (Hm : 0 <= m) :
  d ∈ γ[cong_ad] (mk_cong r m Hm) ->
  testbit_nat (cong_must0_position_mask r m) p = true -> testbit_nat d p = false.
Proof.
  move=> Hd E.
  have Hz : exists z, Z.lnot d - Z.lnot r = z * m.
  { have [z Hzz] : exists z, d - r = z * m := Hd.
    exists (- z). rewrite !zlnot_alt. lia. }
  have Hdn : Z.lnot d ∈ γ[cong_ad] (mk_cong (Z.lnot r) m Hm) := Hz.
  have := cong_must1_bit_cong (Z.lnot r) m (Z.lnot d) p Hm Hdn E.
  rewrite testbit_nat_lnot. by case: (testbit_nat d p).
Qed.

(** * The correspondence. *)


Theorem cong_kb_sound (r m : Z) (Hm : 0 <= m) :
  γ[cong_ad] (mk_cong r m Hm) ⊆ γ[knownbits] (kb_from_cong (mk_cong r m Hm)).
Proof.
  move=> d Hd. apply/kb_gamma_impl => i. rewrite /kb_from_cong /= !testbitE. split.
  - rewrite /cong_must0 testbit_nat_lnot.
    case E: (testbit_nat (cong_must0_position_mask r m) i) => // _.
    exact: (cong_must0_position_mask_bit_cong r m d i Hm Hd E).
  - exact: (cong_must1_bit_cong r m d i Hm Hd).
Qed.

(** On a singleton the induced mask is the point [{r}]: every bit is known,
    and the two fields agree. *)
Lemma kb_from_cong_singleton (r : Z) (H : 0 <= 0) :
  kb_from_cong (mk_cong r 0 H) = {| must0 := r; must1 := r |}.
Proof.
  rewrite /kb_from_cong /= /cong_must0 /cong_must0_position_mask /cong_must1.
  rewrite /low_mask Z.opp_0 Z.land_0_r. cbn.
  by rewrite !Z.land_m1_r Z.lnot_involutive.
Qed.

(** The γ of a point mask is the point. *)
Lemma kb_gamma_point_eq (s d : Z) :
  d ∈ γ[knownbits] {| must0 := s; must1 := s |} <-> d = s.
Proof.
  split.
  - move=> Hd. apply testbit_ext => i.
    have [H0 H1] := proj1 (kb_gamma_impl {| must0 := s; must1 := s |} d) Hd i.
    by case Es: (testbit s i); [rewrite (H1 Es) | rewrite (H0 Es)].
  - by move=> ->; apply/kb_gamma_impl => i; split.
Qed.

(** Exactly when the modulus is zero or a power of two the two views concretize
    to the same set: there the valuation *is* the width, and below it the two
    polarities together pin every bit to the residue's. [m = 0] is the
    singleton, where [kb_from_cong] is the point [{r}]. A modulus with an odd
    factor is the negative side ([cong_kb_not_exact_odd]). *)
Theorem cong_kb_gamma_pow2 (r m : Z) (Hm : 0 <= m) :
  m = 0 \/ (exists n : nat, m = pow2_nat n) ->
  γ[cong_ad] (mk_cong r m Hm) ⊆⊇ γ[knownbits] (kb_from_cong (mk_cong r m Hm)).
Proof.
  move=> [Hm0 | [n Hn]].
  - (* the singleton: both sides are [{r}] *)
    subst m. rewrite (kb_from_cong_singleton r Hm).
    apply/propset_equiv_iff => d.
    by rewrite gamma_singleton (kb_gamma_point_eq r d).
  - subst m. split; first exact: cong_kb_sound.
    move=> d Hd.
    have Hbits : forall k, (k < n)%nat -> testbit_nat d k = testbit_nat r k.
    { move=> k Hk.
      (* the fragment hypothesis is what turns the width into the divisibility,
         and the same one serves both polarities: [Z.lnot] leaves [m] alone *)
      have Hdvd : (pow2_nat (S k) | pow2_nat n)
        by apply/pow2_nat_dvd_iff_le; lia.
      rewrite -!testbitE. case Er: (testbit r k).
      - apply: (kb_gamma_must1 _ _ k Hd).
        rewrite /kb_from_cong /= testbitE.
        exact: (proj2 (cong_must1_bit r (pow2_nat n) k Hm) (conj Hdvd Er)).
      - apply: (kb_gamma_must0 _ _ k Hd).
        rewrite /kb_from_cong /= testbitE /cong_must0 /cong_must0_position_mask
                testbit_nat_lnot.
        have Hnr : testbit_nat (Z.lnot r) k = true by rewrite testbit_nat_lnot -testbitE Er.
        by rewrite (proj2 (cong_must1_bit (Z.lnot r) (pow2_nat n) k Hm)
                      (conj Hdvd Hnr)). }
    exact: (cong_divides_of_bits_below n r (pow2_nat n) d eq_refl Hbits).
Qed.

(** * Bestness.

    [cong_kb_sound] says the mask contains the class; this says nothing
    smaller does. Off the power-of-two fragment that is not impressive but it
    is still true: there the class pins no bit and neither can any known-bits
    element. It would be false, though, if [cong_must1] still truncated a
    singleton to its representative's width — every bit above the truncation
    would come back [QTop] where the class fixes it. *)

(** At a bit the class does not pin, both polarities occur among its members.
    The witness is the class step [2^i·q] with [q] the odd cofactor of [m]:
    a multiple of [m] because [i >= v2 m], and an odd multiple of [2^i], so
    it flips exactly bit [i]. This is the one place bestness needs more than
    soundness. *)
Lemma cong_bit_free (r m : Z) (i : nat) (Hm : 0 <= m) :
  ~ (pow2_nat (S i) | m) ->
  exists d, d ∈ γ[cong_ad] (mk_cong r m Hm)
            /\ testbit_nat d i = negb (testbit_nat r i).
Proof.
  move=> Hnd.
  have Hpos : 0 < m.
  { case: (Z.eq_dec m 0) => [Hz|]; last lia.
    by exfalso; apply: Hnd; rewrite Hz; exact: Z.divide_0_r. }
  have [k [q [Hk [Hm' Hq]]]] := low_mask_odd_cofactor m Hpos.
  have Hki : (k <= i)%nat.
  { case: (Nat.le_gt_cases k i) => // Hgt. exfalso. apply: Hnd.
    apply: (Z.divide_trans _ (pow2_nat k) _); last by rewrite Hm'; exists q; ring.
    by apply/pow2_nat_dvd_iff_le; lia. }
  exists (r + pow2_nat i * q). split; last exact: testbit_add_pow2_odd.
  apply/cong_gammaE. exists (pow2_nat (i - k)).
  have Hsplit : pow2_nat i = pow2_nat (i - k) * pow2_nat k
    by rewrite -pow2_nat_add; have -> : (i - k + k = i)%nat by lia.
  by rewrite Hm' Hsplit; ring.
Qed.

(** [kb_from_cong] never claims a bit is both: it claims one polarity only
    where the class pins that bit to its residue, and the residue has one
    value there. *)
Lemma cong_kb_non_bottom (r m : Z) (Hm : 0 <= m) :
  kb_non_bottom (kb_from_cong (mk_cong r m Hm)).
Proof.
  move=> i.
  rewrite /kb_testbit /kb_from_cong /= /cong_must0 /cong_must0_position_mask
          !testbitE testbit_nat_lnot.
  case E0: (testbit_nat (cong_must1 (Z.lnot r) m) i) => /=;
    last by case: (testbit_nat (cong_must1 r m) i).
  case E1: (testbit_nat (cong_must1 r m) i) => //.
  have [_ Hnr] := proj1 (cong_must1_bit (Z.lnot r) m i Hm) E0.
  have [_ Hr] := proj1 (cong_must1_bit r m i Hm) E1.
  by move: Hnr; rewrite testbit_nat_lnot Hr.
Qed.

(** An unpinned bit takes both values: the mask leaves [i] free only where
    [2^(i+1)] does not divide [m], and there [cong_bit_free] supplies a
    member disagreeing with [r]. *)
Lemma cong_kb_free_bit_takes_both (r m : Z) (Hm : 0 <= m) (i : nat) :
  kb_testbit (kb_from_cong (mk_cong r m Hm)) i = QTop ->
  bit_takes_both (γ[cong_ad] (mk_cong r m Hm)) i.
Proof.
  rewrite /kb_testbit /kb_from_cong /= /cong_must0 /cong_must0_position_mask
          !testbitE testbit_nat_lnot.
  case E0: (testbit_nat (cong_must1 (Z.lnot r) m) i);
    case E1: (testbit_nat (cong_must1 r m) i) => //= _.
  have Hnd : ~ (pow2_nat (S i) | m).
  { move=> Hdvd. case Er: (testbit_nat r i).
    - by rewrite (proj2 (cong_must1_bit r m i Hm) (conj Hdvd Er)) in E1.
    - have Hnr : testbit_nat (Z.lnot r) i = true by rewrite testbit_nat_lnot Er.
      by rewrite (proj2 (cong_must1_bit (Z.lnot r) m i Hm)
                    (conj Hdvd Hnr)) in E0. }
  have [d [Hd Hdi]] := cong_bit_free r m i Hm Hnd.
  apply: (bit_takes_both_differ _ _ r d _ Hd).
  - by apply/cong_gammaE; rewrite Z.sub_diag; exact: Z.divide_0_r.
  - rewrite !testbitE Hdi. by case: (testbit_nat r i).
Qed.

(** [kb_from_cong] is the best known-bits abstraction of a congruence class —
    everywhere, not only on the power-of-two fragment. *)
Theorem cong_kb_best (r m : Z) (Hm : 0 <= m) :
  BestAbstraction (A := knownbits) (kb_from_cong (mk_cong r m Hm))
    (γ[cong_ad] (mk_cong r m Hm)).
Proof.
  apply/is_alpha_iff_best_abstraction.
  apply: (kb_is_alpha_of_free_bits _ _ r); last exact: cong_kb_free_bit_takes_both.
  - by apply/cong_gammaE; rewrite Z.sub_diag; exact: Z.divide_0_r.
  - exact: cong_kb_sound.
Qed.

(** Off the fragment the correspondence is not merely lossy, it is empty: a
    modulus with an odd factor has 2-adic valuation [0], so [kb_from_cong] is
    [kb_top] and the class is invisible. A first-class negative result — it is
    what confines every bestness claim that goes through this map to the
    power-of-two fragment. *)
Remark cong_kb_not_exact_odd (Hm : 0 <= 3) :
  ~ (γ[knownbits] (kb_from_cong (mk_cong 0 3 Hm)) ⊆ γ[cong_ad] (mk_cong 0 3 Hm)).
Proof.
  move=> H.
  have Hkt : kb_from_cong (mk_cong 0 3 Hm) = kb_top by vm_compute.
  have Hk : (1:Z) ∈ γ[knownbits] kb_top.
  { apply/kb_gamma_impl => i. rewrite /kb_top /testbit /=.
    have Hi : 0 <= Z.of_nat i by lia.
    by rewrite (Z.bits_m1 _ Hi) Z.bits_0. }
  rewrite Hkt in H. by have [z Hz] := H 1 Hk; lia.
Qed.

(** * From known bits back to a class: [cong_of_kb]. *)

(** Where neither field leaves a bit unknown, every member has [must1]'s bit:
    the two fields agree there and one of them pins it. No non-bottom
    hypothesis — a bottom bit has no member to speak of. *)
#[local] Lemma kb_member_known_bit (kb : must0_must1) (v : Z) (i : nat) :
  v ∈ γ[knownbits] kb -> testbit (unknown_bits kb) i = false ->
  testbit v i = testbit kb.(must1) i.
Proof.
  move=> Hv. rewrite /unknown_bits testbit_lxor.
  case E1: (testbit kb.(must1) i); case E0: (testbit kb.(must0) i) => //= _.
  - exact: (kb_gamma_must1 _ _ i Hv E1).
  - exact: (kb_gamma_must0 _ _ i Hv E0).
Qed.

(** Every member is congruent to the residue modulo [low_mask u]. *)
#[local] Lemma cong_of_kb_divides (kb : must0_must1) (v : Z) :
  v ∈ γ[knownbits] kb ->
  (low_mask (unknown_bits kb) | v - Z.land kb.(must1) (Z.pred (low_mask (unknown_bits kb)))).
Proof.
  move=> Hv. case: (Z.eq_dec (unknown_bits kb) 0) => [Hu|Hu].
  - have -> : v = kb.(must1).
    { apply: Z_testbit_ext => i. apply: kb_member_known_bit Hv _.
      by rewrite Hu /testbit Z.bits_0. }
    rewrite Hu /low_mask /= Z.land_m1_r Z.sub_diag. exact: Z.divide_0_r.
  - rewrite -(trailing_zeros_nonzero_E _ Hu).
    apply: (cong_divides_of_bits_below (trailing_zeros_nonzero _ Hu)) => // k Hk.
    rewrite /testbit_nat /pow2_nat -Z.ones_equiv Z.land_spec Z.ones_spec_low;
      first lia.
    rewrite Bool.andb_true_r.
    exact: (kb_member_known_bit kb v k Hv
              (trailing_zeros_nonzero_bits_low _ Hu k Hk)).
Qed.

Theorem cong_of_kb_sound (kb : must0_must1) :
  γ[knownbits] kb ⊆ γ[cong_ad] (cong_of_kb kb).
Proof. move=> v Hv. exact: cong_of_kb_divides. Qed.

(** The second witness: [must1] with its lowest unknown bit set, which
    [must1] has clear. At [u = 0] it is [must1] again. *)
#[local] Lemma cong_of_kb_step_member (kb : must0_must1) :
  kb_non_bottom kb ->
  kb.(must1) + low_mask (unknown_bits kb) ∈ γ[knownbits] kb.
Proof.
  move=> Hnb. have Hm1 := kb_must1_member kb Hnb.
  case: (Z.eq_dec (unknown_bits kb) 0) => [Hu|Hu].
  { by rewrite Hu /low_mask /= Z.add_0_r. }
  set T := trailing_zeros_nonzero _ Hu.
  have HT : kb_testbit kb T = QTop
    by apply/(kb_unknown kb T Hnb); exact: trailing_zeros_nonzero_bit.
  have H1 : testbit kb.(must1) T = false
    by move: HT; rewrite /kb_testbit; case: (testbit kb.(must1) T);
       case: (testbit kb.(must0) T).
  have := kb_gamma_set_free_bit kb kb.(must1) T (~~ testbit kb.(must1) T) Hm1 HT.
  rewrite setbit_to_flip lxor_pow2_value H1 -(trailing_zeros_nonzero_E _ Hu).
  by [].
Qed.

(** Best among all classes, not only power-of-two ones: any class holding
    [must1] and [must1 + low_mask u] has a modulus dividing [low_mask u]. *)
Theorem cong_of_kb_best (kb : must0_must1) :
  kb_non_bottom kb ->
  BestAbstraction (A := cong_ad) (cong_of_kb kb) (γ[knownbits] kb).
Proof.
  move=> Hnb. split; first exact: cong_of_kb_sound.
  move=> [[r' m'] Hm'] Hover.
  have Hm1 := kb_must1_member kb Hnb.
  have [k1 Hk1] : (m' | kb.(must1) - r') := Hover _ Hm1.
  have [k2 Hk2] : (m' | kb.(must1) + low_mask (unknown_bits kb) - r')
    := Hover _ (cong_of_kb_step_member kb Hnb).
  have [k3 Hk3] := cong_of_kb_divides kb _ Hm1.
  rewrite /cong_of_kb /=. split.
  - by exists (k2 - k1); lia.
  - by exists (k1 - k3 * (k2 - k1)); nia.
Qed.
