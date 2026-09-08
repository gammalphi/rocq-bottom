(* LeTheory.v - [Z.leb] transfer function for the Congruence single-value
   abstraction: [cong_le] takes two congruences (r, m) and returns a
   [quadrivalent]. Split out of Congruence.v.

   The operations themselves live in [ZCongruenceOps.v]; this file is proofs only. *)

(* STATUS: le (Z.leb): exact + best (cong_le_exact / cong_le_best). *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import autoreflect.
Require Import Stdlib.Bool.Bool.
Require Import QuadrivalentTheory.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.ZArith.Znumtheory.
Require Import ZCongruence.
Require Import ZCongruenceTheory.
Require Import Transfer_function.ZCongruence.ZCongruenceOps.
Open Scope Z_scope.

Local Instance qv_exact_order : ExactOrder QuadrivalentTheory.qv.
Proof. move=> q1 q2. exact: qv_sqsubseteq_exact. Qed.

Lemma cong_le_exact r1 m1 r2 m2 (Hm1 : 0 <= m1) (Hm2 : 0 <= m2) :
  ExactlyRepresents (A:=QuadrivalentTheory.qv)
    (cong_le (mk_cong r1 m1 Hm1) (mk_cong r2 m2 Hm2))
    (collecting_binary_forward Z.leb (γ[cong_ad] (mk_cong r1 m1 Hm1))
                                     (γ[cong_ad] (mk_cong r2 m2 Hm2))).
Proof.
  rewrite /cong_le.
  have HS_bool : forall b, b ∈ collecting_binary_forward Z.leb
                              (γ[cong_ad] (mk_cong r1 m1 Hm1))
                              (γ[cong_ad] (mk_cong r2 m2 Hm2)) ->
                            b = true \/ b = false.
  { move=> b _. by case: b; [left|right]. }
  cbn [mk_cong proj1_sig].
  case Hm1z : (m1 =? 0); case Hm2z : (m2 =? 0); rewrite /=.
  - (* m1 = 0 ∧ m2 = 0: γ(r1,0) = {r1}, γ(r2,0) = {r2}, S = {Z.leb r1 r2}. *)
    move/Z.eqb_eq: Hm1z => Hm1eq. move/Z.eqb_eq: Hm2z => Hm2eq. subst m1 m2.
    have Ha_eq : forall a, a ∈ γ[cong_ad] (singleton r1) -> a = r1
      by move=> a; exact (proj1 (gamma_singleton _ _)).
    have Hb_eq : forall b, b ∈ γ[cong_ad] (singleton r2) -> b = r2
      by move=> b; exact (proj1 (gamma_singleton _ _)).
    case Hcmp : (r1 <=? r2); split.
    + move=> b. rewrite in_QTrue_iff => ->.
      exists r1, r2. split; [|split].
      * by apply/gamma_singleton.
      * by apply/gamma_singleton.
      * by [].
    + move=> b [a [b' [Ha [Hb' Heq]]]].
      rewrite (Ha_eq _ Ha) (Hb_eq _ Hb') in Heq.
      rewrite in_QTrue_iff. by rewrite -Heq.
    + move=> b. rewrite in_QFalse_iff => ->.
      exists r1, r2. split; [|split].
      * by apply/gamma_singleton.
      * by apply/gamma_singleton.
      * by [].
    + move=> b [a [b' [Ha [Hb' Heq]]]].
      rewrite (Ha_eq _ Ha) (Hb_eq _ Hb') in Heq.
      rewrite in_QFalse_iff. by rewrite -Heq.
  - (* m1 = 0, m2 ≠ 0: γ(r1,0) = {r1}, γ(r2,m2) unbounded.  Result QTop, exact. *)
    move/Z.eqb_eq: Hm1z => Hm1eq. move/Z.eqb_neq: Hm2z => Hm2nz. subst m1.
    split.
    + (* γ(QTop) ⊆ S: every bool is realised. *)
      move=> b _.
      case: b.
      * have [b' [Hb'_in Hb'_le]] := cong_unbounded_above r2 m2 r1 Hm2 Hm2nz.
        exists r1, b'. split; [|split].
        -- by apply/gamma_singleton.
        -- exact: Hb'_in.
        -- by apply/Z.leb_le.
      * have [b' [Hb'_in Hb'_le]] := cong_unbounded_below r2 m2 (r1 - 1) Hm2 Hm2nz.
        exists r1, b'. split; [|split].
        -- by apply/gamma_singleton.
        -- exact: Hb'_in.
        -- by apply/Z.leb_gt; lia.
    + by move=> b _; case: b.
  - (* m1 ≠ 0, m2 = 0. *)
    move/Z.eqb_neq: Hm1z => Hm1nz. move/Z.eqb_eq: Hm2z => Hm2eq. subst m2.
    split.
    + move=> b _.
      case: b.
      * have [a [Ha_in Ha_le]] := cong_unbounded_below r1 m1 r2 Hm1 Hm1nz.
        exists a, r2. split; [|split].
        -- exact: Ha_in.
        -- by apply/gamma_singleton.
        -- by apply/Z.leb_le.
      * have [a [Ha_in Ha_le]] := cong_unbounded_above r1 m1 (r2 + 1) Hm1 Hm1nz.
        exists a, r2. split; [|split].
        -- exact: Ha_in.
        -- by apply/gamma_singleton.
        -- by apply/Z.leb_gt; lia.
    + by move=> b _; case: b.
  - (* m1 ≠ 0, m2 ≠ 0. *)
    move/Z.eqb_neq: Hm1z => Hm1nz. move/Z.eqb_neq: Hm2z => Hm2nz.
    split.
    + move=> b _.
      case: b.
      * have [a [Ha_in _]] := cong_unbounded_above r1 m1 0 Hm1 Hm1nz.
        have [b' [Hb'_in Hb'_le]] := cong_unbounded_above r2 m2 a Hm2 Hm2nz.
        exists a, b'. split; [|split].
        -- exact: Ha_in.
        -- exact: Hb'_in.
        -- by apply/Z.leb_le.
      * have [a [Ha_in _]] := cong_unbounded_above r1 m1 0 Hm1 Hm1nz.
        have [b' [Hb'_in Hb'_le]] := cong_unbounded_below r2 m2 (a - 1) Hm2 Hm2nz.
        exists a, b'. split; [|split].
        -- exact: Ha_in.
        -- exact: Hb'_in.
        -- by apply/Z.leb_gt; lia.
    + by move=> b _; case: b.
Qed.

Lemma cong_le_sound :
  binary_overapproximation cong_ad cong_ad QuadrivalentTheory.qv cong_le
    (collecting_binary_forward Z.leb).
Proof.
  move=> [[r1 m1] Hm1] [[r2 m2] Hm2].
  exact: (proj2 (cong_le_exact r1 m1 r2 m2 Hm1 Hm2)).
Qed.

Lemma cong_le_best r1 m1 r2 m2 (Hm1 : 0 <= m1) (Hm2 : 0 <= m2) :
  BestAbstraction (A:=QuadrivalentTheory.qv)
    (cong_le (mk_cong r1 m1 Hm1) (mk_cong r2 m2 Hm2))
    (collecting_binary_forward Z.leb (γ[cong_ad] (mk_cong r1 m1 Hm1))
                                     (γ[cong_ad] (mk_cong r2 m2 Hm2))).
Proof.
  apply: is_alpha_is_best_abstraction.
  apply: exact_is_is_alpha. exact: cong_le_exact.
Qed.

(** * Exact for γ, but not α-complete.

    [cong_le_exact] is about the operands' *own* concretizations. On an
    arbitrary abstracted set it fails, and it has to: a congruence class is
    unbounded in both directions, so [cong_le] answers [QTop] as soon as one
    modulus is non-zero — while the set it abstracts may well be finite and
    ordered. [{0,10}] against [{20}] is the smallest instance.

    This is what makes the congruence half of the product comparison
    ([Transfer_function/ZIntervalCongruence/CompareTheory.v]) a *sound*
    partner rather than a second decision: the interval half is α-complete
    and the meet keeps it. *)
Section LeNotAlphaComplete.

Definition le_S2 : ℘ Z := {[ x | x = 0 \/ x = 10 ]}.
Definition le_S1 : ℘ Z := {[ x | x = 20 ]}.

Let c2 : zcongruence := mk_cong 0 10 ltac:(lia).
Let c1 : zcongruence := ZCongruence.singleton 20.

(** [{0,10}] and its class [10ℤ] have the same congruence abstractions: a
    class containing [0] and [10] has a modulus dividing [10]. *)
Lemma le_S2_is_alpha : IsAlpha (A:=cong_ad) c2 le_S2.
Proof.
  apply/(is_alpha_same_abstraction (A:=cong_ad) c2 (γ[cong_ad] c2) le_S2).
  - move=> z /propset_elem_of_iff [->|->]; rewrite /c2; [by exists 0 | by exists 1].
  - move=> b Hb z Hz.
    have H0 : (0:Z) ∈ γ[cong_ad] b by apply: Hb; apply/propset_elem_of_iff; left.
    have H10 : (10:Z) ∈ γ[cong_ad] b by apply: Hb; apply/propset_elem_of_iff; right.
    move: Hz. rewrite /c2 => -[k Hk]. clear Hb.
    move: b H0 H10 => [[rb mb] Hmb] [i Hi] [j Hj].
    have Hg : (mb | z - rb).
    { have H10' : 10 = (j - i) * mb by nia.
      exists (i + k * (j - i)).
      have -> : (i + k * (j - i)) * mb = i * mb + k * ((j - i) * mb) by ring.
      rewrite -H10'. lia. }
    exact: Hg.
  - apply/is_alpha_iff_best_abstraction.
    exact: (proj2 (exact_order_is_all_maximally_reduced cong_ad) cong_exact_order c2).
Qed.

Lemma cong_le_no_alpha_complete :
  ~ (forall (a2 a1 : zcongruence) (S2 S1 : ℘ Z),
       binary_alpha_complete cong_ad cong_ad QuadrivalentTheory.qv cong_le
         (collecting_binary_forward Z.leb) a2 a1 S2 S1).
Proof.
  move=> Hac.
  have Ha1 : IsAlpha (A:=cong_ad) c1 le_S1.
  { apply: exact_is_is_alpha. rewrite /ExactlyRepresents /le_S1 /c1.
    apply/propset_equiv_iff => z. rewrite gamma_singleton.
    by rewrite propset_elem_of_iff. }
  have Halpha := Hac c2 c1 le_S2 le_S1 le_S2_is_alpha Ha1.
  have Hsub : collecting_binary_forward Z.leb le_S2 le_S1
                ⊆ γ[QuadrivalentTheory.qv] QTrue.
  { move=> b [d2 [d1 [/propset_elem_of_iff Hd2 [/propset_elem_of_iff Hd1 <-]]]].
    apply/QuadrivalentTheory.in_QTrue_iff. apply/Z.leb_le. lia. }
  have Hle := proj1 (Halpha QTrue) Hsub.
  by move: Hle; rewrite /c2 /c1; vm_compute.
Qed.

End LeNotAlphaComplete.
