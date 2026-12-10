(* BitopBackwardTheory.v - Backward bitwise operations on the interval ×
   congruence product: the class step from known bits ([kb_classes]), and
   its instances.

   STATUS:
   - [kb_classes] sound for a commutative operation whose left solve on known
     bits is ([kb_classes_sound]);
   - the instances [impl_backward_zic_lor] and [impl_backward_zic_lxor]
     ([impl_backward_zic_{lor,lxor}_{overapproximation,le_lift}]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  KnownBits KnownBitsTheory ZCongruenceKnownBits ZCongruenceKnownBitsTheory
  Transfer_function.KnownBits.KnownBitsOps
  Transfer_function.KnownBits.BackwardBitwiseTheory
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.BitOpBackwardTheory
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps
  Transfer_function.ZIntervalCongruence.BitopSplitOps
  Transfer_function.ZIntervalCongruence.BitopSplitTheory
  Transfer_function.ZIntervalCongruence.BitopCongTheory.
Require BackwardTheory.

Require Import Transfer_function.ZInterval.BitOpBackwardPackTheory.

Import ZIntervalCongruenceBackwardOps.Private.

Open Scope Z_scope.

(** * The class step. *)

(** Each operand's known bits: its class's, met with its interval's
    ([zic_kb]). *)
Lemma nbzic_kb_sound (a : nbzic) : γ[nbzic] a ⊆ γ[knownbits] (BitopSplitOps.zic_kb (nb_car a)).
Proof. move=> z. rewrite nb_gamma_car. exact: zic_kb_sound. Qed.

Lemma nbzic_kb_non_bottom (a : nbzic) : kb_non_bottom (BitopSplitOps.zic_kb (nb_car a)).
Proof.
  apply/kb_non_bottom_non_empty. have [z Hz] := nb_nonempty a.
  exists z. apply: nbzic_kb_sound. by rewrite nb_gamma_car.
Qed.

Lemma kb_classes_sound (op : Z -> Z -> Z)
  (bl : must0_must1 -> must0_must1 -> must0_must1 -> must0_must1) :
  (forall x y, op x y = op y x) ->
  (forall k2 k1 k0, kb_non_bottom k2 -> kb_non_bottom k1 -> kb_non_bottom k0 ->
     collecting_binary_backward_left op (γ[knownbits] k2) (γ[knownbits] k1) (γ[knownbits] k0)
       ⊆ γ[knownbits] (bl k2 k1 k0)) ->
  forall a2 a1 a0 : nbzic,
  let S2 := collecting_binary_backward_left op (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
  let S1 := collecting_binary_backward_right op (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
  match kb_classes bl a2 a1 a0 with
  | WithBottom.Bot => S2 ⊆⊇ ∅
  | WithBottom.NotBot (c2, c1) => S2 ⊆ γ[cong] c2 /\ S1 ⊆ γ[cong] c1
  end.
Proof.
  move=> Hcomm Hbl a2 a1 a0 S2 S1.
  set K2 := BitopSplitOps.zic_kb (nb_car a2).
  set K1 := BitopSplitOps.zic_kb (nb_car a1).
  set K0 := BitopSplitOps.zic_kb (nb_car a0).
  have N2 := nbzic_kb_non_bottom a2.
  have N1 := nbzic_kb_non_bottom a1.
  have N0 := nbzic_kb_non_bottom a0.
  have HL : S2 ⊆ γ[knownbits] (bl K2 K1 K0).
  { etransitivity; last exact: Hbl.
    apply: collecting_binary_backward_left_mono; exact: nbzic_kb_sound. }
  (* The right operand's set is a left one, swapped. *)
  have HR : S1 ⊆ γ[knownbits] (bl K1 K2 K0).
  { rewrite /S1 -(collecting_binary_backward_left_comm op Hcomm).
    etransitivity; last exact: Hbl.
    apply: collecting_binary_backward_left_mono; exact: nbzic_kb_sound. }
  rewrite /kb_classes -/K2 -/K1 -/K0.
  case: kb_non_bottomP => Hnb; last first.
  { split=> // z /HL Hz. apply: Hnb. apply/kb_non_bottom_non_empty. by exists z. }
  split=> z Hz; [exact: cong_of_kb_sound _ z (HL z Hz) | exact: cong_of_kb_sound _ z (HR z Hz)].
Qed.

(** * [Z.lor] / [Z.lxor]. *)

Lemma lor_forward_sound (a2 a1 : nbzic) (x y : Z) :
  x ∈ γ[nbzic] a2 -> y ∈ γ[nbzic] a1 -> Z.lor x y ∈ γ[rawzic] (lor_forward a2 a1).
Proof.
  rewrite !nb_gamma_car => Hx Hy.
  apply: (zic_lor_split_raw_sound _ _ (proj2_sig a2) (proj2_sig a1)). by exists x, y.
Qed.

Lemma lxor_forward_sound (a2 a1 : nbzic) (x y : Z) :
  x ∈ γ[nbzic] a2 -> y ∈ γ[nbzic] a1 -> Z.lxor x y ∈ γ[rawzic] (lxor_forward a2 a1).
Proof.
  rewrite !nb_gamma_car => Hx Hy.
  apply: (zic_lxor_split_raw_sound _ _ (proj2_sig a2) (proj2_sig a1)). by exists x, y.
Qed.

Notation lor_classes_sound :=
  (kb_classes_sound Z.lor kb_backward_lor_left Z.lor_comm
     (fun k2 k1 k0 N2 N1 N0 => proj2 (kb_backward_lor_left_exact k2 k1 k0 N2 N1 N0))).

Notation lxor_classes_sound :=
  (kb_classes_sound Z.lxor kb_backward_lxor_left Z.lxor_comm
     (fun k2 k1 k0 N2 N1 N0 => proj2 (kb_backward_lxor_left_exact k2 k1 k0 N2 N1 N0))).

Theorem impl_backward_zic_lor_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.lor) (collecting_binary_backward_right Z.lor)
    impl_backward_zic_lor.
Proof.
  exact: (product_iterate_overapproximation lor_forward_sound
            impl_backward_interval_ior_most_precise lor_classes_sound).
Qed.

Theorem impl_backward_zic_lor_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_lor a2 a1 a0)
    (impl_backward_zic_of_itv ZIntervalBackwardOps.impl_backward_interval_ior a2 a1 a0).
Proof.
  exact: (product_iterate_le_lift lor_forward_sound
            impl_backward_interval_ior_most_precise lor_classes_sound).
Qed.

Theorem impl_backward_zic_lxor_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.lxor) (collecting_binary_backward_right Z.lxor)
    impl_backward_zic_lxor.
Proof.
  exact: (product_iterate_overapproximation lxor_forward_sound
            impl_backward_interval_ixor_most_precise lxor_classes_sound).
Qed.

Theorem impl_backward_zic_lxor_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_lxor a2 a1 a0)
    (impl_backward_zic_of_itv ZIntervalBackwardOps.impl_backward_interval_ixor a2 a1 a0).
Proof.
  exact: (product_iterate_le_lift lxor_forward_sound
            impl_backward_interval_ixor_most_precise lxor_classes_sound).
Qed.
