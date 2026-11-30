(* BitopBackwardTheory.v - Backward bitwise operations on the interval ×
   congruence product: the class step from known bits ([kb_classes]) and the
   round ([bitop_round]), for any operation.

   STATUS:
   - [kb_classes] sound for a commutative operation whose left solve on known
     bits is ([kb_classes_sound]);
   - the iterated round sound ([bitop_iterate_overapproximation]) and at least
     as precise as the interval step lifted ([bitop_iterate_le_lift]);
   - its instances [impl_backward_zic_lor] and [impl_backward_zic_lxor]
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
  Transfer_function.ZIntervalCongruence.BackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps
  Transfer_function.ZIntervalCongruence.BitopSplitOps
  Transfer_function.ZIntervalCongruence.BitopSplitTheory
  Transfer_function.ZIntervalCongruence.BitopCongTheory.
Require BackwardTheory.

Open Scope Z_scope.

(** * The class step. *)

(** Each operand's known bits: its class's, met with its interval's
    ([zic_kb]). *)
Lemma nbzic_kb_sound (a : nbzic) : γ[nbzic] a ⊆ γ[knownbits] (zic_kb (nb_car a)).
Proof. move=> z. rewrite nb_gamma_car. exact: zic_kb_sound. Qed.

Lemma nbzic_kb_non_bottom (a : nbzic) : kb_non_bottom (zic_kb (nb_car a)).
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
  set K2 := zic_kb (nb_car a2).
  set K1 := zic_kb (nb_car a1).
  set K0 := zic_kb (nb_car a0).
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

(** * The round. *)

Section Round.
  Variable op : Z -> Z -> Z.
  Variable fwd : non_empty -> non_empty -> ZIntervalCongruence.t.
  Variable itv : nb_interval -> nb_interval -> nb_interval -> itv_binary_result.
  Variable cls : non_empty -> non_empty -> non_empty -> WithBottom.with_bottom (zcongruence * zcongruence).
  Notation L := (collecting_binary_backward_left op).
  Notation R := (collecting_binary_backward_right op).
  Hypothesis Hfwd : forall (a2 a1 : nbzic) x y,
    x ∈ γ[nbzic] a2 -> y ∈ γ[nbzic] a1 -> op x y ∈ γ[rawzic] (fwd a2 a1).
  Hypothesis Hitv : backward_itv_most_precise L R itv.
  Hypothesis Hcls : forall a2 a1 a0 : nbzic,
    let S2 := L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
    let S1 := R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
    match cls a2 a1 a0 with
    | WithBottom.Bot => S2 ⊆⊇ ∅
    | WithBottom.NotBot (c2, c1) => S2 ⊆ γ[cong] c2 /\ S1 ⊆ γ[cong] c1
    end.

  Lemma bitop_itv_overapproximation :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (impl_backward_zic_of_itv itv).
  Proof using Hitv.
    apply: impl_backward_zic_of_itv_total_overapproximation.
    exact: BackwardTheory.binary_most_precise_overapproximation Hitv.
  Qed.

  Lemma bitop_cls_overapproximation :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (impl_backward_zic_of_cong cls).
  Proof using Hcls.
    exact: (impl_backward_zic_of_cong_overapproximation _ _ _
              (collecting_binary_backward_empty_iff op)
              (collecting_binary_backward_left_sub op)
              (collecting_binary_backward_right_sub op) Hcls).
  Qed.

  Lemma bitop_round_overapproximation :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (bitop_round fwd itv cls).
  Proof using Hcls Hfwd Hitv.
    apply: BackwardTheory.narrow_result_overapproximation;
      first exact: (narrow_zic_spec op fwd Hfwd).
    exact: (BackwardTheory.seq_overapproximation _ _ (collecting_binary_backward_shrink op)
              _ _ bitop_itv_overapproximation bitop_cls_overapproximation).
  Qed.

  Theorem bitop_iterate_overapproximation (k : nat) :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (Backward.iterate k (bitop_round fwd itv cls)).
  Proof using Hcls Hfwd Hitv.
    exact: (BackwardTheory.iterate_overapproximation _ _ (collecting_binary_backward_shrink op)
              _ _ bitop_round_overapproximation).
  Qed.

  (** The first round's interval step is the lift's, against a result operand
      the narrowing can only shrink ([impl_backward_zic_of_itv_result_mono]). *)
  Theorem bitop_iterate_le_lift (k : nat) (a2 a1 a0 : nbzic) :
    BackwardTheory.binary_result_le a2 a1 (Backward.iterate k (bitop_round fwd itv cls) a2 a1 a0)
      (impl_backward_zic_of_itv itv a2 a1 a0).
  Proof using Hcls Hfwd Hitv.
    apply: BackwardTheory.binary_result_le_trans.
    - exact: (BackwardTheory.iterate_le _ _ (collecting_binary_backward_shrink op)
                _ _ _ _ _ bitop_round_overapproximation).
    - rewrite /bitop_round /Backward.narrow_result.
      case E: (narrow_zic fwd a2 a1 a0) => [a0'|] //.
      have H1 := BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
                   (impl_backward_zic_of_itv itv) _ a2 a1 a0' bitop_cls_overapproximation.
      have H2 := impl_backward_zic_of_itv_result_mono _ L R
                   (collecting_binary_backward_left_mono op)
                   (collecting_binary_backward_right_mono op)
                   Hitv a2 a1 a0 a0' (narrow_zic_sub _ _ _ _ _ E).
      exact: BackwardTheory.binary_result_le_trans H1 H2.
  Qed.
End Round.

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
  exact: (bitop_iterate_overapproximation _ _ _ _ lor_forward_sound
            impl_backward_interval_ior_most_precise lor_classes_sound).
Qed.

Theorem impl_backward_zic_lor_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_lor a2 a1 a0)
    (impl_backward_zic_of_itv impl_backward_interval_ior a2 a1 a0).
Proof.
  exact: (bitop_iterate_le_lift _ _ _ _ lor_forward_sound
            impl_backward_interval_ior_most_precise lor_classes_sound).
Qed.

Theorem impl_backward_zic_lxor_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.lxor) (collecting_binary_backward_right Z.lxor)
    impl_backward_zic_lxor.
Proof.
  exact: (bitop_iterate_overapproximation _ _ _ _ lxor_forward_sound
            impl_backward_interval_ixor_most_precise lxor_classes_sound).
Qed.

Theorem impl_backward_zic_lxor_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_lxor a2 a1 a0)
    (impl_backward_zic_of_itv impl_backward_interval_ixor a2 a1 a0).
Proof.
  exact: (bitop_iterate_le_lift _ _ _ _ lxor_forward_sound
            impl_backward_interval_ixor_most_precise lxor_classes_sound).
Qed.
