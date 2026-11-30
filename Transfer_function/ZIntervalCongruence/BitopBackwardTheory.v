(* BitopBackwardTheory.v - Backward bitwise operations on the interval ×
   congruence product: the class step from known bits ([kb_classes]) and the
   round ([bitop_round]), for any operation.

   STATUS:
   - [kb_classes] sound for a commutative operation whose left solve on known
     bits is ([kb_classes_sound]);
   - the iterated round sound ([bitop_iterate_overapproximation]) and at least
     as precise as the interval step lifted ([bitop_iterate_le_lift]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  KnownBits KnownBitsTheory ZCongruenceKnownBits ZCongruenceKnownBitsTheory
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
