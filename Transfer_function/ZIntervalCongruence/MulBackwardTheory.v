(* MulBackwardTheory.v - Backward [Z.mul] on the interval × congruence
   product: by a constant ([impl_backward_zic_times]), and in general
   ([impl_backward_zic_mul]).

   STATUS:
   - [times k]: exact ([impl_backward_zic_times_exact]);
   - [mul]: sound ([impl_backward_zic_mul_overapproximation]), and exact as
     soon as an operand is a point, where it is [times]
     ([impl_backward_zic_mul_exact_at_point]). Otherwise it is the interval
     step, which does not read the classes. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination autoreflect
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.BackwardMulOps
  Transfer_function.ZInterval.MulBackwardTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.DivTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.AddBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require BackwardTheory.

Import ZIntervalCongruenceBackwardOps.Private.

Open Scope Z_scope.

(** * [times k]: exact. *)

Lemma solve_zic_times_gamma (k : Z) (a0 : rawzic) :
  γ[rawzic] (solve_zic_times k a0) ⊆⊇ {[ z | z * k ∈ γ[rawzic] a0 ]}.
Proof.
  have Hbot c : ~ c ∈ γ[rawzic] ZIntervalCongruence.bottom
    := proj1 (proj1 (propset_equiv_iff _ _) bottom_gamma_empty c).
  apply/propset_equiv_iff => z. unfold_set.
  rewrite /solve_zic_times (rawzic_gammaE a0).
  case: (Z.eq_dec k 0) => [-> | Hk].
  - rewrite Z.mul_0_r.
    case: (itv_gammaP (fst a0) 0) => Hi; case: (cong_gammaP (snd a0) 0) => Hc; cbn [andb];
      try by split=> [/Hbot | []].
    split=> // _. apply/rawzic_gammaE. split; [by [] | exact: cong_gamma_top].
  - move: (cong_times_preimage_gammaE (snd a0) k Hk z).
    rewrite /ZCongruenceOps.cong_times_preimage.
    case: (ZCongruenceOps.Private.cong_times_preimage _ _ _) => [|c] Hc.
    + split=> [/Hbot // | [_ /Hc //]].
    + rewrite rawzic_gammaE /= (mul_block_iff (fst a0) k Hk z).
      by split=> -[Hi Hc']; split=> //; apply/Hc.
Qed.

(** [c · k = c0]: the backward set of the operand, against the point [k]. *)
Notation times_backward k S S0 :=
  (collecting_binary_backward_left Z.mul S {[ z | z = k ]} S0).

Lemma times_answer_exact (k : Z) (a a0 : nbzic) (S : ℘ Z) :
  S ⊆⊇ times_backward k (γ[nbzic] a) (γ[nbzic] a0) ->
  BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic))
    (impl_backward_zic_times k a a0) a S.
Proof.
  move=> HS. apply: zic_operand_result_exact.
  rewrite /ExactlyRepresents /refine_zic meet_gamma solve_zic_times_gamma HS.
  rewrite collecting_binary_backward_left_split collecting_binary_solve_left_point.
  rewrite !nb_gamma_car. reflexivity.
Qed.

Theorem impl_backward_zic_times_exact (k : Z) :
  BackwardTheory.unary_exact (A1:=nbzic) (A0:=nbzic)
    (fun S S0 => times_backward k S S0) (impl_backward_zic_times k).
Proof. move=> a a0. exact: (times_answer_exact k a a0 _ (reflexivity _)). Qed.

(** * [mul].

    Against a point operand, [times] answers for the other operand, exactly;
    the point's [None] is exact once that answer supplies a witness
    ([pair_exact_point_right]). *)

Lemma nbzic_singleton_gamma (a : nbzic) (k : Z) :
  ZInterval.is_singleton (fst (nb_car a)) = Some k -> γ[nbzic] a ⊆⊇ {[ z | z = k ]}.
Proof. move=> Hs. apply/propset_equiv_iff => z. rewrite nb_gamma_car. exact: nbzic_is_point. Qed.

Section PointOperand.
  Variables (a2 a1 a0 : nbzic).
  Let S2 := collecting_binary_backward_left Z.mul (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  Let S1 := collecting_binary_backward_right Z.mul (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  Let Hempty : S2 ⊆⊇ ∅ <-> S1 ⊆⊇ ∅ := collecting_binary_backward_empty_iff _ _ _ _.
  Let W := collecting_binary_backward_inhabited_iff Z.mul (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).

  Lemma mul_point_right_exact (k : Z) :
    ZInterval.is_singleton (fst (nb_car a1)) = Some k ->
    BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
      (Backward.pair (impl_backward_zic_times k a2 a0) (WithBottom.NotBot None)) a2 a1 S2 S1.
  Proof using.
    move=> /nbzic_singleton_gamma Hk.
    apply: (pair_exact_point_right _ _ _ _ _ _ Hempty (proj1 W)).
    - apply: times_answer_exact. rewrite /S2 Hk. reflexivity.
    - move=> Hne. split=> //. apply: (exactly_represents_point _ k) => //; first by rewrite Hk.
      exact: collecting_binary_backward_right_sub.
  Qed.

  (** The mirror image, through the commutativity of [Z.mul]. *)
  Lemma mul_point_left_exact (k : Z) :
    ZInterval.is_singleton (fst (nb_car a2)) = Some k ->
    BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
      (Backward.pair (WithBottom.NotBot None) (impl_backward_zic_times k a1 a0)) a2 a1 S2 S1.
  Proof using.
    move=> /nbzic_singleton_gamma Hk.
    apply: (pair_exact_point_left _ _ _ _ _ _ Hempty (proj2 W)).
    - move=> Hne. split=> //. apply: (exactly_represents_point _ k) => //; first by rewrite Hk.
      exact: collecting_binary_backward_left_sub.
    - apply: times_answer_exact.
      rewrite /S1 -(collecting_binary_backward_left_comm Z.mul Z.mul_comm) Hk. reflexivity.
  Qed.
End PointOperand.

(** On [nbzic] a point is a point interval. *)
Lemma nbzic_point_singleton (a : nbzic) :
  nbzic_point a -> exists k, ZInterval.is_singleton (fst (nb_car a)) = Some k.
Proof.
  rewrite /nbzic_point nb_gamma_car => -[k Hk]. exists k.
  have [Hi _] := nbzic_point_parts a k Hk.
  have [w Hw] := nb_nonempty a.
  have Hkk : k ∈ γ[itv] (fst (nb_car a)).
  { have Ew : w = k := Hk w Hw. rewrite -Ew. exact: gamma_fst_itv. }
  move: Hi Hkk. case: (fst (nb_car a)) => l h Hi Hkk.
  apply/ZIntervalTheory.is_singleton_spec => z. split; first exact: Hi. by move=> ->.
Qed.

Theorem impl_backward_zic_mul_exact_at_point (a2 a1 a0 : nbzic) :
  nbzic_point a2 \/ nbzic_point a1 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (impl_backward_zic_mul a2 a1 a0) a2 a1
    (collecting_binary_backward_left Z.mul (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_binary_backward_right Z.mul (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  move=> Hp. rewrite /impl_backward_zic_mul.
  case E1: (ZInterval.is_singleton (fst (`a1))) => [k|]; first exact: mul_point_right_exact.
  have [k E2] : exists k, ZInterval.is_singleton (fst (nb_car a2)) = Some k.
  { case: Hp => /nbzic_point_singleton // -[k Ek]. by move: E1; rewrite /nb_car Ek. }
  move: (E2). rewrite /nb_car => ->. exact: mul_point_left_exact E2.
Qed.

Theorem impl_backward_zic_mul_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.mul) (collecting_binary_backward_right Z.mul)
    impl_backward_zic_mul.
Proof.
  move=> a2 a1 a0. rewrite /impl_backward_zic_mul.
  case E1: (ZInterval.is_singleton (fst (`a1))) => [k|].
  { apply: BackwardTheory.binary_spec_at_exact_overapproximation. exact: mul_point_right_exact. }
  case E2: (ZInterval.is_singleton (fst (`a2))) => [k|].
  { apply: BackwardTheory.binary_spec_at_exact_overapproximation. exact: mul_point_left_exact. }
  exact: (impl_backward_zic_of_itv_total_overapproximation Z.mul _
            impl_backward_interval_mul_overapproximation a2 a1 a0).
Qed.

(** At least as precise as the interval step lifted: against a point operand
    the answer is exact. *)
Theorem impl_backward_zic_mul_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_mul a2 a1 a0)
    (impl_backward_zic_of_itv BackwardMulOps.impl_backward_interval_mul a2 a1 a0).
Proof.
  have Hl := impl_backward_zic_of_itv_total_overapproximation Z.mul _
               impl_backward_interval_mul_overapproximation a2 a1 a0.
  rewrite /impl_backward_zic_mul.
  case E1: (ZInterval.is_singleton (fst (`a1))) => [k|].
  { exact: exact_le_overapproximation (mul_point_right_exact a2 a1 a0 k E1) Hl. }
  case E2: (ZInterval.is_singleton (fst (`a2))) => [k|].
  { exact: exact_le_overapproximation (mul_point_left_exact a2 a1 a0 k E2) Hl. }
  exact: BackwardTheory.binary_result_le_refl.
Qed.
