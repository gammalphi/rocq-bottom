(* ShiftBackwardTheory.v - Backward [Z.shiftr] on the interval × congruence
   product ([impl_backward_zic_shiftr]).

   STATUS:
   - sound ([impl_backward_zic_shiftr_overapproximation]);
   - at least as precise as the interval step lifted
     ([impl_backward_zic_shiftr_le_lift]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination Primitives
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.DivTheory
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZInterval.BackwardShiftOps
  Transfer_function.ZInterval.ShiftBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.BackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.MulBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require BackwardTheory.

Open Scope Z_scope.

Notation L := (collecting_binary_backward_left Z.shiftr).
Notation R := (collecting_binary_backward_right Z.shiftr).

(** Against the singleton count [n >= 0], the operand's backward set is in
    [cong_div_preimage_in]'s set at [2^n]. *)
Lemma shiftr_left_div_preimage (a2 a1 a0 : nbzic) (n : Z) (Hn : 0 <= n <= shiftl_alloc_limit) :
  γ[nbzic] a1 ⊆⊇ {[ z | z = n ]} ->
  L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) ⊆
    div_preimage (snd (nb_car a2)) (snd (nb_car a0)) (shiftl_positive_or_zero 1 n Hn).
Proof.
  move=> H1 x [y [c0 [Hx [Hy [Hc0 E]]]]].
  have Ey : y = n := proj1 H1 y Hy. subst y.
  move: Hx Hc0. rewrite !nb_gamma_car => /rawzic_gammaE [_ Hx] /rawzic_gammaE [_ Hc0].
  split=> //. rewrite /shiftl_positive_or_zero Z.shiftl_1_l -Z.shiftr_div_pow2 ?E //. lia.
Qed.

Lemma shiftr_class_step_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    shiftr_class_step.
Proof.
  move=> a2 a1 a0. rewrite /shiftr_class_step.
  have Hsub2 := collecting_binary_backward_left_sub Z.shiftr (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  have Hsub1 := collecting_binary_backward_right_sub Z.shiftr (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  have Hnone : BackwardTheory.binary_spec_at Overapproximates Overapproximates
                 (WithBottom.NotBot (None, None)) a2 a1
                 (L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
                 (R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)) by [].
  case E1: (ZInterval.is_singleton _) => [n|//].
  case: (Sumbool.sumbool_of_bool _) => [Hn|//].
  have HD := shiftr_left_div_preimage a2 a1 a0 n (count_in_range n Hn) (nbzic_singleton_gamma a1 n E1).
  move: (fun x Hx => cong_div_preimage_in_sound (snd (nb_car a2)) (snd (nb_car a0)) _
                       (pow2_count_pos n (count_in_range n Hn)) x (HD x Hx)).
  case: (cong_div_preimage_in _ _ _ _) => [|c] Hc.
  - have H2 : L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) ⊆⊇ ∅ by split=> // x /Hc.
    split=> //. exact/(collecting_binary_backward_empty_iff Z.shiftr).
  - apply: (BackwardTheory.pair_spec_at (A2:=nbzic) (A1:=nbzic)); first exact: collecting_binary_backward_empty_iff.
    + apply: zic_operand_result_over. apply: operand_meet_parts => //.
      move=> z /Hsub2. rewrite nb_gamma_car. exact: gamma_fst_itv.
    + by split=> //.
Qed.

Lemma impl_backward_zic_shiftr_itv_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    (impl_backward_zic_of_itv impl_backward_interval_shiftr_capped).
Proof.
  exact: impl_backward_zic_of_itv_total_overapproximation impl_backward_interval_shiftr_capped_over.
Qed.

Theorem impl_backward_zic_shiftr_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    impl_backward_zic_shiftr.
Proof.
  exact: (BackwardTheory.seq_overapproximation _ _ (collecting_binary_backward_shrink Z.shiftr)
            _ _ impl_backward_zic_shiftr_itv_overapproximation shiftr_class_step_overapproximation).
Qed.

Theorem impl_backward_zic_shiftr_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_shiftr a2 a1 a0)
    (impl_backward_zic_of_itv impl_backward_interval_shiftr_capped a2 a1 a0).
Proof.
  exact: (BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R _ _ a2 a1 a0
            shiftr_class_step_overapproximation).
Qed.
