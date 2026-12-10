(* QuotBackwardTheory.v - Backward [Z.quot] on the interval × congruence
   product ([impl_backward_zic_quot]).

   STATUS:
   - sound ([impl_backward_zic_quot_overapproximation]);
   - at least as precise as the interval step lifted
     ([impl_backward_zic_quot_le_lift]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination ZTheory
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.DivTheory
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.QuotBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.QuotTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.MulBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require BackwardTheory.

Import ZIntervalCongruenceBackwardOps.Private.

Open Scope Z_scope.

Notation L := collecting_quot_backward_left.
Notation R := collecting_quot_backward_right.

Lemma quot_class_by_sound (i2 : interval) (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k) :
  {[ x | x ∈ γ[itv] i2 /\ x ∈ γ[cong] c2 /\ Z.quot x k ∈ γ[cong] c0 ]}
    ⊆ γ[WithBottom.ad cong] (quot_class_by i2 c2 c0 k Hk).
Proof.
  move=> x [Hi [Hx Hq]].
  have Hp H0 := cong_quot_preimage_nonneg_sound c2 c0 k Hk x (conj Hx (conj H0 Hq)).
  have Hn H0 := cong_quot_preimage_nonpos_sound c2 c0 k Hk x (conj Hx (conj H0 Hq)).
  rewrite /quot_class_by.
  case Ep: (ZIntervalCongruenceOps.itv_positive_or_zerob i2);
    first exact: Hp (itv_positive_or_zerob_mem _ _ Ep Hi).
  case En: (ZIntervalCongruenceOps.itv_negative_or_zerob i2);
    first exact: Hn (itv_negative_or_zerob_mem _ _ En Hi).
  case: (Z.le_ge_cases 0 x) => [/Hp|/Hn]; [exact: (WithBottom.join_sub_l cong) | exact: (WithBottom.join_sub_r cong)].
Qed.

Section LeftClass.
  Variables (a2 a1 a0 : nbzic).
  Let S2 := L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).

  (** Against the singleton divisor [k], the operand's backward set, with
      [x ÷ k' = f (x ÷ k)] and [f] mapping the result's class into [c0]. *)
  Lemma quot_left_class (k k' : Z) (f : Z -> Z) (c0 : zcongruence) (Hk : 0 < k') :
    γ[nbzic] a1 ⊆⊇ {[ z | z = k ]} ->
    (forall x, Z.quot x k' = f (Z.quot x k)) ->
    (forall y, y ∈ γ[cong] (snd (nb_car a0)) -> f y ∈ γ[cong] c0) ->
    S2 ⊆ γ[WithBottom.ad cong] (quot_class_by (fst (nb_car a2)) (snd (nb_car a2)) c0 k' Hk).
  Proof using.
    move=> H1 Hs Hc0 x [y [q [Hx [Hy [Hq [_ E]]]]]].
    have Ey : y = k := proj1 H1 y Hy. subst y.
    move: Hx Hq. rewrite !nb_gamma_car => /rawzic_gammaE [Hi Hx] /rawzic_gammaE [_ Hq].
    apply: quot_class_by_sound. do 2 (split=> //).
    rewrite Hs E. exact: Hc0.
  Qed.
End LeftClass.

Lemma quot_class_step_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    quot_class_step.
Proof.
  move=> a2 a1 a0. rewrite /quot_class_step.
  have Hsub2 := collecting_binary_backward_left_partial_sub is_nonzero Z.quot (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  have Hsub1 := collecting_binary_backward_right_partial_sub is_nonzero Z.quot (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  case E1: (ZInterval.is_singleton _) => [k|//].
  have H1 := nbzic_singleton_gamma a1 k E1.
  have Hans := left_class_answer_overapproximation
                 (collecting_binary_backward_partial_empty_iff is_nonzero Z.quot)
                 (collecting_binary_backward_left_partial_sub is_nonzero Z.quot)
                 (collecting_binary_backward_right_partial_sub is_nonzero Z.quot) a2 a1 a0.
  case: (Z_lt_dec 0 k) => [Hk|Hk].
  - apply: Hans.
    exact: (quot_left_class a2 a1 a0 k k id _ Hk H1).
  - case: (Z_lt_dec k 0) => [Hn|Hn].
    + apply: Hans.
      apply: (quot_left_class a2 a1 a0 k (- k) Z.opp _ _ H1) => [x|y].
      * apply: Z.quot_opp_r. lia.
      * by rewrite cong_opp_gammaE Z.opp_involutive.
    + (* The divisor is [{0}]: no pair. *)
      have H2 : L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) ⊆⊇ ∅.
      { split=> // x [y [q [_ [Hy [_ [Hnz _]]]]]].
        have Ey : y = k := proj1 H1 y Hy. apply: Hnz. lia. }
      split=> //. exact/(collecting_binary_backward_partial_empty_iff is_nonzero Z.quot).
Qed.

Lemma impl_backward_zic_quot_itv_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    (impl_backward_zic_of_itv ZIntervalBackwardOps.impl_backward_interval_quot).
Proof.
  apply: impl_backward_zic_of_itv_nonzero_overapproximation.
  exact: BackwardTheory.binary_most_precise_overapproximation
           impl_backward_interval_quot_most_precise.
Qed.

Theorem impl_backward_zic_quot_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    impl_backward_zic_quot.
Proof.
  exact: (BackwardTheory.seq_overapproximation _ _
            (collecting_binary_backward_partial_shrink is_nonzero Z.quot)
            _ _ impl_backward_zic_quot_itv_overapproximation quot_class_step_overapproximation).
Qed.

Theorem impl_backward_zic_quot_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_quot a2 a1 a0)
    (impl_backward_zic_of_itv ZIntervalBackwardOps.impl_backward_interval_quot a2 a1 a0).
Proof.
  exact: (BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R _ _ a2 a1 a0
            quot_class_step_overapproximation).
Qed.
