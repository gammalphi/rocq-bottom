(* ShiftBackwardTheory.v - Backward [Z.shiftl] and [Z.shiftr] on the
   interval × congruence product ([impl_backward_zic_shiftl],
   [impl_backward_zic_shiftr]).

   STATUS:
   - sound ([impl_backward_zic_{shiftl,shiftr}_overapproximation]);
   - at least as precise as the interval step lifted
     ([impl_backward_zic_{shiftl,shiftr}_le_lift]);
   - [shiftl] exact against a singleton count in range
     ([impl_backward_zic_shiftl_exact_at_count]);
   - against a count set, the class best in congruence for up to
     [shift_count_fuel + 1] counts ([cong_times_progression_preimage_best],
     [cong_div_progression_preimage_best]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination Primitives
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.DivTheory
  Transfer_function.ZCongruence.TimesProgressionTheory
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZInterval.BackwardShiftOps
  Transfer_function.ZInterval.ShiftBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.MulBackwardTheory
  Transfer_function.ZIntervalCongruence.ShiftTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require BackwardTheory.

Open Scope Z_scope.

(** * [Z.shiftl]. *)

Notation Ll := (collecting_binary_backward_left Z.shiftl).
Notation Rl := (collecting_binary_backward_right Z.shiftl).

Notation cmod a := (snd (` (snd (@proj1_sig ZIntervalCongruence.t _ a)))).

(** The counts are [l1 + m1·t] with [0 <= t] and [m1·t <= h1 − l1]: [l1] is
    a member, the reducedness spent ([count_min_witness_cong]). A singleton
    count set ([m1 = 0]) is [t = 0]. *)
Lemma count_set_decomp (a1 : nbzic) (l1 h1 n : Z) :
  fst (nb_car a1) = (WithTop.NotTop l1, WithTop.NotTop h1) -> n ∈ γ[nbzic] a1 -> 0 <= cmod a1 ->
  exists t, 0 <= t /\ Z.max 1 (cmod a1) * t <= h1 - l1 /\ n = l1 + cmod a1 * t.
Proof.
  move=> Ei Hn HM.
  have Hw : count_min_witness (nb_car a1) = Some l1 by rewrite /count_min_witness Ei.
  have [t Et] := count_min_witness_cong (nb_car a1) l1 n (nb_maximally_reduced a1) Hw
                   ltac:(by rewrite -nb_gamma_car).
  have Et' : n - l1 = t * cmod a1 := Et.
  move: Hn. rewrite nb_gamma_car => /rawzic_gammaE [Hi _]. rewrite Ei in Hi. move: Hi => [Hlo Hhi].
  have Hln : l1 <= n by exact: Hlo.
  have Hnh : n <= h1 by exact: Hhi.
  case: (Z.eq_dec (cmod a1) 0) => H0.
  - exists 0. rewrite H0 in Et'. lia.
  - exists t. have -> : Z.max 1 (cmod a1) = cmod a1 by lia. nia.
Qed.

Lemma pow2_progression (l1 m1 t : Z) (Hl : 0 <= l1 <= shiftl_alloc_limit) (Hm : 0 <= m1 <= shiftl_alloc_limit) :
  0 <= t -> shiftl_positive_or_zero 1 l1 Hl * shiftl_positive_or_zero 1 m1 Hm ^ t = 2 ^ (l1 + m1 * t).
Proof.
  move=> Ht. rewrite /shiftl_positive_or_zero !Z.shiftl_1_l -Z.pow_mul_r -?Z.pow_add_r; nia.
Qed.

Lemma shiftl_class_step_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) Ll Rl
    shiftl_class_step.
Proof.
  move=> a2 a1 a0. rewrite /shiftl_class_step.
  have Hsub2 := collecting_binary_backward_left_sub Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  have Hsub1 := collecting_binary_backward_right_sub Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  case Ei: (fst (nb_car a1)) => [[|l1] [|h1]] //.
  case: (Sumbool.sumbool_of_bool _) => [Hl|//]; case: (Sumbool.sumbool_of_bool _) => [Hm|//].
  apply: (left_class_answer_overapproximation (collecting_binary_backward_empty_iff Z.shiftl)
            (collecting_binary_backward_left_sub Z.shiftl) (collecting_binary_backward_right_sub Z.shiftl)).
  move=> x [n [y [Hx [Hn [Hy E]]]]].
  have [Hl1 _] := count_in_range l1 Hl.
  have [t [Ht [Htk En]]] := count_set_decomp a1 l1 h1 n Ei Hn (proj1 (count_in_range _ Hm)).
  move: Hx Hy. rewrite !nb_gamma_car => /rawzic_gammaE [_ Hx] /rawzic_gammaE [_ Hy].
  apply: cong_times_progression_preimage_sound; first lia.
  split=> //. exists t. do 2 (split=> //).
  have HM : 0 <= cmod a1 := proj1 (count_in_range _ Hm).
  have Hn0 : 0 <= n by nia.
  have E2 : x * 2 ^ n = y by rewrite -E Z.shiftl_mul_pow2; lia.
  by rewrite pow2_progression // -En E2.
Qed.

Lemma shiftl_counts_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) Ll Rl shiftl_counts.
Proof.
  exact: (BackwardTheory.seq_overapproximation _ _ (collecting_binary_backward_shrink Z.shiftl)
            _ _ (impl_backward_zic_of_itv_total_overapproximation Z.shiftl _
                   impl_backward_interval_shiftl_capped_over)
            shiftl_class_step_overapproximation).
Qed.

Section Shiftl.
  Variables (a2 a1 a0 : nbzic).
  Let S2 := collecting_binary_backward_left Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  Let S1 := collecting_binary_backward_right Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).

  Theorem impl_backward_zic_shiftl_exact_at_count (n : Z) (Hn : 0 <= n <= shiftl_alloc_limit) :
    ZInterval.is_singleton (fst (nb_car a1)) = Some n ->
    BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
      (Backward.pair (impl_backward_zic_times (shiftl_positive_or_zero 1 n Hn) a2 a0)
         (WithBottom.NotBot None)) a2 a1 S2 S1.
  Proof using.
    move=> /nbzic_singleton_gamma Hk.
    apply: (pair_exact_point_right _ _ _ _ _ _ (collecting_binary_backward_empty_iff _ _ _ _)
              (proj1 (collecting_binary_backward_inhabited_iff _ _ _ _))).
    - apply: times_answer_exact. rewrite /S2 Hk.
      apply/propset_equiv_iff => x.
      have E : Z.shiftl x n = x * shiftl_positive_or_zero 1 n Hn.
      { by rewrite /shiftl_positive_or_zero Z.shiftl_1_l Z.shiftl_mul_pow2; lia. }
      split=> -[y [c0 [Hx [Hy [Hc0 Ec0]]]]].
      + have Ey : y = n := Hy. subst y.
        exists (shiftl_positive_or_zero 1 n Hn), c0. rewrite -E.
        by split=> //; split=> //; split.
      + have Ey : y = shiftl_positive_or_zero 1 n Hn := Hy. subst y.
        exists n, c0. rewrite E.
        by split=> //; split=> //; split.
    - move=> Hne. split=> //. apply: (exactly_represents_point _ n) => //; first by rewrite Hk.
      exact: collecting_binary_backward_right_sub.
  Qed.

  Theorem impl_backward_zic_shiftl_overapproximation_at :
    BackwardTheory.binary_spec_at (Overapproximates (A:=nbzic)) (Overapproximates (A:=nbzic))
      (impl_backward_zic_shiftl a2 a1 a0) a2 a1 S2 S1.
  Proof using.
    have Hl := shiftl_counts_overapproximation a2 a1 a0.
    rewrite /impl_backward_zic_shiftl.
    case E1: (ZInterval.is_singleton _) => [n|//].
    case: (Sumbool.sumbool_of_bool _) => [Hn|//].
    exact: BackwardTheory.binary_spec_at_exact_overapproximation
             (impl_backward_zic_shiftl_exact_at_count _ (count_in_range n Hn) E1).
  Qed.

  Theorem impl_backward_zic_shiftl_le_lift :
    BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_shiftl a2 a1 a0)
      (impl_backward_zic_of_itv impl_backward_interval_shiftl_capped a2 a1 a0).
  Proof using.
    have Hl := impl_backward_zic_of_itv_total_overapproximation Z.shiftl _
                 impl_backward_interval_shiftl_capped_over a2 a1 a0.
    have Hc := BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) Ll Rl
                 (impl_backward_zic_of_itv impl_backward_interval_shiftl_capped) _ a2 a1 a0
                 shiftl_class_step_overapproximation.
    rewrite /impl_backward_zic_shiftl.
    case E1: (ZInterval.is_singleton _) => [n|]; last exact: Hc.
    case: (Sumbool.sumbool_of_bool _) => [Hn|_]; last exact: Hc.
    exact: exact_le_overapproximation
             (impl_backward_zic_shiftl_exact_at_count _ (count_in_range n Hn) E1) Hl.
  Qed.
End Shiftl.

Theorem impl_backward_zic_shiftl_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.shiftl) (collecting_binary_backward_right Z.shiftl)
    impl_backward_zic_shiftl.
Proof. exact: impl_backward_zic_shiftl_overapproximation_at. Qed.

(** * [Z.shiftr]. *)

Notation L := (collecting_binary_backward_left Z.shiftr).
Notation R := (collecting_binary_backward_right Z.shiftr).

Lemma shiftr_class_step_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    shiftr_class_step.
Proof.
  move=> a2 a1 a0. rewrite /shiftr_class_step.
  have Hsub2 := collecting_binary_backward_left_sub Z.shiftr (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  have Hsub1 := collecting_binary_backward_right_sub Z.shiftr (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  case Ei: (fst (nb_car a1)) => [[|l1] [|h1]] //.
  case: (Sumbool.sumbool_of_bool _) => [Hl|//]; case: (Sumbool.sumbool_of_bool _) => [Hm|//].
  apply: (left_class_answer_overapproximation (collecting_binary_backward_empty_iff Z.shiftr)
            (collecting_binary_backward_left_sub Z.shiftr) (collecting_binary_backward_right_sub Z.shiftr)).
  move=> x [n [y [Hx [Hn [Hy E]]]]].
  have [Hl1 _] := count_in_range l1 Hl.
  have [t [Ht [Htk En]]] := count_set_decomp a1 l1 h1 n Ei Hn (proj1 (count_in_range _ Hm)).
  move: Hx Hy. rewrite !nb_gamma_car => /rawzic_gammaE [_ Hx] /rawzic_gammaE [_ Hy].
  apply: cong_div_progression_preimage_sound; first lia.
  split=> //. exists t. do 2 (split=> //).
  have HM : 0 <= cmod a1 := proj1 (count_in_range _ Hm).
  have Hn0 : 0 <= n by nia.
  have E2 : x / 2 ^ n = y by rewrite -E Z.shiftr_div_pow2; lia.
  by rewrite pow2_progression // -En E2.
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
