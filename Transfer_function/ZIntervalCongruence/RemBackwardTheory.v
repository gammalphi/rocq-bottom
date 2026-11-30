(* RemBackwardTheory.v - Backward [Z.rem] on the interval × congruence
   product ([impl_backward_zic_rem]).

   STATUS:
   - sound ([impl_backward_zic_rem_overapproximation]);
   - exact when the divisor and the result are points
     ([impl_backward_zic_rem_exact_at_point]): [c rem k = c0] is then a class
     and a sign ([Z_rem_char]). With several remainders the class is their
     join plus [kℤ], and the interval is the interval step's. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory ZTheory
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZInterval.BackwardRemOps
  Transfer_function.ZInterval.RemBackwardTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.AddTheory
  Transfer_function.ZIntervalCongruence.BackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.AddBackwardTheory
  Transfer_function.ZIntervalCongruence.MulBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require BackwardTheory.

Open Scope Z_scope.

(** * The pieces of the solve set. *)

Lemma rem_window_gamma (k c0 : Z) :
  c0 ∈ γ[rawzic] (rem_window k) <-> Z.abs c0 < Z.abs k.
Proof.
  rewrite rawzic_gammaE. split.
  - move=> [Hi _]. have := gamma_itv_low _ _ _ Hi. have := gamma_itv_high _ _ _ Hi. lia.
  - move=> H. split; last exact: cong_gamma_top. by split; unfold_set; simpl; lia.
Qed.

Lemma rem_sign_itv_sound (i0 : interval) (c0 c : Z) :
  c0 ∈ γ[itv] i0 -> 0 <= c * c0 -> c ∈ γ[itv] (rem_sign_itv i0).
Proof.
  move: i0 => [[|l] [|h]] H0 Hs; unfold_set in H0; simpl in H0;
    rewrite /rem_sign_itv /rem_sign_below;
    repeat (case: Z.ltb_spec => ?); split; unfold_set; simpl; try done; nia.
Qed.

(** Against a single remainder the sign interval is the sign condition. *)
Lemma rem_sign_itv_exact (i0 : interval) (c0 c : Z) :
  (forall z, z ∈ γ[itv] i0 -> z = c0) -> c0 ∈ γ[itv] i0 ->
  c ∈ γ[itv] (rem_sign_itv i0) -> 0 <= c * c0.
Proof.
  move: i0 => [[|l] [|h]] Hpt H0 Hc; unfold_set in H0; simpl in H0.
  - have := Hpt (c0 + 1) ltac:(by split; unfold_set). lia.
  - have := Hpt (c0 - 1) ltac:(split; unfold_set; simpl; try done; lia). lia.
  - have := Hpt (c0 + 1) ltac:(split; unfold_set; simpl; try done; lia). lia.
  - have El := Hpt l ltac:(split; unfold_set; simpl; lia).
    have Eh := Hpt h ltac:(split; unfold_set; simpl; lia). subst l h.
    move: Hc. rewrite /rem_sign_itv /rem_sign_below.
    case: (Z.ltb_spec 0 c0) => Hpos; first by move=> /gamma_itv_low; nia.
    case: (Z.ltb_spec c0 0) => Hneg; first by move=> /gamma_itv_high; nia.
    have -> : c0 = 0 by lia. lia.
Qed.

Local Lemma not_in_bottom (c : Z) : ~ c ∈ γ[rawzic] ZIntervalCongruence.bottom.
Proof. exact: (proj1 (proj1 (propset_equiv_iff _ _) bottom_gamma_empty c)). Qed.

(** The solve set lies inside the interval step's dividend. *)
Lemma solve_zic_rem_left_itv (k : Z) (d : interval) (a0 : nbzic) :
  γ[rawzic] (solve_zic_rem_left k d a0) ⊆ γ[rawzic] (d, ZCongruence.top_cong).
Proof.
  move=> c. rewrite /solve_zic_rem_left.
  case: (Z.eqb k 0); first by move/not_in_bottom.
  case: (ZIntervalCongruence.is_bottomb _); first by move/not_in_bottom.
  move=> /rawzic_gammaE [/itv_meetE [Hd _] _]. apply/rawzic_gammaE.
  split; [exact: Hd | exact: cong_gamma_top].
Qed.

(** * The solve set against a point divisor. *)

Section PointDivisor.
  Variables (a2 a1 a0 : nbzic) (k : Z).
  Hypothesis Hk : γ[nbzic] a1 ⊆⊇ {[ z | z = k ]}.

  Let i2 := ZIntervalCongruenceAPI.to_nb_interval a2.
  Let i1 := ZIntervalCongruenceAPI.to_nb_interval a1.
  Let i0 := ZIntervalCongruenceAPI.to_nb_interval a0.
  Let S2 := collecting_rem_backward_left (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  Let S1 := collecting_rem_backward_right (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  Let w := ZIntervalCongruence.meet (nb_car a0) (rem_window k).

  Local Lemma w_gamma (c0 : Z) :
    c0 ∈ γ[rawzic] w <-> c0 ∈ γ[nbzic] a0 /\ Z.abs c0 < Z.abs k.
  Proof.
    rewrite /w (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) c0) nb_gamma_car.
    by split=> -[Ha Hw]; split=> //; apply/rem_window_gamma.
  Qed.

  Lemma solve_zic_rem_left_sound :
    S2 ⊆ γ[rawzic] (solve_zic_rem_left k (backward_interval_rem_dividend i2 i1 i0) a0).
  Proof using Hk.
    move=> c [c1 [c0 [H2 [H1 [H0 [Hnz Hr]]]]]].
    have E1 : c1 = k := proj1 (proj1 (propset_equiv_iff _ _) Hk c1) H1. subst c1.
    have Hc0 : Z.abs c0 < Z.abs k by rewrite -Hr; exact: Z.rem_bound_abs.
    have [Hdiv Hsign] := proj1 (Z_rem_char c k c0 Hnz Hc0) Hr.
    have Hw : c0 ∈ γ[rawzic] w by apply/w_gamma.
    rewrite /solve_zic_rem_left. case: (Z.eqb_spec k 0) => // _. rewrite -/w.
    case Hb: (ZIntervalCongruence.is_bottomb w).
    { exfalso. exact: (proj1 (is_bottomb_gamma_empty w Hb) c0 Hw). }
    apply/rawzic_gammaE. split.
    - apply/itv_meetE. split.
      + apply: backward_interval_rem_dividend_sound. exists k, c0.
        by split; [|split; [|split]]; try exact: nbzic_gamma_itv.
      + exact: rem_sign_itv_sound (gamma_fst_itv _ _ Hw) Hsign.
    - apply: cong_add_sound. exists c0, (c - c0).
      split; first exact: gamma_snd_cong _ _ Hw.
      split; last ring.
      by apply/cong_gammaE; rewrite Z.sub_0_r Z.divide_abs_l.
  Qed.

  (** Against a single remainder [p] the window keeps [{p}] or nothing, so
      the class is [p + kℤ] and the sign interval is [p]'s sign: together,
      [Z_rem_char]. Whatever the interval [d]. *)
  Lemma solve_zic_rem_left_exact (d : interval) :
    nbzic_point a0 ->
    γ[rawzic] (nb_car a2) ∩ γ[rawzic] (solve_zic_rem_left k d a0) ⊆ S2.
  Proof using Hk.
    move=> [p Hp] c [H2 Hs]. move: Hs.
    rewrite /solve_zic_rem_left. case: (Z.eqb_spec k 0) => [_ /not_in_bottom // | Hnz].
    rewrite -/w. case Hb: (ZIntervalCongruence.is_bottomb w); first by move/not_in_bottom.
    move=> /rawzic_gammaE [/itv_meetE [_ Hsg] Hcl].
    have Hmr : MaximallyReduced (A:=rawzic) w.
    { case: (meet_zic_pred (nb_car a0) (rem_window k)) => // /is_bottomP.
      by rewrite -/w Hb. }
    pose wn : nbzic := exist _ w Hmr.
    have Hwp : γ[rawzic] (nb_car wn) ⊆ {[ z | z = p ]}.
    { by move=> z /w_gamma [/Hp]. }
    have [Hpi Hpc] := nbzic_point_parts wn p Hwp.
    have [z0 Hz0] := nb_nonempty wn.
    have Ez0 : z0 = p := Hwp z0 Hz0. subst z0.
    have [Hp0 Hpk] := proj1 (w_gamma p) Hz0.
    have Hdiv : (k | c - p).
    { have [x [y [Hx [Hy Exy]]]] := cong_add_gamma_complete _ _ c Hcl.
      have Ex : x = p := Hpc x Hx. subst x.
      move: Hy => /cong_gammaE. rewrite Z.sub_0_r Z.divide_abs_l.
      by have -> : c - p = y by lia. }
    have Hsign : 0 <= c * p := rem_sign_itv_exact (fst w) p c Hpi (gamma_fst_itv _ _ Hz0) Hsg.
    have Hr : Z.rem c k = p := proj2 (Z_rem_char c k p Hnz Hpk) (conj Hdiv Hsign).
    exists k, p. split; first by rewrite nb_gamma_car.
    split; first exact: (proj2 (proj1 (propset_equiv_iff _ _) Hk k)).
    by split.
  Qed.

  (** An empty divisor answer from the interval step: the relation is empty. *)
  Lemma rem_divisor_empty :
    ZInterval.non_bottomb (backward_interval_rem_divisor i2 i1 i0) = false ->
    S2 ⊆⊇ ∅ /\ S1 ⊆⊇ ∅.
  Proof using.
    move=> Hd.
    have HS1 : S1 ⊆⊇ ∅.
    { apply/propset_equiv_iff => c. split=> // Hc. apply: (proj1 (non_bottom_empty _ (elimF (non_bottombP _) Hd)) c).
      apply: backward_interval_rem_divisor_sound.
      apply: (collecting_binary_backward_right_partial_mono is_nonzero Z.rem _ _ (nbzic_gamma_itv a2)
                _ _ (nbzic_gamma_itv a1) _ _ (nbzic_gamma_itv a0)). exact: Hc. }
    split=> //. by apply/(collecting_binary_backward_partial_empty_iff is_nonzero Z.rem).
  Qed.
End PointDivisor.

(** * The packaged step. *)

Theorem impl_backward_zic_rem_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    collecting_rem_backward_left collecting_rem_backward_right impl_backward_zic_rem.
Proof.
  move=> a2 a1 a0. rewrite /impl_backward_zic_rem.
  case E1: (ZInterval.is_singleton (fst (`a1))) => [k|]; last first.
  { exact: (impl_backward_zic_of_itv_nonzero_overapproximation Z.rem _
              impl_backward_interval_rem_overapproximation a2 a1 a0). }
  have Hk := nbzic_singleton_gamma a1 k E1.
  cbv zeta. case Hd: (ZInterval.non_bottomb _); last exact: rem_divisor_empty.
  apply: (BackwardTheory.pair_spec_at (Overapproximates (A:=nbzic)) (Overapproximates (A:=nbzic)));
    first exact: collecting_binary_backward_partial_empty_iff.
  - apply: zic_operand_result_over => c Hc. split.
    + rewrite -nb_gamma_car. exact: collecting_binary_backward_left_partial_sub Hc.
    + exact: solve_zic_rem_left_sound Hk c Hc.
  - split=> //. exact: collecting_binary_backward_right_partial_sub.
Qed.

Theorem impl_backward_zic_rem_exact_at_point (a2 a1 a0 : nbzic) :
  nbzic_point a1 -> nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (impl_backward_zic_rem a2 a1 a0) a2 a1
    (collecting_rem_backward_left (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_rem_backward_right (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  move=> /nbzic_point_singleton [k E1] Hp0. rewrite /impl_backward_zic_rem.
  move: (E1). rewrite /nb_car => ->.
  have Hk := nbzic_singleton_gamma a1 k E1.
  cbv zeta. case Hd: (ZInterval.non_bottomb _); last exact: rem_divisor_empty.
  apply: (pair_exact_point_right _ _ _ _ _ _
            (collecting_binary_backward_partial_empty_iff _ _ _ _ _)
            (proj1 (collecting_binary_backward_partial_inhabited_iff _ _ _ _ _))).
  - apply: zic_operand_result_exact.
    rewrite /ExactlyRepresents /refine_zic meet_gamma. split.
    + exact: solve_zic_rem_left_exact Hk _ Hp0.
    + move=> c Hc. split.
      * rewrite -nb_gamma_car. exact: collecting_binary_backward_left_partial_sub Hc.
      * exact: solve_zic_rem_left_sound Hk c Hc.
  - move=> Hne. split=> //. apply: (exactly_represents_point _ k) => //; first by rewrite Hk.
    exact: collecting_binary_backward_right_partial_sub.
Qed.

(** At least as precise as the interval step lifted. The interval step runs
    inside, and its divisor answer decides [Bot]; the point divisor itself
    has nothing else to learn. *)
Theorem impl_backward_zic_rem_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_rem a2 a1 a0)
    (impl_backward_zic_of_itv impl_backward_interval_rem a2 a1 a0).
Proof.
  rewrite /impl_backward_zic_rem.
  case E1: (ZInterval.is_singleton (fst (`a1))) => [k|]; last exact: BackwardTheory.binary_result_le_refl.
  cbv zeta. case Hd: (ZInterval.non_bottomb _) => //.
  set i2 := ZIntervalCongruenceAPI.to_nb_interval a2.
  set i1 := ZIntervalCongruenceAPI.to_nb_interval a1.
  set i0 := ZIntervalCongruenceAPI.to_nb_interval a0.
  rewrite /impl_backward_zic_of_itv /impl_backward_interval_rem /impl_backward_itv /hoist_itv
          /operand_result.
  move: (ZIntervalAPI.to_non_emptyP (backward_interval_rem_divisor i2 i1 i0)).
  case: (ZIntervalAPI.to_non_empty (backward_interval_rem_divisor i2 i1 i0)) => [b1|] Hb1;
    last by exfalso; apply: Hb1; apply/non_bottombP.
  move: (ZIntervalAPI.to_non_emptyP (backward_interval_rem_dividend i2 i1 i0)).
  case: (ZIntervalAPI.to_non_empty (backward_interval_rem_dividend i2 i1 i0)) => [b2|] Hb2.
  - cbn [Backward.pair]. apply: BackwardTheory.pair_le.
    + case: (ZInterval.is_included _ _); first exact: zic_operand_result_le_none.
      apply: zic_operand_result_mono. rewrite /lift_itv_operand Hb2.
      exact: solve_zic_rem_left_itv.
    + case: (ZInterval.is_included _ _); first by cbn [BackwardTheory.unary_result_le].
      apply: zic_operand_result_none_le => z Hz. apply/rawzic_gammaE.
      split; last exact: cong_gamma_top.
      (* [b1] is a non-empty part of the point interval [k]. *)
      have Hpt : forall y, y ∈ γ[itv] (fst (nb_car a1)) -> y = k.
      { move: E1. rewrite /nb_car. case: (fst (`a1)) => l h Es y Hy.
        exact: (proj1 (proj1 (ZIntervalTheory.is_singleton_spec l h k) Es y) Hy). }
      have [y Hy] := proj1 (non_bottom_non_empty _) (elimT (non_bottombP _) Hd).
      have Hy1 : y ∈ γ[itv] (fst (nb_car a1)).
      { exact: (ad_γ_order_preserving (A:=itv) _ _ (backward_interval_rem_divisor_lower_bound i2 i1 i0) y Hy). }
      have Ez : z = k := Hpt z (gamma_fst_itv _ _ Hz).
      have Ey : y = k := Hpt y Hy1.
      rewrite Hb1 Ez -Ey. exact: Hy.
  - cbn [Backward.pair].
    rewrite (zic_operand_result_empty a2 _ _) //.
    move=> z /solve_zic_rem_left_itv /rawzic_gammaE [Hz _].
    exact: (proj1 (non_bottom_empty _ Hb2) z Hz).
Qed.
