(* AddBackwardTheory.v - Backward [Z.add] and [Z.sub] on the interval ×
   congruence product ([solve_zic_{add,sub}_{left,right}]).

   The interval derivation ([ZInterval/AddBackwardTheory.v]) carries over
   unchanged: the backward set is the operand met with the forward image of
   the inverse ([collecting_binary_backward_{left,right}_inverse]), and the
   product meet is exact. Only the forward step differs: best, but not
   γ-exact ([add_reduced_not_gamma_exact]).

   STATUS:
   - sound ([backward_zic_{add,sub}_{left,right}_over]);
   - exact against a point: the other operand or the result
     ([backward_zic_{add,sub}_{left,right}_exact]);
   - not best in general, for two independent reasons
     ([backward_zic_add_left_not_best_cong], [backward_zic_add_left_not_best_bounds]).

   Best would mean the hull and the class of
   [{ m0·i − m1·j | i ∈ [0, n0], j ∈ [0, n1] } ∩ γ a2], the lattice points of
   a polygon. When those points are not collinear they contain an empty, hence
   unimodular, triangle: they generate the lattice, and the class is the
   meet's. When they are collinear the class can be coarser
   ([..._not_best_cong]). The bounds are a two-dimensional integer program
   regardless: a difference of two progressions has gaps near its ends
   ([..._not_best_bounds]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.AddBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.ComponentwiseTheory
  Transfer_function.ZIntervalCongruence.BackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require BackwardTheory.

Open Scope Z_scope.

(** * The meet with the forward image of an inverse. *)

Section Inverse.
  Variables (f : Z -> Z -> Z) (gA : rawzic -> rawzic -> rawzic).

  Lemma backward_zic_left_over_of_inverse (g : Z -> Z -> Z)
    (Hinv : forall c2 c1 c0, f c2 c1 = c0 <-> g c0 c1 = c2)
    (Hg : forall a0 a1 : nbzic,
        collecting_binary_forward g (γ[rawzic] (nb_car a0)) (γ[rawzic] (nb_car a1))
        ⊆ γ[rawzic] (gA (nb_car a0) (nb_car a1))) :
    ternary_overapproximation nbzic nbzic nbzic rawzic
      (refine_left (fun a2 a1 a0 => gA (nb_car a0) (nb_car a1)))
      (collecting_binary_backward_left f).
  Proof.
    move=> a2 a1 a0.
    rewrite /Overapproximates /refine_left /refine_zic meet_gamma !nb_gamma_car.
    rewrite (collecting_binary_backward_left_inverse f g Hinv).
    apply: propset_intersection_mono; [reflexivity | exact: Hg].
  Qed.

  Lemma backward_zic_right_over_of_inverse (g : Z -> Z -> Z)
    (Hinv : forall c2 c1 c0, f c2 c1 = c0 <-> g c0 c2 = c1)
    (Hg : forall a0 a2 : nbzic,
        collecting_binary_forward g (γ[rawzic] (nb_car a0)) (γ[rawzic] (nb_car a2))
        ⊆ γ[rawzic] (gA (nb_car a0) (nb_car a2))) :
    ternary_overapproximation nbzic nbzic nbzic rawzic
      (refine_right (fun a2 a1 a0 => gA (nb_car a0) (nb_car a2)))
      (collecting_binary_backward_right f).
  Proof.
    move=> a2 a1 a0.
    rewrite /Overapproximates /refine_right /refine_zic meet_gamma !nb_gamma_car.
    rewrite (collecting_binary_backward_right_inverse f g Hinv).
    apply: propset_intersection_mono; [reflexivity | exact: Hg].
  Qed.

  Lemma backward_zic_left_exact_of_inverse (g : Z -> Z -> Z)
    (Hinv : forall c2 c1 c0, f c2 c1 = c0 <-> g c0 c1 = c2) (a2 a1 a0 : nbzic) :
    ExactlyRepresents (A:=rawzic) (gA (nb_car a0) (nb_car a1))
      (collecting_binary_forward g (γ[rawzic] (nb_car a0)) (γ[rawzic] (nb_car a1))) ->
    ExactlyRepresents (A:=rawzic) (refine_zic a2 (gA (nb_car a0) (nb_car a1)))
      (collecting_binary_backward_left f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
  Proof.
    move=> Hg. rewrite !nb_gamma_car.
    exact: (backward_binary_left_exact_of_inverse rawzic rawzic rawzic f g Hinv gA
              ZIntervalCongruence.meet meet_gamma _ _ _ Hg).
  Qed.

  Lemma backward_zic_right_exact_of_inverse (g : Z -> Z -> Z)
    (Hinv : forall c2 c1 c0, f c2 c1 = c0 <-> g c0 c2 = c1) (a2 a1 a0 : nbzic) :
    ExactlyRepresents (A:=rawzic) (gA (nb_car a0) (nb_car a2))
      (collecting_binary_forward g (γ[rawzic] (nb_car a0)) (γ[rawzic] (nb_car a2))) ->
    ExactlyRepresents (A:=rawzic) (refine_zic a1 (gA (nb_car a0) (nb_car a2)))
      (collecting_binary_backward_right f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
  Proof.
    move=> Hg. rewrite !nb_gamma_car.
    exact: (backward_binary_right_exact_of_inverse rawzic rawzic rawzic f g Hinv gA
              ZIntervalCongruence.meet meet_gamma _ _ _ Hg).
  Qed.
End Inverse.

(** [Z.sub] with its arguments flipped, the inverse recovering [c1] from
    [c2 - c1 = c0]. *)
Local Lemma sub_flip_sound (a0 a2 : nbzic) :
  collecting_binary_forward (fun c0 c2 => c2 - c0) (γ[rawzic] (nb_car a0)) (γ[rawzic] (nb_car a2))
  ⊆ γ[rawzic] (sub_raw (nb_car a2) (nb_car a0)).
Proof.
  rewrite (collecting_binary_forward_flip Z.sub).
  exact: (forward_reduced_sound Z.sub sub_reduced sub_reduced_best a2 a0).
Qed.

Local Lemma sub_flip_exact (a0 a2 : nbzic) :
  ExactlyRepresents (A:=rawzic) (sub_raw (nb_car a2) (nb_car a0))
    (collecting_binary_forward Z.sub (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a0))) ->
  ExactlyRepresents (A:=rawzic) (sub_raw (nb_car a2) (nb_car a0))
    (collecting_binary_forward (fun c0 c2 => c2 - c0) (γ[rawzic] (nb_car a0))
       (γ[rawzic] (nb_car a2))).
Proof. by rewrite /ExactlyRepresents (collecting_binary_forward_flip Z.sub). Qed.

(** * Sound. *)

Lemma backward_zic_add_left_over :
  ternary_overapproximation nbzic nbzic nbzic rawzic
    (refine_left solve_zic_add_left) (collecting_binary_backward_left Z.add).
Proof.
  exact: (backward_zic_left_over_of_inverse Z.add sub_raw Z.sub Zadd_inverse_left
            (forward_reduced_sound Z.sub sub_reduced sub_reduced_best)).
Qed.

Lemma backward_zic_add_right_over :
  ternary_overapproximation nbzic nbzic nbzic rawzic
    (refine_right solve_zic_add_right) (collecting_binary_backward_right Z.add).
Proof.
  exact: (backward_zic_right_over_of_inverse Z.add sub_raw Z.sub Zadd_inverse_right
            (forward_reduced_sound Z.sub sub_reduced sub_reduced_best)).
Qed.

Lemma backward_zic_sub_left_over :
  ternary_overapproximation nbzic nbzic nbzic rawzic
    (refine_left solve_zic_sub_left) (collecting_binary_backward_left Z.sub).
Proof.
  exact: (backward_zic_left_over_of_inverse Z.sub add_raw Z.add Zsub_inverse_left
            (forward_reduced_sound Z.add add_reduced add_reduced_best)).
Qed.

Lemma backward_zic_sub_right_over :
  ternary_overapproximation nbzic nbzic nbzic rawzic
    (refine_right solve_zic_sub_right) (collecting_binary_backward_right Z.sub).
Proof.
  exact: (backward_zic_right_over_of_inverse Z.sub (fun x y => sub_raw y x)
            (fun c0 c2 => c2 - c0) Zsub_inverse_right sub_flip_sound).
Qed.

(** * Exact against a point. *)

Definition nbzic_point (a : nbzic) : Prop :=
  exists k, γ[nbzic] a ⊆ {[ z | z = k ]}.

Lemma backward_zic_add_left_exact (a2 a1 a0 : nbzic) :
  nbzic_point a1 \/ nbzic_point a0 ->
  ExactlyRepresents (A:=rawzic) (refine_left solve_zic_add_left a2 a1 a0)
    (collecting_binary_backward_left Z.add (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  rewrite /nbzic_point !nb_gamma_car => Hp.
  apply: (backward_zic_left_exact_of_inverse Z.add sub_raw Z.sub Zadd_inverse_left).
  case: Hp => -[k Hk]; [exact: sub_raw_point_right_exact Hk | exact: sub_raw_point_left_exact Hk].
Qed.

Lemma backward_zic_add_right_exact (a2 a1 a0 : nbzic) :
  nbzic_point a2 \/ nbzic_point a0 ->
  ExactlyRepresents (A:=rawzic) (refine_right solve_zic_add_right a2 a1 a0)
    (collecting_binary_backward_right Z.add (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  rewrite /nbzic_point !nb_gamma_car => Hp.
  apply: (backward_zic_right_exact_of_inverse Z.add sub_raw Z.sub Zadd_inverse_right).
  case: Hp => -[k Hk]; [exact: sub_raw_point_right_exact Hk | exact: sub_raw_point_left_exact Hk].
Qed.

Lemma backward_zic_sub_left_exact (a2 a1 a0 : nbzic) :
  nbzic_point a1 \/ nbzic_point a0 ->
  ExactlyRepresents (A:=rawzic) (refine_left solve_zic_sub_left a2 a1 a0)
    (collecting_binary_backward_left Z.sub (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  rewrite /nbzic_point !nb_gamma_car => Hp.
  apply: (backward_zic_left_exact_of_inverse Z.sub add_raw Z.add Zsub_inverse_left).
  case: Hp => -[k Hk]; [exact: add_raw_point_right_exact Hk | exact: add_raw_point_left_exact Hk].
Qed.

Lemma backward_zic_sub_right_exact (a2 a1 a0 : nbzic) :
  nbzic_point a2 \/ nbzic_point a0 ->
  ExactlyRepresents (A:=rawzic) (refine_right solve_zic_sub_right a2 a1 a0)
    (collecting_binary_backward_right Z.sub (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  rewrite /nbzic_point !nb_gamma_car => Hp.
  apply: (backward_zic_right_exact_of_inverse Z.sub (fun x y => sub_raw y x)
            (fun c0 c2 => c2 - c0) Zsub_inverse_right).
  apply: sub_flip_exact.
  case: Hp => -[k Hk]; [exact: sub_raw_point_left_exact Hk | exact: sub_raw_point_right_exact Hk].
Qed.

(** * Not best.

    Two counterexamples for [c2 + c1 = c0], one per reason. *)

Local Definition nb_0_8 : nbzic := interval_cong_elt 0 8 0 1
  ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 8) ltac:(lia).
Local Definition nb_0_10_by10 : nbzic := interval_cong_elt 0 10 0 10
  ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 1) ltac:(lia).
Local Definition nb_0_2_by2 : nbzic := interval_cong_elt 0 2 0 2
  ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 1) ltac:(lia).

Local Lemma eltE {l h r m Hmge Hm Hl Hh Hlh} (z : Z) :
  z ∈ γ[nbzic] (interval_cong_elt l h r m Hmge Hm Hl Hh Hlh) <-> l <= z <= h /\ (m | z - r).
Proof. exact: interval_cong_elt_gammaE. Qed.

(** A candidate holding [S] and missing a point of the meet refutes
    [MostPrecise]. *)
Local Lemma not_most_precise_witness (r b : rawzic) (S : ℘ Z) (z : Z) :
  S ⊆ γ[rawzic] b -> z ∈ γ[rawzic] r -> ~ z ∈ γ[rawzic] b ->
  ~ MostPrecise (A:=rawzic) r S.
Proof. move=> Hsub Hz Hnz H. apply: Hnz. exact: (most_precise_is_optimal b Hsub z Hz). Qed.

(** The class. [{0, 10} − {0, 2} = {−2, 0, 8, 10}]; within [[0, 8]] that
    leaves [{0, 8}], whose class is [8ℤ]. The meet keeps the lattice's [2ℤ]:
    the two points left are collinear, one step [(1, 1)] apart, so they
    generate a sublattice only. *)
Example backward_zic_add_left_not_best_cong :
  ~ MostPrecise (A:=rawzic) (refine_left solve_zic_add_left nb_0_8 nb_0_2_by2 nb_0_10_by10)
      (collecting_binary_backward_left Z.add
         (γ[nbzic] nb_0_8) (γ[nbzic] nb_0_2_by2) (γ[nbzic] nb_0_10_by10)).
Proof.
  apply: (not_most_precise_witness _
            ((WithTop.NotTop 0, WithTop.NotTop 8), ZCongruence.mk_cong 0 8 ltac:(lia)) _ 2).
  - move=> c2 [c1 [c0 [/eltE [H2 _]
                    [/eltE [H1 [j Hj]]
                     [/eltE [H0 [i Hi]] E]]]]].
    apply/rawzic_gammaE. split; first by unfold_set; split=> /=; lia.
    have [-> | ->] : c2 = 0 \/ c2 = 8 by lia.
    + by exists 0.
    + by exists 1.
  - apply: (proj2 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) _)). split.
    + vm_compute. split; [by split; discriminate | by exists 2].
    + vm_compute. split; [by split; discriminate | by exists 1].
  - move=> /rawzic_gammaE [_ [q Hq]]. lia.
Qed.

Local Definition nb_m3_1 : nbzic := interval_cong_elt (-3) 1 0 1
  ltac:(lia) ltac:(lia) ltac:(by exists (-3)) ltac:(by exists 1) ltac:(lia).
Local Definition nb_0_6_by3 : nbzic := interval_cong_elt 0 6 0 3
  ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 2) ltac:(lia).
Local Definition nb_0_4_by2 : nbzic := interval_cong_elt 0 4 0 2
  ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 2) ltac:(lia).

(** The bounds. [{0, 3, 6} − {0, 2, 4} = {−4, −2, −1, 0, 1, 2, 3, 4, 6}]
    misses [−3] and [5]. Within [[−3, 1]] that leaves [{−2, −1, 0, 1}], from
    four non-collinear lattice points, so the class is right; but the meet
    keeps the bound [−3], which lies in a gap. *)
Example backward_zic_add_left_not_best_bounds :
  ~ MostPrecise (A:=rawzic) (refine_left solve_zic_add_left nb_m3_1 nb_0_4_by2 nb_0_6_by3)
      (collecting_binary_backward_left Z.add
         (γ[nbzic] nb_m3_1) (γ[nbzic] nb_0_4_by2) (γ[nbzic] nb_0_6_by3)).
Proof.
  apply: (not_most_precise_witness _
            ((WithTop.NotTop (-2), WithTop.NotTop 1), ZCongruence.top_cong) _ (-3)).
  - move=> c2 [c1 [c0 [/eltE [H2 _]
                    [/eltE [H1 [j Hj]]
                     [/eltE [H0 [i Hi]] E]]]]].
    apply/rawzic_gammaE. split; last exact: cong_gamma_top.
    unfold_set; split=> /=; lia.
  - apply: (proj2 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) _)). split.
    + vm_compute. split; [by split; discriminate | by exists (-3)].
    + vm_compute. split; [by split; discriminate | by exists (-3)].
  - move=> /rawzic_gammaE [Hi _]. have := gamma_itv_low _ _ _ Hi. lia.
Qed.

(** * Exact as soon as one of the three is a point.

    A point result, or the other operand a point, makes an answer exact
    outright. A point operand makes its own answer exact as soon as its
    backward set is not empty — the meet sits inside the point — and when it
    is empty, the other answer is exact and says [Bot]. *)

Local Lemma point_refine_exact (x : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  nbzic_point x -> (exists z, z ∈ S) -> Overapproximates (A:=rawzic) (refine_zic x s) S ->
  ExactlyRepresents (A:=rawzic) (refine_zic x s) S.
Proof.
  rewrite /nbzic_point nb_gamma_car => -[k Hk] [w Hw] Hov. split; last exact: Hov.
  have Hin : forall z, z ∈ γ[rawzic] (refine_zic x s) -> z = k.
  { move=> z /(proj1 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) z)) [Hz _].
    exact: Hk z Hz. }
  move=> z Hz. by rewrite (Hin z Hz) -(Hin w (Hov w Hw)).
Qed.

(** An exact answer that is not [Bot] answers for a non-empty set. *)
Local Lemma exact_answer_witness (o : option nbzic) (a : nbzic) (S : ℘ Z) :
  BackwardTheory.operand_spec (ExactlyRepresents (A:=nbzic)) o a S -> exists z, z ∈ S.
Proof.
  move=> [H _]. have [w Hw] := nb_nonempty (BackwardTheory.refined_operand a o).
  exists w. apply: (proj1 H w). by rewrite nb_gamma_car.
Qed.

Section ExactAtPoint.
  Variables (f : Z -> Z -> Z) (sleft sright : nbzic -> nbzic -> nbzic -> ZIntervalCongruence.t).
  Hypothesis HoverL : ternary_overapproximation nbzic nbzic nbzic rawzic
    (refine_left sleft) (collecting_binary_backward_left f).
  Hypothesis HoverR : ternary_overapproximation nbzic nbzic nbzic rawzic
    (refine_right sright) (collecting_binary_backward_right f).
  Hypothesis HexL : forall a2 a1 a0, nbzic_point a1 \/ nbzic_point a0 ->
    ExactlyRepresents (A:=rawzic) (refine_left sleft a2 a1 a0)
      (collecting_binary_backward_left f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
  Hypothesis HexR : forall a2 a1 a0, nbzic_point a2 \/ nbzic_point a0 ->
    ExactlyRepresents (A:=rawzic) (refine_right sright a2 a1 a0)
      (collecting_binary_backward_right f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).

  Theorem impl_backward_zic_solve_exact_at_point (a2 a1 a0 : nbzic) :
    nbzic_point a2 \/ nbzic_point a1 \/ nbzic_point a0 ->
    BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
      (impl_backward_zic_solve sleft sright a2 a1 a0) a2 a1
      (collecting_binary_backward_left f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
      (collecting_binary_backward_right f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
  Proof using HoverL HoverR HexL HexR.
    set S2 := collecting_binary_backward_left f _ _ _.
    set S1 := collecting_binary_backward_right f _ _ _.
    have Hempty : S2 ⊆⊇ ∅ <-> S1 ⊆⊇ ∅ by exact: collecting_binary_backward_empty_iff.
    have W21 : (exists z, z ∈ S2) -> exists z, z ∈ S1.
    { move=> [c2 [c1 [c0 [H2 [H1 [H0 E]]]]]]. by exists c1, c2, c0. }
    have W12 : (exists z, z ∈ S1) -> exists z, z ∈ S2.
    { move=> [c1 [c2 [c0 [H2 [H1 [H0 E]]]]]]. by exists c2, c1, c0. }
    rewrite /impl_backward_zic_solve.
    have RL := zic_operand_result_exact a2 (sleft a2 a1 a0) S2.
    have RR := zic_operand_result_exact a1 (sright a2 a1 a0) S1.
    case=> [Hp | [Hp | Hp]].
    - (* [a2] a point: the right answer first. *)
      have HR := RR (HexR a2 a1 a0 (or_introl Hp)).
      move: HR RL. rewrite /BackwardTheory.binary_spec_at /Backward.pair.
      case: (zic_operand_result a1 _) => [|o1] HR RL.
      + case: (zic_operand_result a2 _) => [|o2]; by split=> //; apply/Hempty.
      + have Hne := W12 (exact_answer_witness _ _ _ HR).
        have /= := RL (point_refine_exact a2 _ _ Hp Hne (HoverL a2 a1 a0)).
        by case: (zic_operand_result a2 _) => [|o2] HL; [split=> //; apply/Hempty | split].
    - (* [a1] a point: the left answer first. *)
      have HL := RL (HexL a2 a1 a0 (or_introl Hp)).
      move: HL RR. rewrite /BackwardTheory.binary_spec_at /Backward.pair.
      case: (zic_operand_result a2 _) => [|o2] HL RR.
      + by split=> //; apply/Hempty.
      + have Hne := W21 (exact_answer_witness _ _ _ HL).
        have /= := RR (point_refine_exact a1 _ _ Hp Hne (HoverR a2 a1 a0)).
        by case: (zic_operand_result a1 _) => [|o1] HR; [split=> //; apply/Hempty | split].
    - apply: BackwardTheory.pair_spec_at => //.
      + exact: RL (HexL a2 a1 a0 (or_intror Hp)).
      + exact: RR (HexR a2 a1 a0 (or_intror Hp)).
  Qed.
End ExactAtPoint.
