(* LeBackwardTheory.v - Backward [Z.leb] and [Z.ltb] on the interval ×
   congruence product: exact. The executable side is
   [ZIntervalCongruenceBackwardOps.v].

   The backward set reads the other operand only up to its hull, and an
   [nbzic] has the hull of its interval component: maximal reduction attains
   every finite bound, and a [Top] bound is unbounded ([nbzic_itv_hull]).
   Exactness is then a calculation from the interval theorem. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  Quadrivalent QuadrivalentTheory
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.Quadrivalent.OpsTheory
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface
  Transfer_function.ZInterval.LeTheory
  Transfer_function.ZInterval.LeBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory.
Require BackwardTheory ZIntervalCongruenceAPI.

Import ZIntervalCongruenceBackwardOps.Private.

Open Scope Z_scope.

(** * Backward [Z.leb], exact.

    By calculation from the interval theorem. The product step meets [a2]
    with the interval solve set, so its γ is [γ a2] cut by the interval
    backward set of the two interval components. That set reads the other
    operand only through what lies below and above its members, and there the
    interval component and the operand agree ([nbzic_itv_hull]). *)

(** [Z.leb]'s backward sets read the other operand only up to its hull:
    replacing it by a superset each of whose points lies between two of its
    members changes nothing. *)
Lemma collecting_leb_backward_left_hull (S2 S1 S1' : ℘ Z) (S0 : ℘ bool) :
  S1 ⊆ S1' ->
  (forall y, y ∈ S1' -> exists lo hi, lo ∈ S1 /\ hi ∈ S1 /\ lo <= y <= hi) ->
  collecting_binary_backward_left Z.leb S2 S1' S0
  ⊆⊇ collecting_binary_backward_left Z.leb S2 S1 S0.
Proof.
  move=> Hsub Hhull.
  split; last by apply: collecting_binary_backward_left_mono.
  move=> c2. unfold_set => -[y [c0 [H2 [Hy [H0 Heq]]]]].
  have [lo [hi [Hlo [Hhi Hb]]]] := Hhull y Hy.
  rewrite -Heq in H0. case: (Z.leb_spec c2 y) H0 => Hc H0.
  - exists hi, true. do 3 (split=> //). apply/Z.leb_le. lia.
  - exists lo, false. do 3 (split=> //). apply/Z.leb_gt. lia.
Qed.

Lemma collecting_leb_backward_right_hull (S2 S2' S1 : ℘ Z) (S0 : ℘ bool) :
  S2 ⊆ S2' ->
  (forall y, y ∈ S2' -> exists lo hi, lo ∈ S2 /\ hi ∈ S2 /\ lo <= y <= hi) ->
  collecting_binary_backward_right Z.leb S2' S1 S0
  ⊆⊇ collecting_binary_backward_right Z.leb S2 S1 S0.
Proof.
  move=> Hsub Hhull.
  split; last by apply: collecting_binary_backward_right_mono.
  move=> c1. unfold_set => -[y [c0 [Hy [H1 [H0 Heq]]]]].
  have [lo [hi [Hlo [Hhi Hb]]]] := Hhull y Hy.
  rewrite -Heq in H0. case: (Z.leb_spec y c1) H0 => Hc H0.
  - exists lo, true. do 3 (split=> //). apply/Z.leb_le. lia.
  - exists hi, false. do 3 (split=> //). apply/Z.leb_gt. lia.
Qed.

(** [γ[nbqv]] is [γ[qv]] read through [proj1_sig] ([Induced]), by
    conversion; named so that it can serve as a view. *)
Theorem backward_zic_leb_left_exact :
  ternary_exact nbzic nbzic nbqv rawzic (refine_left solve_zic_leb_left)
    (collecting_binary_backward_left Z.leb).
Proof.
  move=> a2 a1 q0.
  have Hi := backward_interval_leb_left_exact (ZIntervalCongruenceAPI.to_nb_interval a2) (ZIntervalCongruenceAPI.to_nb_interval a1) q0.
  rewrite /ExactlyRepresents /ZIntervalBackwardOps.backward_interval_leb_left /refine_by in Hi.
  rewrite /ExactlyRepresents /refine_left /solve_zic_leb_left backward_zic_gamma.
  transitivity (γ[nbzic] a2 ∩ γ[itv] (ZInterval.meet (fst (nb_car a2))
                  (ZIntervalBackwardOps.solve_leb_left
                     (ZIntervalCongruenceAPI.to_nb_interval a2)
                     (ZIntervalCongruenceAPI.to_nb_interval a1) q0))).
  { apply/propset_equiv_iff => z. split=> -[H2 Hs]; split=> //.
    - apply/itv_meetE. split=> //. exact: gamma_fst_itv.
    - by case/itv_meetE: Hs. }
  rewrite Hi collecting_binary_backward_left_restrict; first exact: nbzic_gamma_itv.
  apply: collecting_leb_backward_left_hull; first exact: nbzic_gamma_itv.
  exact: nbzic_itv_hull.
Qed.

Theorem backward_zic_leb_right_exact :
  ternary_exact nbzic nbzic nbqv rawzic (refine_right solve_zic_leb_right)
    (collecting_binary_backward_right Z.leb).
Proof.
  move=> a2 a1 q0.
  have Hi := backward_interval_leb_right_exact (ZIntervalCongruenceAPI.to_nb_interval a2) (ZIntervalCongruenceAPI.to_nb_interval a1) q0.
  rewrite /ExactlyRepresents /ZIntervalBackwardOps.backward_interval_leb_right /refine_by in Hi.
  rewrite /ExactlyRepresents /refine_right /solve_zic_leb_right backward_zic_gamma.
  transitivity (γ[nbzic] a1 ∩ γ[itv] (ZInterval.meet (fst (nb_car a1))
                  (ZIntervalBackwardOps.solve_leb_right
                     (ZIntervalCongruenceAPI.to_nb_interval a2)
                     (ZIntervalCongruenceAPI.to_nb_interval a1) q0))).
  { apply/propset_equiv_iff => z. split=> -[H1 Hs]; split=> //.
    - apply/itv_meetE. split=> //. exact: gamma_fst_itv.
    - by case/itv_meetE: Hs. }
  rewrite Hi collecting_binary_backward_right_restrict; first exact: nbzic_gamma_itv.
  apply: collecting_leb_backward_right_hull; first exact: nbzic_gamma_itv.
  exact: nbzic_itv_hull.
Qed.

(** * [Z.ltb], exact, as [Z.leb] under negation.

    [Z.ltb c2 c1 = negb (Z.leb c1 c2)], and that is the whole proof, exactly as
    on intervals: the collecting semantics of [<] is the one of [<=] with the
    operands swapped and the result negated
    ([collecting_binary_backward_{left,right}_negb_dual], [OpsTheory.v]), and
    the [Z.leb] theorems above discharge what is left. No case analysis on the
    quadrivalent survives: the one piece of real content is the abstract
    negation [nb_abs_negb_mem].

    The two solve sets are the [Z.leb] ones on the swapped operands *by
    definition*, so the transport is conversion rather than a lemma. *)

Theorem backward_zic_ltb_left_exact :
  ternary_exact nbzic nbzic nbqv rawzic (refine_left solve_zic_ltb_left)
    (collecting_binary_backward_left Z.ltb).
Proof.
  move=> a2 a1 q0.
  apply: (exactly_represents_set_equiv _
            (collecting_binary_backward_right Z.leb
               (γ[nbzic] a1) (γ[nbzic] a2) (γ[nbqv] (nb_abs_negb q0)))).
  - symmetry.
    exact: (OpsTheory.collecting_binary_backward_left_negb_dual Z.ltb Z.leb ltb_neg
              _ _ _ _ (OpsTheory.nb_abs_negb_mem q0)).
  - exact: (backward_zic_leb_right_exact a1 a2 (nb_abs_negb q0)).
Qed.

Theorem backward_zic_ltb_right_exact :
  ternary_exact nbzic nbzic nbqv rawzic (refine_right solve_zic_ltb_right)
    (collecting_binary_backward_right Z.ltb).
Proof.
  move=> a2 a1 q0.
  apply: (exactly_represents_set_equiv _
            (collecting_binary_backward_left Z.leb
               (γ[nbzic] a1) (γ[nbzic] a2) (γ[nbqv] (nb_abs_negb q0)))).
  - symmetry.
    exact: (OpsTheory.collecting_binary_backward_right_negb_dual Z.ltb Z.leb ltb_neg
              _ _ _ _ (OpsTheory.nb_abs_negb_mem q0)).
  - exact: (backward_zic_leb_left_exact a1 a2 (nb_abs_negb q0)).
Qed.

(** * Not α-complete in the refined operand.

    α does not commute with cutting a set down. *)

Local Definition nb_0_3 : nbzic.
Proof.
  refine (interval_cong_elt 0 3 0 1 _ _ _ _ _);
    [lia | lia | exists 0; lia | exists 3; lia | lia].
Defined.

(** [S2 = {0,1,3}] against [{2}], known [true]: the backward set is [{0,1}],
    but [α S2 = [0,3]] and the step answers [[0,2]]. *)
Example backward_zic_leb_left_no_alpha_complete :
  ~ (forall (a2 a1 : nbzic) (q0 : nb_quadrivalent) (S2 S1 : ℘ Z) (S0 : ℘ bool),
       IsAlpha (A:=nbzic) a2 S2 -> IsAlpha (A:=nbzic) a1 S1 ->
       IsAlpha (A:=nbqv) q0 S0 ->
       IsAlpha (A:=rawzic) (refine_left solve_zic_leb_left a2 a1 q0)
         (collecting_binary_backward_left Z.leb S2 S1 S0)).
Proof.
  move=> Hac.
  have Ha2 : IsAlpha (A:=nbzic) nb_0_3 {[ x | x = 0 \/ x = 1 \/ x = 3 ]}.
  { apply: (nbzic_is_alpha_of_points nb_0_3 0 3 0 1 0 _ _ erefl);
      try by unfold_set; lia.
    move=> z Hz. unfold_set in Hz. apply/rawzic_gammaE.
    split; [by unfold_set; simpl; lia | by exists z; lia]. }
  have Ha1 : IsAlpha (A:=nbzic) (singleton_nb 2) {[ x | x = 2 ]}.
  { apply: exact_is_is_alpha. exact: (singleton_nb_gamma 2). }
  have H := Hac _ _ _ _ _ _ Ha2 Ha1 nbqv_qtrue_is_alpha.
  apply: (not_is_alpha_witness _ ((WithTop.NotTop 0, WithTop.NotTop 1), ZCongruence.top_cong)
            _ 2 _ _ _ H).
  - move=> c Hc'. unfold_set in Hc'. move: Hc' => -[c1 [c0 [H2 [-> [-> /Z.leb_le Hc]]]]].
    apply/rawzic_gammaE. split; last exact: cong_gamma_top.
    unfold_set; simpl; lia.
  - apply/backward_zic_gammaE. split.
    + apply/rawzic_gammaE. split; first by unfold_set; simpl; lia.
      by exists 2; lia.
    + by unfold_set; simpl; lia.
  - move=> /rawzic_gammaE [Hi _]. move: Hi. unfold_set. simpl. lia.
Qed.
