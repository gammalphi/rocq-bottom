(* BitOpBackwardPackTheory.v - the three packaged backward bitwise transfer
   functions: [impl_backward_interval_{iand,ior,ixor}] proved most precise
   against the ZIntervalBackwardOps interfaces.

   Split out of [BitOpBackwardTheory.v] so that each theory file imports one
   Ops file's [Private]: this one needs ZIntervalBackwardOps', the DP itself
   needs BitOpBackwardOps'. *)
From Stdlib Require Import ZArith Lia List.
Require Import ssreflect ssrbool ssrfun.
Require Import Abstraction AbstractLattice AbstractionCombination.
From FastExtraction Require Import ZPrimitives.
Require Import ZTheory ZInterval ZIntervalTheory.
Require Import Transfer_function.ZInterval.BitAutomatonOps.
Require Import Transfer_function.ZInterval.BitAutomatonTheory.
Require Import Transfer_function.ZInterval.BitwiseOps.
Require Import Transfer_function.ZInterval.BitwiseTheory.
Require Import Transfer_function.ZInterval.BitOpBackwardTheory.
Require Import Transfer_function.ZInterval.ZIntervalBackwardOps.
Require Import Transfer_function.ZInterval.BackwardInterface.
Require Import Transfer_function.ZInterval.BackwardInterfaceTheory.
Import ZIntervalBackwardOps.Private.

Open Scope Z_scope.

(** ** The three packaged transfer functions. *)

Lemma impl_backward_interval_iand_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.land) (collecting_binary_backward_right Z.land)
    ZIntervalBackwardOps.impl_backward_interval_iand.
Proof.
  move=> i2 i1 i0.
  rewrite /ZIntervalBackwardOps.impl_backward_interval_iand
          /ZIntervalBackwardOps.Private.impl_backward_interval_iand
          impl_backward_itv_pair_eq. move: i2 i1 i0.
  apply: (impl_backward_itv_most_precise nbitv
            (fun i2 i1 i0 => refine_by i2 (fst (ZIntervalBackwardOps.solve_iand i2 i1 i0)))
            (fun i2 i1 i0 => refine_by i1 (snd (ZIntervalBackwardOps.solve_iand i2 i1 i0))) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.land)).
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - exact: (bitop_backward_itv_left_best Z.land andb andb_agree Z.land_comm).
  - exact: (bitop_backward_itv_right_best Z.land andb andb_agree Z.land_comm).
Qed.

Lemma impl_backward_interval_ior_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.lor) (collecting_binary_backward_right Z.lor)
    ZIntervalBackwardOps.impl_backward_interval_ior.
Proof.
  move=> i2 i1 i0.
  rewrite /ZIntervalBackwardOps.impl_backward_interval_ior
          /ZIntervalBackwardOps.Private.impl_backward_interval_ior
          impl_backward_itv_pair_eq. move: i2 i1 i0.
  apply: (impl_backward_itv_most_precise nbitv
            (fun i2 i1 i0 => refine_by i2 (fst (ZIntervalBackwardOps.solve_ior i2 i1 i0)))
            (fun i2 i1 i0 => refine_by i1 (snd (ZIntervalBackwardOps.solve_ior i2 i1 i0))) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.lor)).
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - exact: (bitop_backward_itv_left_best Z.lor orb orb_agree Z.lor_comm).
  - exact: (bitop_backward_itv_right_best Z.lor orb orb_agree Z.lor_comm).
Qed.

Lemma impl_backward_interval_ixor_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.lxor) (collecting_binary_backward_right Z.lxor)
    ZIntervalBackwardOps.impl_backward_interval_ixor.
Proof.
  move=> i2 i1 i0.
  rewrite /ZIntervalBackwardOps.impl_backward_interval_ixor
          /ZIntervalBackwardOps.Private.impl_backward_interval_ixor
          impl_backward_itv_pair_eq. move: i2 i1 i0.
  apply: (impl_backward_itv_most_precise nbitv
            (fun i2 i1 i0 => refine_by i2 (fst (ZIntervalBackwardOps.solve_ixor i2 i1 i0)))
            (fun i2 i1 i0 => refine_by i1 (snd (ZIntervalBackwardOps.solve_ixor i2 i1 i0))) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.lxor)).
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - exact: (bitop_backward_itv_left_best Z.lxor xorb xorb_agree Z.lxor_comm).
  - exact: (bitop_backward_itv_right_best Z.lxor xorb xorb_agree Z.lxor_comm).
Qed.


(** * Why not solve-then-meet: the [Z.lxor] witness.

    The record of what the DP above buys, kept here because it is the reason
    the DP exists. Solve-then-meet — approximate the solve set, then meet it
    with the incoming operand — is best only when the solve set is exactly
    representable; the gap is [hull(γ i2 ∩ hull T) ≠ hull(γ i2 ∩ T)] for a
    non-convex [T], and it is not specific to [Z.lxor]: backward mul has it
    too ([backward_interval_mul_not_best], [MulBackwardTheory.v]).

    [Z.lxor] is the clean instance. It is its own inverse in each argument, so
    the solve set *is* a forward image and the solve step is best for free
    ([interval_lxor_solve_left_best] below); all the loss is therefore in the
    meet, with no second cause to disentangle — where mul also loses to
    divisibility and to a fuel. The transfer function this section refers to
    is the one that route would give, kept local since nothing calls it. *)

(** * The inverse laws.

    The only arithmetic content of the file. [Z.lxor] recovers either argument
    from the result and the other one, being its own inverse in each — the
    counterpart of the [lia]-discharged [Zadd_inverse_left] and friends. *)

Lemma Zlxor_inverse_left c2 c1 c0 : Z.lxor c2 c1 = c0 <-> Z.lxor c0 c1 = c2.
Proof. split=> <-; by rewrite Z.lxor_assoc Z.lxor_nilpotent Z.lxor_0_r. Qed.

Lemma Zlxor_inverse_right c2 c1 c0 : Z.lxor c2 c1 = c0 <-> Z.lxor c0 c2 = c1.
Proof. rewrite (Z.lxor_comm c2 c1). exact: Zlxor_inverse_left. Qed.

(** * The solve step, which is best.

    [collecting_binary_solve_left Z.lxor S1 S0] is
    [{c2 | ∃ c1 ∈ S1, c0 ∈ S0, c2 ^ c1 = c0}]; the inverse law turns it into
    the forward image of [Z.lxor] over [S0 × S1], which [interval_lxor_is_alpha]
    abstracts as well as an interval can. Nothing sharper can be returned
    here: a congruence or known-bits refinement of backward lxor has to act on
    the meet below, not on this step. *)

Lemma interval_lxor_solve_left_is_alpha (i1 i0 : interval) :
  non_bottom i1 -> non_bottom i0 ->
  IsAlpha (A:=itv) (BitwiseOps.interval_lxor i0 i1)
    (collecting_binary_solve_left Z.lxor (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hnb1 Hnb0.
  apply: (is_alpha_set_equiv (A:=itv) _
            (collecting_binary_forward Z.lxor (γ[itv] i0) (γ[itv] i1))).
  - symmetry.
    exact: (collecting_binary_solve_left_inverse Z.lxor Z.lxor Zlxor_inverse_left).
  - exact: (interval_lxor_is_alpha i0 i1 Hnb0 Hnb1).
Qed.

Lemma interval_lxor_solve_left_best (i1 i0 : interval) :
  non_bottom i1 -> non_bottom i0 ->
  BestAbstraction (A:=itv) (BitwiseOps.interval_lxor i0 i1)
    (collecting_binary_solve_left Z.lxor (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hnb1 Hnb0.
  apply: is_alpha_is_best_abstraction. exact: interval_lxor_solve_left_is_alpha.
Qed.



Local Definition backward_interval_lxor_left (i2 i1 i0 : nb_interval) : interval :=
  ZInterval.meet (`i2) (BitwiseOps.interval_lxor (`i0) (`i1)).

(** * Precision: sound, not exact, not best.

    One witness settles both, and it isolates the structural gap: the solve
    step is *best* here (proved just above), so any loss must come from the
    meet, and it does.

    [i1 = [1,1]] against [i0 = [0,2]] solves to [{1} ^ {0,1,2} = {0,1,3}],
    whose best interval is [[0,3]] — the hole at [2] is exactly what an
    interval cannot record. Meeting with [i2 = [2,2]] therefore keeps
    [[2,2]], while the concrete backward set is empty: [2 ^ 1 = 3 ∉ γ i0].

    Cf. [MulBackwardTheory.v], where the same shape loses for a second,
    independent reason (divisibility) that has no analogue here. *)

(** The operands' non-bottomness is part of their type, so the examples have
    to supply it. [nb i] is [i] with that proof found by [lia] (or by [done],
    for the [Top] bounds where [non_bottom] is [True]). *)
Local Definition nbI (i : interval) (H : non_bottom i) : nb_interval := exist _ i H.
Local Notation nb i := (nbI i ltac:(by simpl; try lia)) (only parsing).
Local Notation N := WithTop.NotTop.

Example backward_interval_lxor_hull_only :
  backward_interval_lxor_left (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2))
  = (N 2, N 2).
Proof. reflexivity. Qed.

(** The concrete backward set of that witness is empty. Both statements below
    are this fact against the non-empty [[2,2]] the function returns. *)
Lemma backward_interval_lxor_witness_empty (c2 : Z) :
  c2 ∈ collecting_binary_backward_left Z.lxor
         (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2)) -> False.
Proof.
  unfold_set. move=> [c1 [c0 [H2 [H1 [H0 Heq]]]]].
  unfold_set in H2; unfold_set in H1; unfold_set in H0; simpl in *.
  have Hc2e : c2 = 2 by lia.
  have Hc1e : c1 = 1 by lia.
  move: Heq. rewrite Hc2e Hc1e.
  have -> : Z.lxor 2 1 = 3 by reflexivity.
  lia.
Qed.

Example backward_interval_lxor_not_exact :
  ~ ExactlyRepresents (A:=itv)
      (backward_interval_lxor_left (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2)))
      (collecting_binary_backward_left Z.lxor
         (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2))).
Proof.
  move=> [Hunder _].
  (* [2] is in the abstract result … *)
  have H2 : 2 ∈ γ[itv] (backward_interval_lxor_left
                          (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2)))
    by rewrite backward_interval_lxor_hull_only; apply/itv_gammaP; reflexivity.
  (* … and the concrete backward set it would have to belong to is empty. *)
  exact: (backward_interval_lxor_witness_empty _ (Hunder _ H2)).
Qed.

(** The bestness statement. [IsAlpha αS S] is the Galois-connection form of
    "αS is the best abstraction of S" (cf. [is_alpha_iff_best_abstraction]);
    it fails because the backward set is empty while the result is the
    non-empty [[2,2]], so the γ-empty [[5,4]] is a strictly better answer. *)
Example backward_interval_lxor_not_best :
  ~ IsAlpha (A:=itv)
      (backward_interval_lxor_left (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2)))
      (collecting_binary_backward_left Z.lxor
         (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2))).
Proof.
  move=> /(_ (N 5, N 4)) [Hle _].
  have Hsub : collecting_binary_backward_left Z.lxor
                (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2))
              ⊆ γ[itv] (N 5, N 4).
  { move=> c2 Hc2. exfalso. exact: backward_interval_lxor_witness_empty Hc2. }
  (* [IsAlpha] would force the result ⊑ [[5,4]]; it computes to [[2,2]], and
     [[5,4]] is γ-empty ([5 > 4]), so that inclusion is false. *)
  have Hle' : (N 2, N 2) ⊑[itv] (N 5, N 4)
    by rewrite -backward_interval_lxor_hull_only; exact: Hle Hsub.
  move: Hle' => /is_includedP. simpl. done.
Qed.
