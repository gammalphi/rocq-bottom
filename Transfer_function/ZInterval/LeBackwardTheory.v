(* LeBackwardTheory.v - Backward (refinement) transfer function for [Z.leb]
   on the ZInterval single-value abstraction.  The computational side is the
   [Z.leb] section of [ZIntervalBackwardOps.v]; the forward direction is
   [LeTheory.v].

   [Z.leb] is the easiest backward step in the development, and for a reason
   worth naming: [c2 <= c1] is a *monotone* two-variable constraint, so each
   projection of its solution set is already an interval and each of its
   points is realised by an explicit partner -- [max(c2, l1)] for a [c2] that
   must be below something, [min(c2 - 1, h1)] for one that must be above.
   There is no hull to take, hence no precision to lose, hence [exact] rather
   than merely [best].

   The one thing that is not shared with the arithmetic operations is the
   *type*: the result of a comparison is a [quadrivalent], not an interval, so
   the third operand is a [nb_quadrivalent] and the specification lives at
   [A0 := nbqv].  That is what [impl_backward_itv]'s type parameter and
   [BackwardInterfaceTheory.v]'s [Section ImplGen] are for.

   STATUS:
   - leb backward left/right: exact
     ([backward_interval_leb_{left,right}_exact]), stated as [ternary_exact]
     on [nbitv] operands against an [nbqv] result;
   - packaged: [impl_backward_interval_leb_exact]. *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Quadrivalent QuadrivalentTheory.
From Stdlib Require Import Lia.
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.ZIntervalOps.
Require Import Transfer_function.ZInterval.LeTheory. (* [ltb_neg] *)
Require Import Transfer_function.Quadrivalent.QuadrivalentOps. (* [nb_abs_negb] *)
Require Transfer_function.Quadrivalent.OpsTheory. (* the [negb] dualities *)
Require Import Transfer_function.ZInterval.ZIntervalBackwardOps.
Require Import Transfer_function.ZInterval.BackwardInterface.
Require Import Transfer_function.ZInterval.BackwardInterfaceTheory.
Import ZIntervalBackwardOps.Private.

Open Scope Z_scope.
Generalizable All Variables.

(** * The four witnesses.

    All the content of the file.  Each says that one side of the constraint
    is decided by *one* bound of the other operand, and -- the half that makes
    the result exact rather than sound -- that every point the bound admits
    has a partner in the operand.

    The partner is different in each case, and each is the extreme that is
    still legal: the operand's own bound when that works, and a clamp of the
    candidate when the bound is absent. *)

Lemma leb_true_witness (i1 : nb_interval) (c2 : Z) :
  (exists c1, c1 ∈ γ[itv] (`i1) /\ c2 <= c1)
  <-> c2 ∈ γ[itv] (WithTop.Top, snd (`i1)).
Proof.
  case: i1 => [[[|l1] [|h1]] Hnb]; move: Hnb => /= Hnb;
    rewrite /=; unfold_set; split;
    try (by move=> [c1 [Hc1 Hle]]; lia).
  all: move=> Hc2.
  all: first [ (exists h1; repeat split; lia)
             | (exists (Z.max c2 l1); repeat split; lia)
             | (exists c2; repeat split; lia) ].
Qed.

Lemma leb_false_witness (i1 : nb_interval) (c2 : Z) :
  (exists c1, c1 ∈ γ[itv] (`i1) /\ c1 < c2)
  <-> c2 ∈ γ[itv] (bound_succ (fst (`i1)), WithTop.Top).
Proof.
  case: i1 => [[[|l1] [|h1]] Hnb]; move: Hnb => /= Hnb;
    rewrite /= /bound_succ /=; unfold_set; split;
    try (by move=> [c1 [Hc1 Hle]]; lia).
  all: move=> Hc2.
  all: first [ (exists l1; repeat split; lia)
             | (exists (Z.min (c2 - 1) h1); repeat split; lia)
             | (exists (c2 - 1); repeat split; lia) ].
Qed.

Lemma leb_ge_witness (i2 : nb_interval) (c1 : Z) :
  (exists c2, c2 ∈ γ[itv] (`i2) /\ c2 <= c1)
  <-> c1 ∈ γ[itv] (fst (`i2), WithTop.Top).
Proof.
  case: i2 => [[[|l2] [|h2]] Hnb]; move: Hnb => /= Hnb;
    rewrite /=; unfold_set; split;
    try (by move=> [c2 [Hc2 Hle]]; lia).
  all: move=> Hc1.
  all: first [ (exists l2; repeat split; lia)
             | (exists (Z.min c1 h2); repeat split; lia)
             | (exists c1; repeat split; lia) ].
Qed.

Lemma leb_lt_witness (i2 : nb_interval) (c1 : Z) :
  (exists c2, c2 ∈ γ[itv] (`i2) /\ c1 < c2)
  <-> c1 ∈ γ[itv] (WithTop.Top, bound_pred (snd (`i2))).
Proof.
  case: i2 => [[[|l2] [|h2]] Hnb]; move: Hnb => /= Hnb;
    rewrite /= /bound_pred /=; unfold_set; split;
    try (by move=> [c2 [Hc2 Hle]]; lia).
  all: move=> Hc1.
  all: first [ (exists h2; repeat split; lia)
             | (exists (Z.max (c1 + 1) l2); repeat split; lia)
             | (exists (c1 + 1); repeat split; lia) ].
Qed.

(** * The solve sets are the solve sets.

    Three cases each, and [QBottom] is ruled out by [nb_quadrivalent] rather
    than reasoned about.  [QTop] is the one that needs the operands'
    non-bottomness: "some boolean is admissible" is only informative because
    the other operand has *some* element to compare against. *)

Lemma solve_leb_left_gamma (i2 i1 : nb_interval) (q0 : nb_quadrivalent) (c2 : Z) :
  c2 ∈ γ[itv] (solve_leb_left i2 i1 q0)
  <-> exists c1 c0, c1 ∈ γ[itv] (`i1) /\ c0 ∈ γ[qv] (`q0) /\ Z.leb c2 c1 = c0.
Proof.
  case: q0 => [[|||] Hq0] //=; rewrite /solve_leb_left /=.
  - rewrite -leb_true_witness. split.
    + move=> [c1 [Hc1 Hle]]. exists c1, true.
      by split; [ | split; [apply/in_QTrue_iff | apply/Z.leb_le]].
    + move=> [c1 [c0 [Hc1 [Hc0 Heq]]]].
      have E : c0 = true by apply/in_QTrue_iff.
      rewrite E in Heq.
      exists c1. by split; [ | apply/Z.leb_le].
  - rewrite -leb_false_witness. split.
    + move=> [c1 [Hc1 Hlt]]. exists c1, false.
      split=> //. split; first by apply/in_QFalse_iff.
      by apply/Z.leb_gt.
    + move=> [c1 [c0 [Hc1 [Hc0 Heq]]]].
      have E : c0 = false by apply/in_QFalse_iff.
      rewrite E in Heq.
      exists c1. split=> //. by apply/Z.leb_gt.
  - split.
    + move=> _. case: i1 => [i1 H1].
      have [c1 Hc1] := proj1 (non_bottom_non_empty i1) H1.
      by exists c1, (Z.leb c2 c1); split; [ | split; [apply/in_QTop_iff | ]].
    + by move=> _; unfold_set.
Qed.

Lemma solve_leb_right_gamma (i2 i1 : nb_interval) (q0 : nb_quadrivalent) (c1 : Z) :
  c1 ∈ γ[itv] (solve_leb_right i2 i1 q0)
  <-> exists c2 c0, c2 ∈ γ[itv] (`i2) /\ c0 ∈ γ[qv] (`q0) /\ Z.leb c2 c1 = c0.
Proof.
  case: q0 => [[|||] Hq0] //=; rewrite /solve_leb_right /=.
  - rewrite -leb_ge_witness. split.
    + move=> [c2 [Hc2 Hle]]. exists c2, true.
      by split; [ | split; [apply/in_QTrue_iff | apply/Z.leb_le]].
    + move=> [c2 [c0 [Hc2 [Hc0 Heq]]]].
      have E : c0 = true by apply/in_QTrue_iff.
      rewrite E in Heq.
      exists c2. by split; [ | apply/Z.leb_le].
  - rewrite -leb_lt_witness. split.
    + move=> [c2 [Hc2 Hlt]]. exists c2, false.
      split=> //. split; first by apply/in_QFalse_iff.
      by apply/Z.leb_gt.
    + move=> [c2 [c0 [Hc2 [Hc0 Heq]]]].
      have E : c0 = false by apply/in_QFalse_iff.
      rewrite E in Heq.
      exists c2. split=> //. by apply/Z.leb_gt.
  - split.
    + move=> _. case: i2 => [i2 H2].
      have [c2 Hc2] := proj1 (non_bottom_non_empty i2) H2.
      by exists c2, (Z.leb c2 c1); split; [ | split; [apply/in_QTop_iff | ]].
    + by move=> _; unfold_set.
Qed.

(** * Exactness.

    The meet with the operand is what turns "the solve set" into "the backward
    set": the latter is the former intersected with the operand, and
    [itv_meetE] says the meet's γ is that intersection on the nose. *)

Theorem backward_interval_leb_left_exact :
  ternary_exact nbitv nbitv nbqv itv backward_interval_leb_left
    (collecting_binary_backward_left Z.leb).
Proof.
  move=> i2 i1 q0.
  rewrite /ExactlyRepresents. apply/propset_equiv_iff => c2.
  rewrite /backward_interval_leb_left /refine_by itv_meetE
          (solve_leb_left_gamma i2 i1 q0 c2).
  case: i2 => [i2 H2]; case: i1 => [i1 H1]; case: q0 => [q0 Hq0].
  unfold_set. split.
  - move=> [Hc2 [c1 [c0 [Hc1 [Hc0 Heq]]]]]. exists c1; exists c0. by [].
  - move=> [c1 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]]. split=> //. exists c1; exists c0. by [].
Qed.

Theorem backward_interval_leb_right_exact :
  ternary_exact nbitv nbitv nbqv itv backward_interval_leb_right
    (collecting_binary_backward_right Z.leb).
Proof.
  move=> i2 i1 q0.
  rewrite /ExactlyRepresents. apply/propset_equiv_iff => c1.
  rewrite /backward_interval_leb_right /refine_by itv_meetE
          (solve_leb_right_gamma i2 i1 q0 c1).
  case: i2 => [i2 H2]; case: i1 => [i1 H1]; case: q0 => [q0 Hq0].
  unfold_set. split.
  - move=> [Hc1 [c2 [c0 [Hc2 [Hc0 Heq]]]]]. exists c2; exists c0. by [].
  - move=> [c2 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]]. split=> //. exists c2; exists c0. by [].
Qed.

(** * Through the packaged interface. *)

Lemma impl_backward_interval_leb_exact :
  backward_itv_qv_exact
    (collecting_binary_backward_left Z.leb) (collecting_binary_backward_right Z.leb)
    impl_backward_interval_leb.
Proof.
  move=> i2 i1 q0.
  rewrite /impl_backward_interval_leb impl_backward_itv_solve_eq. move: i2 i1 q0.
  apply: (impl_backward_itv_exact nbqv
            (fun i2 i1 q0 => refine_by i2 (solve_leb_left i2 i1 q0))
            (fun i2 i1 q0 => refine_by i1 (solve_leb_right i2 i1 q0)) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.leb));
    try (move=> i2 i1 q0; exact: itv_meet_lower_bound_l).
  - exact: backward_interval_leb_left_exact.
  - exact: backward_interval_leb_right_exact.
Qed.


(** * Backward [Z.ltb], as [Z.leb] under negation.

    [Z.ltb c2 c1 = negb (Z.leb c1 c2)], and that is the whole proof:
    [collecting_binary_backward_{left,right}_negb_dual] ([OpsTheory.v]) turns
    the collecting semantics of [<] into the collecting semantics of [<=] with
    the operands swapped and the result negated, and the [Z.leb] theorems
    above discharge what is left. No case analysis on the quadrivalent
    survives at all: the one piece of real content, that the abstract negation
    is exact, is [abs_negb_exact], and [nb_abs_negb_mem] is it read through γ.

    So [<] is exact for the same reason [<=] is, not by a separate argument --
    which is also why a client must route [<] through here rather than encode
    it, [c2 <= c1 - 1] having no bound arithmetic at [Top]. *)

Theorem backward_interval_ltb_left_exact :
  ternary_exact nbitv nbitv nbqv itv backward_interval_ltb_left
    (collecting_binary_backward_left Z.ltb).
Proof.
  move=> i2 i1 q0.
  apply: (exactly_represents_set_equiv _
            (collecting_binary_backward_right Z.leb
               (γ[nbitv] i1) (γ[nbitv] i2) (γ[nbqv] (nb_abs_negb q0)))).
  - symmetry.
    exact: (OpsTheory.collecting_binary_backward_left_negb_dual Z.ltb Z.leb ltb_neg
              _ _ _ _ (OpsTheory.nb_abs_negb_mem q0)).
  - exact: (backward_interval_leb_right_exact i1 i2 (nb_abs_negb q0)).
Qed.

Theorem backward_interval_ltb_right_exact :
  ternary_exact nbitv nbitv nbqv itv backward_interval_ltb_right
    (collecting_binary_backward_right Z.ltb).
Proof.
  move=> i2 i1 q0.
  apply: (exactly_represents_set_equiv _
            (collecting_binary_backward_left Z.leb
               (γ[nbitv] i1) (γ[nbitv] i2) (γ[nbqv] (nb_abs_negb q0)))).
  - symmetry.
    exact: (OpsTheory.collecting_binary_backward_right_negb_dual Z.ltb Z.leb ltb_neg
              _ _ _ _ (OpsTheory.nb_abs_negb_mem q0)).
  - exact: (backward_interval_leb_left_exact i1 i2 (nb_abs_negb q0)).
Qed.

Lemma impl_backward_interval_ltb_exact :
  backward_itv_qv_exact
    (collecting_binary_backward_left Z.ltb) (collecting_binary_backward_right Z.ltb)
    impl_backward_interval_ltb.
Proof.
  move=> i2 i1 q0.
  rewrite /impl_backward_interval_ltb impl_backward_itv_solve_eq. move: i2 i1 q0.
  apply: (impl_backward_itv_exact nbqv
            (fun i2 i1 q0 => refine_by i2 (solve_ltb_left i2 i1 q0))
            (fun i2 i1 q0 => refine_by i1 (solve_ltb_right i2 i1 q0)) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.ltb));
    try (move=> i2 i1 q0; exact: itv_meet_lower_bound_l).
  - exact: backward_interval_ltb_left_exact.
  - exact: backward_interval_ltb_right_exact.
Qed.
