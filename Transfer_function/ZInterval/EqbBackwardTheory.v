(* EqbBackwardTheory.v - Backward (refinement) transfer function for [Z.eqb]
   on the ZInterval single-value abstraction.  The computational side is the
   [Z.eqb] section of [ZIntervalBackwardOps.v]; the forward direction is
   [EqbTheory.v].

   Three of the four cases are exact and none of them is arithmetic:

   - [QTrue] is [c2 = c1], so the refinement is the *meet* of the two
     operands, and the meet of intervals is exact ([itv_meetE]);
   - [QTop] learns nothing, and neither does [QFalse] when the other operand
     holds two or more values -- some element of it always differs from any
     given [c2] ([is_singleton_witness_not_x]);
   - [QFalse] against a *singleton* [{x}] is the one that bites: the solve set
     is [γ i2] with the single point [x] removed, and an interval cannot hold
     a hole.  The best answer is therefore
     [ZInterval.itv_remove_point], which only moves a bound when [x] *is* one
     ([most_precise_itv_remove_point], [ZIntervalTheory.v]).

   So [Z.eqb] is [best] and provably not [exact]
   ([backward_interval_eqb_not_exact]) -- the one place in the two comparisons
   where precision is lost, and lost for the structural reason rather than for
   want of a better formula.  Its neighbour [Z.leb] is exact throughout
   ([LeBackwardTheory.v]).

   As there, the result operand is a [nb_quadrivalent] rather than an
   [nb_interval], and the specification lives at [A0 := nbqv].

   STATUS:
   - eqb backward left/right: best
     ([backward_interval_eqb_{left,right}_best]), not exact
     ([backward_interval_eqb_not_exact]);
   - packaged: [impl_backward_interval_eqb_most_precise]. *)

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
Require Import Transfer_function.ZInterval.ZIntervalBackwardOps.
Require Import Transfer_function.ZInterval.BackwardInterface.
Require Import Transfer_function.ZInterval.BackwardInterfaceTheory.
Import ZIntervalBackwardOps.Private.

Open Scope Z_scope.
Generalizable All Variables.

(** * Bestness, one quadrivalent at a time.

    [QBottom] is ruled out by [nb_quadrivalent] rather than reasoned about,
    which is what the [//=] after the case split discharges. *)

Theorem backward_interval_eqb_left_best :
  ternary_best nbitv nbitv nbqv itv backward_interval_eqb_left
    (collecting_binary_backward_left Z.eqb).
Proof.
  move=> [i2 H2] [i1 H1] q0.
  rewrite /backward_interval_eqb_left.
  case: q0 => [[|||] Hq0] //=; rewrite /solve_eqb_left /=.
  - (* [QTrue]: the meet, and exact. *)
    apply: exact_is_most_precise.
    rewrite /ExactlyRepresents /refine_by /=.
    apply/propset_equiv_iff => c2. rewrite itv_meetE.
    unfold_set. split.
    + move=> [Hc2 Hc1]. exists c2; exists true.
      repeat split=> //. by apply/Z.eqb_eq.
    + move=> [c1 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
      move: Hc0 => /= Hc0. rewrite Hc0 in Heq.
      have E : c2 = c1 by apply/Z.eqb_eq.
      subst c1. by split.
  - (* [QFalse]. *)
    case E : (ZInterval.is_singleton i1) => [x|].
    + (* The other operand is [{x}]: the solve set is [γ i2] minus a point,
         and only the hull of that survives. *)
      have Hspec : forall z, z ∈ γ[itv] i1 <-> z = x.
      { move: E. case: i1 H1 => [l1 h1] H1 /= E.
        exact: (proj1 (is_singleton_spec l1 h1 x) E). }
      apply: (most_precise_set_equiv (A:=itv) _ {[z | z ∈ γ[itv] i2 /\ z <> x]}).
      * apply/propset_equiv_iff => c2. unfold_set. split.
        -- move=> [Hc2 Hne]. exists x; exists false.
           split=> //. split; first by apply/Hspec.
           split=> //. by apply/Z.eqb_neq.
        -- move=> [c1 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
           move: Hc0 => /= Hc0. rewrite Hc0 in Heq.
           move: Heq => /Z.eqb_neq Hne. split=> //.
           by move: (proj1 (Hspec c1) Hc1) => ?; subst c1.
      * apply: (most_precise_gamma_equiv (A:=itv) (ZInterval.itv_remove_point i2 x)).
        -- exact: (refine_by_gamma_eq (exist _ i2 H2) _
                     (fun z => itv_remove_point_gamma_sub i2 x z)).
        -- exact: most_precise_itv_remove_point.
    + (* Two or more values on the other side: every [c2] has a partner that
         differs from it, so nothing is learned, exactly. *)
      apply: exact_is_most_precise.
      rewrite /ExactlyRepresents /refine_by /=.
      apply/propset_equiv_iff => c2. rewrite itv_meetE.
      move: E. case: i1 H1 => [l1 h1] H1 E.
      unfold_set. split.
      * move=> [Hc2 _].
        have [c1 [Hc1 Hne]] := is_singleton_witness_not_x l1 h1 c2 H1
                                 ltac:(rewrite E; discriminate).
        exists c1; exists false. split=> //. split=> //. split=> //.
        by apply/Z.eqb_neq; lia.
      * move=> [c1 [c0 [Hc2 _]]]. by split.
  - (* [QTop]: nothing is learned, and the operands' non-bottomness is what
       makes that exact rather than merely sound. *)
    apply: exact_is_most_precise.
    rewrite /ExactlyRepresents /refine_by /=.
    apply/propset_equiv_iff => c2. rewrite itv_meetE.
    unfold_set. split.
    + move=> [Hc2 _].
      have [c1 Hc1] := proj1 (non_bottom_non_empty i1) H1.
      exists c1; exists (Z.eqb c2 c1). by repeat split.
    + move=> [c1 [c0 [Hc2 _]]]. by split.
Qed.

(** [Z.eqb] is commutative, so the right refinement is the left one on the
    swapped operands -- which is how [solve_eqb_right] is defined, so the two
    functions are equal on the nose and only the collecting sets have to be
    swapped back. *)
Theorem backward_interval_eqb_right_best :
  ternary_best nbitv nbitv nbqv itv backward_interval_eqb_right
    (collecting_binary_backward_right Z.eqb).
Proof.
  move=> i2 i1 q0.
  apply: (most_precise_set_equiv (A:=itv) _
            (collecting_binary_backward_left Z.eqb
               (γ[nbitv] i1) (γ[nbitv] i2) (γ[nbqv] q0))).
  - exact: (collecting_binary_backward_left_comm Z.eqb Z.eqb_sym _ _ _).
  - exact: (backward_interval_eqb_left_best i1 i2 q0).
Qed.

(** * Through the packaged interface. *)

Lemma impl_backward_interval_eqb_most_precise :
  backward_itv_qv_most_precise
    (collecting_binary_backward_left Z.eqb) (collecting_binary_backward_right Z.eqb)
    impl_backward_interval_eqb.
Proof.
  move=> i2 i1 q0.
  rewrite /impl_backward_interval_eqb impl_backward_itv_solve_eq. move: i2 i1 q0.
  apply: (impl_backward_itv_most_precise nbqv
            (fun i2 i1 q0 => refine_by i2 (solve_eqb_left i2 i1 q0))
            (fun i2 i1 q0 => refine_by i1 (solve_eqb_right i2 i1 q0)) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.eqb));
    try (move=> i2 i1 q0; exact: itv_meet_lower_bound_l).
  - exact: backward_interval_eqb_left_best.
  - exact: backward_interval_eqb_right_best.
Qed.

(** * Best is the ceiling: the hole is really lost.

    [i2 = [0,2]] against [i1 = {1}] with the result known [false].  The solve
    set is [{0,2}]; the answer is [[0,2]], because [1] is strictly inside and
    no interval excludes it.  [MostPrecise] holds -- [[0,2]] is the hull of
    [{0,2}] -- and [ExactlyRepresents] cannot. *)

Local Definition nbI (i : interval) (H : non_bottom i) : nb_interval := exist _ i H.
Local Notation nb i := (nbI i ltac:(by simpl; try lia)) (only parsing).

Local Definition eqb_ne_i2 : nb_interval := nb (WithTop.NotTop 0, WithTop.NotTop 2).
Local Definition eqb_ne_i1 : nb_interval := nb (WithTop.NotTop 1, WithTop.NotTop 1).

Example backward_interval_eqb_not_exact :
  ~ ExactlyRepresents (A:=itv)
      (backward_interval_eqb_left eqb_ne_i2 eqb_ne_i1 nb_qfalse)
      (collecting_binary_backward_left Z.eqb
         (γ[nbitv] eqb_ne_i2) (γ[nbitv] eqb_ne_i1) (γ[nbqv] nb_qfalse)).
Proof.
  move=> H.
  have Hans : backward_interval_eqb_left eqb_ne_i2 eqb_ne_i1 nb_qfalse
              = (WithTop.NotTop 0, WithTop.NotTop 2) by vm_compute.
  have H1 : 1 ∈ γ[itv] (backward_interval_eqb_left eqb_ne_i2 eqb_ne_i1 nb_qfalse)
    by rewrite Hans; apply/itv_gammaP.
  move: (proj1 H 1 H1). unfold_set => -[c1 [c0 [Hc2 [Hc1 [Hc0 Heq]]]]].
  move: Hc1 Hc0 Heq. rewrite /eqb_ne_i2 /eqb_ne_i1 /nbI /=.
  unfold_set => Hc1 Hc0 Heq.
  have E : c1 = 1 by lia.
  subst c1 c0. by move: Heq.
Qed.
