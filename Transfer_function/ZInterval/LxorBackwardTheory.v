(* LxorBackwardTheory.v - Backward (refinement) transfer function for [Z.lxor]
   on the ZInterval single-value abstraction.

   This is the derivation of [AddBackwardTheory.v], stopped one step short of
   its conclusion. [Z.lxor] is its own inverse in each argument, so the
   backward collecting semantics splits into "incoming set ∩ forward image of
   the inverse" ([collecting_binary_backward_left_inverse]) — the invertible
   case, not the solver case that [Z.mul] and [Z.quot] are stuck in. What does
   *not* follow is exactness: backward add is exact because [interval_sub] is,
   and [interval_lxor] is only *best*, the image of [Z.lxor] over two intervals
   having holes.

   So the solve step is best for free: it is [interval_lxor] itself, and
   [interval_lxor_best] already says so. All the loss is in the final meet,
   which is the structural gap of [MulBackwardTheory.v] —
   [hull(γ i2 ∩ hull T) ≠ hull(γ i2 ∩ T)] for a non-convex [T]. Unlike mul,
   that gap is the *only* one here; there is no [Z.lxor] analogue of the
   divisibility loss.

   Nothing of this transfers to [Z.land] or [Z.lor]: neither is invertible,
   and their solve sets are not forward images of anything already defined.

   STATUS:
   - lxor backward left/right: sound
     ([backward_interval_lxor_{left,right}_sound]), with a *best* solve step
     ([interval_lxor_solve_left_best]);
   - not exact and not best ([backward_interval_lxor_not_{exact,best}]);
   - available through the packaged refinement interface
     ([impl_backward_interval_lxor_overapproximation]). *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Quadrivalent.
From Stdlib Require Import Lia.
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.ZIntervalOps.
Require Import Transfer_function.ZInterval.ZIntervalBackwardOps.
Require Import Transfer_function.ZInterval.BitwiseOps.
Require Import Transfer_function.ZInterval.BitwiseTheory.
Require Import Transfer_function.ZInterval.BackwardInterfaceTheory.
Open Scope Z_scope.
Generalizable All Variables.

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
    the forward image of [Z.lxor] over [S0 × S1], which [interval_lxor_alpha]
    abstracts as well as an interval can. Nothing sharper can be returned
    here: a congruence or known-bits refinement of backward lxor has to act on
    the meet below, not on this step. *)

Lemma interval_lxor_solve_left_alpha (i1 i0 : interval) :
  non_bottom i1 -> non_bottom i0 ->
  IsAlpha (A:=itv) (interval_lxor i0 i1)
    (collecting_binary_solve_left Z.lxor (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hnb1 Hnb0.
  apply: (is_alpha_set_equiv (A:=itv) _
            (collecting_binary_forward Z.lxor (γ[itv] i0) (γ[itv] i1))).
  - symmetry.
    exact: (collecting_binary_solve_left_inverse Z.lxor Z.lxor Zlxor_inverse_left).
  - exact: (interval_lxor_alpha i0 i1 Hnb0 Hnb1).
Qed.

Lemma interval_lxor_solve_left_best (i1 i0 : interval) :
  non_bottom i1 -> non_bottom i0 ->
  BestAbstraction (A:=itv) (interval_lxor i0 i1)
    (collecting_binary_solve_left Z.lxor (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hnb1 Hnb0.
  apply: is_alpha_is_best_abstraction. exact: interval_lxor_solve_left_alpha.
Qed.


(** * Backward [Z.lxor].

    The generic step is [backward_binary_left_sound_of_solver]: a solve set
    that over-approximates, and a meet that over-approximates the
    intersection. Both are in hand — the first as the [Overapproximates]
    consequence of the [IsAlpha] above, the second as [itv_meet_exact].

    The *exact* version of the same step
    ([backward_binary_left_exact_of_inverse], which backward add uses) is out
    of reach: it wants the abstract forward transfer function of the inverse
    to be exact, and [interval_lxor] is not. *)

Lemma backward_interval_lxor_left_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_lxor_left
    (collecting_binary_backward_left Z.lxor).
Proof.
  (* [γ[nbitv]] only reduces to [γ[itv]] on an explicit pair. *)
  move=> [i2 H2] [i1 H1] [i0 H0].
  exact: (backward_binary_left_sound_of_solver itv itv itv Z.lxor
            (fun a1 a0 => interval_lxor a0 a1) ZInterval.meet
            (fun a b => proj2 (itv_meet_exact a b))
            i2 i1 i0
            (is_alpha_overapproximates _ _
               (interval_lxor_solve_left_alpha i1 i0 H1 H0))).
Qed.

(** The right refinement is the left one on the swapped operands; the only
    thing to check is that the two collecting semantics agree, which is
    [collecting_binary_backward_left_comm] at [Z.lxor_comm]. *)
Lemma backward_interval_lxor_right_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_lxor_right
    (collecting_binary_backward_right Z.lxor).
Proof.
  move=> i2 i1 i0.
  rewrite /Overapproximates
    -(collecting_binary_backward_left_comm Z.lxor Z.lxor_comm
        (γ[nbitv] i1) (γ[nbitv] i2) (γ[nbitv] i0)).
  exact: (backward_interval_lxor_left_sound i1 i2 i0).
Qed.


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


(** * The low-level refinement interface.

    Both refinements are a meet, so the "never grows the operand" side of the
    interface is the generic one — including on the right, which is the left
    refinement on the swapped operands and therefore meets with [i1]. *)

Lemma backward_interval_lxor_left_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_lxor_left i2 i1 i0 ⊑[itv] (`i2).
Proof. exact: itv_meet_lower_bound_l. Qed.

Lemma backward_interval_lxor_right_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_lxor_right i2 i1 i0 ⊑[itv] (`i1).
Proof. exact: itv_meet_lower_bound_l. Qed.

(** Sound, and provably not best ([backward_interval_lxor_not_best] above),
    so [_overapproximation] is the strongest form available. *)
Lemma impl_backward_interval_lxor_overapproximation :
  backward_itv_overapproximation
    (collecting_binary_backward_left Z.lxor) (collecting_binary_backward_right Z.lxor)
    impl_backward_interval_lxor.
Proof.
  (* The interface is stated on the solve sets; [impl_backward_itv_solve_eq]
     ([BackwardInterfaceTheory.v]) turns it back into the meet the
     [ternary_*] lemmas below are about. *)
  move=> i2 i1 i0.
  rewrite /impl_backward_interval_lxor impl_backward_itv_solve_eq. move: i2 i1 i0.
  apply: (impl_backward_itv_overapproximation nbitv
            backward_interval_lxor_left backward_interval_lxor_right _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.lxor)).
  - exact: backward_interval_lxor_left_lower_bound.
  - exact: backward_interval_lxor_right_lower_bound.
  - exact: backward_interval_lxor_left_sound.
  - exact: backward_interval_lxor_right_sound.
Qed.


(** * The interface at work. *)

(** [x ^ [3,3] = [7,9]] pins [x] to [[4,11]]. The true set is [{4,10,11}]; the
    interval keeps its hull, and the right operand learns nothing. *)
Example backward_lxor_refines :
  view (impl_backward_interval_lxor (nb itv_top) (nb (N 3, N 3)) (nb (N 7, N 9)))
  = Some (Some (N 4, N 11), None).
Proof. reflexivity. Qed.

(** Contradiction detection: [2 ^ 1 = 3], never [0]. Both components are
    γ-empty, and the interface reports that once. *)
Example backward_lxor_detects_contradiction :
  impl_backward_interval_lxor (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 0))
  = WithBottom.Bot.
Proof. reflexivity. Qed.

(** Signs come out of the forward theory unchanged: [x ^ y = -1] with
    [y ∈ [0,7]] forces [x] negative, and [x = Z.lnot y ∈ [-8,-1]]. *)
Example backward_lxor_sign :
  view (impl_backward_interval_lxor (nb itv_top) (nb (N 0, N 7)) (nb (N (-1), N (-1))))
  = Some (Some (N (-8), N (-1)), None).
Proof. reflexivity. Qed.

(** The hole the meet cannot see, at the interface: the answer is ⊥, and
    nothing at all is learned. Cf. [backward_interval_lxor_not_best]. *)
Example backward_lxor_hull_only_learns_nothing :
  view (impl_backward_interval_lxor (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2)))
  = Some (None, None).
Proof. reflexivity. Qed.
