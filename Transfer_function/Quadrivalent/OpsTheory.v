Require Import Abstraction.
Require Import AbstractionCombination.
(* Qualified: [BackwardTheory.unary_spec] / [binary_spec] would otherwise
   shadow [Abstraction.v]'s. *)
Require BackwardTheory.
Require Import ssrbool ssreflect.
Require Import autoreflect.
Require Import QuadrivalentTheory.
Require Import Transfer_function.Quadrivalent.QuadrivalentOps.
Include QuadrivalentTheory.

(** Svaquadrivalent: extends a boolean lattice with boolean
    operations. All the operations are verified computationally,
    using boolean reflection of the Prop-predicates. *)
Module Concrete := Datatypes.

Lemma AutoReflect_unfold_set S P' b (c:bool) :
  AutoReflect (c ∈ S) b -> UnfoldSet (c ∈ S) P' -> AutoReflect P' b.
Proof.
  move=> Hr. case. move=> Hu. by apply: (equivP _ Hu).
Qed.
  
Global Hint Extern 0 (AutoReflect (_ ∈ _), _) =>
         class_apply AutoReflect_unfold_set : typeclass_instances.


(* TODO: use [Reflectable] (autoreflect.v) rather than [AutoReflect] here: the
   computation itself is irrelevant at this point. *)

(* Note: we could generalize to other decidable sets than (γ q). *)
Instance AutoReflect_collecting_forward (c:bool) f S1 inS1:
  (forall (x:bool), AutoReflect(x ∈ S1)(inS1 x)) ->
  AutoReflect(c ∈ collecting_forward f S1)
    (bool_exists (fun b => inS1 b && bool_eq (f b) c)).
Proof.
  move=> H1. rewrite /collecting_forward.
  (* We have to help a bit the instance search. *)
  eassert(AutoReflect(exists c1 : bool, c1 ∈ S1 /\ f c1 = c) _) by apply _.
  apply _.
Qed.

Instance AutoReflect_collecting_binary_forward (c0:bool) f  S2 inS2 S1 inS1:
  (forall (x:bool), AutoReflect(x ∈ S2)(inS2 x)) ->  
  (forall (x:bool), AutoReflect(x ∈ S1)(inS1 x)) ->
  AutoReflect(c0 ∈ collecting_binary_forward f S2 S1)
    (bool_exists (fun b : bool =>
                    bool_exists (fun b0 : bool =>
                                   [&& inS2 b, inS1 b0 & bool_eq (f b b0) c0] ))).
Proof.
  move=> H2 H1. rewrite /collecting_binary_forward.
  eassert(AutoReflect(exists c2 c1 : bool, c2 ∈ S2 /\ c1 ∈ S1 /\ f c2 c1 = c0) _) by apply _.
  apply _.
Qed.

Instance AutoReflect_collecting_backward (c:bool) f S1 inS1 S0 inS0:
  (forall (x:bool), AutoReflect(x ∈ S1)(inS1 x)) ->
  (forall (x:bool), AutoReflect(x ∈ S0)(inS0 x)) ->  
  AutoReflect(c ∈ collecting_backward f S1 S0)
    (bool_exists
       (fun b : bool => ([&& inS1 c, inS0 b & bool_eq (f c) b] ))).
Proof.
  move=> H1 H0.
  rewrite /collecting_backward.
  eassert(AutoReflect(exists c0 : bool, c ∈ S1 /\ c0 ∈ S0 /\ f c = c0) _) by apply _.
  apply _.
Qed.

Instance AutoReflect_collecting_binary_backward_left (c2:bool) f  S2 inS2 S1 inS1 S0 inS0:
  (forall (x:bool), AutoReflect(x ∈ S2)(inS2 x)) ->  
  (forall (x:bool), AutoReflect(x ∈ S1)(inS1 x)) ->
  (forall (x:bool), AutoReflect(x ∈ S0)(inS0 x)) ->
  AutoReflect(c2 ∈ collecting_binary_backward_left f S2 S1 S0)
    (bool_exists
       (fun b : bool => bool_exists (fun b0 : bool => [&& inS2 c2, inS1 b, inS0 b0 & bool_eq (f c2 b) b0] ))).
Proof.
  move=> H2 H1 H0. rewrite /collecting_binary_backward_left. 
  eassert(AutoReflect(exists c1 c0 : bool, c2 ∈ S2 /\ c1 ∈ S1 /\ c0 ∈ S0 /\ f c2 c1 = c0) _) by apply _.
  (* eassert(AutoReflect(c2 ∈ collecting_binary_backward_left f S2 S1 S0) _) by apply _. *)
  apply _.
Qed.


Instance AutoReflect_collecting_binary_backward_right (c1:bool) f  S2 inS2 S1 inS1 S0 inS0:
  (forall (x:bool), AutoReflect(x ∈ S2)(inS2 x)) ->  
  (forall (x:bool), AutoReflect(x ∈ S1)(inS1 x)) ->
  (forall (x:bool), AutoReflect(x ∈ S0)(inS0 x)) ->
  AutoReflect(c1 ∈ collecting_binary_backward_right f S2 S1 S0)
    (bool_exists
       (fun c2 : bool => bool_exists (fun c0 : bool => [&& inS2 c2, inS1 c1, inS0 c0 & bool_eq (f c2 c1) c0] ))).
Proof.
  move=> H2 H1 H0. rewrite /collecting_binary_backward_right.
  eassert(AutoReflect(exists c2 c0 : bool, c2 ∈ S2 /\ c1 ∈ S1 /\ c0 ∈ S0 /\ f c2 c1 = c0) _) by apply _.
  apply _.
Qed.




(** ** abs_negb *)

Lemma abs_negb_exact: unary_exact qv qv abs_negb
                        (collecting_forward Concrete.negb).
Proof.
  move=> q1.
  rewrite /ExactlyRepresents. unfold_set.
  move: q1.
  solve_with_autoreflect.
Qed.


Lemma backward_abs_negb_exact: binary_exact qv qv qv backward_abs_negb
                                 (collecting_backward Concrete.negb).
Proof.
  move=> a1 a0.
  rewrite /ExactlyRepresents. unfold_set.
  move: a1 a0.
  solve_with_autoreflect.
Qed.


(** * The low-level refinement interface.

    The generic packaging of [Backward.v] / [BackwardTheory.v] instantiated
    at [nbqv], exactly as [BackwardInterfaceTheory.v] instantiates it at
    [nbitv]. Every quadrivalent backward function is *exact*, so each of the
    four lands on [BackwardTheory.binary_exact] / [unary_exact], the
    strongest of the three interface statements.

    Two ingredients are needed per operation, and both are already proved
    above: the raw function is exact at γ, and it refines — it never grows
    its operand. The third, that the two backward sets are empty together, is
    generic ([collecting_binary_backward_empty_iff]). *)

Notation backward_qv_exact := (BackwardTheory.binary_exact (A2:=nbqv) (A1:=nbqv) (A0:=nbqv)).
Notation backward_qv_exact1 := (BackwardTheory.unary_exact (A1:=nbqv) (A0:=nbqv)).

(** Every backward function here refines the operand it is about, and does
    so unconditionally — the [QBottom] rows return [QBottom], which is below
    everything — so the non-bottomness of the operands is not needed and the
    obligation is a plain 64-case enumeration on the raw function. *)
Lemma backward_qv_lower_bound_l
  (b : quadrivalent -> quadrivalent -> quadrivalent -> quadrivalent) :
  (forall q2 q1 q0, is_included (b q2 q1 q0) q2) ->
  forall (a2 a1 a0 : nb_quadrivalent), b (`a2) (`a1) (`a0) ⊑[qv] (`a2).
Proof. move=> H a2 a1 a0. exact: (elimT (qv_sqsubseteqP _ _) (H _ _ _)). Qed.

Lemma backward_qv_lower_bound_r
  (b : quadrivalent -> quadrivalent -> quadrivalent -> quadrivalent) :
  (forall q2 q1 q0, is_included (b q2 q1 q0) q1) ->
  forall (a2 a1 a0 : nb_quadrivalent), b (`a2) (`a1) (`a0) ⊑[qv] (`a1).
Proof. move=> H a2 a1 a0. exact: (elimT (qv_sqsubseteqP _ _) (H _ _ _)). Qed.

Section Impl.
  Variables (bleft bright :
    nb_quadrivalent -> nb_quadrivalent -> nb_quadrivalent -> quadrivalent).
  Variables (FL FR : setop3 bool bool bool bool).

  Hypothesis Hempty : forall S2 S1 S0, FL S2 S1 S0 ⊆⊇ ∅ <-> FR S2 S1 S0 ⊆⊇ ∅.
  Hypothesis HleL : forall a2 a1 a0, bleft  a2 a1 a0 ⊑[qv] (`a2).
  Hypothesis HleR : forall a2 a1 a0, bright a2 a1 a0 ⊑[qv] (`a1).

  Lemma impl_backward_qv_exact :
    ternary_exact nbqv nbqv nbqv qv bleft  FL ->
    ternary_exact nbqv nbqv nbqv qv bright FR ->
    backward_qv_exact FL FR
      (fun a2 a1 a0 => hoist_qv a2 a1 (bleft a2 a1 a0) (bright a2 a1 a0)).
  Proof using Hempty HleL HleR.
    exact: (BackwardTheory.hoist_binary_exact (R2:=ad) (R1:=ad) (A0:=nbqv)
              (fun q => q <> QBottom) (fun q => q <> QBottom)
              (Subset.Transport.anti (R:=ad) (fun q => q <> QBottom))
              (Subset.Transport.anti (R:=ad) (fun q => q <> QBottom))
              to_non_bottom to_non_bottom to_non_bottom_spec to_non_bottom_spec
              qv_eqb qv_eqb qv_eqbP qv_eqbP
              bleft bright HleL HleR FL FR Hempty).
  Qed.
End Impl.

Lemma impl_backward_abs_negb_exact :
  backward_qv_exact1 (collecting_backward Concrete.negb) impl_backward_abs_negb.
Proof.
  have Heq : forall a1 a0, impl_backward_abs_negb a1 a0 =
                          hoist_qv_unary a1 (backward_abs_negb (`a1) (`a0)).
  { move=> [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_negb /hoist_qv_unary /Backward.hoist_unary
            /Backward.refinement /to_non_bottom /backward_abs_negb /abs_negb.
    case: q1 H1; case: q0 H0; simpl; try reflexivity; try congruence. }
  move=> a1 a0. rewrite (Heq a1 a0).
  apply: (BackwardTheory.hoist_unary_exact (R1:=ad) (A0:=nbqv) (fun q => q <> QBottom)
            (Subset.Transport.anti (R:=ad) (fun q => q <> QBottom))
            to_non_bottom to_non_bottom_spec
            qv_eqb qv_eqbP
            (fun a1 a0 => backward_abs_negb (`a1) (`a0))).
  - (* refines *) by move=> [q1 H1] [q0 H0] /=; apply/qv_sqsubseteqP; case: q1 H1; case: q0 H0.
  - (* exact at γ *) by move=> [q1 H1] [q0 H0]; exact: (backward_abs_negb_exact q1 q0).
Qed.

(** Abstract and. *)

Lemma abs_andb_exact: binary_exact qv qv qv abs_andb
                        (collecting_binary_forward Concrete.andb).
Proof.
  move => a2 a1. to_set. move: a2 a1. solve_with_autoreflect.
Qed.

Lemma backward_abs_andb_left_exact:
  ternary_exact qv qv qv qv backward_abs_andb_left
    (collecting_binary_backward_left andb).
Proof.
  move=> a2 a1 a0. to_set. move: a2 a1 a0.
  solve_with_autoreflect.
Qed.

Lemma backward_abs_andb_right_exact:
  ternary_exact qv qv qv qv backward_abs_andb_right
    (collecting_binary_backward_right andb).
Proof.
  move=> a2 a1 a0. to_set. move: a2 a1 a0. solve_with_autoreflect.
Qed.    

Lemma impl_backward_abs_andb_exact :
  backward_qv_exact
    (collecting_binary_backward_left andb) (collecting_binary_backward_right andb)
    impl_backward_abs_andb.
Proof.
  have Heq : forall a2 a1 a0, impl_backward_abs_andb a2 a1 a0 =
      hoist_qv a2 a1 (backward_abs_andb_left  (`a2) (`a1) (`a0))
                     (backward_abs_andb_right (`a2) (`a1) (`a0)).
  { move=> [q2 H2] [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_andb /hoist_qv /Backward.hoist_binary
            /Backward.refinement /to_non_bottom
            /backward_abs_andb_left /backward_abs_andb_right.
    case: q2 H2; case: q1 H1; case: q0 H0; simpl;
      try reflexivity; try congruence;
      try (case: (qv_eqb _ _) => [|]; case: (qv_eqb _ _) => [|];
           try reflexivity; try congruence). }
  move=> a2 a1 a0. rewrite (Heq a2 a1 a0).
  apply: (impl_backward_qv_exact
            (fun a2 a1 a0 => backward_abs_andb_left  (`a2) (`a1) (`a0))
            (fun a2 a1 a0 => backward_abs_andb_right (`a2) (`a1) (`a0)) _ _
            (@collecting_binary_backward_empty_iff _ _ _ andb)).
  - by apply: backward_qv_lower_bound_l => q2 q1 q0; case: q2; case: q1; case: q0.
  - by apply: backward_qv_lower_bound_r => q2 q1 q0; case: q2; case: q1; case: q0.
  - by move=> [q2 H2] [q1 H1] [q0 H0]; exact: (backward_abs_andb_left_exact q2 q1 q0).
  - by move=> [q2 H2] [q1 H1] [q0 H0]; exact: (backward_abs_andb_right_exact q2 q1 q0).
Qed.









Lemma abs_orb_exact: binary_exact qv qv qv abs_orb
                       (collecting_binary_forward Concrete.orb).
Proof.
  move => a2 a1. to_set. move: a2 a1. solve_with_autoreflect.
Qed.

Lemma backward_abs_orb_left_exact:
  ternary_exact qv qv qv qv backward_abs_orb_left
    (collecting_binary_backward_left orb).
Proof.
  move=> a2 a1 a0. to_set. move: a2 a1 a0. solve_with_autoreflect.
Qed.    

Lemma backward_abs_orb_right_exact:
  ternary_exact qv qv qv qv backward_abs_orb_right
    (collecting_binary_backward_right orb).
Proof.
    move=> a2 a1 a0. to_set. move: a2 a1 a0. solve_with_autoreflect.
Qed.    



Lemma impl_backward_abs_orb_exact :
  backward_qv_exact
    (collecting_binary_backward_left orb) (collecting_binary_backward_right orb)
    impl_backward_abs_orb.
Proof.
  have Heq : forall a2 a1 a0, impl_backward_abs_orb a2 a1 a0 =
      hoist_qv a2 a1 (backward_abs_orb_left  (`a2) (`a1) (`a0))
                     (backward_abs_orb_right (`a2) (`a1) (`a0)).
  { move=> [q2 H2] [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_orb /hoist_qv /Backward.hoist_binary
            /Backward.refinement /to_non_bottom
            /backward_abs_orb_left /backward_abs_orb_right.
    case: q2 H2; case: q1 H1; case: q0 H0; simpl;
      try reflexivity; try congruence;
      try (case: (qv_eqb _ _) => [|]; case: (qv_eqb _ _) => [|];
           try reflexivity; try congruence). }
  move=> a2 a1 a0. rewrite (Heq a2 a1 a0).
  apply: (impl_backward_qv_exact
            (fun a2 a1 a0 => backward_abs_orb_left  (`a2) (`a1) (`a0))
            (fun a2 a1 a0 => backward_abs_orb_right (`a2) (`a1) (`a0)) _ _
            (@collecting_binary_backward_empty_iff _ _ _ orb)).
  - by apply: backward_qv_lower_bound_l => q2 q1 q0; case: q2; case: q1; case: q0.
  - by apply: backward_qv_lower_bound_r => q2 q1 q0; case: q2; case: q1; case: q0.
  - by move=> [q2 H2] [q1 H1] [q0 H0]; exact: (backward_abs_orb_left_exact q2 q1 q0).
  - by move=> [q2 H2] [q1 H1] [q0 H0]; exact: (backward_abs_orb_right_exact q2 q1 q0).
Qed.

Lemma abs_xorb_exact: binary_exact qv qv qv abs_xorb
                        (collecting_binary_forward Concrete.xorb).
Proof.
  move => a2 a1. to_set. move: a2 a1. solve_with_autoreflect.
Qed.


Lemma backward_abs_xorb_left_exact:
  ternary_exact qv qv qv qv backward_abs_xorb_left
    (collecting_binary_backward_left xorb).
Proof.
    move=> a2 a1 a0. to_set. move: a2 a1 a0. solve_with_autoreflect.
Qed.    

Lemma backward_abs_xorb_right_exact:
  ternary_exact qv qv qv qv backward_abs_xorb_right
    (collecting_binary_backward_right xorb).
Proof.
  move=> a2 a1 a0. to_set. move: a2 a1 a0. solve_with_autoreflect.
Qed.    


Lemma impl_backward_abs_xorb_exact :
  backward_qv_exact
    (collecting_binary_backward_left xorb) (collecting_binary_backward_right xorb)
    impl_backward_abs_xorb.
Proof.
  have Heq : forall a2 a1 a0, impl_backward_abs_xorb a2 a1 a0 =
      hoist_qv a2 a1 (backward_abs_xorb_left  (`a2) (`a1) (`a0))
                     (backward_abs_xorb_right (`a2) (`a1) (`a0)).
  { move=> [q2 H2] [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_xorb /hoist_qv /Backward.hoist_binary
            /Backward.refinement /to_non_bottom
            /backward_abs_xorb_left /backward_abs_xorb_right.
    case: q2 H2; case: q1 H1; case: q0 H0; simpl;
      try reflexivity; try congruence;
      try (case: (qv_eqb _ _) => [|]; case: (qv_eqb _ _) => [|];
           try reflexivity; try congruence). }
  move=> a2 a1 a0. rewrite (Heq a2 a1 a0).
  apply: (impl_backward_qv_exact
            (fun a2 a1 a0 => backward_abs_xorb_left  (`a2) (`a1) (`a0))
            (fun a2 a1 a0 => backward_abs_xorb_right (`a2) (`a1) (`a0)) _ _
            (@collecting_binary_backward_empty_iff _ _ _ xorb)).
  - by apply: backward_qv_lower_bound_l => q2 q1 q0; case: q2; case: q1; case: q0.
  - by apply: backward_qv_lower_bound_r => q2 q1 q0; case: q2; case: q1; case: q0.
  - by move=> [q2 H2] [q1 H1] [q0 H0]; exact: (backward_abs_xorb_left_exact q2 q1 q0).
  - by move=> [q2 H2] [q1 H1] [q0 H0]; exact: (backward_abs_xorb_right_exact q2 q1 q0).
Qed.

