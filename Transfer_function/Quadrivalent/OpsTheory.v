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

    Two steps, and only one of them is generic. [BackwardTheory.pair_spec]
    pairs two operand answers and hoists [Bot] out; producing one operand's
    answer needs a γ-emptiness test and a comparison of the operand with its
    refinement, and both are the quadrivalent domain's. [operand_result_qv]
    below is that step, and it is the exact counterpart of ZInterval's
    [operand_result] ([BackwardInterfaceTheory.v]).

    Every quadrivalent backward function is *exact*, so each of the four
    lands on [BackwardTheory.binary_exact] / [unary_exact], the strongest of
    the three interface statements.

    Two ingredients are needed per operation, and both are already proved
    above: the raw function is exact at γ, and it refines — it never grows
    its operand. The third, that the two backward sets are empty together, is
    generic ([collecting_binary_backward_empty_iff]). *)

Notation backward_qv_exact := (BackwardTheory.binary_exact (A2:=nbqv) (A1:=nbqv) (A0:=nbqv)).
Notation backward_qv_exact1 := (BackwardTheory.unary_exact (A1:=nbqv) (A0:=nbqv)).

(** Proof by "symbolic execution" on every path: split every [match] the goal
    is stuck on, remember which branch was taken, and use the recorded
    equations to kill the branches that cannot occur — including, here, the
    rows where an operand is [QBottom], which the [q <> QBottom] hypotheses
    of [nb_quadrivalent] rule out. On a four-element domain that is a
    complete decision procedure for the shape of a backward answer, which is
    what the [Heq] lemmas below need and what a hand-written case list would
    have to spell out three times over. *)
Ltac symbolic_run :=
  repeat (
      match goal with
      | |- context [match ?x with _ => _ end] => destruct x eqn:?
      | H : _ = _ |- _ => try injection H as H; try congruence; try subst
      end;
      simpl in *;
      try congruence;
      try done
    ).

(** One operand's answer, from the quadrivalent it was refined to.

    The progress test compares by *order*, not by structural equality: a
    [false] from [is_included] is [¬ (`a ⊑ r)] on the nose, which is the half
    of [⊏] the interface promises. Deciding [r = `a] with [qv_eqb] instead
    would leave that half to be recovered from [r <> `a], which takes
    antisymmetry of [⊑[qv]]. Both are a direct match on sixteen pairs, so the
    order test is free. *)
Definition operand_result_qv (a : nb_quadrivalent) (r : quadrivalent) : qv_result1 :=
  match to_non_bottom r with
  | Some b => WithBottom.NotBot (if is_included (`a) r then None else Some b)
  | None => WithBottom.Bot
  end.

Lemma operand_result_qv_exact (a : nb_quadrivalent) (r : quadrivalent) (S : ℘ bool) :
  r ⊑[qv] (`a) -> ExactlyRepresents (A:=qv) r S ->
  BackwardTheory.result_spec (ExactlyRepresents (A:=nbqv)) (operand_result_qv a r) a S.
Proof.
  case: a => q Hq /= Hle Hrel. rewrite /operand_result_qv.
  move: (to_non_bottom_spec r).
  case: (to_non_bottom r) => [[b Hb]|] Hbe; last first.
  { exact (empty_overapproximation_is_empty (A:=qv) r S
             (Exactly_represents_overapproximates (A:=qv) r S) Hbe). }
  simpl in Hbe. subst b.
  case Hinc: (is_included q r).
  - (* [q ⊑ r] and [r ⊑ q]: nothing was learned. *)
    have Hqr : q ⊑[qv] r := elimT (qv_sqsubseteqP _ _) Hinc.
    have Hg : γ[qv] r ⊆⊇ γ[qv] q := ad_equiv_proper qv r q (conj Hle Hqr).
    by split=> //; exact: (exactly_represents_gamma_equiv (A:=qv) r q S Hg Hrel).
  - (* [q ⋢ r]: a strict refinement, and the failed test *is* its second half. *)
    split; first exact: Hrel.
    split; first exact: Hle.
    by move=> /= Hab; move: (introT (qv_sqsubseteqP q r) Hab); rewrite Hinc.
Qed.

Lemma impl_backward_abs_negb_exact :
  backward_qv_exact1 (collecting_backward Concrete.negb) impl_backward_abs_negb.
Proof.
  have Heq : forall a1 a0, impl_backward_abs_negb a1 a0 =
                           operand_result_qv a1 (backward_abs_negb (`a1) (`a0)).
  { move=> [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_negb /operand_result_qv
            /backward_abs_negb /abs_negb.
    symbolic_run. }
  move=> [q1 H1] [q0 H0]. rewrite (Heq (exist _ q1 H1) (exist _ q0 H0)).
  apply: operand_result_qv_exact; last exact: (backward_abs_negb_exact q1 q0).
  by apply/qv_sqsubseteqP; case: q1 H1; case: q0 H0.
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
      Backward.pair
        (operand_result_qv a2 (backward_abs_andb_left  (`a2) (`a1) (`a0)))
        (operand_result_qv a1 (backward_abs_andb_right (`a2) (`a1) (`a0))).
  { move=> [q2 H2] [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_andb /operand_result_qv /Backward.pair
            /backward_abs_andb_left /backward_abs_andb_right.
    symbolic_run. }
  move=> a2 a1 a0. rewrite (Heq a2 a1 a0). move: a2 a1 a0.
  apply: (BackwardTheory.pair_spec _ _ (@collecting_binary_backward_empty_iff _ _ _ andb));
    move=> [q2 H2] [q1 H1] [q0 H0]; apply: operand_result_qv_exact;
    [ by apply/qv_sqsubseteqP; case: q2 H2; case: q1 H1; case: q0 H0
    | exact: (backward_abs_andb_left_exact  q2 q1 q0)
    | by apply/qv_sqsubseteqP; case: q2 H2; case: q1 H1; case: q0 H0
    | exact: (backward_abs_andb_right_exact q2 q1 q0) ].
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
      Backward.pair
        (operand_result_qv a2 (backward_abs_orb_left  (`a2) (`a1) (`a0)))
        (operand_result_qv a1 (backward_abs_orb_right (`a2) (`a1) (`a0))).
  { move=> [q2 H2] [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_orb /operand_result_qv /Backward.pair
            /backward_abs_orb_left /backward_abs_orb_right.
    symbolic_run. }
  move=> a2 a1 a0. rewrite (Heq a2 a1 a0). move: a2 a1 a0.
  apply: (BackwardTheory.pair_spec _ _ (@collecting_binary_backward_empty_iff _ _ _ orb));
    move=> [q2 H2] [q1 H1] [q0 H0]; apply: operand_result_qv_exact;
    [ by apply/qv_sqsubseteqP; case: q2 H2; case: q1 H1; case: q0 H0
    | exact: (backward_abs_orb_left_exact  q2 q1 q0)
    | by apply/qv_sqsubseteqP; case: q2 H2; case: q1 H1; case: q0 H0
    | exact: (backward_abs_orb_right_exact q2 q1 q0) ].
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
      Backward.pair
        (operand_result_qv a2 (backward_abs_xorb_left  (`a2) (`a1) (`a0)))
        (operand_result_qv a1 (backward_abs_xorb_right (`a2) (`a1) (`a0))).
  { move=> [q2 H2] [q1 H1] [q0 H0].
    rewrite /impl_backward_abs_xorb /operand_result_qv /Backward.pair
            /backward_abs_xorb_left /backward_abs_xorb_right.
    symbolic_run. }
  move=> a2 a1 a0. rewrite (Heq a2 a1 a0). move: a2 a1 a0.
  apply: (BackwardTheory.pair_spec _ _ (@collecting_binary_backward_empty_iff _ _ _ xorb));
    move=> [q2 H2] [q1 H1] [q0 H0]; apply: operand_result_qv_exact;
    [ by apply/qv_sqsubseteqP; case: q2 H2; case: q1 H1; case: q0 H0
    | exact: (backward_abs_xorb_left_exact  q2 q1 q0)
    | by apply/qv_sqsubseteqP; case: q2 H2; case: q1 H1; case: q0 H0
    | exact: (backward_abs_xorb_right_exact q2 q1 q0) ].
Qed.

