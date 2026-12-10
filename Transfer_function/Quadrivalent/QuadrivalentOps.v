(* QuadrivalentOps.v - Computational transfer functions for the Quadrivalent
   single-value abstraction: the forward boolean operations and their
   backward (refinement) counterparts. This is the executable core,
   destined to be extracted 1:1 to OCaml. Their proofs are in
   [OpsTheory.v].

   STATUS: negb, andb, orb, xorb, forward and backward (OpsTheory). *)

Require Import base.                (* the [`x] notation for [proj1_sig] *)
Require Backward.
Require Import AbstractionCombination.   (* [WithBottom.Bot] / [NotBot] *)
Require Import Quadrivalent.

(** * The low-level refinement interface. *)

Definition qv_result1 : Type := Backward.unary_result nb_quadrivalent.
Definition qv_result2 : Type := Backward.binary_result nb_quadrivalent nb_quadrivalent.

(* Abstract negation function *)
Definition abs_negb (x:quadrivalent) : quadrivalent :=
  match x with
  | QBottom => QBottom
  | QFalse => QTrue
  | QTrue => QFalse
  | QTop => QTop
  end.

(** [abs_negb] on [nb_quadrivalent]: negation cannot reach [QBottom] from a
    non-bottom operand.  A pure retyping -- the [sig] is a [Prop], so this
    *is* [abs_negb] once extracted, and the extraction driver inlines it so
    that the emitted call is to [abs_negb] itself. *)
Lemma abs_negb_non_bottom (q : quadrivalent) : q <> QBottom -> abs_negb q <> QBottom.
Proof. destruct q; try discriminate; auto. Qed.

Definition nb_abs_negb (q : nb_quadrivalent) : nb_quadrivalent :=
  exist _ (abs_negb (` q)) (abs_negb_non_bottom _ (proj2_sig q)).

(** [impl_backward_abs_negb] is a direct match, and so are the three binary
    functions below: on a four-element domain writing the answer out is
    cheaper than computing it. The two cases where the raw
    [backward_abs_negb] is [QBottom] (the operand set was unsatisfiable) are
    reported as [Bot]; the cases where the refinement is the operand
    unchanged are reported as [None]; the rest refine. *)
Definition impl_backward_abs_negb (a1 a0 : nb_quadrivalent) : qv_result1 :=
  match `a1, `a0 with
  | QBottom, _ | _, QBottom => WithBottom.Bot
  | QTop, QTop => WithBottom.NotBot None
  | QTop, QTrue => WithBottom.NotBot (Some nb_qfalse)
  | QTop, QFalse => WithBottom.NotBot (Some nb_qtrue)
  | QTrue, (QFalse | QTop) => WithBottom.NotBot None
  | QFalse, (QTrue | QTop) => WithBottom.NotBot None
  | _, _ => WithBottom.Bot
  end.

(* Abstract AND function *)
Definition abs_andb (x y:quadrivalent) : quadrivalent :=
  match x,y with
  | QBottom, _ | _, QBottom => QBottom
  | QFalse, _ | _, QFalse => QFalse
  | QTrue, a | a, QTrue => a
  | QTop, QTop => QTop
  end.

Definition backward_abs_andb_left (a2 a1 a0:quadrivalent) : quadrivalent :=
  match a2, a1, a0 with
  | QBottom, _ , _ => QBottom
  | QFalse, _, QTrue => QBottom
  | QTrue, QTrue, QFalse => QBottom
  | QTrue, QFalse, QTrue => QBottom
  | _, QBottom, _ => QBottom                                                                       
  | _, _ , QBottom => QBottom
  | QTop, QFalse, QTrue => QBottom
  | QTop, QTrue, QFalse => QFalse
  | QTop, _, QTrue => QTrue
  | _, _, _ => a2
  end.

Definition impl_backward_abs_andb (a2 a1 a0 : nb_quadrivalent) : qv_result2 :=
  match `a2, `a1, `a0 with
  | QBottom, _, _ | _, QBottom, _ | _, _, QBottom => WithBottom.Bot
  | QFalse, _, QTrue => WithBottom.Bot
  | QTrue, QTrue, QFalse => WithBottom.Bot
  | QTrue, QFalse, QTrue => WithBottom.Bot
  | QTop, QFalse, QTrue => WithBottom.Bot
  | QTop, QTrue, QFalse => WithBottom.NotBot (Some nb_qfalse, None)
  | QTop, QTrue, QTrue => WithBottom.NotBot (Some nb_qtrue, None)
  | QTop, QTop, QTrue => WithBottom.NotBot (Some nb_qtrue, Some nb_qtrue)
  | QTrue, QTop, QTrue => WithBottom.NotBot (None, Some nb_qtrue)
  | QTrue, QTop, QFalse => WithBottom.NotBot (None, Some nb_qfalse)
  | _, _, _ => WithBottom.NotBot (None, None)
  end.

(* Abstract OR function *)
Definition abs_orb (x y:quadrivalent) : quadrivalent :=
  match x,y with
  | QBottom, _ | _, QBottom => QBottom
  | QTrue, _ | _, QTrue => QTrue
  | QFalse, a | a, QFalse => a
  | QTop, QTop => QTop
  end.

Definition backward_abs_orb_left (a2 a1 a0:quadrivalent) : quadrivalent :=
  match a2, a1, a0 with
  | QBottom, _ , _ => QBottom
  | QTrue, _, QFalse => QBottom
  | QFalse, QTrue, QFalse => QBottom
  | QFalse, QFalse, QTrue => QBottom
  | _, QBottom, _ => QBottom                                                                       
  | _, _ , QBottom => QBottom
  | QTop, QTrue, QFalse => QBottom
  | QTop, QFalse, QTrue => QTrue
  | QTop, _, QFalse => QFalse
  | _, _, _ => a2
  end.

Definition impl_backward_abs_orb (a2 a1 a0 : nb_quadrivalent) : qv_result2 :=
  match `a2, `a1, `a0 with
  | QBottom, _, _ | _, QBottom, _ | _, _, QBottom => WithBottom.Bot
  | QTrue, _, QFalse => WithBottom.Bot
  | QFalse, QTrue, QFalse => WithBottom.Bot
  | QFalse, QFalse, QTrue => WithBottom.Bot
  | QTop, QTrue, QFalse => WithBottom.Bot
  | QTop, QFalse, QTrue => WithBottom.NotBot (Some nb_qtrue, None)
  | QTop, QFalse, QFalse => WithBottom.NotBot (Some nb_qfalse, None)
  | QTop, QTop, QFalse => WithBottom.NotBot (Some nb_qfalse, Some nb_qfalse)
  | QFalse, QTop, QTrue => WithBottom.NotBot (None, Some nb_qtrue)
  | QFalse, QTop, QFalse => WithBottom.NotBot (None, Some nb_qfalse)
  | _, _, _ => WithBottom.NotBot (None, None)
  end.

(* Abstract XOR function *)
Definition abs_xorb (x y:quadrivalent) : quadrivalent :=
  match x,y with
  | QBottom, _ | _, QBottom => QBottom
  | QFalse, a | a, QFalse => a
  | QTrue, a | a, QTrue => abs_negb a
  | QTop, QTop => QTop
  end.

Definition backward_abs_xorb_left (a2 a1 a0:quadrivalent) : quadrivalent :=
  match a2, a1, a0 with
  | QBottom, _ , _ => a2
  | QTrue, QTrue, QTrue => QBottom
  | QTrue, QFalse, QFalse => QBottom                            
  | QFalse, QTrue, QFalse => QBottom
  | QFalse, QFalse, QTrue => QBottom                               
  | _, QBottom, _ => QBottom
  | _, _ , QBottom => QBottom
  | QTop, QTrue, QTrue => QFalse
  | QTop, QTrue, QFalse => QTrue
  | QTop, QFalse, QTrue => QTrue
  | QTop, QFalse, QFalse => QFalse
  | _, _, _ => a2
  end.

Definition impl_backward_abs_xorb (a2 a1 a0 : nb_quadrivalent) : qv_result2 :=
  match `a2, `a1, `a0 with
  | QBottom, _, _ | _, QBottom, _ | _, _, QBottom => WithBottom.Bot
  | QTrue, QTrue, QTrue => WithBottom.Bot
  | QTrue, QFalse, QFalse => WithBottom.Bot
  | QFalse, QTrue, QFalse => WithBottom.Bot
  | QFalse, QFalse, QTrue => WithBottom.Bot
  | QTop, QTrue, QTrue => WithBottom.NotBot (Some nb_qfalse, None)
  | QTop, QTrue, QFalse => WithBottom.NotBot (Some nb_qtrue, None)
  | QTop, QFalse, QTrue => WithBottom.NotBot (Some nb_qtrue, None)
  | QTop, QFalse, QFalse => WithBottom.NotBot (Some nb_qfalse, None)
  | QTrue, QTop, QTrue => WithBottom.NotBot (None, Some nb_qfalse)
  | QTrue, QTop, QFalse => WithBottom.NotBot (None, Some nb_qtrue)
  | QFalse, QTop, QTrue => WithBottom.NotBot (None, Some nb_qtrue)
  | QFalse, QTop, QFalse => WithBottom.NotBot (None, Some nb_qfalse)
  | _, _, _ => WithBottom.NotBot (None, None)
  end.

Module Boolean_Forward.
  Definition andb := abs_andb.
  Definition orb := abs_orb.
  Definition negb := abs_negb.
  Definition xorb := abs_xorb.      
End Boolean_Forward.

Module Boolean_Backward.
  Definition negb := impl_backward_abs_negb.  
  Definition andb := impl_backward_abs_andb.
  Definition orb := impl_backward_abs_orb.
  Definition xorb := impl_backward_abs_xorb.  
End Boolean_Backward.

Module Private.

(* The right-handed variants swap the operands; only the theory reads them. *)
Definition backward_abs_negb (a1 a0 : quadrivalent) : quadrivalent :=
  match a1, a0 with
  | _, QBottom => QBottom
  | a, QTop => a
  | QBottom, _ => QBottom        (* Nothing to learn. *)
  | QTop, _ => abs_negb a0
  | QTrue, QFalse => QTrue
  | QFalse, QTrue => QFalse
  | _, _ => QBottom
  end.

Definition backward_abs_andb_right a2 a1 a0 := backward_abs_andb_left a1 a2 a0.
Definition backward_abs_orb_right a2 a1 a0 := backward_abs_orb_left a1 a2 a0.
Definition backward_abs_xorb_right a2 a1 a0 := backward_abs_xorb_left a1 a2 a0.

End Private.
