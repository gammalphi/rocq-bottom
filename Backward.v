(** Backward.v - The low-level interface of backward (refinement) transfer
   functions: its result types, and combinators that is not specific to any
   abstraction. This is the executable core; the specification these types
   satisfy is in [BackwardTheory.v].

   A backward step asks what values of an operand could have produced a given
   result against the other operand. Its answer has three shapes, and the first
   is the one a plain [option] per operand cannot express:

   - the constraint is *unsatisfiable*, so no value of *either* operand
     survives. This is a property of the whole step rather than of one operand:
     the two refinements are the two projections of a single relation, and a
     projection is empty exactly when the relation is
     ([collecting_binary_backward_empty_iff], [Abstraction.v]). So it is hoisted
     out of the pair, as [WithBottom.Bot];

   - an operand is *unchanged* — nothing was learned, [None]; 

   - an operand is *refined*, [Some a'] with [a'] strictly below it. *)

Require Import AbstractionCombination.   (* [WithBottom.with_bottom] *)

(** * The two result types. *)

Definition unary_result (A1 : Type) : Type :=
  WithBottom.with_bottom (option A1).

Definition binary_result (A2 A1 : Type) : Type :=
  WithBottom.with_bottom (option A2 * option A1)%type.

(** * Pairing two operand answers.

    A binary answer is two unary ones, with a shared [Bot]. One side reporting
    [Bot] is enough, and the other side's answer is then discarded rather than
    consulted. *)
Definition pair {A2 A1 : Type} (r2 : unary_result A2) (r1 : unary_result A1)
  : binary_result A2 A1 :=
  match r2, r1 with
  | WithBottom.NotBot o2, WithBottom.NotBot o1 => WithBottom.NotBot (o2, o1)
  | _, _ => WithBottom.Bot
  end.
