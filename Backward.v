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
Require Import Primitives.               (* [Fuel] *)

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

(** * One operand's answer, from a solve set.

    [incl x s]: [x] is inside [s], decided without refining; [refine x s]: [x]
    refined by [s] — their meet, or the step's own refinement when it is
    already below [x] — [None] when it is γ-empty. The solve set has its own
    type: steps produce it unreduced and possibly empty, and [refine] reduces
    and tests emptiness once. A refinement is strict when [incl] is complete,
    as it is on maximally reduced operands. *)
Definition operand_result {A S : Type} (incl : A -> S -> bool) (refine : A -> S -> option A)
  (x : A) (s : S) : unary_result A :=
  if incl x s then WithBottom.NotBot None
  else
    match refine x s with
    | Some b => WithBottom.NotBot (Some b)
    | None => WithBottom.Bot
    end.

(** * Combining steps.

    Simple sound steps are combined by running each on the operands the
    previous ones left, until none learns anything. *)

(** The operand an answer leaves. *)
Definition refined {A : Type} (a : A) (o : option A) : A :=
  match o with Some a' => a' | None => a end.

(** A step's answer [r] for the operands [o2], [o1] left, restated for the
    original operands: a later refinement replaces an earlier one. *)
Definition chain {A2 A1 : Type} (o2 : option A2) (o1 : option A1) (r : binary_result A2 A1)
  : binary_result A2 A1 :=
  match r with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot (o2', o1') =>
      WithBottom.NotBot (match o2' with None => o2 | Some _ => o2' end,
                         match o1' with None => o1 | Some _ => o1' end)
  end.

Section Combinators.
  Context {A2 A1 A0 : Type}.
  Notation step := (A2 -> A1 -> A0 -> binary_result A2 A1).

  (** Example: backward [x & y = z] on interval × congruence, from two steps
      that each answer one component:
      - [fitv], the interval step lifted: intervals for [x], [y] from theirs
        and [z]'s;
      - [fcls], the class step: classes for [x], [y] from the operands' known
        bits (each class met with its interval's common prefix) and, against a
        low mask, from [z]'s class.
      Neither subsumes the other. They are combined as
      [iterate k (narrow_result fwd (seq fitv fcls))], [fwd] meeting [z] with
      the forward image, and each combinator gains something:
      - [seq]: [fcls] reads what [fitv] learned. With [x ∈ [0, 15]],
        [y ∈ [7, 8]], [z = 5], [fitv] gives [x ∈ [5, 13]], [y = 7]; [fcls]
        then sees the mask [7] and gives [x ≡ 5 (mod 8)], so [x ∈ {5, 13}].
        On the inputs it only gives [x] odd.
      - [narrow_result]: the backward sets do not change, but [fitv] reads [z]
        through its interval only. With [x ∈ [0, 6] ∩ 2ℤ], [y = 5],
        [z ∈ [1, 4]], the forward image [x & 5 ≡ 0 (mod 4)] narrows [z] to
        [4], and [fitv] gives [x ∈ {4, 6}] at once, where it needs two rounds
        otherwise.
      - [iterate]: a round answers each operand from the round's inputs, so
        what it learns about one reaches the other only in the next. With [x]
        odd, [y ∈ [1, 3]], [z = 0], a round gives [y = 2], and only the next
        gives [x ≡ 1 (mod 4)]. Rounds can be arbitrarily many, hence [k]: with
        [x ∈ [0, 2000] ∩ 17 + 31ℤ], [y = 14], [z = 0] ([x ≡ 0, 1 (mod 16)], no
        class), each round moves [x]'s bounds by one block of 16 and the class
        snaps them, 14 rounds down to [x ∈ [17, 1536]]; larger moduli, more
        rounds. *)

  (** [b], then [b'] on what [b] left, so that [b'] reads what [b] learned. *)
  Definition seq (b b' : step) : step := fun a2 a1 a0 =>
    match b a2 a1 a0 with
    | WithBottom.Bot => WithBottom.Bot
    | WithBottom.NotBot (o2, o1) => chain o2 o1 (b' (refined a2 o2) (refined a1 o1) a0)
    end.

  (** [b] against the result operand narrowed by [n] (e.g. met with a forward
      step's image); [Bot] when [n] leaves nothing. *)
  Definition narrow_result (n : A2 -> A1 -> A0 -> option A0) (b : step) : step :=
    fun a2 a1 a0 =>
      match n a2 a1 a0 with
      | None => WithBottom.Bot
      | Some a0' => b a2 a1 a0'
      end.

  (** [b], rerun on its own answer at most [k] more times, stopping as soon as
      it learns nothing. *)
  Fixpoint iterate (k : Fuel.t) (b : step) : step := fun a2 a1 a0 =>
    match k with
    | Fuel.Stop => b a2 a1 a0
    | Fuel.More k' =>
        match b a2 a1 a0 with
        | WithBottom.Bot => WithBottom.Bot
        | WithBottom.NotBot (None, None) => WithBottom.NotBot (None, None)
        | WithBottom.NotBot (o2, o1) =>
            chain o2 o1 (iterate k' b (refined a2 o2) (refined a1 o1) a0)
        end
    end.
End Combinators.
