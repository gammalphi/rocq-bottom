(* BackwardTheory.v - What the backward (refinement) interface of [Backward.v]
   promises, and the generic combination. Proofs only; nothing here is
   extracted.

   The specification is parameterised by the precision relation, exactly as
   [unary_spec] / [binary_spec] / [ternary_spec] are ([Abstraction.v]), so
   soundness and optimality are two instances of one statement rather than two
   interfaces.

   Producing one operand's answer is the abstraction's business: it needs a
   γ-emptiness test and a comparison of the operand with its refinement, neither
   of which exists at this level. What *is* generic is the pairing — that a
   binary answer is two unary ones with [Bot] hoisted out — and that is
   [pair_spec], whose only hypothesis is that the two backward sets are empty
   together. *)

Require Import Abstraction AbstractLattice AbstractionCombination Backward.
Require Import ssreflect ssrbool ssrfun.
Require Import base.

Generalizable All Variables.

(** * One operand's answer.

    The value the answer says the operand now has: unchanged on [None], the
    refinement on [Some]. This is the whole meaning of the [option], and
    naming it lets [operand_spec] below be read as one precision claim plus
    one progress claim rather than as a case split. *)
Definition refined_operand `{A : abstract_domain C} (input : A) (result : option A) : A :=
  odflt input result.

(** [None] claims the incoming operand already is [rel] of the backward set;
    [Some a'] claims the refinement is [rel], and that it is a *strict*
    refinement of the previous value — [⊏]; i.e. [Some] represents a progress
    in precision. *)
Definition operand_spec `{A : abstract_domain C}
  (rel : A -> ℘ C -> Prop) (result : option A) (input : A) (S : ℘ C) : Prop :=
  rel (refined_operand input result) S /\
  if result is Some output then output ⊏[A] input else True.

(** Weakening the precision claim about one operand (e.g. best -> sound). *)
Lemma operand_spec_weaken `{A : abstract_domain C}
  (rel rel' : A -> ℘ C -> Prop) result input S :
  (forall x T, rel x T -> rel' x T) -> operand_spec rel result input S -> operand_spec rel' result input S.
Proof. by move=> Hw [Hr Hprog]; split; first exact: Hw. Qed.


(** * One operand's answer, with unsatisfiability.

    [Bot] is a claim about the result of the whole operation (the backward set
    is empty), not about a particular operand. That claim does not fit inside
    operand_spec (whose subject is an operand), so [result_spec] wraps
    [operand_spec] and owns the [Bot | NotBot] distinction.

    It is [S ⊆⊇ ∅] whatever [rel] is, and that is not a simplification: on an
    empty set [Overapproximates], [MostPrecise] and [ExactlyRepresents]
    coincide, so there is nothing to weaken or strengthen there. It is
    [BestAbstraction] that would not follow (a γ-empty element need not be
    ⊑-below every over-approximation), but the distinction between empty
    elements matters less than just knowing that result is empty. *)
Definition result_spec `{A : abstract_domain C}
  (rel : A -> ℘ C -> Prop) (res : unary_result A) (input : A) (S : ℘ C) : Prop :=
  match res with
  | WithBottom.Bot => S ⊆⊇ ∅
  | WithBottom.NotBot result => operand_spec rel result input S
  end.

Lemma result_spec_weaken `{A : abstract_domain C}
  (rel rel' : A -> ℘ C -> Prop) res input S :
  (forall x T, rel x T -> rel' x T) -> result_spec rel res input S -> result_spec rel' res input S.
Proof. move=> Hw. case: res => [|result] //=. exact: operand_spec_weaken. Qed.

(** * The unary specification.

    There is one projection, so "the two are empty together" is vacuous and
    [Bot] simply reports that projection empty — which is to say a unary
    backward step is [result_spec] and nothing more. *)
Section UnarySpec.
  Context `{A1 : abstract_domain C1} `{A0 : abstraction C0}.

  Definition unary_spec (rel1 : A1 -> ℘ C1 -> Prop)
    (F : setop2 C1 C0 C1) (f' : A1 -> A0 -> unary_result A1) : Prop :=
    forall a1 a0, result_spec rel1 (f' a1 a0) a1 (F (γ[A1] a1) (γ[A0] a0)).

  Definition unary_overapproximation := unary_spec Overapproximates.
  Definition unary_most_precise := unary_spec MostPrecise.
  Definition unary_exact := unary_spec ExactlyRepresents.

  Lemma unary_spec_weaken (rel rel' : A1 -> ℘ C1 -> Prop) F f' :
    (forall a S, rel a S -> rel' a S) -> unary_spec rel F f' -> unary_spec rel' F f'.
  Proof. move=> Hw Hs a1 a0. exact: (result_spec_weaken _ _ _ _ _ Hw (Hs a1 a0)). Qed.

  Lemma unary_exact_overapproximation F f' :
    unary_exact F f' -> unary_overapproximation F f'.
  Proof.
    apply: unary_spec_weaken => a S Hx; exact: Exactly_represents_overapproximates.
  Qed.

  Lemma unary_most_precise_overapproximation F f' :
    unary_most_precise F f' -> unary_overapproximation F f'.
  Proof. by apply: unary_spec_weaken => a S []. Qed.
End UnarySpec.

(** * The binary specification. *)

Section BinarySpec.
  Context `{A2 : abstract_domain C2} `{A1 : abstract_domain C1}
          `{A0 : abstraction C0}.

  Definition binary_spec (rel2 : A2 -> ℘ C2 -> Prop) (rel1 : A1 -> ℘ C1 -> Prop)
    (FL : setop3 C2 C1 C0 C2) (FR : setop3 C2 C1 C0 C1)
    (f' : A2 -> A1 -> A0 -> binary_result A2 A1) : Prop :=
    forall a2 a1 a0,
      match f' a2 a1 a0 with
      | WithBottom.Bot =>
          FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0) ⊆⊇ ∅ /\
          FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0) ⊆⊇ ∅
      | WithBottom.NotBot (res2, res1) =>
          operand_spec rel2 res2 a2 (FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)) /\
          operand_spec rel1 res1 a1 (FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0))
      end.

  Definition binary_overapproximation := binary_spec Overapproximates Overapproximates.
  Definition binary_most_precise := binary_spec MostPrecise MostPrecise.
  Definition binary_exact := binary_spec ExactlyRepresents ExactlyRepresents.


  Lemma binary_spec_weaken
    (rel2 rel2' : A2 -> ℘ C2 -> Prop) (rel1 rel1' : A1 -> ℘ C1 -> Prop)
    FL FR f' :
    (forall a S, rel2 a S -> rel2' a S) -> (forall a S, rel1 a S -> rel1' a S) ->
    binary_spec rel2 rel1 FL FR f' -> binary_spec rel2' rel1' FL FR f'.
  Proof.
    move=> H2 H1 Hs a2 a1 a0. move: (Hs a2 a1 a0).
    case: (f' a2 a1 a0) => [|[o2 o1]] //= [Hl Hr].
    by split; [apply: (operand_spec_weaken _ _ _ _ _ H2 Hl)
              | apply: (operand_spec_weaken _ _ _ _ _ H1 Hr)].
  Qed.

  Lemma binary_exact_overapproximation FL FR f' :
    binary_exact FL FR f' -> binary_overapproximation FL FR f'.
  Proof.
    apply: binary_spec_weaken => a S Hx; exact: Exactly_represents_overapproximates.
  Qed.

  Lemma binary_most_precise_overapproximation FL FR f' :
    binary_most_precise FL FR f' -> binary_overapproximation FL FR f'.
  Proof. by apply: binary_spec_weaken => a S []. Qed.
End BinarySpec.


(** * The binary answer is the two unary ones.

    The only thing a binary backward step adds to two independent unary ones
    is that [Bot] is hoisted out of the pair, and the only thing that makes
    the hoisting sound is that the two backward sets are empty together —
    [collecting_binary_backward_empty_iff] ([Abstraction.v]) for a total
    operation and its [_partial] twin for partial ones. That is the sole
    hypothesis here, and it mentions no abstraction: everything an
    abstraction contributes has already happened inside the two
    [result_spec]s. *)

Section Pairing.
  Context `{A2 : abstract_domain C2} `{A1 : abstract_domain C1}
          `{A0 : abstraction C0}.

  (** [binary_spec] at one point, for the two sets it answers for. *)
  Definition binary_spec_at
    (rel2 : A2 -> ℘ C2 -> Prop) (rel1 : A1 -> ℘ C1 -> Prop)
    (r : binary_result A2 A1) a2 a1 (S2 : ℘ C2) (S1 : ℘ C1) : Prop :=
    match r with
    | WithBottom.Bot => S2 ⊆⊇ ∅ /\ S1 ⊆⊇ ∅
    | WithBottom.NotBot (o2, o1) => operand_spec rel2 o2 a2 S2 /\ operand_spec rel1 o1 a1 S1
    end.

  Lemma binary_spec_at_weaken
    (rel2 rel2' : A2 -> ℘ C2 -> Prop) (rel1 rel1' : A1 -> ℘ C1 -> Prop) r a2 a1 S2 S1 :
    (forall a S, rel2 a S -> rel2' a S) -> (forall a S, rel1 a S -> rel1' a S) ->
    binary_spec_at rel2 rel1 r a2 a1 S2 S1 -> binary_spec_at rel2' rel1' r a2 a1 S2 S1.
  Proof.
    move=> H2 H1. case: r => [|[o2 o1]] //= [Hl Hr].
    by split; [apply: (operand_spec_weaken _ _ _ _ _ H2 Hl)
              | apply: (operand_spec_weaken _ _ _ _ _ H1 Hr)].
  Qed.

  Lemma binary_spec_at_exact_overapproximation r a2 a1 S2 S1 :
    binary_spec_at ExactlyRepresents ExactlyRepresents r a2 a1 S2 S1 ->
    binary_spec_at Overapproximates Overapproximates r a2 a1 S2 S1.
  Proof.
    apply: binary_spec_at_weaken => a S Hx; exact: Exactly_represents_overapproximates.
  Qed.

  (** The pairing at one point: the two answers, given for two sets that are
      empty together. *)
  Lemma pair_spec_at
    (rel2 : A2 -> ℘ C2 -> Prop) (rel1 : A1 -> ℘ C1 -> Prop)
    (r2 : unary_result A2) (r1 : unary_result A1) a2 a1 (S2 : ℘ C2) (S1 : ℘ C1) :
    (S2 ⊆⊇ ∅ <-> S1 ⊆⊇ ∅) ->
    result_spec rel2 r2 a2 S2 -> result_spec rel1 r1 a1 S1 ->
    binary_spec_at rel2 rel1 (Backward.pair r2 r1) a2 a1 S2 S1.
  Proof.
    move=> Hempty. rewrite /binary_spec_at /Backward.pair.
    case: r2 => [|o2]; case: r1 => [|o1] /= HL HR.
    (* Both sides detected the contradiction, or one did: either report is
       reliable, and [Hempty] carries it to the other operand. *)
    - by split.
    - by split; last exact: (proj1 Hempty HL).
    - by split; first exact: (proj2 Hempty HR).
    (* Neither did: the pair is the two answers, unchanged. *)
    - by split.
  Qed.

  Variables (FL : setop3 C2 C1 C0 C2) (FR : setop3 C2 C1 C0 C1).
  Hypothesis Hempty : forall S2 S1 S0, FL S2 S1 S0 ⊆⊇ ∅ <-> FR S2 S1 S0 ⊆⊇ ∅.

  Theorem pair_spec
    (rel2 : A2 -> ℘ C2 -> Prop) (rel1 : A1 -> ℘ C1 -> Prop)
    (f2 : A2 -> A1 -> A0 -> unary_result A2)
    (f1 : A2 -> A1 -> A0 -> unary_result A1) :
    (forall a2 a1 a0,
        result_spec rel2 (f2 a2 a1 a0) a2 (FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0))) ->
    (forall a2 a1 a0,
        result_spec rel1 (f1 a2 a1 a0) a1 (FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0))) ->
    binary_spec rel2 rel1 FL FR
      (fun a2 a1 a0 => Backward.pair (f2 a2 a1 a0) (f1 a2 a1 a0)).
  Proof using Hempty.
    move=> H2 H1 a2 a1 a0.
    exact: (pair_spec_at rel2 rel1 _ _ a2 a1 _ _ (Hempty _ _ _) (H2 a2 a1 a0) (H1 a2 a1 a0)).
  Qed.
End Pairing.

(** * Comparing two answers.

    [r] is at least as precise as [r'] on the same operands: [Bot] is below
    everything, a non-[Bot] answer is never below [Bot], and otherwise the
    refined operands are compared by γ. *)

Definition unary_result_le `{A : abstract_domain C} (x : A) (r r' : unary_result A) : Prop :=
  match r, r' with
  | WithBottom.Bot, _ => True
  | WithBottom.NotBot o, WithBottom.NotBot o' =>
      γ[A] (refined_operand x o) ⊆ γ[A] (refined_operand x o')
  | WithBottom.NotBot _, WithBottom.Bot => False
  end.

Definition binary_result_le `{A2 : abstract_domain C2} `{A1 : abstract_domain C1}
  (a2 : A2) (a1 : A1) (r r' : binary_result A2 A1) : Prop :=
  match r, r' with
  | WithBottom.Bot, _ => True
  | WithBottom.NotBot (o2, o1), WithBottom.NotBot (o2', o1') =>
      γ[A2] (refined_operand a2 o2) ⊆ γ[A2] (refined_operand a2 o2') /\
      γ[A1] (refined_operand a1 o1) ⊆ γ[A1] (refined_operand a1 o1')
  | WithBottom.NotBot _, WithBottom.Bot => False
  end.

Section ResultOrder.
  Context `{A2 : abstract_domain C2} `{A1 : abstract_domain C1}.

  Lemma binary_result_le_refl (a2 : A2) (a1 : A1) r : binary_result_le a2 a1 r r.
  Proof. case: r => [|[o2 o1]] //=. split; reflexivity. Qed.

  Lemma pair_le (a2 : A2) (a1 : A1) r2 r1 r2' r1' :
    unary_result_le a2 r2 r2' -> unary_result_le a1 r1 r1' ->
    binary_result_le a2 a1 (Backward.pair r2 r1) (Backward.pair r2' r1').
  Proof.
    case: r2 => [|o2]; case: r1 => [|o1]; case: r2' => [|o2']; case: r1' => [|o1'] //=;
      by [move=> _ [] | move=> [] | split].
  Qed.
End ResultOrder.
