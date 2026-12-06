(* BackwardTheory.v - What the backward (refinement) interface of [Backward.v]
   promises, and the generic combination. Proofs only; nothing here is
   extracted.

   The specification is parameterised by the precision relation, exactly as
   [unary_spec] / [binary_spec] / [ternary_spec] are ([Abstraction.v]), so
   soundness and optimality are two instances of one statement rather than two
   interfaces.

   Producing one operand's answer needs a γ-emptiness test and a comparison of
   the operand with its refinement, neither of which exists at this level:
   [operand_result] takes them from the abstraction. What is generic besides
   is the pairing — that a binary answer is two unary ones with [Bot] hoisted
   out — and that is [pair_spec], whose only hypothesis is that the two
   backward sets are empty together. *)

Require Import Abstraction AbstractLattice AbstractionCombination Backward.
Require Import ssreflect ssrbool ssrfun.
Require Import base.
Require Import Primitives.   (* [Fuel] *)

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

(** Two answers alike: the same shape, and [⊑⊒] refinements. Not equality,
    which would compare the proofs a subset carrier holds; not equal γ, along
    which [⊏] does not move in general. *)
Definition result_equiv `{A : abstract_domain C} (r r' : unary_result A) : Prop :=
  match r, r' with
  | WithBottom.Bot, WithBottom.Bot => True
  | WithBottom.NotBot None, WithBottom.NotBot None => True
  | WithBottom.NotBot (Some b), WithBottom.NotBot (Some b') => b ⊑⊒[A] b'
  | _, _ => False
  end.

Lemma result_equiv_refl `{A : abstract_domain C} (r : unary_result A) : result_equiv r r.
Proof. case: r => [|[b|]] //=. reflexivity. Qed.

Lemma result_spec_equiv `{A : abstract_domain C}
  (rel : A -> ℘ C -> Prop) (r r' : unary_result A) (x : A) (T : ℘ C) :
  (forall a a', a ⊑⊒[A] a' -> rel a T -> rel a' T) ->
  result_equiv r r' -> result_spec rel r x T -> result_spec rel r' x T.
Proof.
  move=> Hrel. case: r => [|[b|]]; case: r' => [|[b'|]] //= Hbb' [Hb [Hbx Hxb]].
  have [H1 H2] := Hbb'. split; first exact: Hrel Hb.
  split; first by transitivity b.
  move=> Hxb'. apply: Hxb. by transitivity b'.
Qed.

(** [operand_result] carries whatever precision its refinement has. The
    refinement is strict because [incl] is complete: an operand below its
    refinement is inside the solve set. *)
Lemma operand_result_spec `{A : abstract_domain C} {S : Type}
  (incl : A -> S -> bool) (refine : A -> S -> option A)
  (rel : A -> ℘ C -> Prop) (x : A) (s : S) (T : ℘ C) :
  (forall b, refine x s = Some b -> x ⊑[A] b -> incl x s) ->
  (incl x s -> rel x T) ->
  (forall b, refine x s = Some b -> rel b T /\ b ⊑[A] x) ->
  (refine x s = None -> T ⊆⊇ ∅) ->
  result_spec rel (operand_result incl refine x s) x T.
Proof.
  move=> Hcomplete Hincl Hsome Hnone. rewrite /operand_result.
  case Hi: (incl x s); first by split=> //; exact: Hincl.
  case Eb: (refine x s) => [b|]; last exact: Hnone.
  have [Hb Hbx] := Hsome b Eb.
  split=> //. split=> // Hxb. by move: (Hcomplete b Eb Hxb); rewrite Hi.
Qed.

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

  Lemma binary_result_le_trans (a2 : A2) (a1 : A1) r r' r'' :
    binary_result_le a2 a1 r r' -> binary_result_le a2 a1 r' r'' -> binary_result_le a2 a1 r r''.
  Proof.
    case: r => [|[o2 o1]] //; case: r' => [|[o2' o1']] //; case: r'' => [|[o2'' o1'']] //=.
    move=> [H2 H1] [H2' H1']. split=> z Hz; [exact: H2' (H2 z Hz) | exact: H1' (H1 z Hz)].
  Qed.

  Lemma pair_le (a2 : A2) (a1 : A1) r2 r1 r2' r1' :
    unary_result_le a2 r2 r2' -> unary_result_le a1 r1 r1' ->
    binary_result_le a2 a1 (Backward.pair r2 r1) (Backward.pair r2' r1').
  Proof.
    case: r2 => [|o2]; case: r1 => [|o1]; case: r2' => [|o2']; case: r1' => [|o1'] //=;
      by [move=> _ [] | move=> [] | split].
  Qed.
End ResultOrder.

(** * Combining steps ([Backward.seq], [Backward.narrow_result], [Backward.iterate]).

    Sound once shrinking the operands to sets that hold their backward sets
    does not lose any of them ([collecting_binary_backward_shrink]); a later
    answer then holds the earlier backward sets too. *)

Lemma strict_sqsubseteq_le_trans `{A : abstract_domain C} (x y z : A) :
  x ⊏[A] y -> y ⊑[A] z -> x ⊏[A] z.
Proof.
  move=> [Hxy Hyx] Hyz. split; first by transitivity y.
  move=> Hzx. apply: Hyx. by transitivity z.
Qed.

Section OperandChain.
  Context `{A : abstract_domain C}.

  Lemma refined_le (a : A) o (S : ℘ C) :
    operand_spec Overapproximates o a S -> Backward.refined a o ⊑[A] a.
  Proof. case: o => [x|] [_ H] /=; [exact: (proj1 H) | reflexivity]. Qed.

  Lemma operand_spec_over_sub (a : A) o (S S' : ℘ C) :
    S ⊆ S' -> operand_spec Overapproximates o a S' -> operand_spec Overapproximates o a S.
  Proof. move=> HS [Ho Hp]. split=> //. move=> z /HS. exact: Ho. Qed.

  (** A later answer, for a set holding the earlier one. *)
  Lemma operand_spec_chain (a : A) o o' (S S' : ℘ C) :
    operand_spec Overapproximates o a S -> S ⊆ S' ->
    operand_spec Overapproximates o' (Backward.refined a o) S' ->
    operand_spec Overapproximates (match o' with None => o | Some _ => o' end) a S.
  Proof.
    move=> Ho HS. case: o' => [x|] // [Hx Hp]. split.
    - move=> z /HS. exact: Hx.
    - exact: strict_sqsubseteq_le_trans Hp (refined_le _ _ _ Ho).
  Qed.

  Lemma operand_chain_le (a : A) o o' (S' : ℘ C) :
    operand_spec Overapproximates o' (Backward.refined a o) S' ->
    γ[A] (refined_operand a (match o' with None => o | Some _ => o' end))
      ⊆ γ[A] (refined_operand a o).
  Proof. case: o' => [x|] [_ Hp]; last reflexivity. exact: sound_order (proj1 Hp). Qed.
End OperandChain.

Lemma iterate_S {A2 A1 A0 : Type} k (b : A2 -> A1 -> A0 -> binary_result A2 A1) a2 a1 a0 :
  Backward.iterate (Fuel.More k) b a2 a1 a0 =
  match b a2 a1 a0 with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot (None, None) => WithBottom.NotBot (None, None)
  | WithBottom.NotBot (o2, o1) =>
      Backward.chain o2 o1 (Backward.iterate k b (Backward.refined a2 o2) (Backward.refined a1 o1) a0)
  end.
Proof. by []. Qed.

Lemma subset_empty {C} (S S' : ℘ C) : S ⊆ S' -> S' ⊆⊇ ∅ -> S ⊆⊇ ∅.
Proof. move=> H /propset_equiv_iff H'. apply/propset_equiv_iff => z. by split => //; move/H/H'. Qed.

Section Combinators.
  Context `{A2 : abstract_domain C2} `{A1 : abstract_domain C1} `{A0 : abstraction C0}.
  Variables (FL : setop3 C2 C1 C0 C2) (FR : setop3 C2 C1 C0 C1).
  Hypothesis Hshrink : forall S2 T2 S1 T1 S0,
    FL S2 S1 S0 ⊆ T2 -> FR S2 S1 S0 ⊆ T1 ->
    FL S2 S1 S0 ⊆ FL T2 T1 S0 /\ FR S2 S1 S0 ⊆ FR T2 T1 S0.

  Lemma chain_spec_at (a2 : A2) (a1 : A1) (a0 : A0) o2 o1 r :
    operand_spec Overapproximates o2 a2 (FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)) ->
    operand_spec Overapproximates o1 a1 (FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)) ->
    binary_spec_at Overapproximates Overapproximates r
      (Backward.refined a2 o2) (Backward.refined a1 o1)
      (FL (γ[A2] (Backward.refined a2 o2)) (γ[A1] (Backward.refined a1 o1)) (γ[A0] a0))
      (FR (γ[A2] (Backward.refined a2 o2)) (γ[A1] (Backward.refined a1 o1)) (γ[A0] a0)) ->
    binary_spec_at Overapproximates Overapproximates (Backward.chain o2 o1 r) a2 a1
      (FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)) (FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)).
  Proof using Hshrink.
    move=> H2 H1 Hr.
    have [HL HR] := Hshrink _ _ _ _ _ (proj1 H2) (proj1 H1).
    case: r Hr => [|[o2' o1']] [Hr2 Hr1].
    - split; [exact: subset_empty HL Hr2 | exact: subset_empty HR Hr1].
    - split; [exact: operand_spec_chain H2 HL Hr2 | exact: operand_spec_chain H1 HR Hr1].
  Qed.

  Lemma chain_le (a2 : A2) (a1 : A1) o2 o1 r S2 S1 :
    binary_spec_at Overapproximates Overapproximates r
      (Backward.refined a2 o2) (Backward.refined a1 o1) S2 S1 ->
    binary_result_le a2 a1 (Backward.chain o2 o1 r) (WithBottom.NotBot (o2, o1)).
  Proof.
    case: r => [|[o2' o1']] // [H2 H1].
    split; [exact: operand_chain_le H2 | exact: operand_chain_le H1].
  Qed.

  Theorem seq_overapproximation (b b' : A2 -> A1 -> A0 -> binary_result A2 A1) :
    binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR b -> binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR b' ->
    binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR (Backward.seq b b').
  Proof using Hshrink.
    move=> Hb Hb' a2 a1 a0. move: (Hb a2 a1 a0). rewrite /Backward.seq.
    case: (b a2 a1 a0) => [|[o2 o1]] // [H2 H1].
    exact: chain_spec_at H2 H1 (Hb' _ _ a0).
  Qed.

  Theorem seq_le b b' a2 a1 a0 :
    binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR b' ->
    binary_result_le a2 a1 (Backward.seq b b' a2 a1 a0) (b a2 a1 a0).
  Proof.
    move=> Hb'. rewrite /Backward.seq. case: (b a2 a1 a0) => [|[o2 o1]] //.
    exact: chain_le (Hb' _ _ a0).
  Qed.

  (** The narrowing keeps both backward sets ([collecting_binary_backward_narrow_result]). *)
  Theorem narrow_result_overapproximation n b :
    (forall a2 a1 a0,
        match n a2 a1 a0 with
        | None => FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0) ⊆⊇ ∅ /\ FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0) ⊆⊇ ∅
        | Some a0' => FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0) ⊆ FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0') /\
                      FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0) ⊆ FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0')
        end) ->
    binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR b ->
    binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR (Backward.narrow_result n b).
  Proof.
    move=> Hn Hb a2 a1 a0. move: (Hn a2 a1 a0). rewrite /Backward.narrow_result.
    case: (n a2 a1 a0) => [a0'|] // [HL HR].
    move: (Hb a2 a1 a0'). case: (b a2 a1 a0') => [|[o2 o1]] [H2 H1].
    - split; [exact: subset_empty HL H2 | exact: subset_empty HR H1].
    - split; [exact: operand_spec_over_sub HL H2 | exact: operand_spec_over_sub HR H1].
  Qed.

  Theorem iterate_overapproximation k b :
    binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR b -> binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR (Backward.iterate k b).
  Proof using Hshrink.
    move=> Hb. elim: k => [|k IH] a2 a1 a0; first exact: Hb.
    move: (Hb a2 a1 a0). rewrite iterate_S.
    case: (b a2 a1 a0) => [|[[x2|] [x1|]]] [H2 H1]; try by split.
    all: exact: chain_spec_at H2 H1 (IH _ _ a0).
  Qed.

  Theorem iterate_le k b a2 a1 a0 :
    binary_overapproximation (A2:=A2) (A1:=A1) (A0:=A0) FL FR b ->
    binary_result_le a2 a1 (Backward.iterate k b a2 a1 a0) (b a2 a1 a0).
  Proof using Hshrink.
    move=> Hb. case: k => [|k]; first exact: binary_result_le_refl.
    rewrite iterate_S.
    case: (b a2 a1 a0) => [|[[x2|] [x1|]]] //; try exact: binary_result_le_refl.
    all: exact: chain_le (iterate_overapproximation k b Hb _ _ a0).
  Qed.

  Lemma binary_spec_at_exact_equiv (a2 : A2) (a1 : A1) r S2 S2' S1 S1' :
    S2 ⊆⊇ S2' -> S1 ⊆⊇ S1' ->
    binary_spec_at ExactlyRepresents ExactlyRepresents r a2 a1 S2 S1 ->
    binary_spec_at ExactlyRepresents ExactlyRepresents r a2 a1 S2' S1'.
  Proof.
    move=> E2 E1. case: r => [|[o2 o1]] [H2 H1].
    - split; [by rewrite -E2 | by rewrite -E1].
    - case: H2 H1 => [X2 P2] [X1 P1].
      split; split=> //; rewrite /ExactlyRepresents; [rewrite -E2 | rewrite -E1]; assumption.
  Qed.

  (** An exact later answer, after a sound earlier one, is exact: the backward
      sets are the same on the operands the earlier one left. *)
  Lemma chain_exact_at
    (HmonoL : Proper ((⊆) ==> (⊆) ==> (⊆) ==> (⊆)) FL)
    (HmonoR : Proper ((⊆) ==> (⊆) ==> (⊆) ==> (⊆)) FR)
    (a2 : A2) (a1 : A1) (a0 : A0) o2 o1 r :
    operand_spec Overapproximates o2 a2 (FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)) ->
    operand_spec Overapproximates o1 a1 (FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)) ->
    binary_spec_at ExactlyRepresents ExactlyRepresents r
      (Backward.refined a2 o2) (Backward.refined a1 o1)
      (FL (γ[A2] (Backward.refined a2 o2)) (γ[A1] (Backward.refined a1 o1)) (γ[A0] a0))
      (FR (γ[A2] (Backward.refined a2 o2)) (γ[A1] (Backward.refined a1 o1)) (γ[A0] a0)) ->
    binary_spec_at ExactlyRepresents ExactlyRepresents (Backward.chain o2 o1 r) a2 a1
      (FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)) (FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0)).
  Proof using Hshrink.
    move=> H2 H1 Hr.
    have [SL SR] := Hshrink _ _ _ _ _ (proj1 H2) (proj1 H1).
    have G2 : γ[A2] (Backward.refined a2 o2) ⊆ γ[A2] a2 by apply: sound_order; exact: refined_le H2.
    have G1 : γ[A1] (Backward.refined a1 o1) ⊆ γ[A1] a1 by apply: sound_order; exact: refined_le H1.
    have EL : FL (γ[A2] (Backward.refined a2 o2)) (γ[A1] (Backward.refined a1 o1)) (γ[A0] a0)
              ⊆⊇ FL (γ[A2] a2) (γ[A1] a1) (γ[A0] a0).
    { apply/propset_equiv_iff => z. split; last exact: SL.
      move: (HmonoL _ _ G2 _ _ G1 _ _ (fun y (H : y ∈ γ[A0] a0) => H)). by move=> /(_ z). }
    have ER : FR (γ[A2] (Backward.refined a2 o2)) (γ[A1] (Backward.refined a1 o1)) (γ[A0] a0)
              ⊆⊇ FR (γ[A2] a2) (γ[A1] a1) (γ[A0] a0).
    { apply/propset_equiv_iff => z. split; last exact: SR.
      move: (HmonoR _ _ G2 _ _ G1 _ _ (fun y (H : y ∈ γ[A0] a0) => H)). by move=> /(_ z). }
    case: r {Hr} (binary_spec_at_exact_equiv _ _ _ _ _ _ _ EL ER Hr) => [|[o2' o1']] [Hr2 Hr1].
    - by split.
    - split.
      + case: o2' Hr2 => [x|] [X P]; split=> //; last exact: (proj2 H2).
        exact: strict_sqsubseteq_le_trans P (refined_le _ _ _ H2).
      + case: o1' Hr1 => [x|] [X P]; split=> //; last exact: (proj2 H1).
        exact: strict_sqsubseteq_le_trans P (refined_le _ _ _ H1).
  Qed.

  (** A sound answer below an exact one is exact. *)
  Lemma binary_spec_at_exact_le (a2 : A2) (a1 : A1) r r' S2 S1 :
    binary_result_le a2 a1 r r' ->
    binary_spec_at Overapproximates Overapproximates r a2 a1 S2 S1 ->
    binary_spec_at ExactlyRepresents ExactlyRepresents r' a2 a1 S2 S1 ->
    binary_spec_at ExactlyRepresents ExactlyRepresents r a2 a1 S2 S1.
  Proof.
    case: r => [|[o2 o1]]; case: r' => [|[o2' o1']] //= [L2 L1] [[O2 P2] [O1 P1]] [[E2 _] [E1 _]].
    split; split=> //; apply/propset_equiv_iff => z; split.
    - move=> /L2. exact: (proj1 (propset_equiv_iff _ _) E2 z).1.
    - exact: O2.
    - move=> /L1. exact: (proj1 (propset_equiv_iff _ _) E1 z).1.
    - exact: O1.
  Qed.
End Combinators.
