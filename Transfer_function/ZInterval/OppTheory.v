(* OppTheory.v - [Z.opp] transfer function for the ZInterval single-value
   abstraction: [interval_opp] on one interval. Split out of Z_interval.v.

   Filed on its own rather than with [add]/[sub] because [MulTheory.v] and
   [QuotTheory.v] both reduce sign cases through negation (architecture.org:
   "MulTheory imports OppTheory"). *)

(* STATUS: opp (Z.opp): exact, even when the interval may be bottom
     (interval_opp_sound, interval_opp_exact). *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Stdlib.Bool.Bool.
Require Import Quadrivalent.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.ZIntervalOps.
Import ZIntervalOps.Private.

Open Scope Z_scope.
Generalizable All Variables.

(* opp: the unary minus. It is sound and exact, even when the interval may be bottom. *)
Section Interval_opp.

  (** * Negation and best abstraction transfer. *)

  (** The bound-level involution. *)
  Lemma bound_opp_involutive (a : WithTop.with_top Z) : bound_opp (bound_opp a) = a.
  Proof. by case: a => [|a] //=; rewrite Z.opp_involutive. Qed.

  Lemma interval_opp_involutive (i : interval) :
    interval_opp (interval_opp i) = i.
  Proof.
    case: i => [l h] /=. by repeat rewrite -> bound_opp_involutive.
  Qed.

  (** Soundness: [opp] of a point of the input interval lands in the output
      interval, by antitonicity of [Z.opp]. *)
  Lemma interval_opp_sound :
    unary_overapproximation itv itv interval_opp (collecting_forward Z.opp).
  Proof.
    move=> a c. unfold_set. move=> [c0 [Hc0 <-]].
    move: a Hc0 => [[|l] [|h]] /=; unfold_set => Hc0; unfold_set; split => //=.
    all: lia.
  Qed.

  (** Opp is sound and and involution in the abstract, so exact. *)
  Lemma interval_opp_exact:
    unary_exact itv itv interval_opp
      (collecting_forward Z.opp).
  Proof.
    apply: (sound_involutive_exact itv Z.opp interval_opp
              Z.opp_involutive interval_opp_involutive interval_opp_sound).
  Qed.

  (** [interval_opp] preserves ⊑.  Raw [itv] has no [ExactOrder], so this
      has to be checked on the bounds. *)
  Lemma interval_opp_monotone (a b : interval) :
    a ⊑[itv] b -> interval_opp a ⊑[itv] interval_opp b.
  Proof.
    move: a b => [[|la] [|ha]] [[|lb] [|hb]] //=; try lia.
    all: rewrite /GLB.glb_is_included; lia.
  Qed.

  (** The rest of this section is [Section AbstractBijection] instantiated
      at [Z.opp] / [interval_opp], each its own inverse.  The names and
      statements are unchanged; only the proofs are now shared with
      [Z.lnot] and with the translation [c ↦ c + K]. *)

  (** Best abstraction transfers through Z.opp:
      if a is best for S, then opp(a) is best for {z | -z ∈ S}. *)
  Lemma best_abstraction_opp (a : interval) (S : propset Z) :
    BestAbstraction (A:=itv) a S ->
    BestAbstraction (A:=itv) (interval_opp a) {[ z | (-z) ∈ S ]}.
  Proof.
    exact: (best_abstraction_bijection itv Z.opp Z.opp interval_opp interval_opp
              Z.opp_involutive Z.opp_involutive
              interval_opp_involutive interval_opp_involutive
              interval_opp_monotone interval_opp_monotone
              interval_opp_sound interval_opp_sound a S).
  Qed.

  Lemma propset_opp_involutive (S : ℘ Z) :
    {[ z | -z ∈ {[ z' | -z' ∈ S ]} ]} ⊆⊇ S.
  Proof.
    exact: (propset_preimage_cancel Z.opp Z.opp Z.opp_involutive S).
  Qed.

  (** Map a set equivalence through [Z.opp]. *)
  Lemma propset_opp_equiv (S S' : ℘ Z) : S ⊆⊇ S' -> {[z | -z ∈ S]} ⊆⊇ {[z | -z ∈ S']}.
  Proof. exact: (propset_preimage_equiv Z.opp S S'). Qed.

  (** Solving an equivalence for the negated side: an operation that commutes
      with negation states its commutation as [f (-S) ⊆⊇ -(f S)], but what the
      sign-case transports consume is that read the other way round.  Negate
      both sides and cancel — this one propset rule is the whole content of the
      per-operation [collecting_*_opp_{l,r}_inv] lemmas it replaces, and it
      composes by [transitivity] like any other rewriting step. *)
  Lemma propset_opp_equiv_inv (S S' : ℘ Z) :
    S ⊆⊇ {[ z | -z ∈ S' ]} -> {[ z | -z ∈ S ]} ⊆⊇ S'.
  Proof.
    exact: (propset_preimage_equiv_inv Z.opp Z.opp Z.opp_involutive S S').
  Qed.

  (** Non-emptiness transports through [Z.opp], for the existence hypotheses of
      the quarter transports. *)
  Lemma opp_nonempty (S : ℘ Z) : (exists c, c ∈ S) -> exists c, c ∈ {[ z | -z ∈ S ]}.
  Proof. exact: (preimage_nonempty Z.opp Z.opp Z.opp_involutive S). Qed.

  (** IsAlpha transports through interval_opp / Z.opp on both sides, since
      opp is an involutive bijection (concrete and abstract) and exact. *)
  Lemma is_alpha_opp_iff (a : interval) (S : ℘ Z) :
    IsAlpha (A:=itv) a S <-> IsAlpha (A:=itv) (interval_opp a) {[ z | -z ∈ S ]}.
  Proof.
    exact: (is_alpha_bijection_iff itv Z.opp Z.opp interval_opp interval_opp
              Z.opp_involutive Z.opp_involutive
              interval_opp_involutive interval_opp_involutive
              interval_opp_monotone interval_opp_monotone
              interval_opp_sound interval_opp_sound a S).
  Qed.

  (** α-completeness in [collecting_forward] form.  [Z.lnot] had this and
      [Z.opp] did not; the generic section gives both. *)
  Lemma interval_opp_alpha_complete (a : interval) (S : ℘ Z) :
    unary_alpha_complete itv itv interval_opp (collecting_forward Z.opp) a S.
  Proof.
    exact: (bijection_alpha_complete itv Z.opp Z.opp interval_opp interval_opp
              Z.opp_involutive Z.opp_involutive
              interval_opp_involutive interval_opp_involutive
              interval_opp_monotone interval_opp_monotone
              interval_opp_sound interval_opp_sound a S).
  Qed.

  (** ** Best abstraction transport on the collapsed-bottom domain.

      The leaf bestness lemmas of the backward transfer functions that take
      the [bottom] contradiction branch ([Z.rem], the quotient quadrants) are
      stated on [itv_canon_ad], which has a least element — raw [itv] does
      not, so [bottom] is α of ∅ only on the canon domain. The sign-cut
      transports those leaves rest on must therefore run on [itv_canon_ad]
      too. [itv_canon_ad] shares [γ] and the carrier with [itv]
      ([ZIntervalTheory.v]), and has [ExactOrder], so
      [bijection_monotone_of_exact_order] supplies the order hypotheses for
      free — this is the same shape as [is_alpha_cong_opp_iff]. *)

  (** Same soundness on the collapsed domain (γ and carrier unchanged). *)
  Lemma itv_canon_opp_sound :
    unary_overapproximation itv_canon_ad itv_canon_ad interval_opp (collecting_forward Z.opp).
  Proof. exact: interval_opp_sound. Qed.

  Lemma itv_canon_opp_monotone (a b : interval) :
    a ⊑[itv_canon_ad] b -> interval_opp a ⊑[itv_canon_ad] interval_opp b.
  Proof.
    exact: (bijection_monotone_of_exact_order itv_canon_ad Z.opp Z.opp
              interval_opp interval_opp
              Z.opp_involutive interval_opp_involutive
              itv_canon_opp_sound itv_canon_opp_sound a b).
  Qed.

  (** α transports through [interval_opp] / [Z.opp] on [itv_canon_ad].  Twin of
      [is_alpha_opp_iff] on raw [itv]; needed because a canon-domain α is not
      in general an [itv]-α when the abstract side is [bottom]. *)
  Lemma is_alpha_itv_canon_opp_iff (a : interval) (S : ℘ Z) :
    IsAlpha (A:=itv_canon_ad) a S <->
    IsAlpha (A:=itv_canon_ad) (interval_opp a) {[ z | -z ∈ S ]}.
  Proof.
    exact: (is_alpha_bijection_iff itv_canon_ad Z.opp Z.opp interval_opp interval_opp
              Z.opp_involutive Z.opp_involutive
              interval_opp_involutive interval_opp_involutive
              itv_canon_opp_monotone itv_canon_opp_monotone
              itv_canon_opp_sound itv_canon_opp_sound a S).
  Qed.

  (** Negating a sign-definite interval flips its type.  Only the proofs need
      this: in [ZIntervalOps.v] the [Program] coercion builds it inline. *)
  Program Definition opp_neg_pos (i : strictly_negative_interval) : strictly_positive_interval :=
    interval_opp i.
  Next Obligation.
    move: i => [[[|l] [|h]] [Hnb Hh]] //=; simpl in Hnb, Hh; split=> //; lia.
  Qed.

  (** opp preserves non-bottom, so we can lift it to nb_interval. *)
  Lemma interval_opp_preserves_non_bottom i:
    non_bottom i -> non_bottom (interval_opp i).
  Proof. move: i => [[|l] [|h]] //=; lia. Qed.

  (** γ of the negated interval at a single member: the pointwise form of
      [interval_opp_exact], in the shape the sign-case transports rewrite
      with.  Stated pointwise rather than as a [⊆⊇] because every use site
      moves one [Z] across the negation. *)
  Lemma gamma_interval_opp (i : interval) (c : Z) :
    c ∈ γ[itv] (interval_opp i) <-> (- c) ∈ γ[itv] i.
  Proof.
    move: i => [[|l] [|h]]; split; unfold_set; simpl; lia.
  Qed.

  (** ** Which operations are odd, and which are even, under negation.

      The sign-case transports in [MulTheory.v], [QuotTheory.v] and
      [QuotBackwardTheory.v] all run on the same two laws: an *odd* operation
      lets [interval_opp] through ([interval_opp_meet],
      [interval_opp_strictly_positive_part], [collecting_mul_opp_{l,r}],
      [collecting_quot_opp_{l,r}]), and an *even* one absorbs it
      ([itv_max_abs_opp], [itv_gammab_opp_zero], [interval_mul_opp_opp],
      [interval_quot_solve_dividend_opp_opp]).

      They are deliberately *not* a rewrite database.  Two reasons, both
      observed rather than guessed: half of them are conditional on
      [non_bottom], so [autorewrite] would fail silently wherever the side
      condition is not to hand; and the call sites want both orientations —
      [interval_quot_solve_divisor_neg_eq] rewrites [interval_opp_meet]
      backwards to *expose* an [interval_opp], while
      [interval_quot_dividend_from_divisor_half_neg_is_alpha] rewrites it
      forwards to *eliminate* one.  A database has one orientation.

      [classify] is the awkward member: it is **not** odd.  It answers [Pos]
      on the singleton [{0}], whose negation is itself, and on any γ-empty
      [(l, h)] with [h <= 0 <= l].  Excluding both — [non_bottom] and
      [0 ∉ γ i] — is exactly enough, and neither hypothesis can be dropped. *)

  (** The two odd-operation laws the backward division proofs consume:
      [interval_opp] is an order-reversing involution, so it commutes with
      the meet and exchanges the ∓1 clamp's sign halves.  Each is one
      [bound_opp] equation at the two bound combinators it reads. *)
  Lemma interval_opp_meet (a b : interval) :
    interval_opp (ZInterval.meet a b) = ZInterval.meet (interval_opp a) (interval_opp b).
  Proof.
    have Hl : forall x y,
        bound_opp (ZInterval.meet_ub x y) = ZInterval.meet_lb (bound_opp x) (bound_opp y)
      by move=> [|x] [|y] //=; f_equal; lia.
    have Hu : forall x y,
        bound_opp (ZInterval.meet_lb x y) = ZInterval.meet_ub (bound_opp x) (bound_opp y)
      by move=> [|x] [|y] //=; f_equal; lia.
    by move: a b => [la ha] [lb hb] /=; rewrite Hl Hu.
  Qed.

  Lemma interval_opp_strictly_positive_part (i : interval) :
    interval_opp (ZInterval.itv_strictly_positive_part i) =
    ZInterval.itv_strictly_negative_part (interval_opp i).
  Proof.
    have H : forall b,
        bound_opp (ZInterval.clamp_lower_bound 1 b) = ZInterval.clamp_upper_bound (-1) (bound_opp b)
      by move=> [|z] //=; f_equal; lia.
    by move: i => [l h] /=; rewrite H.
  Qed.

  Definition classification_opp (c : classification) : classification :=
    match c with Pos => Neg | Neg => Pos | Across => Across end.

  Lemma classify_opp (i : interval) :
    non_bottom i -> ZInterval.itv_gammab i 0 = false ->
    classify (interval_opp i) = classification_opp (classify i).
  Proof.
    move: i => [[|l] [|h]] Hnb Hz;
      move: Hnb Hz;
      rewrite /ZInterval.itv_gammab /ZInterval.glb_gammab /ZInterval.lub_gammab
              /interval_opp /bound_opp /classify /classification_opp /= ?Z.geb_leb;
      repeat (case: Z.leb_spec => ?) => //=; lia.
  Qed.

  Program Definition nb_interval_opp (i : nb_interval) : nb_interval := interval_opp i.
  Next Obligation.
    move: i => [i Hnb]. simpl. by apply interval_opp_preserves_non_bottom.
  Defined.

End Interval_opp.
