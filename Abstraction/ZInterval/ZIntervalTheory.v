(* ZIntervalTheory.v - Interval arithmetic for integers *)
(* Noth: there are intervals in mathcomp; we could reuse their notations. *)

(* All transfer functions now live in Transfer_function/ZInterval/; what is
   left here is the abstraction itself, the generic α-machinery the operation
   proofs share, and the [classify] inversion lemmas. Each operation's
   strongest result is stated in the header of the file that proves it.

   NOTE: this file still bundles the computational core of the abstraction
   (the extractable lattice/bound definitions) and its mathematical theory.
   The Comp/Theory split prescribed by architecture.org is deferred. *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Stdlib.Bool.Bool.
Require Import Quadrivalent.
Require Import ZInterval.
(* From Hammer Require Import Hammer. *)
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Open Scope Z_scope.             (* Arithmetic operations are all on Z; avoids %Z everywhere. *)
Generalizable All Variables.

Open Scope signature_scope.

From Stdlib Require Export Setoid.
From Stdlib Require Export Classes.Morphisms.
From Stdlib Require Export Morphisms.


Declare Scope interval_scope.
Local Open Scope interval_scope.

(* Maybe not needed. *)
(* From Stdlib Require Import Logic.ProofIrrelevance. *)

(* Strategy: do the proofs on the more general case where we have
   markers for infinity, on the bottom and non-bottom cases.

   From that, we can extract specific proofs when we only have finite
   intervals, and better implementations when Z is positive.

   I should start with the best abstraction proof, as it is useful
   after this.  *)

(* We use two representations:
   - One where Z (and le) is extended with -Inf and +Inf. Used only in proofs.
   - One using option Z, used for representation in the interval.
     This will in particular avoid a lot of case splitting. *)

(** * Definitions, core abstraction. *)

Lemma z_cl_equiv_spec a1 a2: Z.eq a1 a2 <-> Z.le a1 a2 /\ Z.le a2 a1.
Proof.
  unfold Z.eq; split.
  - move => ->; split; reflexivity.
  - move => [H1 H2]. apply Z.le_antisymm; assumption.
Qed.

(** Z forms a concrete lattice with Z.le, Z.min, Z.max. *)
Definition Z_CL : @ConcreteLattice Z :=
  @BuildConcreteLattice Z Z Z.le Z.eq Z.min Z.max
    Z.le_preorder z_cl_equiv_spec
    Z.le_min_l Z.le_min_r Z.min_glb
    Z.le_max_l Z.le_max_r Z.max_lub.

Section AD.
  Definition glb : abstract_lattice Z := GLB.al Z_CL.
  Definition lub : abstract_lattice Z := LUB.al Z_CL.
  Definition glbtop : abstract_lattice Z := GLBUnbounded.al Z_CL.
  Definition lubtop : abstract_lattice Z := LUBUnbounded.al Z_CL.
End AD.

(* Interval is the concrete datatype, and itv is the abstraction.  Be
   careful to use functions from/to intervals/nb_intervals for
   functions to be extracted (and not the coercion from itv/nb_itv);
   otherwise, the extraction is messy. *)
Definition definitional_itv : abstract_lattice Z := IntervalUnbounded.al Z_CL.

(** The generic lattice's join and meet agree pointwise with the extracted
    [ZInterval.join] / [ZInterval.meet], but are not convertible to them. *)
#[local] Lemma definitional_itv_join_eq (i1 i2 : interval) :
  ZInterval.join i1 i2 = i1 ⊔[definitional_itv] i2.
Proof. by move: i1 i2 => [[|l1] [|h1]] [[|l2] [|h2]]. Qed.

#[local] Instance itv_laws :
  @abstract_join_semilattice_laws Z definitional_itv ZInterval.join
    (ajsl_equiv definitional_itv).
Proof.
  split.
  - exact: ajsl_ad_laws.
  - exact: ajsl_equiv_compat.
  - move=> a1 a2; rewrite definitional_itv_join_eq; exact: ajsl_join_compat_l.
  - move=> a1 a2; rewrite definitional_itv_join_eq; exact: ajsl_join_compat_r.
Qed.

(** [definitional_itv]'s abstract domain, with the extracted join and meet as
    its operations: [⊔[itv]] is [ZInterval.join] by conversion, and γ, ⊑ and
    every α-notion stay those of [definitional_itv]. *)
Definition itv : abstract_lattice Z :=
  BuildAbstractLattice definitional_itv ZInterval.join ZInterval.meet
    (ajsl_equiv definitional_itv) itv_laws.

(** Intervals are convex: [γ[itv] i] contains every point lying between
    two of its members. Specialisation of [IntervalUnbounded.convex]. *)
Lemma itv_convex (i : interval) (a b c : Z) :
  a ∈ γ[itv] i -> b ∈ γ[itv] i -> a <= c <= b -> c ∈ γ[itv] i.
Proof. case: i => [[|l] [|h]]; unfold_set; simpl; lia. Qed.

Definition nbitv : abstract_domain Z := NonEmpty.ad itv non_bottom.

Lemma gamma_nbitv_gamma_itv c i: c ∈ γ[nbitv] i <-> c ∈ γ[itv] (`i).
Proof. done. Qed.

(** Set-level form of [gamma_nbitv_gamma_itv], for rewriting a whole
    concretization (rather than a membership) when transporting a result
    proved on [nbitv] down to the raw carrier. *)
Lemma gamma_nbitv_gamma_itv_set (i : nb_interval) : γ[nbitv] i ⊆⊇ γ[itv] (`i).
Proof. split=> c; by rewrite gamma_nbitv_gamma_itv. Qed.



Instance glb_gammaP: forall l z, AutoReflect(z ∈ γ[glb] l)(ZInterval.glb_gammab l z).
Proof. apply/Z.leb_spec0. Qed.

Instance lub_gammaP: forall l z, AutoReflect(z ∈ γ[lub] l)(ZInterval.lub_gammab l z).
Proof. move => l z. apply/Z.leb_spec0. Qed.



Instance itv_gammaP i z: AutoReflect(z ∈ γ[itv] i)(itv_gammab i z).
Proof.
  eassert(forall i, AutoReflect(z ∈ γ[glb] i)(_)) by apply _.
  eassert(forall l, AutoReflect(z ∈ γ[glbtop] l)(_)) by apply _.
  eassert(forall i, AutoReflect(z ∈ γ[lub] i)(_)) by apply _.
  eassert(forall l, AutoReflect(z ∈ γ[lubtop] l)(_)) by apply _.
  eassert(forall i, AutoReflect(z ∈ γ[itv] i)(_)) by apply _.
  apply _.
Qed.


(** On non-bottom intervals, the low and high properties are independent. *)
Lemma nbitv_gammaE c i:
  c ∈ γ[nbitv] i <-> let (l,h) := `i in c ∈ γ[glbtop] (l) /\ c ∈ γ[lubtop] (h).
Proof.
  move: i => [[l h] P]. done.
Qed.

(** Reading one bound off a γ-membership.  The other bound may be [Top], and
    these never look at it — which is what keeps the arithmetic in the transfer
    function proofs free of case splits on bounds they do not use. *)
Lemma gamma_itv_low (l : Z) (h : WithTop.with_top Z) c :
  c ∈ γ[itv] (WithTop.NotTop l, h) -> l <= c.
Proof. by move=> [Hl _]; unfold_set in Hl. Qed.

Lemma gamma_itv_high (l : WithTop.with_top Z) (h : Z) c :
  c ∈ γ[itv] (l, WithTop.NotTop h) -> c <= h.
Proof. by move=> [_ Hh]; unfold_set in Hh. Qed.

(** The same reads, with the bound produced by unification rather than named:
    the shape a hypothesis [snd i = NotTop x] selects.  The mirror of
    [gamma_itv_low] / [gamma_itv_high], for the proofs that destructure the
    interval instead of building it. *)
Lemma itv_high_bound (i : interval) (c x : Z) :
  c ∈ γ[itv] i -> snd i = WithTop.NotTop x -> c <= x.
Proof.
  move: i => [[|l] [|h]] Hc //= [<-]; unfold_set in Hc; simpl in *; lia.
Qed.

Lemma itv_low_bound (i : interval) (c x : Z) :
  c ∈ γ[itv] i -> fst i = WithTop.NotTop x -> x <= c.
Proof.
  move: i => [[|l] [|h]] Hc //= [<-]; unfold_set in Hc; simpl in *; lia.
Qed.

(** Exact order. *)

Global Instance z_leP (z2 z1:Z): (AutoReflect(z2 <= z1)(Z.leb z2 z1)).
Proof. apply Z.leb_spec0. Qed.

Global Instance glbtop_is_includedP a2 a1 :
  AutoReflect(a2 ⊑[glbtop] a1)(ZInterval.glbtop_is_includedb a2 a1).
Proof.
  { apply WithTop.is_includedP. apply _. }
Qed.

Global Instance lubtop_is_includedP a2 a1 :
  AutoReflect(a2 ⊑[lubtop] a1)(ZInterval.lubtop_is_includedb a2 a1).
Proof.
{ apply WithTop.is_includedP. apply _. }
Qed.

Global Instance is_includedP a2 a1:
  (AutoReflect(a2 ⊑[itv] a1)(ZInterval.is_included a2 a1)).
Proof.
  move:a2 => [l2 h2].
  move:a1 => [l1 h1].
  apply Conjunction.is_includedP.
  apply glbtop_is_includedP.
  apply lubtop_is_includedP.
Qed.

(** * Stability of the interval domain.

    Interval [⊑] and γ-membership are decidable (the reflections
    above), hence [¬¬]-stable; and [IsAlpha (A:=itv) …], being a
    [∀/↔/→] of those, is stable too. This lets α-completeness proofs
    extract membership witnesses through the [¬¬]-monad, with no
    decidable-membership hypothesis on the abstracted set. *)
Global Instance itv_le_stable (a b : interval) : Stable (a ⊑[itv] b) :=
  dec_stable (decP (is_includedP a b)).

Global Instance itv_gamma_stable (c : Z) (a : interval) :
  Stable (c ∈ γ[itv] a) :=
  dec_stable (decP (itv_gammaP a c)).

Global Instance is_alpha_itv_stable (αS : interval) (S : ℘ Z) :
  Stable (IsAlpha (A:=itv) αS S).
Proof.
  (* [IsAlpha] unfolds to [∀a, S ⊆ γ a ↔ αS ⊑ a]; typeclass resolution
     assembles stability from [stable_forall]/[stable_iff]/[stable_impl]
     and the [itv_le_stable]/[itv_gamma_stable] leaves. *)
  rewrite /IsAlpha. exact _.
Qed.

(** Leaf [Stable] instances for the [glbtop] / [lubtop] components, so
    that [Stable (IsAlpha (A:=glbtop) …)] / [(A:=lubtop) …] can be
    assembled by typeclass resolution in the same way. *)
Global Instance glbtop_le_stable (a b : WithTop.with_top Z) :
  Stable (a ⊑[glbtop] b) :=
  dec_stable (decP (glbtop_is_includedP a b)).

Global Instance lubtop_le_stable (a b : WithTop.with_top Z) :
  Stable (a ⊑[lubtop] b) :=
  dec_stable (decP (lubtop_is_includedP a b)).

Global Instance glbtop_gamma_stable (c : Z) (a : WithTop.with_top Z) :
  Stable (c ∈ γ[glbtop] a).
Proof.
  case: a => [|x] /=.
  - by unfold_set => _; trivial.
  - exact: (dec_stable (decP (glb_gammaP x c))).
Qed.

Global Instance lubtop_gamma_stable (c : Z) (a : WithTop.with_top Z) :
  Stable (c ∈ γ[lubtop] a).
Proof.
  case: a => [|x] /=.
  - by unfold_set => _; trivial.
  - exact: (dec_stable (decP (lub_gammaP x c))).
Qed.

Global Instance is_alpha_glbtop_stable (α : WithTop.with_top Z) (S : ℘ Z) :
  Stable (IsAlpha (A:=glbtop) α S).
Proof. rewrite /IsAlpha. exact _. Qed.

Global Instance is_alpha_lubtop_stable (α : WithTop.with_top Z) (S : ℘ Z) :
  Stable (IsAlpha (A:=lubtop) α S).
Proof. rewrite /IsAlpha. exact _. Qed.

(** Expose [cl_le Z_CL] as [Z.le] so [unfold_set] descends through the
    [ConcreteLattice] abstraction and [lia]/[nia] see the concrete relation. *)
Global Instance unfold_set_cl_le_Z (a b : Z) :
  UnfoldSet (cl_le Z_CL a b) (a <= b)%Z.
Proof. constructor; rewrite /cl_le /=; tauto. Qed.

(** Constructive Markov-style reverse of [no_upper_bound_implies_top_is_best]
    on [Z]: from [IsAlpha Top S], we cannot constructively extract a witness
    above [M], but we can derive its [~~] form. Z totality
    ([Z.le_gt_cases]) is the only classical-flavoured step. *)
Lemma is_alpha_lubtop_top_nn (S : ℘ Z) (M : Z) :
  IsAlpha (A:=lubtop) WithTop.Top S ->
  ~ ~ (exists c, c ∈ S /\ M < c).
Proof.
  move=> Ha Hnex.
  have Hnotsub: ~ (S ⊆ γ[lubtop] (WithTop.NotTop M)).
  { move=> Hsub. exact: (proj1 (Ha (WithTop.NotTop M)) Hsub). }
  apply: Hnotsub => c Hc.
  destruct (Z.le_gt_cases c M) as [Hle | Hgt].
  - exact Hle.
  - exfalso. apply: Hnex. by exists c; split; [exact Hc | exact Hgt].
Qed.

(** CPS wrapper of [is_alpha_lubtop_top_nn]: extract the witness through any
    [Stable] continuation. *)
Lemma is_alpha_lubtop_top_witness {G : Prop} `{Stable G}
      (S : ℘ Z) (M : Z) :
  IsAlpha (A:=lubtop) WithTop.Top S ->
  ((exists c, c ∈ S /\ M < c) -> G) -> G.
Proof.
  move=> Ha Hk. apply: stable => Hng.
  apply: (is_alpha_lubtop_top_nn S M Ha) => Hex.
  exact: (Hng (Hk Hex)).
Qed.

(** [glbtop] dual of [is_alpha_lubtop_top_nn]: from [IsAlpha Top S]
    (S unbounded below), the [~~] form of "an element below M". *)
Lemma is_alpha_glbtop_top_nn (S : ℘ Z) (M : Z) :
  IsAlpha (A:=glbtop) WithTop.Top S ->
  ~ ~ (exists c, c ∈ S /\ c < M).
Proof.
  move=> Ha Hnex.
  have Hnotsub: ~ (S ⊆ γ[glbtop] (WithTop.NotTop M)).
  { move=> Hsub. exact: (proj1 (Ha (WithTop.NotTop M)) Hsub). }
  apply: Hnotsub => c Hc.
  destruct (Z.le_gt_cases M c) as [Hle | Hgt].
  - exact Hle.
  - exfalso. apply: Hnex. by exists c; split; [exact Hc | exact Hgt].
Qed.

Lemma is_alpha_glbtop_top_witness {G : Prop} `{Stable G}
      (S : ℘ Z) (M : Z) :
  IsAlpha (A:=glbtop) WithTop.Top S ->
  ((exists c, c ∈ S /\ c < M) -> G) -> G.
Proof.
  move=> Ha Hk. apply: stable => Hng.
  apply: (is_alpha_glbtop_top_nn S M Ha) => Hex.
  exact: (Hng (Hk Hex)).
Qed.

(** ∅ has no best abstraction on raw [itv]: an [IsAlpha] for it would be a
    ⊑-minimum, and no interval is below both [(0,0)] and its own lower bound
    raised by one.  So an abstracted set is inhabited — in [~~] form, a
    witness not being extractable from a bare [IsAlpha]. *)
Lemma itv_is_alpha_nonempty_nn (i : interval) (S : ℘ Z) :
  IsAlpha (A:=itv) i S -> ~ ~ (exists c, c ∈ S).
Proof.
  move=> Ha Hnex.
  have Hle : forall a : interval, i ⊑[itv] a.
  { move=> a. apply: (proj1 (Ha a)) => c Hc.
    exfalso. apply: Hnex. by exists c. }
  case: i Ha Hle => [[|l] [|h]] Ha Hle.
  - by have := Hle (WithTop.NotTop 0, WithTop.NotTop 0); rewrite /sqsubseteq /=; case.
  - by have := Hle (WithTop.NotTop 0, WithTop.NotTop h); rewrite /sqsubseteq /=; case.
  - by have := Hle (WithTop.NotTop l, WithTop.NotTop 0); rewrite /sqsubseteq /=; case.
  - have := Hle (WithTop.NotTop (l + 1), WithTop.NotTop h).
    rewrite /sqsubseteq /= /GLB.glb_is_included. by move=> [? _]; lia.
Qed.

(** CPS wrapper: the witness reaches any [Stable] continuation, and
    [is_alpha_itv_stable] makes every [IsAlpha (A:=itv) …] goal one. *)
Lemma itv_is_alpha_nonempty_witness {G : Prop} `{Stable G}
      (i : interval) (S : ℘ Z) :
  IsAlpha (A:=itv) i S -> ((exists c, c ∈ S) -> G) -> G.
Proof.
  move=> Ha Hk. apply: stable => Hng.
  apply: (itv_is_alpha_nonempty_nn i S Ha) => Hex.
  exact: (Hng (Hk Hex)).
Qed.


Lemma z_is_unbounded : forall a : Z, exists a' : Z, a' <= a /\ ~ (a' = a).
Proof.
  move=>a. exists (a-1). lia.
Qed.

Lemma z_is_unbounded_up : forall a : Z, exists a' : Z, a <= a' /\ ~ (a' = a).
Proof.
  move=>a. exists (a+1). lia.
Qed.

Lemma z_le_antisymm: Antisymmetric Z (=) Z.le.
Proof. apply _. Qed.


(** ExactOrder for non-empty Z intervals: instantiate the generic
    IntervalUnbounded lemma with Z's unboundedness and antisymmetry. *)
Instance IntervalUnbounded_ExactOrder: ExactOrder nbitv :=
  IntervalUnbounded.nonempty_exact_order Z_CL 0
    (GLBUnbounded.glbunbounded_is_included_exact
       Z.le z_is_unbounded z_le_antisymm)
    (LUBUnbounded.lubunbounded_is_included_exact
       Z.le z_is_unbounded_up z_le_antisymm).


(** * Galois connections. *)

Instance is_alpha_glb: StrongAlphaRelation glb := BoundAbstraction.GLB.galois Z.le.
Instance is_alpha_lub: StrongAlphaRelation lub := BoundAbstraction.LUB.galois Z.le.

Instance is_alpha_glbtop: WeakAlphaRelation glbtop := BoundAbstraction.GLBUnbounded.galoisW Z.le z_is_unbounded z_le_antisymm.
Program Instance is_alpha_lubtop: WeakAlphaRelation lubtop := BoundAbstraction.LUBUnbounded.galoisW Z.le _ _.
Next Obligation.
  unfold CRelationClasses.flip. exists (a+1). lia.
Qed.

Instance galoisW : WeakAlphaRelation itv := AbstractionCombination.Conjunction.galoisW glbtop lubtop is_alpha_glbtop is_alpha_lubtop.

(** Strong α relation for [lubtop] on [Z]: a true biconditional with
    [IsAlpha], obtained by carrying the classical content of the [Top] case
    inside the relation itself (per-[M] [~~] witness). The [NotTop] case
    matches the weak relation. The weak instance [is_alpha_lubtop] is kept
    around because constructing an [IsAlpha Top S] is easier via
    [no_upper_bound] (no [~~]); the strong instance is for *consuming* an
    [IsAlpha Top]. *)
Definition lubtop_strong_α (αS : lubtop) (S : ℘ Z) : Prop :=
  match αS with
  | WithTop.NotTop a => LUB.is_lub Z.le a S
  | WithTop.Top => forall M, ~ ~ (exists c, c ∈ S /\ M < c)
  end.

Lemma lubtop_strong_α_iff (a : lubtop) (S : ℘ Z) :
  lubtop_strong_α a S <-> IsAlpha (A:=lubtop) a S.
Proof.
  case: a => [|a] /=.
  - (* Top *)
    split.
    + move=> Hwit b; case: b => [|M] /=.
      * by unfold_set; split.
      * unfold_set; split; [|by []].
        move=> Hsub. apply: (Hwit M) => [[c [Hcin Hcgt]]].
        have Hle := Hsub _ Hcin. unfold_set in Hle. lia.
    + move=> Ha M. exact: is_alpha_lubtop_top_nn.
  - (* NotTop *)
    split.
    + (* LUB.is_lub a S → IsAlpha (NotTop a) S *)
      move=> Hlub.
      apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_lubtop) (WithTop.NotTop a) S).
      exact Hlub.
    + exact: (IsAlpha_lubtop_NotTop_is_lub Z.le a S).
Qed.

Program Instance lubtop_strong : StrongAlphaRelation lubtop :=
  { strong_α_relation := lubtop_strong_α }.
Next Obligation. exact: lubtop_strong_α_iff. Qed.

(** Witness that the strong instance unlocks no-best-abstraction proofs:
    a bounded set cannot have [Top] as its best abstraction. The weak
    instance is insufficient for this — only the biconditional reduces
    [~ IsAlpha Top S] to a constructive "S is bounded above" claim. *)
Example lubtop_top_not_best_for_bounded :
  ~ IsAlpha (A:=lubtop) WithTop.Top {[ z : Z | -10 <= z <= 10 ]}.
Proof.
  rewrite -lubtop_strong_α_iff /=.
  move=> Hwit. apply: (Hwit 10) => [[c [Hcin Hcgt]]].
  unfold_set in Hcin. lia.
Qed.


Global Instance itv_join_is_lub : JoinIsLUB itv.
Proof.
  move=> a1 a2 c H1 H2.
  have -> : a1 ⊔[itv] a2 = a1 ⊔[definitional_itv] a2 := definitional_itv_join_eq a1 a2.
  exact: (IntervalUnbounded.IntervalUnbounded_JoinIsLUB Z_CL).
Qed.

(** ** Meet.

    [ZInterval.meet] is *exact*: it concretizes to the intersection. Contrast with the
    join, which only over-approximates the union.

    In calculational derivations, it allows turns the [∩] introduced by inverting the
    operation into an abstract operation without loss of precision. *)

Lemma itv_meet_exact (i1 i2 : interval) :
  γ[itv] (ZInterval.meet i1 i2) ⊆⊇ γ[itv] i1 ∩ γ[itv] i2.
Proof.
  move: i1 i2 => [[|l1] [|h1]] [[|l2] [|h2]];
    unfold_set_equiv => c; unfold_set; simpl; lia.
Qed.

(** The same fact pointwise, as a view.  [itv_meet_exact] is the statement a
    calculational derivation wants; this is the one a proof *about a member*
    wants, and going through the set-level form costs a [proj1]/[proj2] and an
    [unfold_set] to take the [∩] apart again at every use.  With this, a
    hypothesis is taken apart by [move=> /itv_meetE [H1 H2]] and a goal is built
    by [apply/itv_meetE; split].

    TODO: this shape is under-used in the development and there are probably
    more of them worth naming. *)
Lemma itv_meetE (i1 i2 : interval) (c : Z) :
  c ∈ γ[itv] (ZInterval.meet i1 i2) <-> c ∈ γ[itv] i1 /\ c ∈ γ[itv] i2.
Proof.
  move: i1 i2 => [[|l1] [|h1]] [[|l2] [|h2]]; split; unfold_set; simpl; lia.
Qed.

(** Non-bottomness of a meet from the four mixed bounds — the shape the
    backward solvers that bound one operand end per constraint reach: each
    [fst a, snd b] pair is exactly one of the two [_complete] conclusions, so
    a witness follows from [non_bottom_non_empty] with no case analysis. *)
Lemma itv_meet_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (fst a, snd b) ->
  non_bottom (fst b, snd a) -> non_bottom (ZInterval.meet a b).
Proof.
  move: a b => [[|la] [|ha]] [[|lb] [|hb]] //=; rewrite /ZInterval.meet /=; lia.
Qed.

(** The meet of two bounds is always *one of them*, and the inclusion test
    on that bound says which. *)
Lemma meet_lb_E (a b : WithTop.with_top Z) :
  ZInterval.meet_lb a b = if ZInterval.glbtop_is_includedb a b then a else b.
Proof.
  move: a b => [|x] [|y] //=.
  case: (Z.leb_spec0 y x) => H; f_equal; lia.
Qed.

Lemma meet_ub_E (a b : WithTop.with_top Z) :
  ZInterval.meet_ub a b = if ZInterval.lubtop_is_includedb a b then a else b.
Proof.
  move: a b => [|x] [|y] //=.
  case: (Z.leb_spec0 x y) => H; f_equal; lia.
Qed.

(** The meet is a lower bound in the abstract order. *)
Lemma itv_meet_lower_bound_l (i1 i2 : interval) : ZInterval.meet i1 i2 ⊑[itv] i1.
Proof.
  apply/is_includedP.
  move: i1 i2 => [[|l1] [|h1]] [[|l2] [|h2]] //=;
    repeat (apply/andP; split=> //); apply/Z.leb_spec0; lia.
Qed.

(** ** Bound-level meet identities and clamps.

     Meeting an abstract bound with [Top] is the identity, but the or-pattern
     in [meet_lb]/[meet_ub] compiles to a match on the *first* argument, so it
     does not reduce on a variable bound.  These two lemmas make that
     reduction explicit.  [QuotBackwardTheory.v] used to carry them; they are
     carrier facts and belong here. *)
Lemma meet_lb_top_r (a : WithTop.with_top Z) : ZInterval.meet_lb a WithTop.Top = a.
Proof. by case: a. Qed.

Lemma meet_ub_top_r (a : WithTop.with_top Z) : ZInterval.meet_ub a WithTop.Top = a.
Proof. by case: a. Qed.

(** The specialised [clamp_*_bound] is exactly the generic [meet_lb] /
    [meet_ub] with a known concrete second argument.  This is the bridge
     from the efficient form to any lemma stated on [meet]. *)
Lemma clamp_lower_bound_meetE (k : Z) (b : WithTop.with_top Z) :
  ZInterval.clamp_lower_bound k b = ZInterval.meet_lb b (WithTop.NotTop k).
Proof. by case: b. Qed.

Lemma clamp_upper_bound_meetE (k : Z) (b : WithTop.with_top Z) :
  ZInterval.clamp_upper_bound k b = ZInterval.meet_ub b (WithTop.NotTop k).
Proof. by case: b. Qed.

(** ** Sign halves: the interval-level [strictly_negative_part] /
     [strictly_positive_part].

     The efficient form clamps only the relevant bound; the bridge back to
     the generic [meet] form is one rewrite.  The pointwise [γ] view is the
     one the backward quotient proofs use most. *)

Lemma itv_strictly_negative_part_meetE (i : interval) :
  ZInterval.itv_strictly_negative_part i =
  ZInterval.meet i (WithTop.Top, WithTop.NotTop (-1)).
Proof.
  move: i => [l h]. rewrite /ZInterval.itv_strictly_negative_part
    /ZInterval.meet /= meet_lb_top_r clamp_upper_bound_meetE. by case: h.
Qed.

Lemma itv_strictly_positive_part_meetE (i : interval) :
  ZInterval.itv_strictly_positive_part i =
  ZInterval.meet i (WithTop.NotTop 1, WithTop.Top).
Proof.
  move: i => [l h]. rewrite /ZInterval.itv_strictly_positive_part
    /ZInterval.meet /= meet_ub_top_r clamp_lower_bound_meetE. by case: l.
Qed.

Lemma itv_strictly_negative_partE (i : interval) (c : Z) :
  c ∈ γ[itv] (ZInterval.itv_strictly_negative_part i) <-> c ∈ γ[itv] i /\ c <= -1.
Proof.
  rewrite itv_strictly_negative_part_meetE itv_meetE.
  by split=> -[H1 H2]; split=> //; move: H2; unfold_set; simpl; lia.
Qed.

Lemma itv_strictly_positive_partE (i : interval) (c : Z) :
  c ∈ γ[itv] (ZInterval.itv_strictly_positive_part i) <-> c ∈ γ[itv] i /\ 1 <= c.
Proof.
  rewrite itv_strictly_positive_part_meetE itv_meetE.
  by split=> -[H1 H2]; split=> //; move: H2; unfold_set; simpl; lia.
Qed.

(** The same, for the halves cut at [0] ([itv_negative_or_zero_part] /
    [itv_positive_or_zero_part]).  Proved directly: unlike the ∓1 halves these have no
    [meet] form to go through, the clamp constant being the same [0] the
    bound is compared against. *)
Lemma itv_negative_or_zero_partE (i : interval) (c : Z) :
  c ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i) <-> c ∈ γ[itv] i /\ c <= 0.
Proof.
  move: i => [l h]; split=> H; move: H;
    rewrite /ZInterval.itv_negative_or_zero_part; case: l => [|l]; case: h => [|h];
    unfold_set; simpl; move=> *; repeat split; lia.
Qed.

Lemma itv_positive_or_zero_partE (i : interval) (c : Z) :
  c ∈ γ[itv] (ZInterval.itv_positive_or_zero_part i) <-> c ∈ γ[itv] i /\ 0 <= c.
Proof.
  move: i => [l h]; split=> H; move: H;
    rewrite /ZInterval.itv_positive_or_zero_part; case: l => [|l]; case: h => [|h];
    unfold_set; simpl; move=> *; repeat split; lia.
Qed.

(** ** Absorbing a sign clamp into a meet.

     Clamping one operand of a meet changes nothing when the *other* operand
     is already clamped at least as tightly: [meet_lb] is a [Z.max], so a [1]
     already present on one side makes a [1] on the other side invisible.

     This is what makes the ∓1 clamp on the incoming divisor redundant in
     [interval_quot_solve_divisor_split] ([ZIntervalBackwardOps.v]) — the solve
     half it is met with is itself clamped off zero. It stops being redundant
     the moment the half carries a *better* bound than ∓1, which is what the
     congruence product's snapped divisor halves supply. *)
Lemma meet_lb_clamp_lower_absorb (k v : Z) (a : WithTop.with_top Z) :
  k <= v ->
  ZInterval.meet_lb (ZInterval.clamp_lower_bound k a) (WithTop.NotTop v)
  = ZInterval.meet_lb a (WithTop.NotTop v).
Proof. by case: a => [|z] /= H; f_equal; lia. Qed.

Lemma meet_ub_clamp_upper_absorb (k v : Z) (a : WithTop.with_top Z) :
  v <= k ->
  ZInterval.meet_ub (ZInterval.clamp_upper_bound k a) (WithTop.NotTop v)
  = ZInterval.meet_ub a (WithTop.NotTop v).
Proof. by case: a => [|z] /= H; f_equal; lia. Qed.

Lemma itv_meet_strictly_positive_part_absorb (i x : interval) (v : Z) :
  fst x = WithTop.NotTop v -> 1 <= v ->
  ZInterval.meet (ZInterval.itv_strictly_positive_part i) x = ZInterval.meet i x.
Proof.
  move: i x => [l h] [lx hx] /= -> Hv.
  by rewrite /ZInterval.meet /ZInterval.itv_strictly_positive_part /=
             (meet_lb_clamp_lower_absorb 1 v l Hv).
Qed.

Lemma itv_meet_strictly_negative_part_absorb (i x : interval) (v : Z) :
  snd x = WithTop.NotTop v -> v <= -1 ->
  ZInterval.meet (ZInterval.itv_strictly_negative_part i) x = ZInterval.meet i x.
Proof.
  move: i x => [l h] [lx hx] /= -> Hv.
  by rewrite /ZInterval.meet /ZInterval.itv_strictly_negative_part /=
             (meet_ub_clamp_upper_absorb (-1) v h Hv).
Qed.

(** ** Carrying a concrete bound through a meet.

     A meet only tightens: if one operand's low bound is a concrete [v], the
     meet's is concrete and no smaller.  This is what transports the divisor
     solver's ∓1 clamp through the meet with the incoming divisor
     ([QuotBackwardTheory.v]), where the clamped bound is what makes the
     unsplit dividend solver the right one to call. *)
Lemma itv_meet_low_ge (i x : interval) (v : Z) :
  fst x = WithTop.NotTop v ->
  exists w, v <= w /\ fst (ZInterval.meet i x) = WithTop.NotTop w.
Proof.
  move: i x => [l h] [lx hx] /= ->.
  by case: l => [|a] /=; [exists v | exists (Z.max a v)]; split=> //; lia.
Qed.

Lemma itv_meet_high_le (i x : interval) (v : Z) :
  snd x = WithTop.NotTop v ->
  exists w, w <= v /\ snd (ZInterval.meet i x) = WithTop.NotTop w.
Proof.
  move: i x => [l h] [lx hx] /= ->.
  by case: h => [|a] /=; [exists v | exists (Z.min a v)]; split=> //; lia.
Qed.

(** ** Structural equality of intervals. *)

Lemma bound_equalP (a b : WithTop.with_top Z) : reflect (a = b) (ZInterval.bound_equal a b).
Proof.
  case: a => [|x]; case: b => [|y] /=; try by constructor.
  case: (Z.eqb_spec x y) => [->|Hne]; constructor=> //. by case.
Qed.

Lemma itv_equalP (i1 i2 : interval) : reflect (i1 = i2) (ZInterval.equiv i1 i2).
Proof.
  move: i1 i2 => [l1 h1] [l2 h2] /=.
  case: (bound_equalP l1 l2) => [->|Hl] /=; last by constructor => - [].
  case: (bound_equalP h1 h2) => [->|Hh] /=; first by constructor.
  by constructor => - [].
Qed.

(** ⊑ is antisymmetric on each bound abstraction, hence on [interval], with no
    side condition.  Nothing about [Z] is involved beyond [z_le_antisymm].

    Note that typeclass resolution has to go through the [abstract_lattice] →
    [abstract_domain] coercion and the [al]/[ad] definitions. For this, the
    idiom is to pass the hypotheses explicitly, as in [antisymmetry H1 H2].  A
    bare [apply: antisymmetry] on a goal [a = b] leaves the relation an evar,
    and resolution then searches every [Antisymmetric] instance in scope. *)
Global Instance glbtop_antisym : Antisymmetric glbtop (=) (⊑[glbtop]) :=
  GLBUnbounded.ad_antisymmetric Z.le (Hanti := z_le_antisymm).

Global Instance lubtop_antisym : Antisymmetric lubtop (=) (⊑[lubtop]) :=
  LUBUnbounded.ad_antisymmetric Z.le (Hanti := z_le_antisymm).

Global Instance itv_antisym : Antisymmetric itv (=) (⊑[itv]) :=
  IntervalUnbounded.ad_antisymmetric Z.le (Hanti := z_le_antisymm).

(** Non-bottom intervals: non_bottom is equivalent to non-empty concretization. *)
Lemma non_bottom_non_empty:
  forall i:interval, (non_bottom i) <->  exists c, c ∈ γ[itv] i.
Proof. exact (IntervalUnbounded.non_bottom_non_empty Z_CL 0). Qed.

(** An interval that abstracts a non-empty set is non-bottom: α-completeness
    makes γ contain the set ([gamma_alpha_extensive]), so any witness in the set
    is a witness in γ.  Spelled out once because the sign-split proofs need it
    for each half they produce. *)
Lemma non_bottom_of_is_alpha (i : interval) (S : ℘ Z) (c : Z) :
  IsAlpha (A:=itv) i S -> c ∈ S -> non_bottom i.
Proof.
  move=> Ha Hc; apply/non_bottom_non_empty.
  exists c; exact: (gamma_alpha_extensive itv _ _ Ha c Hc).
Qed.

(** A witness makes a set non-empty.  Spelled out because the codebase's
    non-emptiness hypotheses are existentials, while the sign split now hands
    back the actual extremal elements. *)
Lemma nonempty_of_mem {C : Type} (S : ℘ C) (c : C) : c ∈ S -> exists c', c' ∈ S.
Proof. by move=> Hc; exists c. Qed.

(** [ZInterval.join] preserves non-bottom: the union of two non-empty intervals is
    non-empty. (Used by the split-aware lattice check, where [join] is typed
    over the non-empty carrier and so must package an [nb_interval].) *)
Lemma itv_join_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZInterval.join a b).
Proof.
  move=> /non_bottom_non_empty Ha _.
  apply/non_bottom_non_empty.
  exact: NonEmpty.nonempty_join_sound itv a b Ha.
Qed.

(** ** Collapsed-bottom intervals.

    The carrier [interval] has many syntactic representations of [∅]
    (any [(NotTop l, NotTop h)] with [l > h]). The [CollapsedBottom]
    combinator from [AbstractionCombination.v] widens the abstract
    order so that every γ-empty element is below everything:

    - The carrier is unchanged: no subset type, no smart constructor.
    - The order becomes [¬ is_empty a1 ∨ a1 ⊑ a2], making all
      γ-empty elements [⊑]-equivalent.
    - The join is redefined so that γ-empty elements act as identities
      ([⊥ ⊔ x = x]).
    - [ExactOrder] and [JoinIsLUB] are recovered.

    This is simpler than the [CanonicalBottom] approach (which restricts
    the carrier to a single chosen γ-empty representative and requires
    a smart constructor, a decidable equality with [bottom], and a
    subset type): here, bottom-testing is done by [non_bottomb], which
    is O(1) on the bounds. *)

Lemma non_bottombP i : reflect (non_bottom i) (non_bottomb i).
Proof.
  case: i => [[|l] [|h]] /=; try by constructor.
  apply: Z.leb_spec0.
Qed.

(** [intersects] is literally the meet-then-test the backward feasibility
    checks used to inline: this is what lets every [meet]/[non_bottomb] proof
    switch to [intersects] by rewriting this first. *)
Lemma intersects_meet_non_bottom (i1 i2 : interval) :
  intersects i1 i2 = non_bottomb (ZInterval.meet i1 i2).
Proof. by []. Qed.

(** The reflection lemma for [intersects], dual to [non_bottombP]: the test
    decides exactly "the two concretizations share a point". *)
Lemma intersectsP (i1 i2 : interval) :
  reflect (exists c, c ∈ γ[itv] i1 /\ c ∈ γ[itv] i2) (intersects i1 i2).
Proof.
  rewrite /intersects.
  apply: (iffP (non_bottombP (ZInterval.meet i1 i2))).
  - move=> /non_bottom_non_empty [c /itv_meetE [H1 H2]].
    exists c; split=> //.
  - move=> [c [H1 H2]].
    apply/non_bottom_non_empty. exists c. apply/itv_meetE; split=> //.
Qed.

(** Symmetry: the meet is symmetric, and [non_bottomb] does not care which
    side the pair came from. *)
Lemma intersects_comm (i1 i2 : interval) : intersects i1 i2 = intersects i2 i1.
Proof.
  case: i1 i2 => [[|l1] [|h1]] [[|l2] [|h2]];
    rewrite /intersects /meet /non_bottomb /=; try by [].
  1: by rewrite (Z.min_comm h1 h2).
  by rewrite (Z.max_comm l1 l2).
  by rewrite (Z.min_comm h1 h2).
  by rewrite (Z.max_comm l1 l2).
  by rewrite (Z.max_comm l1 l2) (Z.min_comm h1 h2).
Qed.

(** A feasible intersection certifies each operand non-empty: a common point
    is a point of [i1] (and of [i2]). *)
Lemma intersects_non_bottom_l (i1 i2 : interval) :
  intersects i1 i2 -> non_bottom i1.
Proof.
  move=> /intersectsP [c [Hc _]]; apply/non_bottom_non_empty; exists c; exact: Hc.
Qed.

Lemma intersects_non_bottom_r (i1 i2 : interval) :
  intersects i1 i2 -> non_bottom i2.
Proof.
  move=> /intersectsP [c [_ Hc]]; apply/non_bottom_non_empty; exists c; exact: Hc.
Qed.

(** A bottom interval really does concretize to ∅. *)
Lemma non_bottom_empty i : ~ non_bottom i -> γ[itv] i ⊆⊇ ∅.
Proof.
  move=> /non_bottom_non_empty Hn.
  apply propset_equiv_empty_iff. exact: Hn.
Qed.

(** γ-emptiness of an interval, in the form [CollapsedBottom] asks. *)
Lemma itv_is_empty_iff (i : interval) :
  CollapsedBottom.is_empty itv i <-> non_bottomb i = false.
Proof.
  rewrite /CollapsedBottom.is_empty propset_equiv_empty_iff -non_bottom_non_empty.
  split=> [H | E H].
  - by case: (non_bottombP i) => // Hnb; case: (H Hnb).
  - by move: H => /non_bottombP; rewrite E.
Qed.

Definition itv_bottomb (i : interval) : bool := ~~ non_bottomb i.

Global Instance itv_bottom_test : BottomTest itv itv_bottomb.
Proof. move=> i Hb. apply/itv_is_empty_iff. exact: negbTE. Qed.

Global Instance itv_exact_bottom_test : ExactBottomTest itv itv_bottomb.
Proof.
  move=> i. apply: (iffP idP); first exact: bottomb_empty.
  move=> /itv_is_empty_iff E. by rewrite /itv_bottomb E.
Qed.

Global Instance itv_decide_membership : DecideMembership itv :=
  Build_DecideMembership _ itv itv_gammab itv_gammaP.

(** The decision procedure [CollapsedBottom] takes as a parameter. Must be
    transparent. *)
Definition itv_is_empty_dec (i : itv) :
  {CollapsedBottom.is_empty itv i} + {~ CollapsedBottom.is_empty itv i} :=
  match Sumbool.sumbool_of_bool (non_bottomb i) with
  | left E => right (fun H => Bool.diff_true_false
                                (eq_trans (eq_sym E)
                                   (proj1 (itv_is_empty_iff i) H)))
  | right E => left (proj2 (itv_is_empty_iff i) E)
  end.

(** Exact order on non-empty intervals: γ-inclusion implies abstract
    inclusion. Needed for [CollapsedBottom_ExactOrder].

    Proved via [nbitv] ([NonEmpty.ad itv non_bottom]), which has
    [ExactOrder] (via [nonempty_exact_order]). Since [i2] is also
    non-empty (witness from [i1] transfers by inclusion), both
    elements land in the [NonEmpty] carrier. *)
Lemma itv_exact_pos (i1 i2 : itv) :
  ~ CollapsedBottom.is_empty itv i1 ->
  γ[itv] i1 ⊆ γ[itv] i2 -> i1 ⊑[itv] i2.
Proof.
  move=> Hne Hsub.
  case: (non_bottombP i1) => [Hnb1 | Hnb1].
  - have Hnb2 : non_bottom i2.
    { move: Hnb1 => /non_bottom_non_empty [c Hc].
      apply non_bottom_non_empty. exists c. unfold_set in *. exact: (Hsub c Hc). }
    exact: (proj2 (exact_order (A:=nbitv) (exist _ i1 Hnb1) (exist _ i2 Hnb2)) Hsub).
  - exfalso. apply: Hne. unfold CollapsedBottom.is_empty. split.
    + rewrite /(_ ⊆ _). move=> c Hc. apply Hnb1.
      apply non_bottom_non_empty. exists c. exact: Hc.
    + move=> c [].
Qed.

(** The collapsed-bottom interval lattice. Same carrier ([interval]),
    same [γ], same meet — only [⊑] and [⊔] change. *)
Definition itv_canon_al : abstract_lattice Z :=
  CollapsedBottom.al_lub itv itv_is_empty_dec.

Definition itv_canon_ad : abstract_domain Z := al_ajsl itv_canon_al.
Definition itv_canon_ajsl : abstract_join_semilattice Z := al_ajsl itv_canon_al.

Global Instance itv_canon_join_is_lub : JoinIsLUB itv_canon_ajsl.
Proof. apply CollapsedBottom.CollapsedBottom_JoinIsLUB. apply _. Qed.

Global Instance itv_canon_exact_order : ExactOrder itv_canon_ad.
Proof. apply CollapsedBottom.CollapsedBottom_ExactOrder. exact: itv_is_empty_dec. exact: itv_exact_pos. Qed.

(** [⊔[itv_canon_ajsl]] is built from the [sumbool] [itv_is_empty_dec], whose
    [Prop] payload has no business in code.  This identifies it with the
    boolean-guarded [join_possibly_bottom] ([ZInterval.v]), so an operation may
    be written with the latter and reasoned about with the former — in
    particular inheriting [itv_canon_join_is_lub]. *)
Lemma itv_canon_join_eq (a b : interval) :
  a ⊔[itv_canon_ajsl] b = join_possibly_bottom a b.
Proof.
  rewrite /(_ ⊔[itv_canon_ajsl] _) /= /CollapsedBottom.join_lub_compat
          /itv_is_empty_dec /join_possibly_bottom.
  by case: (Sumbool.sumbool_of_bool (non_bottomb a)) => -> //;
     case: (Sumbool.sumbool_of_bool (non_bottomb b)) => ->.
Qed.

(** Being a best abstraction on [itv_canon_ad] is being a *sound* one that is
    additionally best on [itv] whenever it is non-bottom. *)
Lemma is_alpha_itv_canon_iff (a : interval) (S : ℘ Z) :
  IsAlpha (A:=itv_canon_ad) a S <->
  S ⊆ γ[itv] a /\ (non_bottomb a = true -> IsAlpha (A:=itv) a S).
Proof.
  split.
  - move=> Hc; split.
    { apply: (proj2 (Hc a)). reflexivity. }
    move=> Ea. have Hne : ~ CollapsedBottom.is_empty itv a
      by move=> /(proj1 (itv_is_empty_iff a)); rewrite Ea.
    move=> b; split.
    + move=> HS. by case: (proj1 (Hc b) HS) => [/Hne [] | Hle].
    + move=> Hle. exact: (proj2 (Hc b) (or_intror Hle)).
  - move=> [Hsub HT].
    case Ea : (non_bottomb a); last first.
    + have Hemp := proj2 (itv_is_empty_iff a) Ea.
      move=> b; split=> _; last by move=> z /Hsub /(proj1 Hemp) [].
      by left.
    + have Ha := HT Ea.
      have Hne : ~ CollapsedBottom.is_empty itv a
        by move=> /(proj1 (itv_is_empty_iff a)); rewrite Ea.
      move=> b; split.
      * move=> HS. right. exact: (proj1 (Ha b) HS).
      * case=> [Hemp | Hle]; first by case: (Hne Hemp).
        exact: (proj2 (Ha b) Hle).
Qed.

(** * Membership through the guarded join.

    [join_possibly_bottom] ([ZInterval.v]) is what every backward transfer
    function whose answer is a join of sign halves returns, so soundness of
    each half and the join's universal property are needed once per such
    operation. *)

(**
    Both are [join_sound] ([AbstractLattice.v]) at the computational join,
    which is the lattice's ⊔ by conversion. Proved that
    way rather than by cases on the bounds, so that they follow the lattice
    rather than [ZInterval.join]'s definition.
 *)
Lemma itv_join_sound_l (a b : interval) (c : Z) :
  c ∈ γ[itv] a -> c ∈ γ[itv] (ZInterval.join a b).

Proof.
  move=> Hc; by apply: (join_sound itv); unfold_set; left.
Qed.

Lemma itv_join_sound_r (a b : interval) (c : Z) :
  c ∈ γ[itv] b -> c ∈ γ[itv] (ZInterval.join a b).

Proof.
  move=> Hc; by apply: (join_sound itv); unfold_set; right.
Qed.

(** The join of two intervals, one lying to the left of the other, is
    their outer bounds. *)
Lemma itv_join_outer (a b : interval) :
  GLBUnbounded.leinf Z.le (fst a) (fst b) -> LUBUnbounded.leinf Z.le (snd a) (snd b) ->
  ZInterval.join a b = (fst a, snd b).
Proof.
  move: a b => [[|la] [|ha]] [[|lb] [|hb]] //= Hl Hh;
    congr pair; try congr WithTop.NotTop; lia.
Qed.

Lemma itv_join_outer_rev (a b : interval) :
  GLBUnbounded.leinf Z.le (fst b) (fst a) -> LUBUnbounded.leinf Z.le (snd b) (snd a) ->
  ZInterval.join a b = (fst b, snd a).
Proof.
  move: a b => [[|la] [|ha]] [[|lb] [|hb]] //= Hl Hh;
    congr pair; try congr WithTop.NotTop; lia.
Qed.

(** Joins regroup freely: the bounds are a [min] and a [max]. *)
Lemma itv_join_interchange (a b c d : interval) :
  ZInterval.join (ZInterval.join a b) (ZInterval.join c d)
  = ZInterval.join (ZInterval.join a c) (ZInterval.join b d).
Proof.
  move: a b c d => [la ha] [lb hb] [lc hc] [ld hd] /=. congr pair.
  - case: la lb lc ld => [|?] [|?] [|?] [|?] //=; congr WithTop.NotTop; lia.
  - case: ha hb hc hd => [|?] [|?] [|?] [|?] //=; congr WithTop.NotTop; lia.
Qed.

Lemma join_possibly_bottom_sound_l (a b : interval) (c : Z) :
  c ∈ γ[itv] a -> c ∈ γ[itv] (join_possibly_bottom a b).

Proof.
  move=> Hc.
  rewrite /join_possibly_bottom.
  have Hnb : ZInterval.non_bottomb a by apply/non_bottombP; apply/non_bottom_non_empty; exists c.
  rewrite Hnb.
  case: (ZInterval.non_bottomb b) => //.
  exact: itv_join_sound_l.
Qed.

Lemma join_possibly_bottom_sound_r (a b : interval) (c : Z) :
  c ∈ γ[itv] b -> c ∈ γ[itv] (join_possibly_bottom a b).

Proof.
  move=> Hc.
  rewrite /join_possibly_bottom.
  have Hnb : ZInterval.non_bottomb b by apply/non_bottombP; apply/non_bottom_non_empty; exists c.
  rewrite Hnb.
  case: (ZInterval.non_bottomb a) => //.
  exact: itv_join_sound_r.
Qed.

Lemma join_possibly_bottom_lower_bound (a b x : interval) :
  a ⊑[itv] x -> b ⊑[itv] x -> join_possibly_bottom a b ⊑[itv] x.

Proof.
  move=> Ha Hb.
  rewrite /join_possibly_bottom.
  case: (ZInterval.non_bottomb a) => //.
  case: (ZInterval.non_bottomb b) => //.
  exact: join_lub.
Qed.

(** * Best abstractions on the collapsed-bottom interval domain.

    Three helpers every backward transfer function whose answer is a guarded
    join of sign halves needs. *)

(**
    [join_possibly_bottom_is_alpha_canon] with [IsAlpha] sides instead of
    exactness. The dividend needs this and the divisor did not: a divisor's
    sign half is *exactly* its part of the backward set, but a dividend's is a
    union of blocks with gaps, so only the weaker [IsAlpha] is available.
    [is_alpha_join_split] already takes [IsAlpha], so this is the original
    proof with its [Hside] converter deleted.
 *)
Lemma is_alpha_itv_to_canon (a : interval) (S : ℘ Z) :
  IsAlpha (A:=itv) a S -> IsAlpha (A:=itv_canon_ad) a S.

Proof.
  move=> Ha.
  apply/is_alpha_itv_canon_iff.
  split=> //.
  by apply: (proj2 (Ha _)); reflexivity.
Qed.

Lemma join_possibly_bottom_is_alpha_canon_gen (a b : interval) (S Sa Sb : ℘ Z) :
  S ⊆⊇ Sa ∪ Sb -> IsAlpha (A:=itv_canon_ad) a Sa ->
  IsAlpha (A:=itv_canon_ad) b Sb ->
  IsAlpha (A:=itv_canon_ad) (join_possibly_bottom a b) S.

Proof.
  move=> HS Ha Hb.
  rewrite -itv_canon_join_eq.
  exact: (is_alpha_join_split itv_canon_ajsl _ _ _ _ _ HS Ha Hb).
Qed.

Lemma is_alpha_canon_of_bottom (a : interval) (S : ℘ Z) :
  ZInterval.non_bottomb a = false -> (forall c, c ∈ S -> False) ->
  IsAlpha (A:=itv_canon_ad) a S.

Proof.
  move=> Ha HS.
  apply/is_alpha_itv_canon_iff.
  split.
  - move=> c Hc.
    by exfalso; exact: HS c Hc.
  - by rewrite Ha.
Qed.

(** Non-bottom intervals are maximally reduced on [itv]. ExactOrder on
    the non-bottom subtype [nbitv] is the source — the only extra step
    is handling the case where the "competing" interval is bottom, in
    which case its [γ] is empty and the [γ]-inclusion hypothesis
    contradicts non-bottomness of [i]. *)
Lemma non_bottom_MaximallyReduced (i : interval) :
  non_bottom i -> MaximallyReduced (A:=itv) i.
Proof.
  move=> Hnb. split; first done.
  move=> i' Hsub. apply: itv_exact_pos => //.
  move=> [Hempty _]. rewrite non_bottom_non_empty in Hnb.
  move: Hnb => [c Hc]. exact: (Hempty c Hc).
Qed.

(** The [IsAlpha] reading of [non_bottom_MaximallyReduced]: a non-bottom
    interval is the best abstraction of its own concretization.  This is the
    form the α-completeness transfer function proofs want. *)
Lemma non_bottom_is_alpha_gamma (i : interval) :
  non_bottom i -> IsAlpha (A:=itv) i (γ[itv] i).
Proof.
  move=> Hnb; apply/is_alpha_iff_best_abstraction.
  exact: non_bottom_MaximallyReduced.
Qed.

(** Conversely, a crossed interval is not maximally reduced: [⊑[itv]] is
    the pointwise bound order, so [(l+1, h)] is equally empty and not
    above [(l, h)]. *)
Lemma itv_maximally_reducedP (i : interval) :
  reflect (MaximallyReduced (A:=itv) i) (non_bottomb i).
Proof.
  case: (non_bottombP i) => Hnb; constructor; first exact: non_bottom_MaximallyReduced.
  case: i Hnb => [[|l] [|h]] //= Hlh [_ Hopt].
  have Hle := Hopt (WithTop.NotTop (l + 1), WithTop.NotTop h).
  have /is_includedP : (WithTop.NotTop l, WithTop.NotTop h)
                         ⊑[itv] (WithTop.NotTop (l + 1), WithTop.NotTop h).
  { apply: Hle. to_set. unfold_set => c /=. lia. }
  rewrite /=. case/andP => /Z.leb_spec0. lia.
Qed.

Global Instance itv_decide_maximally_reduced : DecideMaximallyReduced itv :=
  @Build_DecideMaximallyReduced Z itv non_bottomb itv_maximally_reducedP.

(** * Building a best abstraction, one bound at a time.

    Instantiations at [Z] of the generic lemmas of [BoundAbstraction]: an
    *attained* bound is the best one, an *unbounded* set is best abstracted by
    [Top], and a *cofinal* subset shares the best abstraction of the whole
    (uniformly in [Top] and [NotTop]). *)

Lemma glbtop_of_min (l : Z) (S : ℘ Z) :
  l ∈ S -> (forall z, z ∈ S -> l <= z) ->
  IsAlpha (A:=glbtop) (WithTop.NotTop l) S.
Proof.
  exact: (BoundAbstraction.GLBUnbounded.min_is_best
            Z.le z_is_unbounded z_le_antisymm l S).
Qed.

Lemma lubtop_of_max (h : Z) (S : ℘ Z) :
  h ∈ S -> (forall z, z ∈ S -> z <= h) ->
  IsAlpha (A:=lubtop) (WithTop.NotTop h) S.
Proof.
  exact: (BoundAbstraction.LUBUnbounded.max_is_best
            Z.le z_is_unbounded_up z_le_antisymm h S).
Qed.

(** The [~~] forms are the primitive ones: their hypothesis is weaker, and it
    is what a witness extracted through a [Stable] continuation (e.g. by
    [is_alpha_glbtop_top_nn]) supplies. The plain forms are one line each. *)

Lemma glbtop_top_of_unbounded_nn (S : ℘ Z) :
  (forall M, ~ ~ (exists c, c ∈ S /\ c < M)) ->
  IsAlpha (A:=glbtop) WithTop.Top S.
Proof.
  move=> H.
  apply: (BoundAbstraction.GLBUnbounded.no_lower_bound_nn_implies_top_is_best
            Z.le z_is_unbounded z_le_antisymm S).
  move=> z Hn. apply: (H z) => -[c [Hc Hlt]].
  apply: Hn. exists c. split=> //. lia.
Qed.

Lemma lubtop_top_of_unbounded_nn (S : ℘ Z) :
  (forall M, ~ ~ (exists c, c ∈ S /\ M < c)) ->
  IsAlpha (A:=lubtop) WithTop.Top S.
Proof.
  move=> H.
  apply: (BoundAbstraction.LUBUnbounded.no_upper_bound_nn_implies_top_is_best
            Z.le z_is_unbounded_up z_le_antisymm S).
  move=> z Hn. apply: (H z) => -[c [Hc Hlt]].
  apply: Hn. exists c. split=> //. rewrite /CRelationClasses.flip. lia.
Qed.

Lemma glbtop_top_of_unbounded (S : ℘ Z) :
  (forall M, exists c, c ∈ S /\ c < M) -> IsAlpha (A:=glbtop) WithTop.Top S.
Proof.
  move=> H. apply: glbtop_top_of_unbounded_nn => M Hn. apply: Hn. exact: H.
Qed.

Lemma lubtop_top_of_unbounded (S : ℘ Z) :
  (forall M, exists c, c ∈ S /\ M < c) -> IsAlpha (A:=lubtop) WithTop.Top S.
Proof.
  move=> H. apply: lubtop_top_of_unbounded_nn => M Hn. apply: Hn. exact: H.
Qed.

Lemma glbtop_cofinal (S S' : ℘ Z) (l : glbtop) :
  S' ⊆ S -> (forall z, z ∈ S -> exists z', z' ∈ S' /\ z' <= z) ->
  IsAlpha (A:=glbtop) l S' -> IsAlpha (A:=glbtop) l S.
Proof. move=> Hsub Hcof. exact: (proj1 (BoundAbstraction.GLBUnbounded.cofinal_below_same_is_alpha Z.le S S' l Hsub Hcof)). Qed.

Lemma lubtop_cofinal (S S' : ℘ Z) (h : lubtop) :
  S' ⊆ S -> (forall z, z ∈ S -> exists z', z' ∈ S' /\ z <= z') ->
  IsAlpha (A:=lubtop) h S' -> IsAlpha (A:=lubtop) h S.
Proof. move=> Hsub Hcof. exact: (proj1 (BoundAbstraction.LUBUnbounded.cofinal_above_same_is_alpha Z.le S S' h Hsub Hcof)). Qed.

(** Both bounds at once, and in both directions. Right-to-left is the one the
    bound-at-a-time lemmas above cannot express: it carries an [IsAlpha] proved
    on a superset [S] down to a subset [S'] with the same bounds, which is how a
    transfer function assembled from α-complete pieces (whose collecting set is
    a relaxation, like a Minkowski sum, say) is shown α-complete for the set it
    is really about.

    The second and third hypotheses say that any bound of [S'] bounds [S]
    too. Combined with [S' ⊆ S] this makes [S] and [S'] share the same
    bounds. The point of stating it this way (rather than the witness form [forall z
    ∈ S, exists z' ∈ S', z' <= z] used by [glbtop_cofinal] above) is that a bound may
    be [Top]: then the obligation [S ⊆ γ Top] is trivial, while no concrete
    element could witness a bound that does not exist. *)
Lemma itv_same_alpha_same_bounds (S S' : ℘ Z) (i : interval) :
  S' ⊆ S ->
  (forall b : glbtop, S' ⊆ γ[glbtop] b -> S ⊆ γ[glbtop] b) ->
  (forall b : lubtop, S' ⊆ γ[lubtop] b -> S ⊆ γ[lubtop] b) ->
  IsAlpha (A:=itv) i S' <-> IsAlpha (A:=itv) i S.
Proof. exact: (BoundAbstraction.IntervalUnbounded.same_alpha_same_bounds Z.le S S' i). Qed.

(** The best abstraction of a set pinned between two of its own elements: both
    bounds are attained, so each is the glb (lub) of the set. *)
Lemma is_alpha_itv_attained (l h : Z) (S : ℘ Z) :
  l ∈ S -> h ∈ S -> (forall c, c ∈ S -> l <= c <= h) ->
  IsAlpha (A:=itv) (WithTop.NotTop l, WithTop.NotTop h) S.
Proof.
  move=> Hl Hh Hb; apply/Conjunction.is_alpha_pair_iff; split.
  - apply: glbtop_of_min => // z Hz. by have := Hb _ Hz; lia.
  - apply: lubtop_of_max => // z Hz. by have := Hb _ Hz; lia.
Qed.

(** γ of an interval is convex: the two bounds are all there is, so anything
    between two members is a member. *)
Lemma itv_gamma_convex (b : interval) (lo hi c : Z) :
  lo ∈ γ[itv] b -> hi ∈ γ[itv] b -> lo <= c <= hi -> c ∈ γ[itv] b.
Proof. move: b => [[|lb] [|hb]]; unfold_set; simpl; lia. Qed.

(** An interval's γ is the meet of its two half-lines. *)
Lemma itv_gamma_halves (l h : WithTop.with_top Z) (c : Z) :
  c ∈ γ[itv] (l, h) <-> c ∈ γ[itv] (l, WithTop.Top) /\ c ∈ γ[itv] (WithTop.Top, h).
Proof. case: l h => [|l] [|h]; unfold_set; simpl; intuition. Qed.

(** A half-line is closed downwards (upwards). *)
Lemma itv_gamma_high_le (h : WithTop.with_top Z) (x c : Z) :
  c ∈ γ[itv] (WithTop.Top, h) -> x <= c -> x ∈ γ[itv] (WithTop.Top, h).
Proof. case: h => [|h]; unfold_set; simpl; intuition lia. Qed.

Lemma itv_gamma_low_ge (l : WithTop.with_top Z) (x c : Z) :
  c ∈ γ[itv] (l, WithTop.Top) -> c <= x -> x ∈ γ[itv] (l, WithTop.Top).
Proof. case: l => [|l]; unfold_set; simpl; intuition lia. Qed.

(** [is_alpha_itv_attained] above wants *one* pair of extremes attained, which
    a set with a [Top] side cannot supply.  This is the same argument without
    that restriction: it is enough that every point of the candidate is
    sandwiched between two members, each pair chosen per point.  Any
    over-approximation contains both, and γ is convex, so it contains the
    point.

    Stated on a predicate rather than a set so that the [P lo] obligations
    come out as plain conjunctions at the use site instead of set
    memberships. *)
Lemma most_precise_itv_of_between (a : interval) (P : Z -> Prop) :
  (forall z, P z -> z ∈ γ[itv] a) ->
  (forall c, c ∈ γ[itv] a -> exists lo hi, P lo /\ P hi /\ lo <= c <= hi) ->
  MostPrecise (A:=itv) a {[z | P z]}.
Proof.
  move=> Hsub Hbtw. split; first by move=> z Hz; apply: Hsub.
  move=> b Hb c Hc.
  have [lo [hi [Hlo [Hhi Hle]]]] := Hbtw c Hc.
  apply: (itv_gamma_convex b lo hi c _ _ Hle); apply: Hb; by unfold_set.
Qed.

(** [itv_remove_point] never grows its argument. *)
Lemma itv_remove_point_gamma_sub (i : interval) (x z : Z) :
  z ∈ γ[itv] (ZInterval.itv_remove_point i x) -> z ∈ γ[itv] i.
Proof.
  case: i => [[|l] [|h]]; rewrite /ZInterval.itv_remove_point /=;
    repeat (case: Z.eqb_spec => ?); unfold_set; simpl; lia.
Qed.

(** ...and it is the *best* interval for γ with that point removed.

    The witness pair per point is the whole content.  When the point is not
    [x] it is its own pair.  When it is -- which can only happen with [x]
    strictly inside, since otherwise a bound moved past it -- the pair is the
    two bounds, or [x ∓ 1] on a side that is [Top]. *)
Lemma most_precise_itv_remove_point (i : interval) (x : Z) :
  MostPrecise (A:=itv) (ZInterval.itv_remove_point i x)
    {[z | z ∈ γ[itv] i /\ z <> x]}.
Proof.
  apply: most_precise_itv_of_between.
  - move=> z [Hz Hzx]. move: Hz. case: i => [[|l] [|h]];
      rewrite /ZInterval.itv_remove_point /=; repeat (case: Z.eqb_spec => ?);
      unfold_set; simpl; lia.
  - move=> c Hc. move: Hc. case: i => [[|l] [|h]];
      rewrite /ZInterval.itv_remove_point /=; repeat (case: Z.eqb_spec => ?);
      unfold_set; simpl => Hc.
    all: first
      [ (exists c; exists c; repeat split; lia)
      | (exists (Z.min c (x-1)); exists (Z.max c (x+1)); repeat split; lia)
      | (exists (Z.min c (x-1)); exists h; repeat split; lia)
      | (exists l; exists (Z.max c (x+1)); repeat split; lia)
      | (exists l; exists h; repeat split; lia) ].
Qed.

(** Reading [itv_remove_point] back: that the removed point survived the interval says it was interior: a
    finite bound equal to [x] would have moved past it. *)
Lemma itv_remove_point_low (i : interval) (x lz : Z) :
  x ∈ γ[itv] (ZInterval.itv_remove_point i x) ->
  fst i = WithTop.NotTop lz -> lz < x.
Proof.
  move: i => [[|l] [|h]] Hx //= [<-];
    move: Hx; rewrite /ZInterval.itv_remove_point;
    (case: (Z.eqb_spec l x) => ?);
    (try case: (Z.eqb_spec h x) => ?); unfold_set; simpl; lia.
Qed.

Lemma itv_remove_point_high (i : interval) (x hz : Z) :
  x ∈ γ[itv] (ZInterval.itv_remove_point i x) ->
  snd i = WithTop.NotTop hz -> x < hz.
Proof.
  move: i => [[|l] [|h]] Hx //= [<-];
    move: Hx; rewrite /ZInterval.itv_remove_point;
    (try case: (Z.eqb_spec l x) => ?);
    (case: (Z.eqb_spec h x) => ?); unfold_set; simpl; lia.
Qed.

(** When the upper bound of a non-bottom positive interval is [Top],
    any concrete set [S] best-abstracted by it must be unbounded above
    on [Z]: any candidate finite upper bound [M] would witness
    [(NotTop l, NotTop (Z.max l M))] as an overapproximation, but
    that contradicts the [IsAlpha] equivalence (since the abstract
    [Top] is not [⊑] any finite upper bound).

    Stated through a [Stable] continuation to extract the witness
    without classical reasoning, in the style of
    [Z_is_lub_attained_witness]. *)
Lemma IsAlpha_top_unbounded {G : Prop} `{Stable G} (l : Z) (S : ℘ Z) (M : Z) :
  IsAlpha (A:=itv) (WithTop.NotTop l, WithTop.Top) S ->
  ((exists c, c ∈ S /\ M < c) -> G) -> G.
Proof.
  move=> Halpha Hk.
  have HS : S ⊆ γ[itv] (WithTop.NotTop l, WithTop.Top)
    by apply: (proj2 (Halpha _)); reflexivity.
  apply: stable => Hng.
  set bad : interval := (WithTop.NotTop l, WithTop.NotTop (Z.max l M)).
  suff Habs : (WithTop.NotTop l, WithTop.Top) ⊑[itv] bad.
  { by move: Habs => /= []. }
  apply: (proj1 (Halpha bad)) => c Hc.
  have /= [Hcl _] := HS c Hc.
  unfold_set; split => /=; first exact: Hcl.
  apply: stable => Hncle.
  apply: Hng. apply: Hk.
  exists c. split; [exact Hc | lia].
Qed.

(** Lifts a sound total binary operation on intervals to nb_intervals. *)
Definition non_bottom_lift_total_binary
  (f_itv : interval -> interval -> interval)
  (f_z : Z -> Z -> Z)
  {Hsound :
    binary_overapproximation itv itv itv f_itv
      (collecting_binary_forward f_z)}
  (i1 i2 : nb_interval) : nb_interval :=
  NonEmpty.nonempty_lift_total_binary itv non_bottom non_bottom_non_empty f_itv f_z (Hsound:=Hsound) i1 i2.

(** Lifting soundness from itv to nbitv. *)
Lemma non_bottom_lift_sound
  (f_itv : interval -> interval -> interval)
  (f_z : Z -> Z -> Z)
  (Hsound : binary_overapproximation itv itv itv f_itv
              (collecting_binary_forward f_z)):
  binary_overapproximation nbitv nbitv nbitv
    (non_bottom_lift_total_binary f_itv f_z (Hsound:=Hsound))
    (collecting_binary_forward f_z).
Proof.
  move=> a2 a1 c Hc.
  rewrite gamma_nbitv_gamma_itv /=.
  apply Hsound.
  unfold_set. unfold_set in Hc.
  move: Hc => [c2 [c1 [Hc2 [Hc1 Hc0]]]].
  rewrite !gamma_nbitv_gamma_itv in Hc2, Hc1.
  by exists c2, c1.
Qed.

Lemma is_singleton_spec l h x :
  ZInterval.is_singleton (l, h) = Some x <-> (forall z, z ∈ γ[itv] (l, h) <-> z = x).
Proof.
  rewrite /ZInterval.is_singleton.
  destruct l as [|l']; destruct h as [|h'].
  - split => // Hall.
    have Hx1 : x + 1 = x by apply (proj1 (Hall (x+1))); unfold_set.
    lia.
  - split => // Hall.
    have Hxin : x ∈ γ[itv] (WithTop.Top, WithTop.NotTop h')
      by apply (proj2 (Hall x)).
    unfold_set in Hxin; simpl in Hxin.
    have Hx1 : x - 1 = x by apply (proj1 (Hall (x-1))); unfold_set; simpl; lia.
    lia.
  - split => // Hall.
    have Hxin : x ∈ γ[itv] (WithTop.NotTop l', WithTop.Top)
      by apply (proj2 (Hall x)).
    unfold_set in Hxin; simpl in Hxin.
    have Hx1 : x + 1 = x by apply (proj1 (Hall (x+1))); unfold_set; simpl; lia.
    lia.
  - case: (Z.eqb_spec l' h') => [->|Hne].
    + split.
      * case=> ->. move=> z. unfold_set; simpl. lia.
      * move=> Hall.
        have Hh : h' = x by apply (proj1 (Hall h')); unfold_set; simpl; lia.
        by rewrite Hh.
    + split => // Hall.
      have Hxin : x ∈ γ[itv] (WithTop.NotTop l', WithTop.NotTop h')
        by apply (proj2 (Hall x)).
      unfold_set in Hxin; simpl in Hxin.
      have Hl : l' = x by apply (proj1 (Hall l')); unfold_set; simpl; lia.
      have Hh : h' = x by apply (proj1 (Hall h')); unfold_set; simpl; lia.
      lia.
Qed.

(** [ZInterval.singleton k] contains [k]. *)
Lemma gamma_itv_singleton k : k ∈ γ[itv] (ZInterval.singleton k).
Proof.
  have Hspec : forall z, z ∈ γ[itv] (WithTop.NotTop k, WithTop.NotTop k) <-> z = k.
  { apply (proj1 (is_singleton_spec (WithTop.NotTop k) (WithTop.NotTop k) k)).
    simpl. by rewrite Z.eqb_refl. }
  by apply (proj2 (Hspec k)).
Qed.

(** γ of a singleton is the singleton set, and the singleton interval is its
    best abstraction. *)
Lemma itv_singleton_memE (k c : Z) :
  c ∈ γ[itv] (ZInterval.singleton k) <-> c = k.
Proof.
  rewrite /ZInterval.singleton; split.
  - move=> [H1 H2]; move: H1 H2;
      rewrite /ZInterval.glb_gammab /ZInterval.lub_gammab; unfold_set; lia.
  - move=> ->; exact: gamma_itv_singleton.
Qed.

Lemma itv_singleton_is_alpha (k : Z) :
  IsAlpha (A:=itv) (ZInterval.singleton k) {[ c | c = k ]}.
Proof.
  apply: (is_alpha_set_equiv _ (γ[itv] (ZInterval.singleton k))).
  - split=> z Hz.
    + move: Hz => /itv_singleton_memE Hz. by unfold_set.
    + unfold_set in Hz. by apply/itv_singleton_memE.
  - apply: non_bottom_is_alpha_gamma. apply/non_bottom_non_empty.
    exists k. exact: gamma_itv_singleton.
Qed.

Lemma not_singleton_two_witnesses l h :
  non_bottom (l, h) -> ZInterval.is_singleton (l, h) = None ->
  exists z1 z2, z1 ∈ γ[itv] (l, h) /\ z2 ∈ γ[itv] (l, h) /\ z1 <> z2.
Proof.
  move=> /non_bottom_non_empty [c Hc] Hns.
  unfold_set in Hc.
  destruct l as [|l']; destruct h as [|h']; unfold_set in Hc; simpl in Hc.
  - exists 0, 1. unfold_set; simpl; lia.
  - exists h', (h' - 1). unfold_set; simpl; lia.
  - exists l', (l' + 1). unfold_set; simpl; lia.
  - rewrite /ZInterval.is_singleton in Hns.
    case: (Z.eqb_spec l' h') Hns => [//|Hne _].
    exists l', h'. unfold_set; simpl; lia.
Qed.

(** From [ZInterval.is_singleton (l, h) <> Some x], produce an element of γ
    distinct from [x]. Lets us reduce the four-way case split in
    [may_be_false_eqb_exact] to a uniform "find a witness avoiding y". *)
Lemma is_singleton_witness_not_x l h x :
  non_bottom (l, h) -> ZInterval.is_singleton (l, h) <> Some x ->
  exists c, c ∈ γ[itv] (l, h) /\ c <> x.
Proof.
  move=> Hnb Hns.
  case Hs: (ZInterval.is_singleton (l, h)) Hns => [y|] Hns.
  - exists y.  move/is_singleton_spec: Hs => Hs.
    split; by [apply Hs| congruence].
  - have [z1 [z2 [Hz1 [Hz2 Hne]]]] := not_singleton_two_witnesses _ _ Hnb Hs.
    case: (Z.eq_dec z1 x) => [?|?]; [exists z2|exists z1]; split=> //.
    congruence.
Qed.

(** * Generic α-machinery for interval transfer functions.

    Attainment witnesses for glb/lub in Z, extrema of bounded sets, the
    split-at-zero decomposition of an abstracted set, and the Z-specialised
    [interval_lift2] α-completeness lemma. These are facts about the domain
    rather than about any one operation, and are shared by the [add], [mul]
    and [quot] transfer functions in Transfer_function/ZInterval/. *)

(** Attainment: from [is_glb]/[is_lub] in Z, the bound belongs to the
    set — but membership of an arbitrary [S] is not decidable, so the
    bound is delivered to a continuation under a [¬¬]-stable goal [G].
    Uses the discrete nature of Z: if [l ∉ S], then [l+1] would also be
    a lower bound, contradicting that [l] is the greatest. *)
Lemma Z_is_glb_attained_witness {G : Prop} `{Stable G} (l : Z) (S : ℘ Z) :
  GLB.is_glb Z.le l S -> ((l ∈ S) -> G) -> G.
Proof.
  move=> [Hlb Hglb] Hk. apply: stable => Hng.
  have Hnotin : ~ l ∈ S by move=> Hin; exact: Hng (Hk Hin).
  have H_lp1_lb: forall c, c ∈ S -> l+1 <= c.
  { move=> c Hc.
    have Hle := Hlb _ Hc.
    move: (Zle_lt_or_eq _ _ Hle) => [Hlt|Heq].
    - lia.
    - exfalso. apply Hnotin. rewrite Heq. exact Hc. }
  have := Hglb (l+1) H_lp1_lb. lia.
Qed.

Lemma Z_is_lub_attained_witness {G : Prop} `{Stable G} (h : Z) (S : ℘ Z) :
  LUB.is_lub Z.le h S -> ((h ∈ S) -> G) -> G.
Proof.
  move=> [Hub Hlub] Hk. apply: stable => Hng.
  have Hnotin : ~ h ∈ S by move=> Hin; exact: Hng (Hk Hin).
  have H_hm1_ub: forall c, c ∈ S -> c <= h-1.
  { move=> c Hc.
    have Hle := Hub _ Hc.
    move: (Zle_lt_or_eq _ _ Hle) => [Hlt|Heq].
    - lia.
    - exfalso. apply Hnotin. rewrite -Heq. exact Hc. }
  have := Hlub (h-1) H_hm1_ub. lia.
Qed.

(** Restricting an abstracted set to its non-positive part keeps the
    lower bound [l] as the abstraction's low bound (the low end of [S]
    is [≤ 0], hence retained). The [Top] (unbounded-below) case refutes
    every finite candidate via [is_alpha_glbtop_top_nn]. *)
Lemma glbtop_le0_restrict (l : WithTop.with_top Z) (S : ℘ Z) :
  0 ∈ γ[glbtop] l -> attained S l ->
  IsAlpha (A:=glbtop) l S ->
  IsAlpha (A:=glbtop) l {[ z | z ∈ S /\ z <= 0 ]}.
Proof.
  case: l => [|a] /= Hl0 Hatt Ha.
  - rewrite /IsAlpha => b; case: b => [|M] /=.
    + by unfold_set; split.
    + unfold_set; split; [|by []].
      move=> Hsub.
      apply: (is_alpha_glbtop_top_nn S (Z.min M 0) Ha) => -[c [Hc Hlt]].
      have Hin : c ∈ {[ z | z ∈ S /\ z <= 0 ]} by unfold_set; split=> //; lia.
      move: (Hsub c Hin); unfold_set => /=; lia.
  - move: (IsAlpha_glbtop_NotTop_is_glb Z.le a S Ha) => [Hlb Hgr].
    move: Hl0; unfold_set => Ha0.
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_glbtop)).
    constructor.
    + move=> z; unfold_set => -[Hz _]. exact: (Hlb z Hz).
    + move=> g Hg. apply: Hg. unfold_set; split=> //.
Qed.

(** Mirror: restricting to the non-negative part keeps the upper bound. *)
Lemma lubtop_ge0_restrict (h : WithTop.with_top Z) (S : ℘ Z) :
  0 ∈ γ[lubtop] h -> attained S h ->
  IsAlpha (A:=lubtop) h S ->
  IsAlpha (A:=lubtop) h {[ z | z ∈ S /\ 0 <= z ]}.
Proof.
  case: h => [|a] /= Hh0 Hatt Ha.
  - rewrite /IsAlpha => b; case: b => [|M] /=.
    + by unfold_set; split.
    + unfold_set; split; [|by []].
      move=> Hsub.
      apply: (is_alpha_lubtop_top_nn S (Z.max M 0) Ha) => -[c [Hc Hgt]].
      have Hin : c ∈ {[ z | z ∈ S /\ 0 <= z ]} by unfold_set; split=> //; lia.
      move: (Hsub c Hin); unfold_set => /=; lia.
  - move: (IsAlpha_lubtop_NotTop_is_lub Z.le a S Ha) => [Hub Hlo].
    move: Hh0; unfold_set => Ha0.
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_lubtop)).
    constructor.
    + move=> z; unfold_set => -[Hz _]. exact: (Hub z Hz).
    + move=> g Hg. apply: Hg. unfold_set; split=> //.
Qed.

(** Strict counterparts, for a *divisor*: [0] has to be excluded, so the cut is
    [z < 0] / [0 < z] rather than [z <= 0] / [0 <= z].

    The hypothesis strengthens with it.  A bound merely [<= 0] may *be* [0], and
    then the strict half is empty and the bound is no longer its glb — so
    [0 ∈ γ[glbtop] l] is not enough and [is_low_strictly_negative l] is what is needed.  That is
    exactly what an [across_interval] carries, which is why these apply to
    precisely the divisors that cross zero. *)
Lemma glbtop_lt0_restrict (l : WithTop.with_top Z) (S : ℘ Z) :
  is_low_strictly_negative l -> attained S l ->
  IsAlpha (A:=glbtop) l S ->
  IsAlpha (A:=glbtop) l {[ z | z ∈ S /\ z < 0 ]}.
Proof.
  case: l => [|a] /= Hl0 Hatt Ha.
  - rewrite /IsAlpha => b; case: b => [|M] /=.
    + by unfold_set; split.
    + unfold_set; split; [|by []].
      move=> Hsub.
      apply: (is_alpha_glbtop_top_nn S (Z.min M 0) Ha) => -[c [Hc Hlt]].
      have Hin : c ∈ {[ z | z ∈ S /\ z < 0 ]} by unfold_set; split=> //; lia.
      move: (Hsub c Hin); unfold_set => /=; lia.
  - move: (IsAlpha_glbtop_NotTop_is_glb Z.le a S Ha) => [Hlb Hgr].
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_glbtop)).
    constructor.
    + move=> z; unfold_set => -[Hz _]. exact: (Hlb z Hz).
    + move=> g Hg. apply: Hg. unfold_set; split=> //.
Qed.

(** Mirror: restricting to the strictly positive part keeps the upper bound. *)
Lemma lubtop_gt0_restrict (h : WithTop.with_top Z) (S : ℘ Z) :
  is_high_strictly_positive h -> attained S h ->
  IsAlpha (A:=lubtop) h S ->
  IsAlpha (A:=lubtop) h {[ z | z ∈ S /\ 0 < z ]}.
Proof.
  case: h => [|a] /= Hh0 Hatt Ha.
  - rewrite /IsAlpha => b; case: b => [|M] /=.
    + by unfold_set; split.
    + unfold_set; split; [|by []].
      move=> Hsub.
      apply: (is_alpha_lubtop_top_nn S (Z.max M 0) Ha) => -[c [Hc Hgt]].
      have Hin : c ∈ {[ z | z ∈ S /\ 0 < z ]} by unfold_set; split=> //; lia.
      move: (Hsub c Hin); unfold_set => /=; lia.
  - move: (IsAlpha_lubtop_NotTop_is_lub Z.le a S Ha) => [Hub Hlo].
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_lubtop)).
    constructor.
    + move=> z; unfold_set => -[Hz _]. exact: (Hub z Hz).
    + move=> g Hg. apply: Hg. unfold_set; split=> //.
Qed.

(** A non-empty set of integers bounded above has a greatest element.
    Classically real but not constructible, so delivered double-negated:
    if there were no maximum, every element would be strictly exceeded,
    yielding elements arbitrarily far above [c0] and contradicting the
    bound. Companion to [Z_is_lub_attained_witness] (which assumes the
    bound is already known); here we *produce* it. *)
Lemma Z_bounded_above_max_nn (B : Z) (S : ℘ Z) :
  (exists c, c ∈ S) -> (forall c, c ∈ S -> c <= B) ->
  ~ ~ (exists m, m ∈ S /\ forall z, z ∈ S -> z <= m).
Proof.
  move=> [c0 Hc0] Hbound HnM.
  have Hstep : forall z, z ∈ S -> ~ ~ (exists y, y ∈ S /\ z < y).
  { move=> z Hz Hny. apply: HnM. exists z; split=> // y Hy.
    case: (Z.le_gt_cases y z) => [//|Hgt]. exfalso; apply: Hny. by exists y. }
  have Hchain : forall n : nat, ~ ~ (exists z, z ∈ S /\ c0 + Z.of_nat n <= z).
  { elim => [|n IH].
    - move=> H. apply: H. exists c0; split; [exact Hc0 | simpl; lia].
    - move=> H. apply: IH => -[z [Hz Hzge]].
      apply: (Hstep z Hz) => -[y [Hy Hylt]].
      apply: H. exists y; split; first exact Hy. rewrite Nat2Z.inj_succ; lia. }
  apply: (Hchain (Z.to_nat (B - c0 + 1))) => -[z [Hz Hzge]].
  have Hc0b := Hbound c0 Hc0. have Hzb := Hbound z Hz.
  have HB : 0 <= B - c0 + 1 by lia.
  rewrite (Z2Nat.id _ HB) in Hzge; lia.
Qed.

(** Bound existence, exposed through a [Stable] continuation: a non-empty
    set bounded above by [B] has a lub [m ≤ B]. *)
Lemma Z_bounded_above_lub_witness {G : Prop} `{Stable G} (B : Z) (S : ℘ Z) :
  (exists c, c ∈ S) -> (forall c, c ∈ S -> c <= B) ->
  ((exists m, LUB.is_lub Z.le m S /\ m <= B /\ m ∈ S) -> G) -> G.
Proof.
  move=> Hne Hbound Hk. apply: stable => Hng.
  apply: (Z_bounded_above_max_nn B S Hne Hbound) => -[m [Hm Hmax]].
  apply: Hng; apply: Hk. exists m; split; last by split; [exact: (Hbound m Hm)|exact: Hm].
  constructor.
  - move=> z Hz. exact: (Hmax z Hz).
  - move=> z' Hz'. exact: (Hz' m Hm).
Qed.

(** Mirror: a non-empty set bounded below by [B] has a least element. *)
Lemma Z_bounded_below_min_nn (B : Z) (S : ℘ Z) :
  (exists c, c ∈ S) -> (forall c, c ∈ S -> B <= c) ->
  ~ ~ (exists m, m ∈ S /\ forall z, z ∈ S -> m <= z).
Proof.
  move=> [c0 Hc0] Hbound HnM.
  have Hstep : forall z, z ∈ S -> ~ ~ (exists y, y ∈ S /\ y < z).
  { move=> z Hz Hny. apply: HnM. exists z; split=> // y Hy.
    case: (Z.le_gt_cases z y) => [//|Hgt]. exfalso; apply: Hny. by exists y. }
  have Hchain : forall n : nat, ~ ~ (exists z, z ∈ S /\ z <= c0 - Z.of_nat n).
  { elim => [|n IH].
    - move=> H. apply: H. exists c0; split; [exact Hc0 | simpl; lia].
    - move=> H. apply: IH => -[z [Hz Hzle]].
      apply: (Hstep z Hz) => -[y [Hy Hylt]].
      apply: H. exists y; split; first exact Hy. rewrite Nat2Z.inj_succ; lia. }
  apply: (Hchain (Z.to_nat (c0 - B + 1))) => -[z [Hz Hzle]].
  have Hc0b := Hbound c0 Hc0. have Hzb := Hbound z Hz.
  have HB : 0 <= c0 - B + 1 by lia.
  rewrite (Z2Nat.id _ HB) in Hzle; lia.
Qed.

Lemma Z_bounded_below_glb_witness {G : Prop} `{Stable G} (B : Z) (S : ℘ Z) :
  (exists c, c ∈ S) -> (forall c, c ∈ S -> B <= c) ->
  ((exists m, GLB.is_glb Z.le m S /\ B <= m /\ m ∈ S) -> G) -> G.
Proof.
  move=> Hne Hbound Hk. apply: stable => Hng.
  apply: (Z_bounded_below_min_nn B S Hne Hbound) => -[m [Hm Hmin]].
  apply: Hng; apply: Hk. exists m; split; last by split; [exact: (Hbound m Hm)|exact: Hm].
  constructor.
  - move=> z Hz. exact: (Hmin z Hz).
  - move=> z' Hz'. exact: (Hz' m Hm).
Qed.

(** Z.add is monotone, order-reflecting, and reaches ±∞ in both arguments. *)
Lemma Zadd_monotone_binop : monotone_binop Z.le Z.le Z.le Z.add.
Proof. move=> a1 a1' a2 a2' Ha1 Ha2. lia. Qed.

Lemma Zadd_order_reflecting_left : order_reflecting_left Z.le Z.le Z.add.
Proof. move=> a1 a2 b H. lia. Qed.

Lemma Zadd_order_reflecting_right : order_reflecting_right Z.le Z.le Z.add.
Proof. move=> a b1 b2 H. lia. Qed.

(** Register Z as a [GlbsAreMins] / [LubsAreMaxs] domain.

    The proof bodies above ([Z_is_glb_attained_witness],
    [Z_is_lub_attained_witness]) rely on Z's discreteness ([l+1] is
    still a lower bound if [l ∉ S]). They satisfy the abstract
    [GlbsAreMins] / [LubsAreMaxs] interface in [BoundAbstraction.v],
    which makes the generic [itv_attained_low/high_witness] available
    on Z by typeclass resolution. *)
Global Instance Z_glbs_are_mins : GlbsAreMins Z.le.
Proof. by move=> G HSt l S; exact: Z_is_glb_attained_witness. Qed.

Global Instance Z_lubs_are_maxs : LubsAreMaxs Z.le.
Proof. by move=> G HSt h S; exact: Z_is_lub_attained_witness. Qed.

(** Read at [t ∈ γ l]: if the abstracted set's lower bound does not exclude
    [t], then the set really does have an element at or below [t] — attained
    when the bound is finite, and somewhere below when it is [Top]. We deliver
    this element when the goal is [Stable]. *)
Lemma glbtop_below_witness {G : Prop} `{Stable G}
  (l : WithTop.with_top Z) (S : ℘ Z) (t : Z) :
  t ∈ γ[glbtop] l -> IsAlpha (A:=glbtop) l S ->
  ((exists c, c ∈ S /\ c <= t) -> G) -> G.
Proof.
  case: l => [|a] /= Ht Ha Hk.
  - apply: (is_alpha_glbtop_top_witness S (t + 1) Ha) => -[c [Hc Hlt]].
    apply: Hk. exists c; split=> //; lia.
  - move: (IsAlpha_glbtop_NotTop_is_glb Z.le a S Ha) => Hglb.
    apply: (Z_is_glb_attained_witness a S Hglb) => Hain.
    apply: Hk. by exists a.
Qed.

Lemma lubtop_above_witness {G : Prop} `{Stable G}
  (h : WithTop.with_top Z) (S : ℘ Z) (t : Z) :
  t ∈ γ[lubtop] h -> IsAlpha (A:=lubtop) h S ->
  ((exists c, c ∈ S /\ t <= c) -> G) -> G.
Proof.
  case: h => [|a] /= Ht Ha Hk.
  - apply: (is_alpha_lubtop_top_witness S (t - 1) Ha) => -[c [Hc Hgt]].
    apply: Hk. exists c; split=> //; lia.
  - move: (IsAlpha_lubtop_NotTop_is_lub Z.le a S Ha) => Hlub.
    apply: (Z_is_lub_attained_witness a S Hlub) => Hain.
    apply: Hk. by exists a.
Qed.

(** [Z.le] is decidable, hence stable — needed to aim the two witnesses above
    at an arithmetic goal. *)
Global Instance stable_Zle (a b : Z) : Stable (a <= b) := dec_stable (Z_le_dec a b).

(** A set with a best abstraction reads its cardinality off the abstraction's
    [is_singleton] result. If [IsAlpha i S] and [is_singleton i = Some x], then
    the point [x] is attained in [S]; if [is_singleton i = None], then [S] has
    two distinct elements. Both through a [Stable] continuation, as everything
    extracted from leastness is. *)

Lemma singleton_witness_is_alpha {G : Prop} `{Stable G}
  (i : interval) (S : ℘ Z) (x : Z) :
  IsAlpha (A:=itv) i S -> ZInterval.is_singleton i = Some x ->
  (x ∈ S -> G) -> G.
Proof.
  move: i => [l h] Ha Hs Hk.
  apply: (itv_is_alpha_nonempty_witness (l, h) S Ha) => Hex.
  move: Hs. rewrite /ZInterval.is_singleton.
  case: l Ha => [|l'] Ha //; case: h Ha => [|h'] Ha //.
  case: (Z.eqb_spec l' h') Ha => [-> Ha|//] [Hx]. subst x.
  apply: (itv_attained_high_witness (WithTop.NotTop h') (WithTop.NotTop h')
            S Ha Hex) => Hh.
  exact: Hk.
Qed.

Lemma not_singleton_two_witnesses_is_alpha {G : Prop} `{Stable G}
  (i : interval) (S : ℘ Z) :
  IsAlpha (A:=itv) i S -> ZInterval.is_singleton i = None ->
  ((exists z1 z2, z1 ∈ S /\ z2 ∈ S /\ z1 <> z2) -> G) -> G.
Proof.
  move: i => [l h] Ha Hns Hk.
  apply: (itv_is_alpha_nonempty_witness (l, h) S Ha) => Hex.
  case: l Ha Hns => [|l'] Ha Hns.
  - have [c Hc] := Hex.
    move/Conjunction.is_alpha_pair_iff: Ha => [Hg _].
    apply: (is_alpha_glbtop_top_witness S c Hg) => -[c' [Hc' Hlt]].
    apply: Hk. by exists c, c'; do 2 (split=> //); lia.
  - case: h Ha Hns => [|h'] Ha Hns.
    + have [c Hc] := Hex.
      move/Conjunction.is_alpha_pair_iff: Ha => [_ Hl].
      apply: (is_alpha_lubtop_top_witness S c Hl) => -[c' [Hc' Hgt]].
      apply: Hk. by exists c, c'; do 2 (split=> //); lia.
    + move: Hns. rewrite /ZInterval.is_singleton.
      case: (Z.eqb_spec l' h') => [//|Hne] _.
      apply: (itv_attained_low_witness _ _ S Ha Hex) => /= Hl'.
      apply: (itv_attained_high_witness _ _ S Ha Hex) => /= Hh'.
      apply: Hk. by exists l', h'.
Qed.

(** * Meeting an interval with a covered set.

    A sufficient condition for [α (A ∩ S)] to equal [A ⊓ α S] is that [S] is a
    union of intervals, each of which has a non-empty intersection with [A].

    If this hypothesis does not hold, e.g. A = [0,10], and S = [0,5] ∪ [12,13],
    then the set can differ: [A ⊓ α S = A ⊓ [0,13] = [0,10]] while [α (A ∩ S) =
    α (A ∩ [0,5]) = [0,5]]. The disjoint piece, [12,13], has pushed the extreme
    of [α S] without contributing to [A ∩ S], making the result too wide.

    Here, we index the intervals by a set of integers [K], and name intervals by
    a function [W] from [K] to intervals. *)
Lemma itv_meet_is_alpha_covered (A b : interval) (S K : ℘ Z) (W : Z -> interval) :
  IsAlpha (A:=itv) b S ->
  S ⊆⊇ {[ c | exists k, k ∈ K /\ c ∈ γ[itv] (W k) ]} ->
  (forall k, k ∈ K -> exists c, c ∈ γ[itv] A /\ c ∈ γ[itv] (W k)) ->
  (exists c, c ∈ γ[itv] A /\ c ∈ S) ->
  IsAlpha (A:=itv) (ZInterval.meet A b) {[ c | c ∈ γ[itv] A /\ c ∈ S ]}.
Proof.
  move: b => [lb hb] Hb Hcov Hmeets Hne.
  have HSb : S ⊆ γ[itv] (lb, hb) by apply: (proj2 (Hb _)); reflexivity.
  move: (Hb) => /Conjunction.is_alpha_pair_iff [Hgl Hlu].
  set S' : ℘ Z := {[ c | c ∈ γ[itv] A /\ c ∈ S ]}.
  have HS' : forall c, c ∈ S' <-> (c ∈ γ[itv] A /\ c ∈ S)
    by move=> c; rewrite /S'; unfold_set.
  have Hsub : S' ⊆ γ[itv] (ZInterval.meet A (lb, hb)).
  { move=> c /HS' [HA HS]. apply/itv_meetE; split=> //. exact: HSb. }
  (* The content: a member of [S] on one side of [c0 ∈ γ A] yields a member of
     [S'] no further from [c0] — either the witness that its own piece meets
     [A], or [c0] itself, which that piece then contains by convexity. *)
  have Hpiece : forall s, s ∈ S ->
      exists k, k ∈ K /\ s ∈ γ[itv] (W k) /\
                (forall c, c ∈ γ[itv] (W k) -> c ∈ S) /\
                (exists a, a ∈ γ[itv] A /\ a ∈ γ[itv] (W k)).
  { move=> s HsS.
    have [k [HkK HsW]] : exists k, k ∈ K /\ s ∈ γ[itv] (W k)
      by move: (proj1 Hcov s HsS); unfold_set.
    exists k. do 2 (split=> //). split.
    - move=> c Hc. apply: (proj2 Hcov). unfold_set. by exists k.
    - exact: Hmeets k HkK. }
  have Hlow : forall c0 s, c0 ∈ γ[itv] A -> s ∈ S -> s <= c0 ->
              exists c, c ∈ S' /\ c <= c0.
  { move=> c0 s HA0 HsS Hs.
    have [k [_ [HsW [HinS [a [HaA HaW]]]]]] := Hpiece s HsS.
    case: (Z.le_gt_cases a c0) => Hac.
    - exists a. split; last exact: Hac.
      apply/HS'. split=> //. exact: (HinS a HaW).
    - exists c0. split; last lia.
      apply/HS'. split=> //. apply: (HinS c0).
      exact: (itv_convex (W k) s a c0 HsW HaW ltac:(lia)). }
  have Hhigh : forall c0 s, c0 ∈ γ[itv] A -> s ∈ S -> c0 <= s ->
               exists c, c ∈ S' /\ c0 <= c.
  { move=> c0 s HA0 HsS Hs.
    have [k [_ [HsW [HinS [a [HaA HaW]]]]]] := Hpiece s HsS.
    case: (Z.le_gt_cases c0 a) => Hac.
    - exists a. split; last exact: Hac.
      apply/HS'. split=> //. exact: (HinS a HaW).
    - exists c0. split; last lia.
      apply/HS'. split=> //. apply: (HinS c0).
      exact: (itv_convex (W k) a s c0 HaW HsW ltac:(lia)). }
  apply/(itv_same_alpha_same_bounds (γ[itv] (ZInterval.meet A (lb, hb))) S' _ Hsub).
  - move=> [|m] Hbnd c0 Hc0 //=.
    move: (Hc0) => /itv_meetE [HA0 [Hlb _]].
    unfold_set; simpl.
    apply: (glbtop_below_witness lb S c0 Hlb Hgl) => -[s [HsS Hs]].
    have [c [HcS' Hc]] := Hlow c0 s HA0 HsS Hs.
    have := Hbnd c HcS'. unfold_set. simpl. lia.
  - move=> [|m] Hbnd c0 Hc0 //=.
    move: (Hc0) => /itv_meetE [HA0 [_ Hhb]].
    unfold_set; simpl.
    apply: (lubtop_above_witness hb S c0 Hhb Hlu) => -[s [HsS Hs]].
    have [c [HcS' Hc]] := Hhigh c0 s HA0 HsS Hs.
    have := Hbnd c HcS'. unfold_set. simpl. lia.
  - apply: non_bottom_is_alpha_gamma.
    move: Hne => [c [HA HS]].
    apply/non_bottom_non_empty. exists c. by apply: Hsub; apply/HS'.
Qed.

(** A cheaper meet than the covered one, for the common case where the set is
    already inside the operand: every [collecting_binary_backward_*] set
    carries its operand's conjunct, so backward transfer functions that meet
    with an operand at the end need only this.  On [itv_canon_ad], which has
    [ExactOrder], it is three lines; on raw [itv] it would not hold, ∅ having
    no best abstraction there. *)
Lemma is_alpha_meet_of_subset_canon (a' a : interval) (S : ℘ Z) :
  S ⊆ γ[itv] a' -> IsAlpha (A:=itv_canon_ad) a S ->
  IsAlpha (A:=itv_canon_ad) (ZInterval.meet a' a) S.

Proof.
  move=> HSa' Ha.
  have HSa : S ⊆ γ[itv] a by apply: (proj2 (Ha a)); reflexivity.
  have HSm : S ⊆ γ[itv] (ZInterval.meet a' a).
  { move=> c Hc. apply/itv_meetE; split; [exact: HSa' c Hc | exact: HSa c Hc]. }
  move=> x. split.
  - move=> HSx.
    have Hax : a ⊑[itv_canon_ad] x by apply/(Ha x).
    have Hg : γ[itv] a ⊆ γ[itv] x.
    { rewrite -sqsubseteq_gammaE. exact: (proj1 (@exact_order _ itv_canon_ad _ a x) Hax). }
    apply/(@exact_order _ itv_canon_ad _).
    rewrite sqsubseteq_gammaE => c /itv_meetE [_ Hc].
    exact: Hg c Hc.
  - move=> Hmx c Hc.
    have Hg : γ[itv] (ZInterval.meet a' a) ⊆ γ[itv] x.
    { rewrite -sqsubseteq_gammaE.
      exact: (proj1 (@exact_order _ itv_canon_ad _ (ZInterval.meet a' a) x) Hmx). }
    exact: Hg c (HSm c Hc).
Qed.

(** Split the abstraction of an across-zero abstract set into its two
    sign halves: the non-positive part keeps the low bound [l2] and gets
    a fresh finite high bound [m ≤ 0] (its lub); the non-negative part
    keeps the high bound [h2] and a fresh low bound [p ≥ 0] (its glb).
    Delivered through a [Stable] continuation (the fresh bounds come from
    the bound-existence witnesses, the inherited ones from the
    restriction lemmas). *)
Lemma itv_split_at_zero_is_alpha {G : Prop} `{Stable G}
  (l2 h2 : WithTop.with_top Z) (S2 : ℘ Z) :
  0 ∈ γ[glbtop] l2 -> 0 ∈ γ[lubtop] h2 -> (exists c, c ∈ S2) ->
  IsAlpha (A:=itv) (l2, h2) S2 ->
  (forall m p,
     m <= 0 -> 0 <= p ->
     IsAlpha (A:=itv) (l2, WithTop.NotTop m) {[ z | z ∈ S2 /\ z <= 0 ]} ->
     IsAlpha (A:=itv) (WithTop.NotTop p, h2) {[ z | z ∈ S2 /\ 0 <= z ]} ->
     m ∈ S2 -> p ∈ S2 -> G)
  -> G.
Proof.
  move=> Hl0 Hh0 Hex Ha Hk.
  move: (Ha) => /Conjunction.is_alpha_pair_iff [Hglb Hlub].
  apply: (itv_attained_low_witness l2 h2 S2 Ha Hex) => Hatl.
  apply: (itv_attained_high_witness l2 h2 S2 Ha Hex) => Hath.
  have Hglb' := glbtop_le0_restrict l2 S2 Hl0 Hatl Hglb.
  have Hlub' := lubtop_ge0_restrict h2 S2 Hh0 Hath Hlub.
  apply: (glbtop_below_witness l2 S2 0 Hl0 Hglb) => Hne_neg.  
  apply: (lubtop_above_witness h2 S2 0 Hh0 Hlub) => Hne_pos.
  have Hb_neg : forall c, c ∈ {[ z | z ∈ S2 /\ z <= 0 ]} -> c <= 0
    by move=> c Hc; unfold_set in Hc; tauto.
  have Hb_pos : forall c, c ∈ {[ z | z ∈ S2 /\ 0 <= z ]} -> 0 <= c
    by move=> c Hc; unfold_set in Hc; tauto.
  have Hne_neg' : exists c, c ∈ {[ z | z ∈ S2 /\ z <= 0 ]}
    by move: Hne_neg => [c [Hc Hc0]]; exists c; unfold_set; split.
  have Hne_pos' : exists c, c ∈ {[ z | z ∈ S2 /\ 0 <= z ]}
    by move: Hne_pos => [c [Hc Hc0]]; exists c; unfold_set; split.
  apply: (Z_bounded_above_lub_witness 0 _ Hne_neg' Hb_neg) => -[m [Hlubm [Hm0 Hmemm]]].
  apply: (Z_bounded_below_glb_witness 0 _ Hne_pos' Hb_pos) => -[p [Hglbp [Hp0 Hmemp]]].
  unfold_set in Hmemm; unfold_set in Hmemp.
  apply: (Hk m p ltac:(lia) ltac:(lia) _ _ (proj1 Hmemm) (proj1 Hmemp)).
  - apply/Conjunction.is_alpha_pair_iff; split; first exact Hglb'.
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_lubtop)). exact Hlubm.
  - apply/Conjunction.is_alpha_pair_iff; split; last exact Hlub'.
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_glbtop)). exact Hglbp.
Qed.

(** Strict counterparts of [across_le0_witness] / [across_ge0_witness]: an
    element strictly on one side of 0.  [is_low_strictly_negative] / [is_high_strictly_positive] replace the
    [0 ∈ γ[..]] hypotheses, and in exchange the non-emptiness witness is no
    longer needed — a bound that is [Top] already says the set is unbounded, and
    a finite one is attained. *)
Lemma across_lt0_witness {G : Prop} `{Stable G}
  (l : WithTop.with_top Z) (S : ℘ Z) :
  is_low_strictly_negative l -> IsAlpha (A:=glbtop) l S ->
  ((exists c, c ∈ S /\ c < 0) -> G) -> G.
Proof.
  case: l => [|a] /= Hl0 Ha Hk.
  - apply: (is_alpha_glbtop_top_witness S 0 Ha) => -[c [Hc Hlt]].
    apply: Hk. by exists c.
  - move: (IsAlpha_glbtop_NotTop_is_glb Z.le a S Ha) => Hglb.
    apply: (Z_is_glb_attained_witness a S Hglb) => Hain.
    apply: Hk. by exists a.
Qed.

Lemma across_gt0_witness {G : Prop} `{Stable G}
  (h : WithTop.with_top Z) (S : ℘ Z) :
  is_high_strictly_positive h -> IsAlpha (A:=lubtop) h S ->
  ((exists c, c ∈ S /\ 0 < c) -> G) -> G.
Proof.
  case: h => [|a] /= Hh0 Ha Hk.
  - apply: (is_alpha_lubtop_top_witness S 0 Ha) => -[c [Hc Hgt]].
    apply: Hk. by exists c.
  - move: (IsAlpha_lubtop_NotTop_is_lub Z.le a S Ha) => Hlub.
    apply: (Z_is_lub_attained_witness a S Hlub) => Hain.
    apply: Hk. by exists a.
Qed.

(** Split the abstraction of a set that does not contain 0 into its two strict
    sign halves:

    - the strictly negative part keeps the low bound [l] and gets a fresh finite
      high bound [m ≤ -1] (its lub);

    - the strictly positive part keeps the high bound [h] and gets a fresh low
      bound [p ≥ 1] (its glb).

    This is useful for all operations that require splitting at 0 excluding 0
    (division, remainder), and is an opportunity for domains like congruence and
    known-bits to improve the estimate for the value of [p] and [m]. The bounds
    [m] and [p] are extracted from [S] (they are the largest negative and
    smallest positive elements of [S]) but the extraction is classical, so the
    lemma is in CPS: the continuation receives [m] and [p] together with their
    [IsAlpha] facts on the two halves.

    The [is_low_strictly_negative l] / [is_high_strictly_positive h] guarantee the halves are non-empty, and they
    are exactly what [across_interval] carries. *)
Lemma itv_split_at_zero_strict_is_alpha {G : Prop} `{Stable G}
  (l h : WithTop.with_top Z) (S : ℘ Z) :
  is_low_strictly_negative l -> is_high_strictly_positive h -> (exists c, c ∈ S) ->
  IsAlpha (A:=itv) (l, h) S ->
  (forall m p,
     m ∈ S -> m < 0 -> p ∈ S -> 0 < p ->
     IsAlpha (A:=itv) (l, WithTop.NotTop m) {[ z | z ∈ S /\ z < 0 ]} ->
     IsAlpha (A:=itv) (WithTop.NotTop p, h) {[ z | z ∈ S /\ 0 < z ]} -> G)
  -> G.
Proof.
  move=> Hl Hh Hex Ha Hk.
  move: (Ha) => /Conjunction.is_alpha_pair_iff [Hglb Hlub].
  apply: (itv_attained_low_witness l h S Ha Hex) => Hatl.
  apply: (itv_attained_high_witness l h S Ha Hex) => Hath.
  have Hglb' := glbtop_lt0_restrict l S Hl Hatl Hglb.
  have Hlub' := lubtop_gt0_restrict h S Hh Hath Hlub.
  apply: (across_lt0_witness l S Hl Hglb) => Hne_neg.
  apply: (across_gt0_witness h S Hh Hlub) => Hne_pos.
  have Hb_neg : forall c, c ∈ {[ z | z ∈ S /\ z < 0 ]} -> c <= -1
    by move=> c Hc; unfold_set in Hc; lia.
  have Hb_pos : forall c, c ∈ {[ z | z ∈ S /\ 0 < z ]} -> 1 <= c
    by move=> c Hc; unfold_set in Hc; lia.
  have Hne_neg' : exists c, c ∈ {[ z | z ∈ S /\ z < 0 ]}
    by move: Hne_neg => [c [Hc Hc0]]; exists c; unfold_set; split.
  have Hne_pos' : exists c, c ∈ {[ z | z ∈ S /\ 0 < z ]}
    by move: Hne_pos => [c [Hc Hc0]]; exists c; unfold_set; split.
  apply: (Z_bounded_above_lub_witness (-1) _ Hne_neg' Hb_neg) => -[m [Hlubm [Hm0 Hmemm]]].
  apply: (Z_bounded_below_glb_witness 1 _ Hne_pos' Hb_pos) => -[p [Hglbp [Hp0 Hmemp]]].
  unfold_set in Hmemm; unfold_set in Hmemp.
  apply: (Hk m p (proj1 Hmemm) ltac:(lia) (proj1 Hmemp) ltac:(lia)).
  - apply/Conjunction.is_alpha_pair_iff; split; first exact Hglb'.
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_lubtop)). exact Hlubm.
  - apply/Conjunction.is_alpha_pair_iff; split; last exact Hlub'.
    apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_glbtop)). exact Hglbp.
Qed.

(** Z-specialised variant of [interval_lift2_monotone_alpha_complete]:
    attainment is discharged internally via Z's discreteness
    ([itv_attained_*_witness] route through [Z_is_glb/lub_attained_witness]),
    so callers only supply monotonicity, order-reflection, the four
    [reach] facts, and non-emptiness of the operand sets.

    This is the recommended entry point for proving best abstraction of
    a Z-valued binary operator on [itv]. *)
Lemma Z_interval_lift2_alpha_complete
      (f : Z -> Z -> Z)
      (Hmono : monotone_binop Z.le Z.le Z.le f)
      (Hrefl : order_reflecting_left Z.le Z.le f)
      (Hrefr : order_reflecting_right Z.le Z.le f)
      (Hrbl : reach_below_left Z.le f) (Hrbr : reach_below_right Z.le f)
      (Hral : reach_above_left Z.le f) (Hrar : reach_above_right Z.le f)
      (i2 i1 : interval) (S2 S1 : ℘ Z) :
  (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
  binary_alpha_complete itv itv itv (interval_lift2 f)
    (collecting_binary_forward f) i2 i1 S2 S1.
Proof.
  rewrite /binary_alpha_complete => Hex2 Hex1 Ha2 Ha1.
  case: i2 Ha2 => l2 h2 Ha2; case: i1 Ha1 => l1 h1 Ha1.
  apply: (itv_attained_low_witness  l2 h2 S2 Ha2 Hex2) => Hatl2.
  apply: (itv_attained_high_witness l2 h2 S2 Ha2 Hex2) => Hath2.
  apply: (itv_attained_low_witness  l1 h1 S1 Ha1 Hex1) => Hatl1.
  apply: (itv_attained_high_witness l1 h1 S1 Ha1 Hex1) => Hath1.
  apply: (interval_lift2_monotone_alpha_complete
           Z.le Z.le Z.le z_is_unbounded z_is_unbounded_up z_le_antisymm
           f _ _ _ l2 h2 l1 h1 S2 S1); assumption.
Qed.



(** * The sign-definite intervals smart constructors. *)

(** Building a sign-definite interval from its bounds.  A lemma that fixes the
    bounds and their sign states its operand this way. *)
Definition pos_itv (l : Z) (h : WithTop.with_top Z)
  (Hl : 0 < l) (Hnb : non_bottom (WithTop.NotTop l, h)) : strictly_positive_interval :=
  exist _ (WithTop.NotTop l, h) (conj Hnb Hl).

Definition neg_itv (l : WithTop.with_top Z) (h : Z)
  (Hh : h < 0) (Hnb : non_bottom (l, WithTop.NotTop h)) : strictly_negative_interval :=
  exist _ (l, WithTop.NotTop h) (conj Hnb Hh).

(** An [across_interval] is non-bottom: its low bound is at most -1 and its
    high bound at least 1. *)
Lemma across_non_bottom (i : interval) :
  is_low_strictly_negative (fst i) -> is_high_strictly_positive (snd i) -> non_bottom i.
Proof. case: i => [[|l'] [|h']] //= Hl Hh; lia. Qed.

(** The two halves an [across_interval] splits into at ∓1 are themselves
    non-bottom, hence best abstractions of their own γ. *)
Lemma across_neg_half_non_bottom (l : WithTop.with_top Z) :
  is_low_strictly_negative l -> non_bottom (l, WithTop.NotTop (-1)).
Proof. case: l => [|z] /= Hz //; unfold_set; simpl; lia. Qed.

Lemma across_pos_half_non_bottom (h : WithTop.with_top Z) :
  is_high_strictly_positive h -> non_bottom (WithTop.NotTop 1, h).
Proof. case: h => [|z] /= Hz //; unfold_set; simpl; lia. Qed.

(** The interval's own [divisor_snap]: [classify_divisor] with the crossing
    case resolved at ∓1, which is the best a plain interval can do — it knows
    the divisor straddles zero but not which non-zero values are actually
    there.  A domain that does know supplies a sharper [divisor_snap] and
    inherits the whole quotient chain unchanged; that is the point of the
    indirection. *)
Definition across_neg_itv (i : across_interval) : strictly_negative_interval :=
  neg_itv (fst (`i)) (-1) ltac:(lia)
    (across_neg_half_non_bottom _ (proj1 (proj2_sig i))).

Definition across_pos_itv (i : across_interval) : strictly_positive_interval :=
  pos_itv 1 (snd (`i)) ltac:(lia)
    (across_pos_half_non_bottom _ (proj2 (proj2_sig i))).

(** The ∓1 halves hull back to the interval they came from — which is why
    [snapped_interval] agrees with the operand in the crossing case, and so why
    the uniform "hull of the halves" reading costs nothing here. *)
Lemma across_hull (l h : WithTop.with_top Z) :
  is_low_strictly_negative l -> is_high_strictly_positive h ->
  ZInterval.join (l, WithTop.NotTop (-1)) (WithTop.NotTop 1, h) = (l, h).
Proof. by case: l => [|l']; case: h => [|h'] /= Hl Hh; f_equal; f_equal; lia. Qed.

Definition itv_divisor_snap (i : nb_interval) : divisor_snap :=
  match classify_divisor i with
  | DivPos p => SnapPos p
  | DivNeg n => SnapNeg n
  | DivZero => SnapZero
  | DivAcross Hl Hh =>
      let a : across_interval := exist _ (`i) (conj Hl Hh) in
      SnapAcross (across_neg_itv a) (across_pos_itv a)
  end.

(** [snapped_interval] of the interval's own snap is the sanitized payload in
    the sign-definite cases and the operand itself in the crossing one — the
    ∓1 halves hull back to it ([across_hull]).  Stating it this way keeps
    [snapped_interval] index-free while letting the proofs below case on
    [classify_divisor] as they did before. *)
Lemma itv_snapped_interval (i : nb_interval) :
  snapped_interval (itv_divisor_snap i) =
  match classify_divisor i with
  | DivPos p => `p
  | DivNeg n => `n
  | DivZero => ZInterval.bottom
  | DivAcross _ _ => `i
  end.
Proof.
  rewrite /itv_divisor_snap.
  case: (classify_divisor i) => [iP | iN | | Hl Hh] //=.
  move: Hl Hh; case: (`i) => [l h] /= Hl Hh.
  exact: across_hull.
Qed.

Lemma classify_Pos_inv l h : classify (l, h) = Pos ->
  exists l', l = WithTop.NotTop l' /\ 0 <= l'.
Proof.
  rewrite /classify; case: l => [|x]; case: h => [|y] //.
  - by case: (y <=? 0)%Z.
  - case E: (x >=? 0)%Z => // _.
    by exists x; split=> //; apply Z.geb_le in E; lia.
  - case E: (x >=? 0)%Z; [| by case: (y <=? 0)%Z] => _.
    by exists x; split=> //; apply Z.geb_le in E; lia.
Qed.

Lemma classify_Neg_inv l h : classify (l, h) = Neg ->
  exists h', h = WithTop.NotTop h' /\ h' <= 0.
Proof.
  rewrite /classify; case: l => [|x]; case: h => [|y] //.
  - case E: (y <=? 0)%Z => // _; exists y; split=> //. by apply Z.leb_le.
  - by case: (x >=? 0)%Z.
  - case: (x >=? 0)%Z => //.
    case E: (y <=? 0)%Z => // _; exists y; split=> //; by apply Z.leb_le.
Qed.

(** A sign-definite interval holding [0] has [0] as its inner bound. *)
Lemma classify_pos_zero (l0 h0 : WithTop.with_top Z) :
  classify (l0, h0) = Pos -> itv_gammab (l0, h0) 0 = true -> l0 = WithTop.NotTop 0.
Proof.
  move=> /classify_Pos_inv [c [-> Hc]].
  by rewrite /itv_gammab /glb_gammab => /andP [/Z.leb_le Hc' _]; congr WithTop.NotTop; lia.
Qed.

Lemma classify_neg_zero (l0 h0 : WithTop.with_top Z) :
  classify (l0, h0) = Neg -> itv_gammab (l0, h0) 0 = true -> h0 = WithTop.NotTop 0.
Proof.
  move=> /classify_Neg_inv [d [-> Hd]].
  by rewrite /itv_gammab /lub_gammab => /andP [_ /Z.leb_le Hd']; congr WithTop.NotTop; lia.
Qed.

Local Lemma geb0_false x : (x >=? 0)%Z = false -> x < 0.
Proof. rewrite Z.geb_leb. move/Z.leb_gt. lia. Qed.

Lemma classify_Across_inv l h :
  non_bottom (l, h) -> classify (l, h) = Across ->
  0 ∈ γ[glbtop] l /\ 0 ∈ γ[lubtop] h.
Proof.
  rewrite /classify; case: l => [|x]; case: h => [|y] => Hnb //.
  - case E: (y <=? 0)%Z => // _.
    split; [by unfold_set | unfold_set => /=; move/Z.leb_gt: E; lia].
  - case E: (x >=? 0)%Z => // _.
    split; [unfold_set => /=; move/geb0_false: E; lia | by unfold_set].
  - case E1: (x >=? 0)%Z => //.
    case E2: (y <=? 0)%Z => // _.
    split; [unfold_set => /=; move/geb0_false: E1; lia
           | unfold_set => /=; move/Z.leb_gt: E2; lia].
Qed.

