(* QuadrivalentTheory.v - the quadrivalent abstraction of booleans: its
   concretization, order and lattice laws, and the reflection machinery
   that lets [solve_with_autoreflect] discharge goals about it by
   computation. Merges the former Quadrivalent.v and QuadrivalentTheory.v.

   A quadrivalent value exactly represents the powerset of {true,false} by
   isomorphism, so every operation is exact, and can be proved so by
   computation. *)

Require Import Abstraction.
Require Import AbstractionCombination.
Require Import autoreflect.
From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Ring. (* bool_eq *)
Require Import Quadrivalent.

Include Quadrivalent.

Definition bool_eq := Ring.bool_eq.

Definition qv_gammab q b := 
  match q with
  | QBottom => false
  | QTop => true
  | QFalse => bool_eq b false
  | QTrue => bool_eq b true
  end.

Definition qv_gamma q : ℘ bool:=
  match q with
  | QBottom => ∅
  | QFalse => {[x | x = false]}
  | QTrue => {[x | x = true]}
  | QTop => {[ x | True ]}
  end.

Definition qv_abs : abstraction bool :=
  BuildAbstraction qv_gamma.

Instance qv_gammaP q b: AutoReflect(b ∈ γ[qv_abs] q)(qv_gammab q b).
Proof.
  case: q.
  all: apply: (iffP idP); unfold_set; by case: b.
Qed.


Global Hint Unfold qv_gamma qv_abs : unfold_gamma.
Local Instance qv_gamma_abs: Gamma qv_abs := γ[qv_abs].

(** We avoid giving a new name to equality, by simplicity. *)
Definition qv_setoidabsmixin : abstraction_setoid_laws (Gamma0:=qv_gamma_abs) (Equiv0:=(=)).
Proof.
  repeat constructor; subst; done.
Qed.

Instance qv_sqsubseteq: SqSubsetEq quadrivalent := is_included.
Instance qv_sqsubseteqP q1 q2: AutoReflect(q1 ⊑ q2)(is_included q1 q2).
Proof. 
  apply: (iffP idP); done.
Qed.

(** To make proofs easy, this is definitionally equal to the version
      that AutoReflect generates (simplified with simpl).

      Note that this method works well for booleans, but for other
      types, we probably want to do it more efficiently, e.g. by
      computing finite sets and using a set inclusion operation. *)
Definition boolset_subseteqb inPb inQb :=
  ((inPb false) ==> (inQb false))    
  && ((inPb true) ==> (inQb true)).

Instance AutoReflect_boolset_subseteq P inPb Q inQb:
  (forall (x:bool), AutoReflect(x ∈ P)(inPb x)) ->
  (forall (x:bool), AutoReflect(x ∈ Q)(inQb x)) ->
  AutoReflect(P ⊆ Q)(boolset_subseteqb inPb inQb).
Proof.
  (* have H: P ⊆ Q <-> (false ∈ P -> false ∈ Q) /\ (true ∈ P -> true ∈ Q). *)
  (* { unfold_set. split. *)
  (*   - move=> H. split; by apply: H. *)
  (*   - move=> [Hfalse Htrue] c. by case: c. *)
  (* }. *)
  move=> inPP inQP.
  (** Generate the boolean version from the spec automatically. *)
  (* eassert(Hr1:AutoReflect _ (boolset_subseteqb inPb inQb)) by apply _.     *)
  eassert(Hr2:AutoReflect (P ⊆ Q) _) by apply _.
  exact Hr2.
Qed.

Instance qv_sqsubseteq_gammaP q1 q2: AutoReflect(q1 ⊑γ q2)(is_included q1 q2).
Proof.
  (* to_set. *)
  evar (b:bool).
  (* We synthesize a decision procedure from the definition of q1 ⊑γ q2.  *)
  eassert(Hr:AutoReflect(γ q1 ⊆ γ q2) b) by apply _.
  (* Computationally, we check that it corresponds to is_included. *)
  assert(Hb:b = is_included q1 q2) by (destruct q1,q2; reflexivity).
  rewrite Hb in Hr. exact Hr.
Qed.

Lemma qv_sqsubseteq_exact q1 q2: q1 ⊑ q2 <-> q1 ⊑γ q2.
Proof.
  (* The boolean versions reflect both properties, so they are equal. *)
  have R1: reflect(q1 ⊑ q2)(is_included q1 q2) by apply qv_sqsubseteqP.
  have R2: reflect(q1 ⊑γ q2)(is_included q1 q2) by apply qv_sqsubseteq_gammaP.
  apply Bool.reflect_iff in R1.
  apply Bool.reflect_iff in R2.
  by rewrite R1 R2.
Qed.

Instance qv_sqsubseteq_preorder: @PreOrder quadrivalent (⊑).
Proof.
  (* No need for a case split here; we rely on the fact that ⊆ is
       already a preorder. *)
  constructor.
  - move => x. rewrite qv_sqsubseteq_exact. by to_set.
  - move => x y z. rewrite !qv_sqsubseteq_exact. to_set. by transitivity (γ y).
Qed.

Program Instance qv_admixin : abstract_domain_laws (A:=qv_abs) qv_gamma (⊑).
Next Obligation.
  to_set; apply qv_sqsubseteq_exact.
Defined.

(* Definition qv: abstraction bool := BuildAbstractDomain qv_admixin. *)
Definition qv: abstraction bool := BuildAbstractDomain qv_gamma qv_sqsubseteq qv_admixin.

Definition concr := bool.
Definition ad: abstract_domain concr := qv.

Lemma ad_car_ad_eq_t : ad_car ad = quadrivalent. Proof. reflexivity. Qed.

(** The order is a genuine partial order — the four values are a diamond, with
    one representation of each — so antisymmetry holds with respect to Leibniz
    equality, by the 16-case enumeration. The counterpart of [itv_antisym]
    ([ZIntervalTheory.v]). *)
Global Instance qv_antisym : Antisymmetric ad (=) (⊑[ad]).
Proof. by move=> q1 q2; case: q1; case: q2. Qed.

(** The non-bottom subdomain, the counterpart of [nbitv] in
    [ZIntervalTheory.v]. [QBottom] is the only γ-empty quadrivalent, so
    [NonEmpty]'s predicate can be spelled as the decidable [q <> QBottom] —
    which is what makes [to_non_bottom] a plain match. The backward transfer
    functions take their operands here and return their refinements here;
    [QuadrivalentOps.v] says why. *)
Definition nbqv : abstract_domain concr := NonEmpty.ad ad (fun q => q <> QBottom).

Definition qv_bottomb (q : quadrivalent) : bool := if q is QBottom then true else false.

Global Instance qv_bottom_test : BottomTest ad qv_bottomb.
Proof. case=> //= _. split=> b Hb; by case: Hb. Qed.

Global Instance qv_exact_bottom_test : ExactBottomTest ad qv_bottomb.
Proof.
  case; constructor; first [ split=> b Hb; by case: Hb | move=> [H _] ];
    first [ apply: (H true); unfold_set; by [] | apply: (H false); unfold_set; by [] ].
Qed.

Global Instance qv_decide_membership : DecideMembership ad :=
  Build_DecideMembership _ ad qv_gammab qv_gammaP.


Lemma in_QTrue_iff b : b ∈ γ QTrue <-> b = true.
Proof. unfold_set; reflexivity. Qed.

Lemma in_QFalse_iff b : b ∈ γ QFalse <-> b = false .
Proof. unfold_set; reflexivity. Qed.

Lemma in_QBottom_iff b : b ∈ γ QBottom <-> False.
Proof. unfold_set; reflexivity. Qed.

Lemma in_QTop_iff b : b ∈ γ QTop <-> True.
Proof. unfold_set; reflexivity. Qed.

Lemma in_gamma_not_bottom (q : quadrivalent) (b : bool) :
  b ∈ γ[qv_abs] q -> q <> QBottom.
Proof. by destruct q; unfold_set. Qed.

(** [nbqv]'s defining predicate is [NonEmpty]'s, spelled decidably. *)
Lemma non_bottom_non_empty (q : quadrivalent) :
  q <> QBottom <-> exists b, b ∈ γ[qv] q.
Proof.
  split; last by move=> [b Hb]; apply: in_gamma_not_bottom Hb.
  by case: q => // _; [exists true | exists false | exists true]; unfold_set.
Qed.

(** [to_non_bottom] in the form [Backward.hoist2] asks for. *)
Lemma to_non_bottom_spec (q : quadrivalent) :
  if to_non_bottom q is Some b then `b = q else γ[qv] q ⊆⊇ ∅.
Proof. case: q => //=; reflexivity. Qed.

Lemma to_quadrivalent_true may_true may_false :
  true ∈ γ[qv] (to_quadrivalent may_true may_false) <-> may_true = true.
Proof. case: may_true; case: may_false; unfold_set; intuition. Qed.

Lemma to_quadrivalent_false may_true may_false :
  false ∈ γ[qv] (to_quadrivalent may_true may_false) <-> may_false = true.
Proof. case: may_true; case: may_false; unfold_set; intuition. Qed.

(** The converse: a quadrivalent is the [to_quadrivalent] of its two
    memberships. *)
Lemma to_quadrivalent_gammab (q : quadrivalent) :
  to_quadrivalent (qv_gammab q true) (qv_gammab q false) = q.
Proof. by case: q. Qed.

(** Exactness criterion: [to_quadrivalent] is exact for any concrete set
    [S ⊆ {true, false}] whose realised values are described by the two
    booleans. *)
Lemma to_quadrivalent_exact (may_true may_false : bool) (S : ℘ bool) :
  (true ∈ S <-> may_true = true) ->
  (false ∈ S <-> may_false = true) ->
  ExactlyRepresents (A:=qv) (to_quadrivalent may_true may_false) S.
Proof.
  move=> HT HF. split. 
  - move=> b Hin. case: b Hin => Hin.
    + apply HT. by apply to_quadrivalent_true in Hin.
    + apply HF. by apply to_quadrivalent_false in Hin.
  - move=> b Hin. case: b Hin => Hin.
    + apply to_quadrivalent_true. by apply HT.
    + apply to_quadrivalent_false. by apply HF.
Qed.

(** * Stability.

    [⊑] and γ-membership on [quadrivalent] are decidable (the reflections
    above), hence [¬¬]-stable, and [IsAlpha (A:=qv) …] — a [∀/↔/→] of those
    — is stable too. The counterpart of [itv_le_stable] and friends in
    [ZIntervalTheory.v], and what lets an α-completeness proof spend a
    [¬¬]-witness on a comparison's answer. *)

Global Instance qv_le_stable (q1 q2 : quadrivalent) : Stable (q1 ⊑[qv] q2) :=
  dec_stable (decP (qv_sqsubseteqP q1 q2)).

Global Instance qv_gamma_stable (b : bool) (q : quadrivalent) :
  Stable (b ∈ γ[qv] q) :=
  dec_stable (decP (qv_gammaP q b)).

Global Instance is_alpha_qv_stable (q : quadrivalent) (S : ℘ bool) :
  Stable (IsAlpha (A:=qv) q S).
Proof. rewrite /IsAlpha. exact _. Qed.

Global Instance qv_exact_order : ExactOrder qv := qv_sqsubseteq_exact.

(** A bit [γ q] admits is attained in a set [q] is α of. Leastness only
    refutes its absence, so the witness is a continuation into a [Stable]
    goal. *)
Lemma qv_is_alpha_witness {G : Prop} `{Stable G} (q : quadrivalent) (S : ℘ bool) (b : bool) :
  IsAlpha (A:=qv) q S -> b ∈ γ[qv] q -> (b ∈ S -> G) -> G.
Proof.
  move=> Ha Hb HG. apply: stable => Hno.
  have HS : S ⊆ γ[qv] (if b then QFalse else QTrue).
  { move=> c Hc. have Hcb : c <> b by move=> E; apply: Hno; apply: HG; rewrite -E.
    by destruct b, c; unfold_set. }
  move: (proj1 (Ha _) HS) Hb. clear. by case: b; case: q.
Qed.

(** α-completeness of [to_quadrivalent], with the two "may" halves in
    [¬¬] form.

    [to_quadrivalent_exact] asks for each half as a plain equivalence, which
    a half proved by extracting a witness from a ⊑-least abstraction cannot
    give: from leastness one only ever gets [~ ~ (c ∈ S)]. That suffices for
    the [IsAlpha] conclusion, which is stable — and [IsAlpha] rather than
    [ExactlyRepresents] is then all one can have, since the underapproximation
    half of exactness would need the witness itself. *)
Lemma to_quadrivalent_is_alpha (may_true may_false : bool) (S : ℘ bool) :
  (true ∈ S -> may_true = true) ->
  (false ∈ S -> may_false = true) ->
  (may_true = true -> ~ ~ (true ∈ S)) ->
  (may_false = true -> ~ ~ (false ∈ S)) ->
  IsAlpha (A:=qv) (to_quadrivalent may_true may_false) S.
Proof.
  move=> HTs HFs HTc HFc q. split.
  - move=> Hsub. apply/qv_sqsubseteq_exact => b.
    case: b => Hb.
    + apply: stable => Hn.
      apply: (HTc (proj1 (to_quadrivalent_true _ _) Hb)) => Hin.
      exact: Hn (Hsub _ Hin).
    + apply: stable => Hn.
      apply: (HFc (proj1 (to_quadrivalent_false _ _) Hb)) => Hin.
      exact: Hn (Hsub _ Hin).
  - move=> /qv_sqsubseteq_exact Hle c Hc. apply: Hle.
    case: c Hc => Hc.
    + apply/to_quadrivalent_true. exact: HTs.
    + apply/to_quadrivalent_false. exact: HFs.
Qed.

(** * Lattice operations: reflection and exactness. *)

(** We use the [quad_all] definition to prevents the unification to
duplicate f in every instance. This makes the terms generated by
autoreflect smaller. *)
Definition quad_all (f : quadrivalent -> bool) : bool :=
  f QBottom && f QTrue && f QFalse && f QTop.

Instance AutoReflect_forall_quadrivalent fP fb
  `{forall q:quadrivalent, (AutoReflect (fP q) (fb q))}:
  AutoReflect (forall q:quadrivalent, fP q) (quad_all fb).
Proof.
  apply: (iffP (andPP (andPP (andPP idP idP) idP) idP)).
  - move=> [[[H1 H2] H3] H4] q. apply: H. case:q; done.
  - move=> Hq. repeat split; by apply /H.
Qed.

Lemma eqP q1 q2 : reflect (q1 = q2) (equiv q1 q2).
Proof. rewrite /equiv.
       by case: dec; constructor.
Qed.

Lemma qv_eqbP (q1 q2 : quadrivalent) : reflect (q1 = q2) (qv_eqb q1 q2).
Proof.
  case: q1; case: q2 => //=; constructor; try reflexivity;
  by move=> H; discriminate H.
Qed.

Global Instance AutoReflect_qv_eq q1 q2 : AutoReflect (q1 = q2) (qv_eqb q1 q2) | 10.
Proof. apply: AutoReflect_base. apply: qv_eqbP. Qed.

Lemma join_exact: binary_exact qv qv qv join (∪).
Proof.
  move=> q1 q2.
  rewrite /ExactlyRepresents. unfold_set.
  move: q1 q2.
  (* evar(k:bool). eassert(AutoReflect (forall (q1 q2 : qv) (c : bool), c ∈ γ (join q1 q2) <-> c ∈ γ q1 ∪ γ q2) ?k) by apply _. *)
  solve_with_autoreflect.
Qed.

Lemma meet_exact: binary_exact qv qv qv meet (∩).
Proof.
  move=> q1 q2.
  rewrite /ExactlyRepresents. unfold_set.
  move: q1 q2.
  solve_with_autoreflect.
Qed.

(** Meet absorption: the ⊑-smaller answer *is* the meet, not merely γ-equal to
    it, so a component's answer can be dropped from the executable code rather
    than computed and thrown away. Leibniz equality because the four values are
    a diamond with one representation of each ([qv_antisym]). *)
Lemma qv_meet_id (q1 q2 : quadrivalent) : q1 ⊑ q2 -> meet q1 q2 = q1.
Proof. by case: q1; case: q2. Qed.
