(* KnownBitsTheory.v - Known-bits abstraction for Z using must0_must1 representation *)

(* STATUS: the known-bits domain (must0, must1).
   order : pointwise quadrivalent, exact   lattice : pointwise join/meet
   γ-injective on non-bottom elements, with the sufficient direction of the
   α-characterization.

   All transfer functions now live in Transfer_function/KnownBits/; what is
   left here is the abstraction itself plus the lemmas of the [testbit] /
   [setbit] toolkit and the [bitwise_to_boolean] hint database they share.
   lor, land, lxor : sound + exact       BitwiseTheory.v
   add, sub        : sound + best        AddSubTheory.v
     (add is NOT γ-exact and NOT α-complete; same file) *)

Require Import Abstraction.
Require Import AbstractionCombination.
Require Import autoreflect.
Require Import QuadrivalentTheory.
Require Import ZTheory.
From Stdlib Require Import ssreflect ssrbool.
Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import KnownBits.
Open Scope Z_scope.

(** * Known-bits abstraction

    A known-bits abstract value tracks, for each bit position of an
    unbounded integer, whether the bit is known to be 0, known to be 1,
    or unknown. The representation is a pair (must0, must1) of Z integers:

    - must0 bit i = 0  =>  concrete bit i must be 0
    - must1 bit i = 1  =>  concrete bit i must be 1

    Per-bit mapping to quadrivalent:
    - (0,0) = known 0  (QFalse)
    - (1,1) = known 1  (QTrue)
    - (0,1) = bottom   (QBottom, contradictory)
    - (1,0) = top       (QTop, unknown)

    ** Relation to Vishwanathan et al. 2022

    The arithmetic operations [kb_add] / [kb_sub] and their soundness +
    optimality proofs follow:

      Vishwanathan, Shachnai, Narayana, Nagarakatte, "Sound, Precise,
      and Fast Abstract Interpretation with Tristate Numbers", CGO 2022.
      (PDF in this repository:
      [vishwanathan_et_al2022sound_precise_fast_abstract_interpretation_tristate_numbers.pdf])

    The paper uses the [(value, mask)] representation [(P.v, P.m)] where
    [P.v] holds the known bits and [P.m] marks the unknown bits. We use
    [(must0, must1)] instead, where [must0]/[must1] mark which bits are
    forced to 0/1; the masks coincide via
    [unknown_bits kb = Z.lxor kb.(must0) kb.(must1)]. The σ-decomposition
    variables (sv, sm, Σ, χ, η, R.v, R.m) used by the kernel's
    [tnum_add] / [tnum_sub] map onto our local [let]-bindings in
    [kb_add] / [kb_sub]:

      Paper             Code  (in [kb_add] / [kb_sub])
      ---------------   ------------------------------------
      P.v   = v1         must1 kb1
      P.m   = m1         unknown_bits kb1
      sv    = P.v + Q.v  sv     (kb_add)
      sv    = P.v - Q.m  dv     (kb_sub, "minimum subtraction")
      sm    = P.m + Q.m  sm / dm
      Σ     = sv + sm    sigma
      χ     = Σ ⊕ sv     chi
      η     = χ | P.m | Q.m   eta
      R.v   = sv & ~η    must1 of the result
      R.m   = η          must0 ≡ rv | η   (we store must0, not the mask)

    Per-lemma cross-references to paper results appear as
    "Paper: …" markers on the relevant lemmas below
    (Definition 1: full adder; Lemma 2: minimum carries; Lemma 4:
    capture uncertainty; Lemma 5: equivalence of mask expressions;
    Theorem 6: soundness + optimality of tnum_add). The paper notes
    (§III-B) that the proof for subtraction is "very similar in
    structure"; we make that similarity literal via a shared per-bit
    chain framework ([Section BitChain] below). *)

(** ** Per-bit quadrivalent extraction *)

(** Usual testbit is defined on Z, which requires carrying the side
condition that the index is positive. We don't need that if the index
is a nat. We port all useful lemmas about testbit here. *)
Section Testbit.
  Lemma testbit_0 (i:nat): testbit 0 i = false.
  Proof. apply Z.bits_0. Qed.
  
  Lemma testbit_m1 (i:nat): testbit (-1) i = true.
  Proof. apply Z.bits_m1. lia. Qed.

  (** Bitvector extensionality. *)
  Lemma testbit_ext (a b : Z) :
    (forall i : nat, testbit a i = testbit b i) <-> a = b.
  Proof.
    split.
    - move=> H. apply Z.bits_inj' => n Hn.
      have := H (Z.to_nat n). rewrite /testbit Z2Nat.id //.
    - by move=> ->.
  Qed.

  Lemma Z_testbit_ext (a b : Z) :
    (forall i : nat, testbit a i = testbit b i) -> a = b.
  Proof. by move/testbit_ext. Qed.
End Testbit.


Section Setbit.
  (* Read over write axioms applied to bitvector. *)
  Lemma testbit_over_setbit_same v i b :
    testbit (setbit_to v i b) i = b.
  Proof.
    rewrite /setbit_to /testbit.
    case: b.
    - apply Z.setbit_eq. lia.
    - apply Z.clearbit_eq. 
  Qed.

  Lemma testbit_over_setbit_different v i j b :
    i <> j -> testbit (setbit_to v i b) j = testbit v j.
  Proof.
    move=> Hne. rewrite /setbit_to /testbit.
    have Hne': Z.of_nat i <> Z.of_nat j by lia.
    case: b.
    - apply Z.setbit_neq; lia.
    - apply Z.clearbit_neq; lia.
  Qed.


  (** Testbit + bitwise operations. *)
  Lemma testbit_lor a b i : testbit (Z.lor a b) i = testbit a i || testbit b i.
  Proof. apply Z.lor_spec. Qed.

  Lemma testbit_land a b i : testbit (Z.land a b) i = testbit a i && testbit b i.
  Proof. apply Z.land_spec. Qed.

  Lemma testbit_lxor a b i : testbit (Z.lxor a b) i = xorb (testbit a i) (testbit b i).
  Proof. apply Z.lxor_spec. Qed.

  Lemma testbit_lnot a i : testbit (Z.lnot a) i = negb (testbit a i).
  Proof. rewrite /testbit. apply Z.lnot_spec. lia. Qed.

End Setbit.

(** Hint database for rewriting [testbit] of Z bitwise/add/carry ops
    into boolean expressions.  Hints are added incrementally as lemmas
    are proved.  Use [autorewrite with bitwise_to_boolean]. *)
Create HintDb bitwise_to_boolean discriminated.
Hint Rewrite @testbit_lor @testbit_land @testbit_lxor @testbit_lnot
  : bitwise_to_boolean.

(** [case_testbits i z1 .. zn] case-splits on [testbit] of the given Z
    expressions at position [i].  Supports 1–4 arguments via overloading. *)
Tactic Notation "case_testbits" ident(i) constr(z1) :=
  case: (testbit z1 i).
Tactic Notation "case_testbits" ident(i) constr(z1) constr(z2) :=
  case: (testbit z1 i); case: (testbit z2 i).
Tactic Notation "case_testbits" ident(i) constr(z1) constr(z2) constr(z3) :=
  case: (testbit z1 i); case: (testbit z2 i); case: (testbit z3 i).
Tactic Notation "case_testbits" ident(i) constr(z1) constr(z2) constr(z3) constr(z4) :=
  case: (testbit z1 i); case: (testbit z2 i); case: (testbit z3 i); case: (testbit z4 i).

(** Shorthands for the common case of splitting known-bits projections.
    [case_kb_testbit kb i] gives 4 subgoals (one per quadrivalent value);
    [case_kb2_testbit kb1 kb2 i] gives 16. *)
Ltac case_kb_testbit kb i :=
  case_testbits i kb.(must0) kb.(must1).

Ltac case_kb2_testbit kb1 kb2 i :=
  case_testbits i kb1.(must0) kb1.(must1) kb2.(must0) kb2.(must1).


(** Extensionality: two must0_must1 are equal iff kb_testbit agrees everywhere. *)
Lemma kb_testbit_ext (kb1 kb2 : must0_must1) :
  (forall i : nat, kb_testbit kb1 i = kb_testbit kb2 i) <-> kb1 = kb2.
Proof.
  split.
  - move=> H.
    have Hm0 : kb1.(must0) = kb2.(must0).
    { apply testbit_ext => i. have := H i. rewrite /kb_testbit.
      by case_kb2_testbit kb1 kb2 i. }
    have Hm1 : kb1.(must1) = kb2.(must1).
    { apply testbit_ext => i. have := H i. rewrite /kb_testbit.
      by case_kb2_testbit kb1 kb2 i. }
    destruct kb1, kb2. simpl in *. by subst.
  - by move=> ->.
Qed.

(** ** Gamma (concretization) *)

(** Gamma is defined pointwise via the quadrivalent concretization:
    a concrete integer [v] is in [γ kb] iff at every bit position,
    [testbit v i] belongs to [γ(kb_testbit kb i)]. *)
Definition kb_gamma (kb : must0_must1) : ℘ Z :=
  {[ v | forall i : nat, testbit v i ∈ γ[qv_abs] (kb_testbit kb i) ]}.

Definition kb_abs : abstraction Z := BuildAbstraction kb_gamma.


(** kb_testbit is used to define gamma, but is also a sound transfer
function abstracting testbit. *)
Lemma kb_testbit_sound (i : nat) :
  unary_overapproximation kb_abs qv_abs
    (fun kb => kb_testbit kb i)
    (collecting_forward (fun v => testbit v i)).
Proof.
  move=> kb. rewrite /Overapproximates. to_set. unfold_set.
  move=> b [v [Hv Heq]]. subst. exact (Hv i).
Qed.

(** ** Per-bit equivalence with implication form *)

Lemma kb_testbit_gamma_iff (kb : must0_must1) (v : Z) (i : nat) :
  ((testbit kb.(must0) i = false -> testbit v i = false) /\
   (testbit kb.(must1) i = true  -> testbit v i = true))
  <->
  testbit v i ∈ γ[qv_abs] (kb_testbit kb i).
Proof.
  rewrite /kb_testbit.
  case_kb_testbit kb i;
    unfold_set; case: (testbit v i); intuition discriminate.
Qed.

Lemma kb_gamma_impl (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_abs] kb <->
  forall i : nat,
    (testbit kb.(must0) i = false -> testbit v i = false) /\
    (testbit kb.(must1) i = true  -> testbit v i = true).
Proof.
  unfold_set.
  split; move=> H i; move: (H i); by apply kb_testbit_gamma_iff.
Qed.

(** ** Elimination lemmas *)

Lemma kb_gamma_must0 (kb : must0_must1) (v : Z) (i : nat) :
  v ∈ γ[kb_abs] kb ->
  testbit kb.(must0) i = false ->
  testbit v i = false.
Proof.
  rewrite kb_gamma_impl. move=> H Hm0. have [H0 _] := H i. by apply H0.
Qed.

Lemma kb_gamma_must1 (kb : must0_must1) (v : Z) (i : nat) :
  v ∈ γ[kb_abs] kb ->
  testbit kb.(must1) i = true ->
  testbit v i = true.
Proof.
  rewrite kb_gamma_impl. move=> H Hm1. have [_ H1] := H i. by apply H1.
Qed.

(** Absorption: v ∈ γ(kb) implies v AND must0 = v (v is "below" must0). *)
Lemma kb_gamma_land_must0 (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_abs] kb -> Z.land v kb.(must0) = v.
Proof.
  move=> Hv. apply Z_testbit_ext => i. rewrite testbit_land.
  case Hm0: (testbit kb.(must0) i).
  - by rewrite Bool.andb_true_r.
  - rewrite Bool.andb_false_r. symmetry. by apply (kb_gamma_must0 kb v i).
Qed.

(** Absorption: v ∈ γ(kb) implies v OR must1 = v (v is "above" must1). *)
Lemma kb_gamma_lor_must1 (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_abs] kb -> Z.lor v kb.(must1) = v.
Proof.
  move=> Hv. apply Z_testbit_ext => i. rewrite testbit_lor.
  case Hm1: (testbit kb.(must1) i).
  - rewrite Bool.orb_true_r. symmetry. by apply (kb_gamma_must1 kb v i).
  - by rewrite Bool.orb_false_r.
Qed.

(** Sufficient condition for γ-membership by computation on the masks:
    [v] is in [γ kb] as soon as [v] is bitwise below [must0] and above
    [must1]. Converse of [kb_gamma_land_must0] / [kb_gamma_lor_must1];
    for literal [v] and [kb] both premises are closed computations. *)
Lemma kb_gamma_of_land_lor (kb : must0_must1) (v : Z) :
  Z.land v kb.(must0) = v -> Z.lor v kb.(must1) = v ->
  v ∈ γ[kb_abs] kb.
Proof.
  move=> Hland Hlor. rewrite kb_gamma_impl => i. split.
  - move=> Hm0. have H := f_equal (fun z => testbit z i) Hland.
    rewrite testbit_land Hm0 andbF in H. by rewrite -H.
  - move=> Hm1. have H := f_equal (fun z => testbit z i) Hlor.
    rewrite testbit_lor Hm1 orbT in H. by rewrite -H.
Qed.

(** ** Top and bottom elements *)

Lemma kb_top_full (v : Z) : v ∈ γ[kb_abs] kb_top.
Proof.
  unfold_set. unfold_gamma. move=> i.
  rewrite /kb_top/kb_testbit/must0/must1; simpl.
  rewrite testbit_0. rewrite testbit_m1. done.
Qed.

Lemma kb_bottom_empty (v : Z) : ~ (v ∈ γ[kb_abs] kb_bottom).
Proof.
  unfold_set. unfold_gamma. move /(_ (0%nat)) => H.
  rewrite /kb_bottom/kb_testbit/must0/must1 in H.
  rewrite testbit_0 in H. rewrite testbit_m1 in H. done.
Qed.

(** ** Ordering (pointwise quadrivalent ordering) *)

Definition kb_sqsubseteq (kb1 kb2 : must0_must1) : Prop :=
  forall i : nat, kb_testbit kb1 i ⊑ kb_testbit kb2 i.

Instance kb_sqsubseteq_preorder : PreOrder kb_sqsubseteq.
Proof.
  constructor.
  - move=> x i. reflexivity.
  - move=> x y z Hxy Hyz i. by transitivity (kb_testbit y i).
Qed.

Lemma kb_sqsubseteq_sound (a1 a2 : must0_must1) :
  kb_sqsubseteq a1 a2 -> γ[kb_abs] a1 ⊆ γ[kb_abs] a2.
Proof.
  move=> Hsub c. unfold_set. move=> Hc i.
  move: (Hsub i). rewrite qv_sqsubseteq_exact. unfold_set.
  by apply; apply Hc.
Qed.

Program Instance kb_admixin : abstract_domain_laws (A:=kb_abs) kb_gamma kb_sqsubseteq.
Next Obligation.
  exact kb_sqsubseteq_sound.
Defined.

Definition kb_ad : abstract_domain Z :=
  BuildAbstractDomain kb_gamma kb_sqsubseteq kb_admixin.
Global Hint Unfold kb_ad kb_gamma : unfold_gamma.

(** ** Stability.

    Both relations are a [∀] over bit positions of a decidable quadrivalent
    fact ([qv_le_stable], [qv_gamma_stable]), so [stable_forall] assembles
    them. The counterpart of [itv_le_stable] and friends in
    [ZIntervalTheory.v]; what needs them is the conjunction with an interval
    ([Abstraction/ZIntervalKnownBits/]), whose α-completeness proofs spend a
    [¬¬]-witness on a comparison's answer. *)

Lemma kb_gammaE (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb <-> forall i : nat, testbit v i ∈ γ[qv_abs] (kb_testbit kb i).
Proof. by unfold_set. Qed.

Global Instance kb_le_stable (a b : must0_must1) : Stable (a ⊑[kb_ad] b).
Proof.
  have HQ : Stable (forall i, kb_testbit a i ⊑ kb_testbit b i)
    by apply: stable_forall => i; exact: dec_stable (decP (qv_sqsubseteqP _ _)).
  exact: HQ.
Qed.

Global Instance kb_gamma_stable (v : Z) (a : must0_must1) :
  Stable (v ∈ γ[kb_ad] a).
Proof.
  have HQ : Stable (forall i, testbit v i ∈ γ[qv_abs] (kb_testbit a i))
    by apply: stable_forall => i; exact: dec_stable (decP (qv_gammaP _ _)).
  exact: (stable_of_iff _ _ (kb_gammaE a v) HQ).
Qed.

Global Instance is_alpha_kb_stable (a : must0_must1) (S : ℘ Z) :
  Stable (IsAlpha (A:=kb_ad) a S).
Proof. rewrite /IsAlpha. exact _. Qed.

(** ** The point element [{k}].

    [KnownBits.singleton] forces every bit, so its γ is [{k}] outright and it is α of
    [{k}]: a competitor accepting [k] accepts each of [k]'s bits, which is all
    a forced bit asks of it ([qv_exact_le]). *)

Lemma kb_singleton_testbit (k : Z) (i : nat) :
  kb_testbit (KnownBits.singleton k) i = if testbit k i then QTrue else QFalse.
Proof. rewrite /kb_testbit /KnownBits.singleton /=. by case: (testbit k i). Qed.

Lemma kb_singleton_gamma (k : Z) :
  γ[kb_ad] (KnownBits.singleton k) ⊆⊇ {[ x | x = k ]}.
Proof.
  apply propset_equiv_iff => v. split.
  - move/kb_gammaE => Hv. apply/propset_elem_of_iff.
    apply: Z.bits_inj' => n Hn.
    have := Hv (Z.to_nat n). rewrite kb_singleton_testbit /testbit Z2Nat.id //.
    by case: (Z.testbit k n); case: (Z.testbit v n); unfold_set.
  - move/propset_elem_of_iff => ->. apply/kb_gammaE => i.
    rewrite kb_singleton_testbit. by case: (testbit k i); unfold_set.
Qed.

Lemma kb_singleton_is_alpha (k : Z) :
  IsAlpha (A:=kb_ad) (KnownBits.singleton k) {[ x | x = k ]}.
Proof.
  move=> kb'. split.
  - move=> HS i.
    have Hk : k ∈ γ[kb_ad] kb' by apply: HS; apply/propset_elem_of_iff.
    have Hb := proj1 (kb_gammaE kb' k) Hk i.
    rewrite kb_singleton_testbit. exact: qv_exact_le.
  - move=> Hle v /propset_elem_of_iff ->.
    apply: (sound_order (A:=kb_ad) _ _ Hle).
    apply: (proj2 (kb_singleton_gamma k)). by apply/propset_elem_of_iff.
Qed.

(** ** Lattice operations (pointwise quadrivalent) *)

Require Import AbstractLattice.

Definition kb_equiv (kb1 kb2 : must0_must1) : Prop := kb1 = kb2.

Lemma kb_testbit_join kb1 kb2 i :
  kb_testbit (KnownBits.join kb1 kb2) i =
  QuadrivalentTheory.join (kb_testbit kb1 i) (kb_testbit kb2 i).
Proof.
  rewrite /kb_testbit /KnownBits.join /must0 /must1.
  rewrite testbit_lor testbit_land.
  by case_kb2_testbit kb1 kb2 i.
Qed.

Lemma kb_testbit_meet kb1 kb2 i :
  kb_testbit (kb_meet kb1 kb2) i =
  QuadrivalentTheory.meet (kb_testbit kb1 i) (kb_testbit kb2 i).
Proof.
  rewrite /kb_testbit /kb_meet /must0 /must1.
  rewrite testbit_land testbit_lor.
  by case_kb2_testbit kb1 kb2 i.
Qed.

Lemma kb_meet_le_l (kb1 kb2 : must0_must1) : kb_sqsubseteq (kb_meet kb1 kb2) kb1.
Proof.
  move=> i. rewrite kb_testbit_meet.
  by case: (kb_testbit kb1 i); case: (kb_testbit kb2 i).
Qed.

Lemma kb_meet_gammaE (kb1 kb2 : must0_must1) (c : Z) :
  c ∈ γ[kb_ad] (kb_meet kb1 kb2) <-> c ∈ γ[kb_ad] kb1 /\ c ∈ γ[kb_ad] kb2.
Proof.
  rewrite !kb_gammaE. split.
  - move=> H; split=> i; move: (H i); rewrite kb_testbit_meet;
      by case: (kb_testbit kb1 i); case: (kb_testbit kb2 i);
         case: (testbit c i); unfold_set.
  - move=> [H1 H2] i; move: (H1 i) (H2 i); rewrite kb_testbit_meet;
      by case: (kb_testbit kb1 i); case: (kb_testbit kb2 i);
         case: (testbit c i); unfold_set.
Qed.

Instance kb_ajsl_laws : abstract_join_semilattice_laws kb_ad KnownBits.join kb_equiv.
Proof.
  constructor.
  - exact kb_admixin.
  - move=> a1 a2 ->. split; reflexivity.
  - move=> a1 a2 i. rewrite kb_testbit_join.
    destruct (kb_testbit a1 i), (kb_testbit a2 i); done.
  - move=> a1 a2 i. rewrite kb_testbit_join.
    destruct (kb_testbit a1 i), (kb_testbit a2 i); done.
Qed.

Definition kb_al : abstract_lattice Z :=
  BuildAbstractLattice kb_ad KnownBits.join kb_meet kb_equiv kb_ajsl_laws.

Instance kb_join_is_lub : JoinIsLUB kb_al.
Proof.
  move=> a1 a2 c H1 H2 i. rewrite kb_testbit_join.
  have := H1 i. have := H2 i.
  destruct (kb_testbit a1 i), (kb_testbit a2 i), (kb_testbit c i); done.
Qed.

(** ** Non-bottom known-bits *)

(** Non-bottom means must1 ⊆_bw must0: if must1 bit is 1, must0 bit is 1. *)
Lemma non_bottom_must1_must0 (kb : must0_must1) (i : nat) :
  kb_non_bottom kb ->
  testbit kb.(must1) i = true -> testbit kb.(must0) i = true.
Proof.
  move=> Hnb Hm1. move: (Hnb i). rewrite /kb_testbit Hm1.
  by case: (testbit kb.(must0) i).
Qed.

(** Contrapositive form of [non_bottom_must1_must0]: a non-bottom kb has
    no bit where [must0 = false ∧ must1 = true]. Used throughout the
    σ-decomposition proofs to eliminate the impossible quadrivalent
    case in [case_kb2_testbit]. *)
Lemma non_bottom_no_bad_pair (kb : must0_must1) (i : nat) :
  kb_non_bottom kb ->
  ~ (testbit kb.(must0) i = false /\ testbit kb.(must1) i = true).
Proof.
  move=> Hnb [H0 H1]. by rewrite (non_bottom_must1_must0 _ _ Hnb H1) in H0.
Qed.

Lemma kb_non_bottom_non_empty (kb : must0_must1) :
  kb_non_bottom kb <-> exists v, v ∈ γ[kb_abs] kb.
Proof.
  split.
  - (** non_bottom -> non_empty: we choose [kb.(must1)] as witness. *)
    move=> Hnb. exists kb.(must1). rewrite kb_gamma_impl. move=> i. split.
    + (** must0 bit = false -> must1 bit = false *)
      move=> Hm0.
      (** From non_bottom: kb_testbit kb i <> QBottom.
          With must0 bit = false, if must1 bit were true, we'd get QBottom. *)
      move: (Hnb i). rewrite /kb_testbit Hm0.
      by case: (testbit kb.(must1) i).
    + done.
  - (** non_empty -> non_bottom *)
    move=> [v Hv] i Hbot.
    move: Hv. unfold_set. move /(_ i).
    move: Hbot => ->. unfold_set.
Qed.

(** ** The two fields are members of the concretization. *)

Lemma kb_must1_member (kb : must0_must1) :
  kb_non_bottom kb -> kb.(must1) ∈ γ[kb_ad] kb.
Proof.
  move=> Hnb. apply/kb_gammaE => i. move: (Hnb i). rewrite /kb_testbit.
  by case: (testbit kb.(must0) i); case: (testbit kb.(must1) i); unfold_set.
Qed.

Lemma kb_must0_member (kb : must0_must1) :
  kb_non_bottom kb -> kb.(must0) ∈ γ[kb_ad] kb.
Proof.
  move=> Hnb. apply/kb_gammaE => i. move: (Hnb i). rewrite /kb_testbit.
  by case: (testbit kb.(must0) i); case: (testbit kb.(must1) i); unfold_set.
Qed.

(** A member's [1] bits include [must1]'s and exclude [must0]'s [0] bits, which
    at equal sign is the numeric comparison. *)
Lemma kb_lor_must1 (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> Z.lor v kb.(must1) = v.
Proof.
  move/kb_gammaE => Hv. apply: Z_testbit_ext => i.
  move: (Hv i). rewrite /kb_testbit testbit_lor.
  by case: (testbit kb.(must0) i); case: (testbit kb.(must1) i);
     case: (testbit v i); unfold_set.
Qed.

Lemma kb_land_must0 (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> Z.land v kb.(must0) = v.
Proof.
  move/kb_gammaE => Hv. apply: Z_testbit_ext => i.
  move: (Hv i). rewrite /kb_testbit testbit_land.
  by case: (testbit kb.(must0) i); case: (testbit kb.(must1) i);
     case: (testbit v i); unfold_set.
Qed.

(** Flipping bit [j]: [+ 2^j] or [- 2^j], and nothing above [j] changes. *)
Lemma lxor_pow2_testbit (x : Z) (j : nat) :
  testbit (Z.lxor x (2 ^ Z.of_nat j)) j = negb (testbit x j).
Proof.
  rewrite /testbit Z.lxor_spec (Z.pow2_bits_true _ (Nat2Z.is_nonneg j)).
  by case: (Z.testbit x _).
Qed.

Lemma lxor_pow2_value (x : Z) (j : nat) :
  Z.lxor x (2 ^ Z.of_nat j) =
  if testbit x j then x - 2 ^ Z.of_nat j else x + 2 ^ Z.of_nat j.
Proof.
  have Hclear : forall y, testbit y j = false ->
                  Z.lxor y (2 ^ Z.of_nat j) = y + 2 ^ Z.of_nat j.
  { move=> y Hy. symmetry. apply: Z.add_nocarry_lxor.
    apply: Z.bits_inj' => n Hn. rewrite Z.land_spec Z.bits_0.
    case: (Z.eq_dec n (Z.of_nat j)) => [->|Hnj].
    - move: Hy. rewrite /testbit => ->. done.
    - rewrite (Z.pow2_bits_false _ _ (not_eq_sym Hnj)). by rewrite Bool.andb_false_r. }
  case Ex: (testbit x j); last exact: Hclear.
  set y := Z.lxor x (2 ^ Z.of_nat j).
  have Hy : testbit y j = false by rewrite /y lxor_pow2_testbit Ex.
  have Exy : Z.lxor y (2 ^ Z.of_nat j) = x
    by rewrite /y Z.lxor_assoc Z.lxor_nilpotent Z.lxor_0_r.
  have := Hclear y Hy. rewrite Exy. lia.
Qed.

Lemma lxor_pow2_div_high (x : Z) (j p : nat) :
  (j < p)%nat ->
  Z.lxor x (2 ^ Z.of_nat j) / 2 ^ Z.of_nat p = x / 2 ^ Z.of_nat p.
Proof.
  move=> Hjp. rewrite -!Z.shiftr_div_pow2; try lia.
  apply: Z.bits_inj' => n Hn. rewrite !Z.shiftr_spec; try lia.
  have Hne : Z.of_nat j <> n + Z.of_nat p by lia.
  by rewrite Z.lxor_spec (Z.pow2_bits_false _ _ Hne) Bool.xorb_false_r.
Qed.

(** ** Unknown bits. *)

Lemma kb_unknown (kb: must0_must1) (i: nat) :
  kb_non_bottom kb ->
  testbit (unknown_bits kb) i = true <-> kb_testbit kb i = QTop.
Proof.
  move/(_ i) => HNB. rewrite /unknown_bits/kb_testbit.
  rewrite /kb_non_bottom/kb_testbit in HNB.
  rewrite testbit_lxor.
  move: HNB.
  case H0: (testbit kb.(must0) i); case H1: (testbit kb.(must1) i) => //=.
Qed.
  

Require Import AbstractionCombination.

Definition nbkb : abstract_domain Z := NonEmpty.ad kb_ad kb_non_bottom.


(** Generalization of [kb_gamma_set_free_bit]: bit [i] of [v ∈ γ kb]
    can be replaced by any [b ∈ γ_qv (kb_testbit kb i)] and the result
    stays in [γ kb]. *)
Lemma kb_gamma_setbit (kb : must0_must1) (v : Z) (i : nat) (b : bool) :
  v ∈ γ[kb_abs] kb ->
  b ∈ γ[qv_abs] (kb_testbit kb i) ->
  setbit_to v i b ∈ γ[kb_abs] kb.
Proof.
  move=> Hv Hb j. unfold_set.
  case (Nat.eq_dec i j) => [<- | Hneq].
  - by rewrite testbit_over_setbit_same; move: Hb; unfold_set.
  - rewrite testbit_over_setbit_different //. by have := (Hv j); unfold_set.
Qed.

(** If bit i is free (QTop) in kb, we can set it to any value
    and stay in gamma. *)
Lemma kb_gamma_set_free_bit kb v i b :
  v ∈ γ[kb_abs] kb ->
  kb_testbit kb i = QTop ->
  setbit_to v i b ∈ γ[kb_abs] kb.
Proof.
  move=> Hv Hfree. unfold_set. move=> j.
  case (Nat.eq_dec i j) => [<- | Hneq].
  - rewrite testbit_over_setbit_same Hfree. unfold_set. done.
  - rewrite testbit_over_setbit_different //. by have := (Hv : v ∈ γ[kb_abs] kb) : _ ; unfold_set.
Qed.

(** Setting a bit to its complement is [Z.lxor] with its power of two. *)
Lemma setbit_to_flip (x : Z) (j : nat) :
  setbit_to x j (~~ testbit x j) = Z.lxor x (2 ^ Z.of_nat j).
Proof.
  have Hj := Nat2Z.is_nonneg j.
  apply: Z.bits_inj' => n Hn. rewrite /setbit_to /testbit Z.lxor_spec Z.pow2_bits_eqb //.
  case E: (Z.testbit x (Z.of_nat j)) => /=;
    rewrite ?Z.setbit_eqb ?Z.clearbit_eqb //;
    case: (Z.eqb_spec (Z.of_nat j) n) => [<-|_]; rewrite ?E;
    by case: (Z.testbit x _).
Qed.

(** [kb_testbit] at position [i] is an exact abstraction of
    [fun v => testbit v i], for non-bottom known-bits. Equivalently:
    [γ[qv_abs](kb_testbit kb i) = { testbit v i | v ∈ γ[kb_abs] kb }]. *)
Lemma kb_testbit_exact (a1 : nb_must0_must1) i :
  ExactlyRepresents (A:=qv_abs) (kb_testbit (`a1) i)
    (collecting_forward (fun v => testbit v i) (γ[kb_abs] (`a1))).
Proof.
  move: a1 => [kb Hnb]. simpl.
  rewrite /ExactlyRepresents. to_set. unfold_set. split.
  - (** Completeness: γ[qv](kb_testbit kb i) ⊆ { testbit v i | v ∈ γ kb } *)
    move=> b Hb.
    (** We start from the inhabited witness w. *)
    have [w Hw] := (proj1 (kb_non_bottom_non_empty kb)) Hnb.
    have Hwi : testbit w i ∈ γ[qv_abs] (kb_testbit kb i) by exact (Hw i).
    case (Bool.bool_dec (testbit w i) b) => [<- | Hneq].
    + by exists w.
    + (** Both b and testbit w i are in γ(kb_testbit kb i),
          so kb_testbit kb i must be QTop. *)
      have Htop: kb_testbit kb i = QTop.
      { have Hnot: testbit w i = ~~b
          by destruct (testbit w i); destruct b; done.
        clear Hneq. rewrite Hnot in Hwi.
        by destruct (kb_testbit kb i); destruct b; unfold_set in *. }
      exists (setbit_to w i b). split.
      * by apply kb_gamma_set_free_bit.
      * apply testbit_over_setbit_same.
  - (** Soundness: { testbit v i | v ∈ γ kb } ⊆ γ[qv](kb_testbit kb i) *)
    move=> b [v [Hv Heq]]. subst. exact (Hv i).
Qed.

(** ExactOrder for non-bottom known-bits: follows from kb_testbit
    being exact at every bit position. *)
Instance nbkb_exact_order : ExactOrder nbkb.
Proof.
  move=> [a2 P2] [a1 P1]. split.
  - apply sound_order.
  - rewrite /(_ ⊑γ[nbkb] _) /(_ ⊑[nbkb] _) //=.
    move=> Hsub i.
    rewrite qv_sqsubseteq_exact. unfold_set => b Hb.
    have [v [Hv Hvi]] := (proj1 (kb_testbit_exact (exist _ a2 P2) i)) b Hb.
    have := Hsub v Hv. unfold_set. move /(_ i). by rewrite Hvi.
Qed.

Lemma kb_non_bottomP (kb : must0_must1) :
  reflect (kb_non_bottom kb) (kb_non_bottomb kb).
Proof.
  rewrite /kb_non_bottomb. apply: (iffP (Z.eqb_spec _ _)).
  - move=> H i. have := f_equal (fun z => testbit z i) H.
    rewrite /= testbit_0 /kb_testbit /testbit Z.ldiff_spec.
    by case: (Z.testbit kb.(must0) _); case: (Z.testbit kb.(must1) _).
  - move=> Hnb. apply: Z_testbit_ext => i. rewrite testbit_0.
    move: (Hnb i). rewrite /kb_testbit /testbit Z.ldiff_spec.
    by case: (Z.testbit kb.(must0) _); case: (Z.testbit kb.(must1) _).
Qed.

Global Instance kb_bottom_test : BottomTest kb_ad.
Proof.
  refine (Build_BottomTest _ kb_ad (fun kb => ~~ kb_non_bottomb kb) _) => kb /negP Hnb.
  split=> v Hv; last by case: Hv. exfalso. apply: Hnb.
  apply/kb_non_bottomP. apply/kb_non_bottom_non_empty. by exists v.
Defined.

Global Instance kb_exact_bottom_test : ExactBottomTest kb_ad.
Proof.
  move=> kb. apply: (iffP idP); first exact: bottomb_empty.
  move=> [Hemp _] /=. apply/negP => /kb_non_bottomP /kb_non_bottom_non_empty [v Hv].
  exact: (Hemp v Hv).
Qed.

(** γ as the conjunction of the two fields' constraints: [must0] bounds [z]'s
    [1] bits from above, [must1] from below. *)
Lemma kb_gamma_fields (kb : must0_must1) :
  γ[kb_ad] kb ⊆⊇ {[ z | Z.ldiff z kb.(must0) = 0 ]} ∩ {[ z | Z.ldiff kb.(must1) z = 0 ]}.
Proof.
  apply/propset_equiv_iff => z. split.
  - move=> H. have Hb := proj1 (kb_gamma_impl kb z) H.
    split; apply: Z.bits_inj' => n Hn; rewrite Z.bits_0 Z.ldiff_spec;
      have [H0 H1] := Hb (Z.to_nat n); move: H0 H1; rewrite /testbit Z2Nat.id //;
      by case: (Z.testbit z _); case: (Z.testbit kb.(must0) _);
         case: (Z.testbit kb.(must1) _) => //=; intuition.
  - move=> [H0 H1]. apply/kb_gamma_impl => i.
    have := f_equal (fun w => Z.testbit w (Z.of_nat i)) H0.
    have := f_equal (fun w => Z.testbit w (Z.of_nat i)) H1.
    rewrite !Z.bits_0 !Z.ldiff_spec /testbit.
    by case: (Z.testbit z _); case: (Z.testbit kb.(must0) _);
       case: (Z.testbit kb.(must1) _).
Qed.

Lemma kb_gammaP (kb : must0_must1) (z : Z) :
  reflect (z ∈ γ[kb_ad] kb) (kb_gammab kb z).
Proof.
  have /propset_equiv_iff E := kb_gamma_fields kb.
  apply: (iffP andP) => [[/Z.eqb_spec H0 /Z.eqb_spec H1] | /E [H0 H1]].
  - by apply/E.
  - by split; apply/Z.eqb_spec.
Qed.

Global Instance kb_decide_membership : DecideMembership kb_ad :=
  Build_DecideMembership _ kb_ad kb_gammab kb_gammaP.

Lemma kb_eqbP (kb1 kb2 : must0_must1) : reflect (kb1 = kb2) (kb_eqb kb1 kb2).
Proof.
  case: kb1 kb2 => [m0 m1] [m0' m1']. rewrite /kb_eqb /=.
  apply: (iffP andP) => [[/Z.eqb_spec -> /Z.eqb_spec ->] // | [-> ->]].
  by split; apply/Z.eqb_spec.
Qed.

Lemma kb_maximally_reducedP (kb : must0_must1) :
  reflect (MaximallyReduced (A:=kb_ad) kb) (kb_maximally_reducedb kb).
Proof.
  rewrite /kb_maximally_reducedb.
  case: (kb_non_bottomP kb) => Hnb /=.
  - constructor. split; first done. move=> a' Ha'.
    have Ha'nb : kb_non_bottom a'.
    { apply/kb_non_bottom_non_empty.
      have [v Hv] := proj1 (kb_non_bottom_non_empty kb) Hnb.
      exists v. exact: Ha' v Hv. }
    exact: (proj2 (nbkb_exact_order (exist _ kb Hnb) (exist _ a' Ha'nb)) Ha').
  - have Hempty : forall v, ~ v ∈ γ[kb_ad] kb.
    { move=> v Hv. apply: Hnb. apply/kb_non_bottom_non_empty. by exists v. }
    apply: (iffP (kb_eqbP kb kb_bottom)) => [-> | [_ Hopt]].
    + split; first done. move=> a' _ i.
      by rewrite /kb_testbit /kb_bottom /= testbit_0 testbit_m1.
    + have Hle : kb ⊑[kb_ad] kb_bottom.
      { apply: Hopt. move=> v /Hempty []. }
      have Hbits i : testbit kb.(must0) i = false /\ testbit kb.(must1) i = true.
      { move: (Hle i). rewrite /kb_testbit /kb_bottom /= testbit_0 testbit_m1.
        by case: (testbit kb.(must0) i); case: (testbit kb.(must1) i). }
      case: kb Hnb Hempty Hopt Hle Hbits => m0 m1 /= _ _ _ _ Hbits.
      rewrite /kb_bottom. f_equal; apply: Z_testbit_ext => i;
        [rewrite testbit_0 | rewrite testbit_m1]; apply (Hbits i).
Qed.

Global Instance kb_decide_maximally_reduced : DecideMaximallyReduced kb_ad :=
  @Build_DecideMaximallyReduced Z kb_ad kb_maximally_reducedb kb_maximally_reducedP.

(** ** Gamma-injectivity for non-bottom known-bits *)

(** Non-bottom qv values have antisymmetric ordering. *)
Lemma qv_non_bottom_antisymm (q1 q2 : quadrivalent) :
  q1 <> QBottom -> q2 <> QBottom ->
  q1 ⊑ q2 -> q2 ⊑ q1 -> q1 = q2.
Proof. by destruct q1, q2. Qed.

(** Abstract equivalence on non-bottom known-bits implies structural equality. *)
Lemma nbkb_equiv_eq (kb1 kb2 : nb_must0_must1) :
  kb1 ⊑⊒[nbkb] kb2 -> `kb1 = `kb2.
Proof.
  move=> [Hord1 Hord2].
  destruct kb1 as [kb1 Hnb1], kb2 as [kb2 Hnb2]. simpl in *.
  apply kb_testbit_ext => i.
  apply qv_non_bottom_antisymm; [exact (Hnb1 i) | exact (Hnb2 i) | exact (Hord1 i) | exact (Hord2 i)].
Qed.

(** Non-bottom known-bits have injective gamma. *)
Lemma nbkb_gamma_injective (kb1 kb2 : nb_must0_must1) :
  γ[nbkb] kb1 ⊆⊇ γ[nbkb] kb2 -> `kb1 = `kb2.
Proof.
  move=> Hgamma. apply nbkb_equiv_eq. exact (is_gamma_injective kb1 kb2 Hgamma).
Qed.

(** ** α-characterization (sufficient direction)

   A non-bottom [kb] is the α of [S] whenever, at every bit position,
   [kb_testbit kb i] is the quadrivalent α of [{testbit v i | v ∈ S}].
   The reverse direction needs classical reasoning (extracting a
   per-bit existential from minimality is Markov-style), but this
   direction is what we use to package transfer functions as α. *)
Lemma kb_is_alpha_of_perbit (a : nb_must0_must1) (S : propset Z) :
  (forall i, ExactlyRepresents (A := qv_abs)
              (kb_testbit (`a) i)
              (collecting_forward (fun v => testbit v i) S))
  -> IsAlpha (A := kb_ad) (`a) S.
Proof.
  move: a => [kb Hnb] /=.
  move=> Hper a'. split.
  - (** [S ⊆ γ a' → kb ⊑ a'] *)
    move=> HSa' i. rewrite qv_sqsubseteq_exact. unfold_set => b Hb.
    have [Hsub _] := Hper i.
    have Hex : b ∈ collecting_forward (fun v => testbit v i) S by apply Hsub.
    move: Hex. unfold_set => [[v [Hv Hbv]]]. subst.
    have := HSa' v Hv. by move /(_ i); unfold_set.
  - (** [kb ⊑ a' → S ⊆ γ a'] *)
    move=> Hkba' v Hv j. unfold_set.
    have [_ Hsup] := Hper j.
    have Hb_qv : testbit v j ∈ γ[qv_abs] (kb_testbit kb j).
    { apply Hsup. unfold_set. by exists v. }
    have := Hkba' j. rewrite qv_sqsubseteq_exact. unfold_set.
    by apply.
Qed.

(** Bit [j] takes both values in [S]. *)
Definition bit_takes_both (S : ℘ Z) (j : nat) : Prop :=
  exists v0 v1, v0 ∈ S /\ testbit v0 j = false /\ v1 ∈ S /\ testbit v1 j = true.

(** The sufficient direction as a transfer function meets it: [S] is
    inhabited, [kb] holds all of it, and every bit [kb] leaves unknown is 0
    in one member and 1 in another. A known bit needs no witness of its own:
    any member has it. *)
Lemma kb_is_alpha_of_free_bits (kb : must0_must1) (S : ℘ Z) (z : Z) :
  z ∈ S ->
  (forall v, v ∈ S -> v ∈ γ[kb_ad] kb) ->
  (forall j, kb_testbit kb j = QTop -> bit_takes_both S j) ->
  IsAlpha (A := kb_ad) kb S.
Proof.
  move=> Hz Hsound Hfree.
  have Hnb : kb_non_bottom kb.
  { apply/kb_non_bottom_non_empty. exists z. exact: Hsound. }
  apply: (kb_is_alpha_of_perbit (exist _ kb Hnb)) => j /=. split; last first.
  - move=> b. unfold_set => -[v [Hv <-]].
    by have := Hsound v Hv; rewrite kb_gammaE; apply.
  - move=> b Hb.
    have Hzj : testbit z j ∈ γ[qv_abs] (kb_testbit kb j)
      by have := Hsound z Hz; rewrite kb_gammaE; apply.
    case Eq: (kb_testbit kb j) Hb Hzj => Hb Hzj; unfold_set;
      first [ have [v0 [v1 [Hv0 [Hb0 [Hv1 Hb1]]]]] := Hfree j Eq;
              clear Hb; by case: b; [exists v1 | exists v0]
            | by move: Hb; unfold_set
            | exists z; move: Hb Hzj; unfold_set => -> ->; by split ].
Qed.

(** The usual source of the two witnesses: a member and its flip at [j],
    when [kb] leaves [j] free and [T] keeps both. *)
Lemma kb_flip_bit_takes_both (kb : must0_must1) (T : ℘ Z) (x : Z) (j : nat) :
  kb_testbit kb j = QTop -> x ∈ γ[kb_ad] kb -> x ∈ T ->
  Z.lxor x (2 ^ Z.of_nat j) ∈ T ->
  bit_takes_both (γ[kb_ad] kb ∩ T) j.
Proof.
  move=> Hj Hxk Hx Hy.
  have Hyk : Z.lxor x (2 ^ Z.of_nat j) ∈ γ[kb_ad] kb
    by rewrite -setbit_to_flip; exact: kb_gamma_set_free_bit.
  case Ex: (testbit x j).
  - exists (Z.lxor x (2 ^ Z.of_nat j)), x. by rewrite lxor_pow2_testbit Ex.
  - exists x, (Z.lxor x (2 ^ Z.of_nat j)). by rewrite lxor_pow2_testbit Ex.
Qed.

(** ** α-characterization (necessary direction), as a witness continuation

    The converse the section above declines. Minimality yields only [¬¬∃] —
    extracting a per-bit existential from it is Markov-style — so the witness
    is delivered as a continuation into a [Stable] goal rather than as an
    existential; every goal it is consumed under is a quadrivalent comparison,
    which is decidable. Same shape as [itv_is_alpha_nonempty_witness].

    [b] ranges over the whole of [γ] of the bit, not just the free case: at a
    forced bit the content is that [S] is inhabited, which the same minimality
    argument gives. *)
Lemma kb_is_alpha_bit_witness {G : Prop} `{Stable G}
      (kb : must0_must1) (S : ℘ Z) (i : nat) (b : bool) :
  IsAlpha (A:=kb_ad) kb S -> b ∈ γ[qv_abs] (kb_testbit kb i) ->
  ((exists v, v ∈ S /\ testbit v i = b) -> G) -> G.
Proof.
  move=> Halpha Hb HG. apply: stable => Hno.
  pose kb' := {| must0 := setbit_to kb.(must0) i (negb b);
                 must1 := setbit_to kb.(must1) i (negb b) |}.
  have Hti : kb_testbit kb' i = if b then QFalse else QTrue.
    by rewrite /kb_testbit /kb' /= !testbit_over_setbit_same; destruct b.
  have Htj : forall j, i <> j -> kb_testbit kb' j = kb_testbit kb j.
    by move=> j Hij; rewrite /kb_testbit /kb' /= !testbit_over_setbit_different.
  have HSkb : S ⊆ γ[kb_ad] kb by exact: gamma_alpha_extensive Halpha.
  have HS' : S ⊆ γ[kb_ad] kb'.
  { move=> v Hv. apply/kb_gammaE => j.
    case: (Nat.eq_dec i j) => [<-|Hne]; last first.
    - rewrite Htj //. exact: (proj1 (kb_gammaE kb v) (HSkb v Hv) j).
    - have Hvb : testbit v i <> b by move=> Heq; apply: Hno; apply: HG; exists v.
      rewrite Hti. move: Hvb. by destruct b; destruct (testbit v i) => //= _; unfold_set. }
  have Hle := proj1 (Halpha kb') HS'.
  move: (Hle i). rewrite Hti qv_sqsubseteq_exact. unfold_set. move/(_ b Hb).
  by destruct b.
Qed.

(** must0/must1 are the extreme members, one on each side of zero.

    [must1] is the least non-negative element of γ and [must0] the greatest
    negative one — and the sign of each field says whether that side is
    inhabited at all: no non-negative member iff [must1 < 0], no negative
    member iff [0 <= must0]. Read off the representation, with no scan.

    This is what a caller splitting an operand at zero needs, and it is why
    the split can place its two inner bounds exactly instead of at [-1] and
    [0]: a bound placed at [must0] / [must1] is a *member*, so nothing outside
    γ is scanned and the bound is legal against the mask by construction. *)

(** The general comparison: a member's [1] bits include [must1]'s and lie
    within [must0]'s, which orders them as numbers unless the two straddle
    zero ([land_subset_le]). *)
Lemma kb_must1_le (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> kb.(must1) < 0 \/ 0 <= v -> kb.(must1) <= v.
Proof.
  move=> Hv. apply: land_subset_le.
  have E := kb_lor_must1 kb v Hv.
  apply: Z.bits_inj' => n Hn. rewrite Z.land_spec -E Z.lor_spec.
  by case: (Z.testbit v n); case: (Z.testbit kb.(must1) n).
Qed.

Lemma kb_le_must0 (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> v < 0 \/ 0 <= kb.(must0) -> v <= kb.(must0).
Proof. move=> Hv. apply: land_subset_le. exact: kb_land_must0. Qed.

Lemma kb_must1_least (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> 0 <= v -> kb.(must1) <= v.
Proof. move=> Hv Hnn. apply: kb_must1_le => //. by right. Qed.

Lemma kb_must0_greatest (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> v < 0 -> v <= kb.(must0).
Proof. move=> Hv Hneg. apply: kb_le_must0 => //. by left. Qed.

(** The contrapositives of the two above, and the other half of the headline:
    a field's sign decides whether its side of zero is inhabited. Stated from
    a witness rather than as an [iff], because that is the direction a caller
    has — it holds a member and wants to know the cut point is on the right
    side of zero. *)
Lemma kb_must0_neg (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> v < 0 -> kb.(must0) < 0.
Proof.
  move=> Hv Hneg. have E := kb_land_must0 kb v Hv.
  by have /Z.land_neg [_ ?] : Z.land v kb.(must0) < 0 by rewrite E.
Qed.

Lemma kb_must1_nonneg (kb : must0_must1) (v : Z) :
  v ∈ γ[kb_ad] kb -> 0 <= v -> 0 <= kb.(must1).
Proof.
  move=> Hv Hnn. have E := kb_lor_must1 kb v Hv.
  case: (Z.leb_spec 0 kb.(must1)) => // Hm.
  have : Z.lor v kb.(must1) < 0 by apply/Z.lor_neg; right.
  rewrite E. lia.
Qed.
