(* BitwiseTheory.v - the bitwise transfer functions [kb_lor] / [kb_land] /
   [kb_lxor] on the KnownBits single-value abstraction. Grouped in one file
   because all three are instances of the same generic per-bit argument
   ([kb_bitwise_perbit_sound], [kb_bitwise_sound], [kb_bitwise_exact],
   [kb_bitwise_alpha_complete]). Split out of KnownBits.v. *)

(* STATUS: lor, land, lxor: sound + exact (γ-complete), hence best
     (kb_{lor,land,lxor}_sound, kb_{lor,land,lxor}_exact); and α-complete for
     arbitrary operand sets (kb_{lor,land,lxor}_alpha_complete). *)

From Stdlib Require Import ssreflect ssrbool.
Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import base autoreflect Abstraction AbstractionCombination Quadrivalent KnownBits KnownBitsTheory.
Require Import Transfer_function.KnownBits.KnownBitsOps.
Open Scope Z_scope.

(** ** Bitwise transfer functions *)

Require Import Transfer_function.Quadrivalent.QuadrivalentOps Transfer_function.Quadrivalent.OpsTheory.

(** *** Bitwise independence

    The concrete operation acts on each bit independently ([Bitwise]); the
    abstract one computes the quadrivalent operation at each position, on
    non-bottom operands ([KbPointwise]). *)
Class Bitwise (zop : Z -> Z -> Z) (bop : bool -> bool -> bool) : Prop :=
  testbit_bitwise : forall x y i,
    testbit (zop x y) i = bop (testbit x i) (testbit y i).

Class KbPointwise (kbop : must0_must1 -> must0_must1 -> must0_must1)
    (qvop : quadrivalent -> quadrivalent -> quadrivalent) : Prop :=
  kb_testbit_pointwise : forall kb2 kb1 i,
    kb_testbit kb2 i <> QBottom -> kb_testbit kb1 i <> QBottom ->
    kb_testbit (kbop kb2 kb1) i = qvop (kb_testbit kb2 i) (kb_testbit kb1 i).

(** *** Generic bitwise soundness *)

(** Per-bit soundness from kb_testbit correspondence + qv soundness. *)
Lemma kb_bitwise_perbit_sound
  (bop : bool -> bool -> bool)
  (kbop : must0_must1 -> must0_must1 -> must0_must1)
  (qvop : quadrivalent -> quadrivalent -> quadrivalent)
  (Hkbop : forall kb1 kb2 i,
    kb_testbit kb1 i <> QBottom -> kb_testbit kb2 i <> QBottom ->
    kb_testbit (kbop kb1 kb2) i = qvop (kb_testbit kb1 i) (kb_testbit kb2 i))
  (Hqvop : forall q1 q2 b1 b2,
    b1 ∈ γ[qv_abs] q1 -> b2 ∈ γ[qv_abs] q2 ->
    bop b1 b2 ∈ γ[qv_abs] (qvop q1 q2))
  : forall kb1 kb2 i b1 b2,
    b1 ∈ γ[qv_abs] (kb_testbit kb1 i) ->
    b2 ∈ γ[qv_abs] (kb_testbit kb2 i) ->
    bop b1 b2 ∈ γ[qv_abs] (kb_testbit (kbop kb1 kb2) i).
Proof.
  move=> kb1 kb2 i b1 b2 Hb1 Hb2.
  have Hnb1 := in_gamma_not_bottom _ _ Hb1.
  have Hnb2 := in_gamma_not_bottom _ _ Hb2.
  rewrite Hkbop //. by apply Hqvop.
Qed.

(** Lift per-bit soundness to Z-level binary_overapproximation. *)
Lemma kb_bitwise_sound
  (zop : Z -> Z -> Z) (bop : bool -> bool -> bool)
  (kbop : must0_must1 -> must0_must1 -> must0_must1)
  (Hzop : forall a b i, testbit (zop a b) i = bop (testbit a i) (testbit b i))
  (Hperbit : forall kb1 kb2 i b1 b2,
    b1 ∈ γ[qv_abs] (kb_testbit kb1 i) ->
    b2 ∈ γ[qv_abs] (kb_testbit kb2 i) ->
    bop b1 b2 ∈ γ[qv_abs] (kb_testbit (kbop kb1 kb2) i))
  : binary_overapproximation kb_ad kb_ad kb_ad kbop (collecting_binary_forward zop).
Proof.
  move=> a2 a1. rewrite /Overapproximates. to_set. unfold_set.
  move=> r [v2 [v1 [Hv2 [Hv1 Hr]]]]. subst. move=> i.
  rewrite Hzop. by apply Hperbit.
Qed.

(** *** Exactness, by calculation

    γ of a known-bits value is a product over bit positions ([bits]), and a
    bitwise operation acts on each position independently
    ([collecting_bitwise_bits]). Exactness is then a chain of rewrites under
    the product: the per-bit correspondence ([kb_testbit_lor]), then the
    quadrivalent exactness ([abs_orb_exact]). *)

#[local] Instance qv_gamma_eq_proper : Proper (eq ==> (⊆⊇)) (γ[qv_abs] ).
Proof. move=> ? ? ->. reflexivity. Qed.

(** Bit-by-bit choices of operand bits assemble into operand integers: two
    uses of [testbit_choice], one per operand. What it needs from known bits
    is that [kb_testbit] is a decidable family of bit sets computed from two
    integers. *)
Lemma kb_bits_choice bop (kb2 kb1 : must0_must1) v :
  (forall i, testbit v i ∈ collecting_binary_forward bop
               (γ[qv_abs] (kb_testbit kb2 i)) (γ[qv_abs] (kb_testbit kb1 i))) ->
  exists v2 v1, v2 ∈ γ[kb_abs] kb2 /\ v1 ∈ γ[kb_abs] kb1 /\
                forall i, testbit v i = bop (testbit v2 i) (testbit v1 i).
Proof.
  move=> Hv.
  pose ms := cons kb2.(must0) (cons kb2.(must1)
               (cons kb1.(must0) (cons kb1.(must1) (cons v nil)))).
  pose bits_at i := List.map (fun m => testbit m i).
  (* Operand bits the masks admit, with image the bit of [v]. *)
  pose ok l b2 b1 :=
    qv_gammab (qv_of_bits (List.nth 0 l false) (List.nth 1 l false)) b2 &&
    (qv_gammab (qv_of_bits (List.nth 2 l false) (List.nth 3 l false)) b1 &&
     bool_eq (bop b2 b1) (List.nth 4 l false)).
  have OK i b2 b1 :
    reflect (b2 ∈ γ[qv_abs] (kb_testbit kb2 i) /\
             b1 ∈ γ[qv_abs] (kb_testbit kb1 i) /\ bop b2 b1 = testbit v i)
            (ok (bits_at i ms) b2 b1)
    by exact: (andPP (qv_gammaP _ _) (andPP (qv_gammaP _ _) (bool_eqP _ _))).
  have [v2 H2] :
    exists w, forall i, bool_exists (ok (bits_at i ms) (testbit w i)).
  { apply: (testbit_choice ms (fun l b2 => bool_exists (ok l b2))) => i.
    have := Hv i. unfold_set => -[b2 [b1 [Hb2 [Hb1 E]]]]. exists b2.
    have Hok : ok (bits_at i ms) b2 b1 by apply/OK; repeat split.
    apply/orP. by case: b1 Hok {Hb1 E} => Hok; [right | left]. }
  have [v1 H1] :
    exists w, forall i, ok (bits_at i ms) (testbit v2 i) (testbit w i).
  { apply: (testbit_choice (cons v2 ms)
              (fun l => ok (List.tl l) (List.hd false l))).
    move=> i. by case/orP: (H2 i) => H; eexists; exact: H. }
  exists v2, v1; split; [|split].
  - unfold_set => i. by case/OK: (H1 i).
  - unfold_set => i. by case/OK: (H1 i) => _ [].
  - move=> i. by case/OK: (H1 i) => _ [_ ->].
Qed.

(** The one set identity: a bitwise operation on known-bits sets acts on
    each bit independently. *)
Lemma collecting_bitwise_bits zop bop `{!Bitwise zop bop}
  (kb2 kb1 : must0_must1) :
  collecting_binary_forward zop (γ[kb_abs] kb2) (γ[kb_abs] kb1) ⊆⊇
  bits (fun i => collecting_binary_forward bop
                   (γ[qv_abs] (kb_testbit kb2 i)) (γ[qv_abs] (kb_testbit kb1 i))).
Proof.
  split => v.
  - unfold_set => [[v2 [v1 [Hv2 [Hv1 <-]]]]] i.
    by exists (testbit v2 i), (testbit v1 i); rewrite testbit_bitwise.
  - move=> Hv. have [v2 [v1 [Hv2 [Hv1 E]]]] := kb_bits_choice _ _ _ _ Hv.
    unfold_set. exists v2, v1; do 2 split => //.
    by apply: Z_testbit_ext => i; rewrite testbit_bitwise E.
Qed.

(** Exactness of a quadrivalent operation lifts to exactness of the bitwise
    operation it computes on known bits. *)
Lemma kb_bitwise_exact {zop bop kbop qvop}
  `{HB : Bitwise zop bop} `{HK : KbPointwise kbop qvop}
  (Hqvop : binary_exact qv qv qv qvop (collecting_binary_forward bop))
  (kb2 kb1 : must0_must1) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 ->
  ExactlyRepresents (A:=kb_abs) (kbop kb2 kb1)
    (collecting_binary_forward zop (γ[kb_abs] kb2) (γ[kb_abs] kb1)).
Proof.
  move=> Hnb2 Hnb1.
  have Ekb i : kb_testbit (kbop kb2 kb1) i = qvop (kb_testbit kb2 i) (kb_testbit kb1 i)
    := HK _ _ _ (Hnb2 i) (Hnb1 i).
  have Eqv q2 q1 : γ[qv_abs] (qvop q2 q1) ⊆⊇
                   collecting_binary_forward bop (γ[qv_abs] q2) (γ[qv_abs] q1)
    := Hqvop q2 q1.
  have B := @collecting_bitwise_bits zop bop HB kb2 kb1.
  rewrite /ExactlyRepresents B /= /kb_gamma.
  setoid_rewrite Ekb. setoid_rewrite Eqv. reflexivity.
Qed.

(** *** α-completeness *)

(** The generic per-bit argument, once. [kb_{lor,land,lxor}_exact] is γ-exact
    on the *known-bits* γ's, which is not enough when the operands carry more
    information than their masks — a pair in [Abstraction/ZIntervalKnownBits/]
    does, since its interval cuts the mask's γ down. So the statement is
    α-completeness: arbitrary [S2], [S1] that the masks abstract.

    By calculation: α is computed bit by bit ([kb_is_alpha_perbit]), bit [i]
    of a bitwise image is the image of the operands' bits [i]
    ([collecting_bitwise_testbit]), and there the quadrivalent operation is
    α-complete ([qv_binary_exact_alpha_complete]). *)
Lemma collecting_bitwise_testbit zop bop `{!Bitwise zop bop}
  (S2 S1 : ℘ Z) (i : nat) :
  collecting_forward (fun v => testbit v i) (collecting_binary_forward zop S2 S1) ⊆⊇
  collecting_binary_forward bop (collecting_forward (fun v => testbit v i) S2)
                                (collecting_forward (fun v => testbit v i) S1).
Proof.
  split => b; unfold_set.
  - move=> [_ [[v2 [v1 [Hv2 [Hv1 <-]]]] <-]].
    exists (testbit v2 i), (testbit v1 i). rewrite testbit_bitwise.
    by repeat split; [exists v2 | exists v1].
  - move=> [_ [_ [[v2 [Hv2 <-]] [[v1 [Hv1 <-]] <-]]]].
    exists (zop v2 v1). rewrite testbit_bitwise. by split => //; exists v2, v1.
Qed.

(** Exactness of a quadrivalent operation lifts to α-completeness of the
    bitwise operation it computes on known bits. *)
Lemma kb_bitwise_alpha_complete {zop bop kbop qvop}
  `{HB : Bitwise zop bop} `{HK : KbPointwise kbop qvop}
  (Hqvop : binary_exact qv qv qv qvop (collecting_binary_forward bop))
  (kb2 kb1 : must0_must1) (S2 S1 : ℘ Z) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 ->
  IsAlpha (A:=kb_ad) kb2 S2 -> IsAlpha (A:=kb_ad) kb1 S1 ->
  IsAlpha (A:=kb_ad) (kbop kb2 kb1) (collecting_binary_forward zop S2 S1).
Proof.
  move=> Hnb2 Hnb1 /kb_is_alpha_perbit Ha2 /kb_is_alpha_perbit Ha1.
  apply/kb_is_alpha_perbit => i.
  rewrite (HK _ _ _ (Hnb2 i) (Hnb1 i)).
  rewrite (@collecting_bitwise_testbit zop bop HB S2 S1 i).
  exact: qv_binary_exact_alpha_complete (Ha2 i) (Ha1 i).
Qed.

(** *** [Z.lor] *)

Lemma kb_testbit_lor kb1 kb2 i :
  kb_testbit kb1 i <> QBottom ->
  kb_testbit kb2 i <> QBottom ->
  kb_testbit (kb_lor kb1 kb2) i = abs_orb (kb_testbit kb1 i) (kb_testbit kb2 i).
Proof.
  rewrite /kb_testbit /kb_lor /= testbit_lor testbit_lor.
  by case_kb2_testbit kb1 kb2 i.
Qed.

#[export] Instance bitwise_lor : Bitwise Z.lor orb := testbit_lor.
#[export] Instance kb_pointwise_lor : KbPointwise kb_lor abs_orb :=
  kb_testbit_lor.

Lemma kb_lor_sound :
  binary_overapproximation kb_ad kb_ad kb_ad kb_lor
    (collecting_binary_forward Z.lor).
Proof.
  apply (kb_bitwise_sound _ orb _ testbit_lor).
  apply (kb_bitwise_perbit_sound _ _ abs_orb kb_testbit_lor).
  move=> q1 q2 b1 b2 Hb1 Hb2.
  apply (abs_orb_exact q1 q2). unfold_set. by exists b1, b2.
Qed.

Definition nb_kb_lor : nb_must0_must1 -> nb_must0_must1 -> nb_must0_must1 :=
  NonEmpty.nonempty_lift_total_binary kb_ad kb_non_bottom
    kb_non_bottom_non_empty kb_lor Z.lor (Hsound:=kb_lor_sound).

Lemma kb_lor_exact :
  binary_exact nbkb nbkb nbkb nb_kb_lor (collecting_binary_forward Z.lor).
Proof.
  move=> [a2 Hnb2] [a1 Hnb1].
  exact: (kb_bitwise_exact abs_orb_exact _ _ Hnb2 Hnb1).
Qed.

Lemma kb_lor_alpha_complete (kb2 kb1 : must0_must1) (S2 S1 : ℘ Z) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 ->
  IsAlpha (A:=kb_ad) kb2 S2 -> IsAlpha (A:=kb_ad) kb1 S1 ->
  IsAlpha (A:=kb_ad) (kb_lor kb2 kb1) (collecting_binary_forward Z.lor S2 S1).
Proof.
  exact: (kb_bitwise_alpha_complete abs_orb_exact).
Qed.

(** *** [Z.land] *)

Lemma kb_testbit_land kb1 kb2 i :
  kb_testbit kb1 i <> QBottom ->
  kb_testbit kb2 i <> QBottom ->
  kb_testbit (kb_land kb1 kb2) i = abs_andb (kb_testbit kb1 i) (kb_testbit kb2 i).
Proof.
  rewrite /kb_testbit /kb_land /= testbit_land testbit_land.
  by case_kb2_testbit kb1 kb2 i.
Qed.

#[export] Instance bitwise_land : Bitwise Z.land andb := testbit_land.
#[export] Instance kb_pointwise_land : KbPointwise kb_land abs_andb :=
  kb_testbit_land.

Lemma kb_land_sound :
  binary_overapproximation kb_ad kb_ad kb_ad kb_land
    (collecting_binary_forward Z.land).
Proof.
  apply (kb_bitwise_sound _ andb _ testbit_land).
  apply (kb_bitwise_perbit_sound _ _ abs_andb kb_testbit_land).
  move=> q1 q2 b1 b2 Hb1 Hb2.
  apply (abs_andb_exact q1 q2). unfold_set. by exists b1, b2.
Qed.

Definition nb_kb_land : nb_must0_must1 -> nb_must0_must1 -> nb_must0_must1 :=
  NonEmpty.nonempty_lift_total_binary kb_ad kb_non_bottom
    kb_non_bottom_non_empty kb_land Z.land (Hsound:=kb_land_sound).

Lemma kb_land_exact :
  binary_exact nbkb nbkb nbkb nb_kb_land (collecting_binary_forward Z.land).
Proof.
  move=> [a2 Hnb2] [a1 Hnb1].
  exact: (kb_bitwise_exact abs_andb_exact _ _ Hnb2 Hnb1).
Qed.

Lemma kb_land_alpha_complete (kb2 kb1 : must0_must1) (S2 S1 : ℘ Z) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 ->
  IsAlpha (A:=kb_ad) kb2 S2 -> IsAlpha (A:=kb_ad) kb1 S1 ->
  IsAlpha (A:=kb_ad) (kb_land kb2 kb1) (collecting_binary_forward Z.land S2 S1).
Proof.
  exact: (kb_bitwise_alpha_complete abs_andb_exact).
Qed.

(** *** [Z.lxor] *)

Lemma kb_testbit_lxor kb1 kb2 i :
  kb_testbit kb1 i <> QBottom ->
  kb_testbit kb2 i <> QBottom ->
  kb_testbit (kb_lxor kb1 kb2) i = abs_xorb (kb_testbit kb1 i) (kb_testbit kb2 i).
Proof.
  rewrite /kb_testbit /kb_lxor /= testbit_lor testbit_lor testbit_land
    !testbit_lxor.
  by case_kb2_testbit kb1 kb2 i.
Qed.

#[export] Instance bitwise_lxor : Bitwise Z.lxor xorb := testbit_lxor.
#[export] Instance kb_pointwise_lxor : KbPointwise kb_lxor abs_xorb :=
  kb_testbit_lxor.

Lemma kb_lxor_sound :
  binary_overapproximation kb_ad kb_ad kb_ad kb_lxor
    (collecting_binary_forward Z.lxor).
Proof.
  apply (kb_bitwise_sound _ xorb _ testbit_lxor).
  apply (kb_bitwise_perbit_sound _ _ abs_xorb kb_testbit_lxor).
  move=> q1 q2 b1 b2 Hb1 Hb2.
  apply (abs_xorb_exact q1 q2). unfold_set. by exists b1, b2.
Qed.

Definition nb_kb_lxor : nb_must0_must1 -> nb_must0_must1 -> nb_must0_must1 :=
  NonEmpty.nonempty_lift_total_binary kb_ad kb_non_bottom
    kb_non_bottom_non_empty kb_lxor Z.lxor (Hsound:=kb_lxor_sound).

Lemma kb_lxor_exact :
  binary_exact nbkb nbkb nbkb nb_kb_lxor (collecting_binary_forward Z.lxor).
Proof.
  move=> [a2 Hnb2] [a1 Hnb1].
  exact: (kb_bitwise_exact abs_xorb_exact _ _ Hnb2 Hnb1).
Qed.

Lemma kb_lxor_alpha_complete (kb2 kb1 : must0_must1) (S2 S1 : ℘ Z) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 ->
  IsAlpha (A:=kb_ad) kb2 S2 -> IsAlpha (A:=kb_ad) kb1 S1 ->
  IsAlpha (A:=kb_ad) (kb_lxor kb2 kb1) (collecting_binary_forward Z.lxor S2 S1).
Proof.
  exact: (kb_bitwise_alpha_complete abs_xorb_exact).
Qed.
