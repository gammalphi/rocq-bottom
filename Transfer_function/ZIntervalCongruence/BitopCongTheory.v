(** * BitopCongTheory.v - the congruence of forward [lor] / [land] / [lxor] on
    interval x congruence ([BitopSplitOps.zic_bitop_cong]): sound, and best for
    the operands relaxed to their known bits.

    The bestness is exact ∘ best: the known-bits operation is exact on
    non-bottom operands ([kb_lor_exact]), so the image of the relaxed operands
    *is* γ of its result, and [cong_of_kb] is best for any non-bottom γ. It is
    best among all classes, odd moduli included — but only for the relaxed
    operands. *)

From Stdlib Require Import ZArith Lia Bool.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  Primitives
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  KnownBits KnownBitsTheory
  ZIntervalKnownBits ZIntervalKnownBitsTheory
  ZCongruenceKnownBits ZCongruenceKnownBitsTheory
  Transfer_function.KnownBits.KnownBitsOps
  Transfer_function.KnownBits.BitwiseTheory
  Transfer_function.ZIntervalCongruence.BitopSplitOps.

Open Scope Z_scope.

(** * The operand view. *)

Lemma zic_kb_sound (a : rawzic) : γ[rawzic] a ⊆ γ[kb_ad] (zic_kb a).
Proof.
  case: a => i [[r m] Hm] z [Hi Hc].
  rewrite /zic_kb /kb_reduce_from_itv. apply/kb_meet_gammaE. split.
  - exact: (cong_kb_sound r m Hm z Hc).
  - exact: kb_of_itv_sound.
Qed.

Lemma zic_kb_non_bottom (a : rawzic) (z : Z) :
  z ∈ γ[rawzic] a -> kb_non_bottom (zic_kb a).
Proof. move=> Hz. apply/kb_non_bottom_non_empty. exists z. exact: zic_kb_sound. Qed.

(** * Soundness. *)

Lemma zic_bitop_cong_sound (opZ : Z -> Z -> Z)
    (kb_op : must0_must1 -> must0_must1 -> must0_must1) :
  binary_overapproximation kb_ad kb_ad kb_ad kb_op (collecting_binary_forward opZ) ->
  forall a2 a1 : rawzic,
  Overapproximates (A:=cong_ad) (zic_bitop_cong kb_op a2 a1)
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> Hkb a2 a1 z [x2 [x1 [Hx2 [Hx1 <-]]]].
  apply: cong_of_kb_sound. apply: (Hkb (zic_kb a2) (zic_kb a1)).
  exists x2, x1. split; first exact: zic_kb_sound.
  split; first exact: zic_kb_sound. done.
Qed.

(** * Bestness for the relaxed operands. *)

Theorem zic_bitop_cong_best_kb (opZ : Z -> Z -> Z)
    (kb_op : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzic) :
  (forall kb2 kb1, kb_non_bottom kb2 -> kb_non_bottom kb1 ->
     γ[kb_ad] (kb_op kb2 kb1)
       ⊆⊇ collecting_binary_forward opZ (γ[kb_ad] kb2) (γ[kb_ad] kb1)) ->
  kb_non_bottom (zic_kb a2) -> kb_non_bottom (zic_kb a1) ->
  BestAbstraction (A:=cong_ad) (zic_bitop_cong kb_op a2 a1)
    (collecting_binary_forward opZ (γ[kb_ad] (zic_kb a2)) (γ[kb_ad] (zic_kb a1))).
Proof.
  move=> Hex H2 H1. have [_ Hsup] := Hex _ _ H2 H1.
  apply: (best_abstraction_equiv _ _ _ _ (Hex _ _ H2 H1)).
  apply: cong_of_kb_best. apply/kb_non_bottom_non_empty.
  have [x2 Hx2] := proj1 (kb_non_bottom_non_empty _) H2.
  have [x1 Hx1] := proj1 (kb_non_bottom_non_empty _) H1.
  exists (opZ x2 x1). apply: Hsup. by exists x2, x1.
Qed.

(** * The three operations. *)

Section Ops.

Let exact_lor kb2 kb1 (H2 : kb_non_bottom kb2) (H1 : kb_non_bottom kb1) :
  γ[kb_ad] (kb_lor kb2 kb1)
    ⊆⊇ collecting_binary_forward Z.lor (γ[kb_ad] kb2) (γ[kb_ad] kb1) :=
  kb_lor_exact (exist _ kb2 H2) (exist _ kb1 H1).
Let exact_land kb2 kb1 (H2 : kb_non_bottom kb2) (H1 : kb_non_bottom kb1) :
  γ[kb_ad] (kb_land kb2 kb1)
    ⊆⊇ collecting_binary_forward Z.land (γ[kb_ad] kb2) (γ[kb_ad] kb1) :=
  kb_land_exact (exist _ kb2 H2) (exist _ kb1 H1).
Let exact_lxor kb2 kb1 (H2 : kb_non_bottom kb2) (H1 : kb_non_bottom kb1) :
  γ[kb_ad] (kb_lxor kb2 kb1)
    ⊆⊇ collecting_binary_forward Z.lxor (γ[kb_ad] kb2) (γ[kb_ad] kb1) :=
  kb_lxor_exact (exist _ kb2 H2) (exist _ kb1 H1).

Theorem zic_lor_split_raw_cong_best_kb (a2 a1 : rawzic) (x2 x1 : Z) :
  x2 ∈ γ[rawzic] a2 -> x1 ∈ γ[rawzic] a1 ->
  BestAbstraction (A:=cong_ad) (snd (zic_lor_split_raw a2 a1))
    (collecting_binary_forward Z.lor (γ[kb_ad] (zic_kb a2)) (γ[kb_ad] (zic_kb a1))).
Proof.
  move=> Hx2 Hx1.
  exact: (zic_bitop_cong_best_kb _ _ _ _ exact_lor
            (zic_kb_non_bottom _ _ Hx2) (zic_kb_non_bottom _ _ Hx1)).
Qed.

Theorem zic_land_split_raw_cong_best_kb (a2 a1 : rawzic) (x2 x1 : Z) :
  x2 ∈ γ[rawzic] a2 -> x1 ∈ γ[rawzic] a1 ->
  BestAbstraction (A:=cong_ad) (snd (zic_land_split_raw a2 a1))
    (collecting_binary_forward Z.land (γ[kb_ad] (zic_kb a2)) (γ[kb_ad] (zic_kb a1))).
Proof.
  move=> Hx2 Hx1.
  exact: (zic_bitop_cong_best_kb _ _ _ _ exact_land
            (zic_kb_non_bottom _ _ Hx2) (zic_kb_non_bottom _ _ Hx1)).
Qed.

Theorem zic_lxor_split_raw_cong_best_kb (a2 a1 : rawzic) (x2 x1 : Z) :
  x2 ∈ γ[rawzic] a2 -> x1 ∈ γ[rawzic] a1 ->
  BestAbstraction (A:=cong_ad) (snd (zic_lxor_split_raw a2 a1))
    (collecting_binary_forward Z.lxor (γ[kb_ad] (zic_kb a2)) (γ[kb_ad] (zic_kb a1))).
Proof.
  move=> Hx2 Hx1.
  exact: (zic_bitop_cong_best_kb _ _ _ _ exact_lxor
            (zic_kb_non_bottom _ _ Hx2) (zic_kb_non_bottom _ _ Hx1)).
Qed.

End Ops.
