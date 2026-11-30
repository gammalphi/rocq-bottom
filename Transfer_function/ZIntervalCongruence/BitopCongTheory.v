(** * BitopCongTheory.v - the congruence of forward [lor] / [land] / [lxor] on
    interval x congruence ([BitopSplitOps.zic_bitop_cong]): sound, and best for
    the operands relaxed to their known bits.

    The bestness is exact ∘ best: the known-bits operation is exact on
    non-bottom operands ([kb_lor_exact]), so the image of the relaxed operands
    *is* γ of its result, and [cong_of_kb] is best for any non-bottom γ. It is
    best among all classes, odd moduli included — but only for the relaxed
    operands.

    For the operands themselves it is best among the power-of-two classes
    when theirs are ([zic_bitop_cong_best_pow2]): there the relaxation is
    [α_kb], and the known-bits operation is α-complete. Not among all classes
    ([zic_lor_cong_not_best]). *)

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
  Transfer_function.ZIntervalCongruence.BitopSplitOps
  Transfer_function.ZIntervalCongruence.BitopBoxTheory.

Open Scope Z_scope.

(** * The operand view. *)

Lemma zic_kb_sound (a : rawzic) : γ[rawzic] a ⊆ γ[knownbits] (zic_kb a).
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
  binary_overapproximation knownbits knownbits knownbits kb_op (collecting_binary_forward opZ) ->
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
     γ[knownbits] (kb_op kb2 kb1)
       ⊆⊇ collecting_binary_forward opZ (γ[knownbits] kb2) (γ[knownbits] kb1)) ->
  kb_non_bottom (zic_kb a2) -> kb_non_bottom (zic_kb a1) ->
  BestAbstraction (A:=cong_ad) (zic_bitop_cong kb_op a2 a1)
    (collecting_binary_forward opZ (γ[knownbits] (zic_kb a2)) (γ[knownbits] (zic_kb a1))).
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
  γ[knownbits] (kb_lor kb2 kb1)
    ⊆⊇ collecting_binary_forward Z.lor (γ[knownbits] kb2) (γ[knownbits] kb1) :=
  kb_lor_exact (exist _ kb2 H2) (exist _ kb1 H1).
Let exact_land kb2 kb1 (H2 : kb_non_bottom kb2) (H1 : kb_non_bottom kb1) :
  γ[knownbits] (kb_land kb2 kb1)
    ⊆⊇ collecting_binary_forward Z.land (γ[knownbits] kb2) (γ[knownbits] kb1) :=
  kb_land_exact (exist _ kb2 H2) (exist _ kb1 H1).
Let exact_lxor kb2 kb1 (H2 : kb_non_bottom kb2) (H1 : kb_non_bottom kb1) :
  γ[knownbits] (kb_lxor kb2 kb1)
    ⊆⊇ collecting_binary_forward Z.lxor (γ[knownbits] kb2) (γ[knownbits] kb1) :=
  kb_lxor_exact (exist _ kb2 H2) (exist _ kb1 H1).

Theorem zic_lor_split_raw_cong_best_kb (a2 a1 : rawzic) (x2 x1 : Z) :
  x2 ∈ γ[rawzic] a2 -> x1 ∈ γ[rawzic] a1 ->
  BestAbstraction (A:=cong_ad) (snd (zic_lor_split_raw a2 a1))
    (collecting_binary_forward Z.lor (γ[knownbits] (zic_kb a2)) (γ[knownbits] (zic_kb a1))).
Proof.
  move=> Hx2 Hx1.
  exact: (zic_bitop_cong_best_kb _ _ _ _ exact_lor
            (zic_kb_non_bottom _ _ Hx2) (zic_kb_non_bottom _ _ Hx1)).
Qed.

Theorem zic_land_split_raw_cong_best_kb (a2 a1 : rawzic) (x2 x1 : Z) :
  x2 ∈ γ[rawzic] a2 -> x1 ∈ γ[rawzic] a1 ->
  BestAbstraction (A:=cong_ad) (snd (zic_land_split_raw a2 a1))
    (collecting_binary_forward Z.land (γ[knownbits] (zic_kb a2)) (γ[knownbits] (zic_kb a1))).
Proof.
  move=> Hx2 Hx1.
  exact: (zic_bitop_cong_best_kb _ _ _ _ exact_land
            (zic_kb_non_bottom _ _ Hx2) (zic_kb_non_bottom _ _ Hx1)).
Qed.

Theorem zic_lxor_split_raw_cong_best_kb (a2 a1 : rawzic) (x2 x1 : Z) :
  x2 ∈ γ[rawzic] a2 -> x1 ∈ γ[rawzic] a1 ->
  BestAbstraction (A:=cong_ad) (snd (zic_lxor_split_raw a2 a1))
    (collecting_binary_forward Z.lxor (γ[knownbits] (zic_kb a2)) (γ[knownbits] (zic_kb a1))).
Proof.
  move=> Hx2 Hx1.
  exact: (zic_bitop_cong_best_kb _ _ _ _ exact_lxor
            (zic_kb_non_bottom _ _ Hx2) (zic_kb_non_bottom _ _ Hx1)).
Qed.

End Ops.

(** * Bestness for the operands, among power-of-two classes. *)

(** On the fragment the operand view is [α_kb]: [kb_from_cong] loses nothing
    there ([cong_kb_gamma_pow2]), and the meet with [kb_of_itv] is best for
    bounds on the class ([kb_reduce_from_itv_best]). *)
Lemma zic_kb_is_alpha_pow2 (l h : Z) (c : zcongruence) :
  pow2_fragment c -> non_bottom (WithTop.NotTop l, WithTop.NotTop h) ->
  l ∈ γ[cong_ad] c -> h ∈ γ[cong_ad] c ->
  IsAlpha (A:=knownbits) (zic_kb ((WithTop.NotTop l, WithTop.NotTop h), c))
    (γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), c)).
Proof.
  case: c => [[r m] Hm] Hf Hnb Hl Hh.
  have [Hck Hkc] := cong_kb_gamma_pow2 r m Hm Hf.
  have Hb := kb_reduce_from_itv_best (kb_from_cong (mk_cong r m Hm))
               (WithTop.NotTop l) (WithTop.NotTop h)
               (fun v E => ltac:(case: E => <-; exact: Hck Hl))
               (fun v E => ltac:(case: E => <-; exact: Hck Hh))
               (fun E => ltac:(discriminate E)) (fun E => ltac:(discriminate E)) Hnb.
  apply/is_alpha_iff_best_abstraction.
  apply: (best_abstraction_equiv _ _ _ Hb).
  apply/propset_equiv_iff => z. split.
  - move=> [Hk Hi]. split; [exact: Hi | exact: Hkc].
  - move=> [Hi Hc]. split; [exact: Hck | exact: Hi].
Qed.

#[local] Lemma zic_low_member (l h : Z) (c : zcongruence) :
  non_bottom (WithTop.NotTop l, WithTop.NotTop h) -> l ∈ γ[cong_ad] c ->
  l ∈ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), c).
Proof.
  move=> Hnb Hl. split=> //. move: Hnb => /= Hnb. unfold_set; simpl; lia.
Qed.

(** Any power-of-two class holding the image holds [zic_bitop_cong]'s. The
    operands' known bits are [α_kb] of their γ ([zic_kb_is_alpha_pow2]), so
    the α-complete operation lands below [kb_from_cong c'], whose γ is
    [c']'s; [cong_of_kb] is best for its own γ, hence below [c']. *)
Theorem zic_bitop_cong_best_pow2 (opZ : Z -> Z -> Z)
    (kb_op : must0_must1 -> must0_must1 -> must0_must1)
    (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) (c' : zcongruence) :
  (forall kb2 kb1 S2 S1, kb_non_bottom kb2 -> kb_non_bottom kb1 ->
     IsAlpha (A:=knownbits) kb2 S2 -> IsAlpha (A:=knownbits) kb1 S1 ->
     IsAlpha (A:=knownbits) (kb_op kb2 kb1) (collecting_binary_forward opZ S2 S1)) ->
  pow2_fragment c2 -> non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  l2 ∈ γ[cong_ad] c2 -> h2 ∈ γ[cong_ad] c2 ->
  pow2_fragment c1 -> non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  l1 ∈ γ[cong_ad] c1 -> h1 ∈ γ[cong_ad] c1 ->
  pow2_fragment c' ->
  collecting_binary_forward opZ
    (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
    (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1)) ⊆ γ[cong_ad] c' ->
  zic_bitop_cong kb_op ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                       ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ⊑[cong_ad] c'.
Proof.
  move=> Hac Hf2 Hnb2 Hl2 Hh2 Hf1 Hnb1 Hl1 Hh1 Hf' Hsub.
  have Hm2 := zic_low_member l2 h2 c2 Hnb2 Hl2.
  have Hm1 := zic_low_member l1 h1 c1 Hnb1 Hl1.
  have Ha := Hac _ _ _ _ (zic_kb_non_bottom _ _ Hm2) (zic_kb_non_bottom _ _ Hm1)
               (zic_kb_is_alpha_pow2 l2 h2 c2 Hf2 Hnb2 Hl2 Hh2)
               (zic_kb_is_alpha_pow2 l1 h1 c1 Hf1 Hnb1 Hl1 Hh1).
  have Hext := gamma_alpha_extensive _ _ _ Ha.
  have Hnb0 : kb_non_bottom (kb_op (zic_kb ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
                                   (zic_kb ((WithTop.NotTop l1, WithTop.NotTop h1), c1))).
  { apply/kb_non_bottom_non_empty. exists (opZ l2 l1). apply: Hext. by exists l2, l1. }
  move: Hsub. case: c' Hf' => [[r' m'] Hm'] Hf' Hsub.
  have [Hck Hkc] := cong_kb_gamma_pow2 r' m' Hm' Hf'.
  have Hle := proj1 (Ha (kb_from_cong (mk_cong r' m' Hm'))) (fun z Hz => Hck z (Hsub z Hz)).
  apply: (best_abstraction_is_optimal (BestAbstraction := cong_of_kb_best _ Hnb0)).
  move=> z Hz. apply: Hkc. exact: (sound_order (A:=knownbits) _ _ Hle z Hz).
Qed.

(** The class need not be a power of two, even on the fragment: [{3,4} | 2] is
    [{3, 6}], in [0 mod 3], while bit [0] of [3..4] is free and the result's
    class is [ℤ]. *)
Remark zic_lor_cong_not_best (H3 : 0 <= 3) :
  let a2 := ((WithTop.NotTop 3, WithTop.NotTop 4), top_cong) in
  let a1 := ((WithTop.NotTop 2, WithTop.NotTop 2), ZCongruence.singleton 2) in
  collecting_binary_forward Z.lor (γ[rawzic] a2) (γ[rawzic] a1) ⊆ γ[cong_ad] (mk_cong 0 3 H3)
  /\ ~ (snd (zic_lor_split_raw a2 a1) ⊑[cong_ad] mk_cong 0 3 H3).
Proof.
  move=> a2 a1. split.
  - move=> z [x2 [x1 [[Hi2 _] [[_ Hc1] <-]]]].
    have -> : x1 = 2 by apply/gamma_singleton.
    have Hx : x2 = 3 \/ x2 = 4.
    { move: Hi2. unfold_set; simpl. lia. }
    apply/cong_gammaE.
    case: Hx => ->.
    + by exists 1.
    + by exists 2.
  - have Ep : proj1_sig (snd (zic_lor_split_raw a2 a1)) = (0, 1) by vm_compute.
    move: Ep. case: (snd (zic_lor_split_raw a2 a1)) => [[r m] Hm] /= [_ Em] [[k Hk] _].
    lia.
Qed.
