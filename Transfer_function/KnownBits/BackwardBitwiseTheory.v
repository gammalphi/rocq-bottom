(* BackwardBitwiseTheory.v - Backward [Z.land], [Z.lor], [Z.lxor] on the
   KnownBits single-value abstraction ([kb_backward_land_left],
   [kb_backward_lor_left], [kb_backward_lxor_left]).

   STATUS: exact on both operands ([kb_backward_{land,lor,lxor}_left_exact],
     [kb_backward_{land,lor,lxor}_right_exact]). *)

From Stdlib Require Import ssreflect ssrbool.
Require Import Stdlib.ZArith.ZArith.
Require Import base autoreflect Abstraction AbstractLattice AbstractionCombination
  Primitives Quadrivalent KnownBits KnownBitsTheory.
Require Import NatBits.
Require Import Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.Quadrivalent.OpsTheory
  Transfer_function.KnownBits.KnownBitsOps
  Transfer_function.KnownBits.BitwiseTheory.
Open Scope Z_scope.

(** The backward counterpart of [collecting_bitwise_bits]: the left operands
    of a bitwise operation on known-bits sets are chosen bit by bit. The right
    operand's bits are chosen in [γ kb1] by a decidable constraint on [kb0]'s
    masks and the left operand ([kb_choice]). *)
Lemma collecting_bitwise_backward_left_bits zop bop `{!Bitwise zop bop}
  (kb2 kb1 kb0 : must0_must1) :
  collecting_binary_backward_left zop
    (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0) ⊆⊇
  bits (fun i => collecting_binary_backward_left bop
                   (γ[qv] (kb_testbit kb2 i)) (γ[qv] (kb_testbit kb1 i))
                   (γ[qv] (kb_testbit kb0 i))).
Proof.
  split => x.
  - unfold_set => -[y [c0 [Hx [Hy [Hc E]]]]] i. subst c0.
    exists (y.[i]), (zop x y).[i]. rewrite testbit_bitwise.
    by repeat split; [apply: Hx | apply: Hy | move: (Hc i); rewrite testbit_bitwise].
  - move=> Hx.
    have [i|y [Hy Hy0]] := kb_choice kb1 (cons kb0.(must0) (cons kb0.(must1) (cons x nil)))
      (fun l b => qv_gammab (qv_of_bits (List.nth 0 l false) (List.nth 1 l false))
                            (bop (List.nth 2 l false) b)).
    { have [b1 [b0 [_ [Hb1 [Hb0 E]]]]] := Hx i. subst b0.
      exists b1. split=> //. exact/qv_gammaP. }
    exists y, (zop x y). split; [|split; [|split]] => //.
    + move=> i. by have [b1 [b0 [? _]]] := Hx i.
    + move=> i. rewrite testbit_bitwise. exact: (elimT (qv_gammaP _ _) (Hy0 i)).
Qed.

(** *** [Z.land] *)

Lemma kb_testbit_backward_land_left kb2 kb1 kb0 i :
  kb_testbit kb2 i <> QBottom -> kb_testbit kb1 i <> QBottom ->
  kb_testbit kb0 i <> QBottom ->
  kb_testbit (kb_backward_land_left kb2 kb1 kb0) i =
  backward_abs_andb_left (kb_testbit kb2 i) (kb_testbit kb1 i) (kb_testbit kb0 i).
Proof.
  rewrite /kb_testbit /kb_backward_land_left /= !testbit_ldiff !testbit_lor !testbit_ldiff.
  by case_kb2_testbit kb2 kb1 i; case_kb_testbit kb0 i.
Qed.

Theorem kb_backward_land_left_exact (kb2 kb1 kb0 : must0_must1) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 -> kb_non_bottom kb0 ->
  ExactlyRepresents (A:=knownbits) (kb_backward_land_left kb2 kb1 kb0)
    (collecting_binary_backward_left Z.land
       (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)).
Proof.
  move=> H2 H1 H0.
  rewrite /ExactlyRepresents collecting_bitwise_backward_left_bits kb_gamma_bits.
  apply: bits_proper => i.
  rewrite (kb_testbit_backward_land_left _ _ _ _ (H2 i) (H1 i) (H0 i)).
  exact: backward_abs_andb_left_exact.
Qed.

(** [Z.land] commutes, so the right operand is the left one, swapped. *)
Theorem kb_backward_land_right_exact (kb2 kb1 kb0 : must0_must1) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 -> kb_non_bottom kb0 ->
  ExactlyRepresents (A:=knownbits) (kb_backward_land_left kb1 kb2 kb0)
    (collecting_binary_backward_right Z.land
       (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)).
Proof.
  move=> H2 H1 H0.
  rewrite /ExactlyRepresents -(collecting_binary_backward_left_comm Z.land Z.land_comm).
  exact: kb_backward_land_left_exact.
Qed.

(** *** [Z.lor] *)

Lemma kb_testbit_backward_lor_left kb2 kb1 kb0 i :
  kb_testbit kb2 i <> QBottom -> kb_testbit kb1 i <> QBottom ->
  kb_testbit kb0 i <> QBottom ->
  kb_testbit (kb_backward_lor_left kb2 kb1 kb0) i =
  backward_abs_orb_left (kb_testbit kb2 i) (kb_testbit kb1 i) (kb_testbit kb0 i).
Proof.
  rewrite /kb_testbit /kb_backward_lor_left /= testbit_land !testbit_lor !testbit_ldiff.
  by case_kb2_testbit kb2 kb1 i; case_kb_testbit kb0 i.
Qed.

Theorem kb_backward_lor_left_exact (kb2 kb1 kb0 : must0_must1) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 -> kb_non_bottom kb0 ->
  ExactlyRepresents (A:=knownbits) (kb_backward_lor_left kb2 kb1 kb0)
    (collecting_binary_backward_left Z.lor
       (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)).
Proof.
  move=> H2 H1 H0.
  rewrite /ExactlyRepresents collecting_bitwise_backward_left_bits kb_gamma_bits.
  apply: bits_proper => i.
  rewrite (kb_testbit_backward_lor_left _ _ _ _ (H2 i) (H1 i) (H0 i)).
  exact: backward_abs_orb_left_exact.
Qed.

Theorem kb_backward_lor_right_exact (kb2 kb1 kb0 : must0_must1) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 -> kb_non_bottom kb0 ->
  ExactlyRepresents (A:=knownbits) (kb_backward_lor_left kb1 kb2 kb0)
    (collecting_binary_backward_right Z.lor
       (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)).
Proof.
  move=> H2 H1 H0.
  rewrite /ExactlyRepresents -(collecting_binary_backward_left_comm Z.lor Z.lor_comm).
  exact: kb_backward_lor_left_exact.
Qed.

(** *** [Z.lxor] *)

Lemma kb_testbit_backward_lxor_left kb2 kb1 kb0 i :
  kb_testbit kb2 i <> QBottom -> kb_testbit kb1 i <> QBottom ->
  kb_testbit kb0 i <> QBottom ->
  kb_testbit (kb_backward_lxor_left kb2 kb1 kb0) i =
  backward_abs_xorb_left (kb_testbit kb2 i) (kb_testbit kb1 i) (kb_testbit kb0 i).
Proof.
  rewrite /kb_testbit /kb_backward_lxor_left /= testbit_land !testbit_lor
    testbit_ldiff !testbit_lor !testbit_lxor.
  by case_kb2_testbit kb2 kb1 i; case_kb_testbit kb0 i.
Qed.

Theorem kb_backward_lxor_left_exact (kb2 kb1 kb0 : must0_must1) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 -> kb_non_bottom kb0 ->
  ExactlyRepresents (A:=knownbits) (kb_backward_lxor_left kb2 kb1 kb0)
    (collecting_binary_backward_left Z.lxor
       (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)).
Proof.
  move=> H2 H1 H0.
  rewrite /ExactlyRepresents collecting_bitwise_backward_left_bits kb_gamma_bits.
  apply: bits_proper => i.
  rewrite (kb_testbit_backward_lxor_left _ _ _ _ (H2 i) (H1 i) (H0 i)).
  exact: backward_abs_xorb_left_exact.
Qed.

Theorem kb_backward_lxor_right_exact (kb2 kb1 kb0 : must0_must1) :
  kb_non_bottom kb2 -> kb_non_bottom kb1 -> kb_non_bottom kb0 ->
  ExactlyRepresents (A:=knownbits) (kb_backward_lxor_left kb1 kb2 kb0)
    (collecting_binary_backward_right Z.lxor
       (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)).
Proof.
  move=> H2 H1 H0.
  rewrite /ExactlyRepresents -(collecting_binary_backward_left_comm Z.lxor Z.lxor_comm).
  exact: kb_backward_lxor_left_exact.
Qed.
