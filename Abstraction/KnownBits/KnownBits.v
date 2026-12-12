(* KnownBits.v - Computational core of the known-bits abstraction: the
   [must0_must1] carrier, its non-bottom subset type, the [ZInBits.testbit] /
   [setbit_to] toolkit and the computational lattice operations. This is the
   executable core, destined to be extracted 1:1 to OCaml. Its proofs are in
   [KnownBitsTheory.v]. *)

From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import Quadrivalent.
Require ZTheory.
Require Import Stdlib.ZArith.ZArith.
Open Scope Z_scope.

#[projections(primitive)]
Record must0_must1 := {
  must0 : Z;
  must1 : Z
}.

(* Not [Local]: [Transfer_function/KnownBits/AddSubTheory.v] builds its
   bit-realization witnesses with it. *)
Definition setbit_to (v : Z) (i : InBits.t) (b : bool) : Z :=
  if b then Z.setbit v (InBits.to_Z i)
  else Z.clearbit v (InBits.to_Z i).

(** One bit of each mask, read as a quadrivalent: [must0] says the bit may be
    1, [must1] that it may not be 0. *)
Definition qv_of_bits (m0 m1 : bool) : quadrivalent := to_quadrivalent m0 (negb m1).

Definition kb_testbit (kb : must0_must1) (i : InBits.t) : quadrivalent :=
  qv_of_bits (ZInBits.testbit kb.(must0) i) (ZInBits.testbit kb.(must1) i).

Definition kb_top : must0_must1 := {| must0 := -1; must1 := 0 |}.
Definition kb_bottom : must0_must1 := {| must0 := 0; must1 := -1 |}.

Definition kb_eqb (kb1 kb2 : must0_must1) : bool :=
  (kb1.(must0) =? kb2.(must0)) && (kb1.(must1) =? kb2.(must1)).

(** No bit is contradictory ([must1] set, [must0] clear). *)
Definition kb_non_bottomb (kb : must0_must1) : bool :=
  Z.ldiff kb.(must1) kb.(must0) =? 0.

(** The γ-empty elements are not all equivalent: the order is bitwise, so
    [kb_bottom], with every bit contradictory, is below the others and is
    the only maximally reduced one. *)
Definition kb_maximally_reducedb (kb : must0_must1) : bool :=
  kb_non_bottomb kb || kb_eqb kb kb_bottom.

(** Every bit forced to [k]'s: the two fields coincide, so no bit is left
    unknown and none is contradictory. Used qualified, as
    [KnownBits.singleton], alongside [ZInterval.singleton]. *)
Definition singleton (k : Z) : must0_must1 := {| must0 := k; must1 := k |}.

Definition join (kb1 kb2 : must0_must1) : must0_must1 :=
  {| must0 := Z.lor kb1.(must0) kb2.(must0);
     must1 := Z.land kb1.(must1) kb2.(must1) |}.

Definition kb_meet (kb1 kb2 : must0_must1) : must0_must1 :=
  {| must0 := Z.land kb1.(must0) kb2.(must0);
     must1 := Z.lor kb1.(must1) kb2.(must1) |}.

(** Membership, one field at a time: [z]'s [1] bits are allowed by [must0],
    and [must1]'s are among [z]'s. *)
Definition must0_gammab (m0 z : Z) : bool := Z.ldiff z m0 =? 0.
Definition must1_gammab (m1 z : Z) : bool := Z.ldiff m1 z =? 0.

Definition kb_gammab (kb : must0_must1) (z : Z) : bool :=
  must0_gammab kb.(must0) z && must1_gammab kb.(must1) z.

Definition kb_non_bottom (kb : must0_must1) : Prop :=
  forall i : InBits.t, kb_testbit kb i <> QBottom.

(** When the argument is non-bottom, then we can now the unknown bits
    by a xor of both arguments.  *)
Definition unknown_bits (kb : must0_must1) : Z :=
  Z.lxor kb.(must0) kb.(must1).

(** Where both masks of [kb] have become their sign: past it, every bit of
    [kb] is the same. *)
Definition tail_start (kb : must0_must1) : InBits.t :=
  InBits.max (ZTheory.ZBitSeq.tail_start kb.(must0))
             (ZTheory.ZBitSeq.tail_start kb.(must1)).

(** The eventual bit of a non-bottom value: its sign bits. *)
Definition tail (kb : must0_must1) : quadrivalent :=
  to_quadrivalent (kb.(must0) <? 0) (0 <=? kb.(must1)).

Definition nb_must0_must1 : Type := { kb : must0_must1 | kb_non_bottom kb }.
