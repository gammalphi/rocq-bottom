(* ZIntervalKnownBits.v - Computational core of the reduced product of
   integer intervals and known bits: the raw carrier, the point element and
   the componentwise join. This is the executable core, destined to be
   extracted 1:1 to OCaml. Its proofs are in [ZIntervalKnownBitsTheory.v].

   The carrier is written here as the plain pair [interval * must0_must1]
   rather than through the [Conjunction] domain bundle, which would drag its
   proof fields into this file. The two forms are definitionally equal, so
   [ZIntervalKnownBitsTheory.v] needs no bridging lemmas. *)

From Stdlib Require Import ZArith.
Require Import ZInterval KnownBits.

Open Scope Z_scope.

(** Carrier: an interval paired with a known-bits mask pair, both constraining
    the same concrete value. *)
Definition t := (interval * must0_must1)%type.

(** [singleton k] is the product element concretizing to exactly [{k}], built
    from the component singletons. Already reduced. *)
Definition singleton (k : Z) : t :=
  (ZInterval.singleton k, KnownBits.singleton k).

(** The componentwise join, spelled out rather than read off [rawzikb]'s
    [ajsl_join] field: for cleaned extraction. Its agreement with the field is
    [ZIntervalKnownBitsTheory.join_E], which is what carries
    [MaximallyReducedSubset.join_closed] onto it. *)
Definition join (a2 a1 : t) : t :=
  let (i2, kb2) := a2 in
  let (i1, kb1) := a1 in
  (ZInterval.join i2 i1, KnownBits.join kb2 kb1).
