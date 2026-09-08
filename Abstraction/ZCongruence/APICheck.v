(* APICheck.v - Compile-time conformance check: asserts by module subtyping
   that the congruence abstraction's presentation [ZCongruenceAPI] is a
   [NONEMPTY_ABSTRACT_LATTICE]. The build fails otherwise. *)

Require Import Abstraction AbstractLattice.
Require Import ZCongruence ZCongruenceTheory ZCongruenceAPI.

Module Check <: NONEMPTY_ABSTRACT_DOMAIN := ZCongruenceAPI.
Module SemilatticeCheck <: NONEMPTY_ABSTRACT_JOIN_SEMILATTICE := ZCongruenceAPI.
Module LatticeCheck <: NONEMPTY_ABSTRACT_LATTICE := ZCongruenceAPI.
