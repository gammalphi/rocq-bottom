(* APICheck.v - Compile-time conformance check: asserts by module subtyping
   that the reduced product's presentation [ZIntervalCongruenceAPI] is a
   [NONEMPTY_ABSTRACT_LATTICE]. The build fails otherwise.

   Not extracted, and Required by nothing: a pure assertion. *)

Require Import Abstraction AbstractLattice.
Require Import ZIntervalCongruence ZIntervalCongruenceTheory ZIntervalCongruenceAPI.

Module Check <: NONEMPTY_ABSTRACT_DOMAIN := ZIntervalCongruenceAPI.
Module SemilatticeCheck <: NONEMPTY_ABSTRACT_JOIN_SEMILATTICE := ZIntervalCongruenceAPI.
Module LatticeCheck <: NONEMPTY_ABSTRACT_LATTICE := ZIntervalCongruenceAPI.
