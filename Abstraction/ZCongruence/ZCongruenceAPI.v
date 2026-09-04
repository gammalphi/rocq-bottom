(* ZCongruenceAPI.v - Combines computation [ZCongruence.v] and proofs
   [ZCongruenceTheory.v] to an API conforming to
   [NONEMPTY_ABSTRACT_JOIN_SEMILATTICE] (checked in APICheck.v).

   A congruence class is never empty ([gamma_non_empty]: r ∈ γ(r,m)), so the
   two carriers of the non-empty interface coincide and the emptiness test is
   constantly [true] — the domain has no bottom to represent. This is why the
   interface stops at the join semilattice. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import ssreflect ssrbool ssrfun.
Require Import Abstraction AbstractLattice AbstractionCombination
  ZCongruence ZCongruenceTheory.

Open Scope Z_scope.

Definition concr : Type := Z.
Definition non_empty : Type := zcongruence.
Definition possibly_empty : Type := zcongruence.

Definition gamma_ne (x : non_empty) : propset concr := γ[cong_ad] x.
Definition gamma_pe (x : possibly_empty) : propset concr := γ[cong_ad] x.

Definition singleton (k : concr) : non_empty := ZCongruence.singleton k.

Definition is_included (a b : non_empty) : bool := ZCongruence.is_included a b.

(** The emptiness test of a domain whose elements are all non-empty. *)
Definition is_non_empty (x : possibly_empty) : bool := true.
Definition to_non_empty (x : possibly_empty) : option non_empty := Some x.

Lemma to_non_empty_none : forall x, to_non_empty x = None -> gamma_pe x ⊆⊇ ∅.
Proof. by []. Qed.

Lemma to_non_empty_some : forall x y, to_non_empty x = Some y -> gamma_ne y ⊆⊇ gamma_pe x.
Proof. move=> x y [<-]. by apply/propset_equiv_iff. Qed.

Lemma singleton_sound : forall k, (k ∈ gamma_ne (singleton k)).
Proof. move=> k. by apply/gamma_singleton. Qed.

Definition equiv (a b : non_empty) : bool := ZCongruence.equiv a b.
Definition join (a b : non_empty) : non_empty := cong_join a b.
