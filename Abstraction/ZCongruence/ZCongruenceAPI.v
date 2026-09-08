(* ZCongruenceAPI.v - Combines computation [ZCongruence.v] and proofs
   [ZCongruenceTheory.v] to an API conforming to
   [NONEMPTY_ABSTRACT_LATTICE] (checked in APICheck.v).

   A congruence class is never empty ([gamma_non_empty]: r ∈ γ(r,m)), so the
   carrier itself has no bottom; [possibly_empty] is the [WithBottom] lifting,
   which is what [meet] needs and nothing else does. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import ssreflect ssrbool ssrfun.
Require Import Abstraction AbstractLattice AbstractionCombination
  ZCongruence ZCongruenceTheory.

Open Scope Z_scope.

Definition concr : Type := Z.
Definition non_empty : Type := zcongruence.
Definition possibly_empty : Type := WithBottom.with_bottom zcongruence.

Definition gamma_ne (x : non_empty) : propset concr := γ[cong_ad] x.
Definition gamma_pe (x : possibly_empty) : propset concr :=
  γ[WithBottom.ad cong_ad] x.

Definition singleton (k : concr) : non_empty := ZCongruence.singleton k.

Definition is_included (a b : non_empty) : bool := ZCongruence.is_included a b.

(** The emptiness test is the wrapper's own tag: every element of the carrier
    proper is non-empty, so [Bot] is the only empty value. *)
Definition is_non_empty (x : possibly_empty) : bool :=
  if x is WithBottom.NotBot _ then true else false.
Definition to_non_empty (x : possibly_empty) : option non_empty :=
  if x is WithBottom.NotBot c then Some c else None.

Lemma to_non_empty_none : forall x, to_non_empty x = None -> gamma_pe x ⊆⊇ ∅.
Proof. by case=> [|c] // _; reflexivity. Qed.

Lemma to_non_empty_some : forall x y, to_non_empty x = Some y -> gamma_ne y ⊆⊇ gamma_pe x.
Proof. by case=> // c y [<-]; apply/propset_equiv_iff. Qed.

Lemma singleton_sound : forall k, (k ∈ gamma_ne (singleton k)).
Proof. move=> k. by apply/gamma_singleton. Qed.

Definition equiv (a b : non_empty) : bool := ZCongruence.equiv a b.
Definition join (a b : non_empty) : non_empty := cong_join a b.

(** Two classes can fail to meet ([1 mod 2] and [0 mod 2]), which is the whole
    reason [possibly_empty] is the lifting; [cong_meet_gammaE] is the exactness
    proof. *)
Definition meet (a b : non_empty) : possibly_empty := cong_meet a b.
