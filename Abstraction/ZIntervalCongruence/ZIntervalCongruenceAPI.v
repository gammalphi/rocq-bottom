(* ZIntervalCongruenceAPI.v - Combines computation [ZIntervalCongruence.v] and
   proofs [ZIntervalCongruenceTheory.v] to an API conforming to
   [NONEMPTY_ABSTRACT_LATTICE] (checked in APICheck.v).

   Both carriers already exist in the theory, and neither is a lifting: [nbzic]
   is the maximally-reduced subset and [zic] the same plus the single
   [is_bottom] sentinel, so [meet] lands in [zic] as it stands
   ([meet_zic]) and the emptiness test is [is_bottomb], one comparison.

   Unlike the two component domains, [to_non_empty]'s [None] is *exactly*
   γ-emptiness rather than merely implying it: [zic_gamma_emptyP] is a
   reflection, which is what the maximal-reduction invariant buys. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import ssreflect ssrbool ssrfun.
Require Import Abstraction AbstractLattice AbstractionCombination
  ZInterval ZCongruence ZIntervalCongruence ZIntervalCongruenceTheory.

Open Scope Z_scope.

Definition concr : Type := Z.
Definition non_empty : Type := nbzic.
Definition possibly_empty : Type := zic.

Definition gamma_ne (x : non_empty) : propset concr := γ[nbzic] x.
Definition gamma_pe (x : possibly_empty) : propset concr := γ[zic] x.

Definition singleton (k : concr) : non_empty := singleton_nb k.

Definition is_included (a b : non_empty) : bool :=
  ZIntervalCongruence.is_included (nb_car a) (nb_car b).

Definition is_non_empty (x : possibly_empty) : bool := ~~ is_bottomb (zic_car x).

(* [zic_project] wants the negated bottom test as a proof, so the branch has to
   keep the equation that produced it; [sumbool_of_bool] is the plain-match way
   to have it, and unlike a dependent [match] on the boolean it needs no
   generalization to case-split on below. *)
Definition to_non_empty (x : possibly_empty) : option non_empty :=
  match Sumbool.sumbool_of_bool (is_bottomb (zic_car x)) with
  | left _ => None
  | right H => Some (zic_project x (negbT H))
  end.

(* Everything the laws need about [to_non_empty], proved once: the two carriers
   agree on [Some], and [None] is the bottom test. *)
Lemma to_non_emptyP x :
  if to_non_empty x is Some y then nb_car y = zic_car x
  else is_bottomb (zic_car x).
Proof.
  rewrite /to_non_empty.
  case: (Sumbool.sumbool_of_bool (is_bottomb (zic_car x))) => H.
  - by rewrite H.
  - exact: zic_project_car.
Qed.

Lemma to_non_empty_none : forall x, to_non_empty x = None -> gamma_pe x ⊆⊇ ∅.
Proof.
  move=> x; move: (to_non_emptyP x).
  by case: (to_non_empty x) => // Hb _; apply/zic_gamma_emptyP.
Qed.

Lemma to_non_empty_some : forall x y, to_non_empty x = Some y -> gamma_ne y ⊆⊇ gamma_pe x.
Proof.
  move=> x y; move: (to_non_emptyP x).
  case: (to_non_empty x) => // z Hz [<-].
  rewrite /gamma_ne /gamma_pe nb_gamma_car zic_gamma_car Hz. reflexivity.
Qed.

Lemma singleton_sound : forall k, (k ∈ gamma_ne (singleton k)).
Proof. move=> k. exact: (proj2 (singleton_nb_gamma k) k erefl). Qed.

Definition equiv (a b : non_empty) : bool :=
  ZIntervalCongruence.equiv (nb_car a) (nb_car b).
Definition join (a b : non_empty) : non_empty := a ⊔[nbzic] b.
Definition meet (a b : non_empty) : possibly_empty := meet_zic a b.
