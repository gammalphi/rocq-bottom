(* ZIntervalCongruenceAPI.v - Combines computation [ZIntervalCongruence.v] and
   proofs [ZIntervalCongruenceTheory.v] to an API conforming to
   [NONEMPTY_ABSTRACT_LATTICE] (checked in APICheck.v).

   Both carriers already exist in the theory, and neither is a lifting: [nbzic]
   is the maximally-reduced subset and [zic] the same plus the single
   [is_bottom] sentinel, so [meet] lands in [zic] as it stands
   ([meet_zic_pred]) and the emptiness test is [is_bottomb], one comparison.

   Unlike the two component domains, [to_non_empty]'s [None] is *exactly*
   γ-emptiness rather than merely implying it: [zic_gamma_emptyP] is a
   reflection, which is what the maximal-reduction invariant buys. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import ssreflect ssrbool ssrfun.
Require Import Abstraction AbstractLattice AbstractionCombination
  ZInterval ZCongruence ZIntervalCongruence ZIntervalCongruenceTheory.

Open Scope Z_scope.

Definition concr : Type := Z.

(** The two carriers, written as [sig]s over the *concrete*
    [ZIntervalCongruence.t] rather than as [nbzic] / [zic], to which they are
    definitionally equal. The difference is invisible to Rocq and decisive for
    extraction: otherwise we would have [Obj.t] and [Obj.magic] everywhere. *)
Definition non_empty : Type :=
  { a : ZIntervalCongruence.t | MaximallyReducedSubset.pred rawzic a }.
Definition possibly_empty : Type :=
  { a : { a : ZIntervalCongruence.t
        | CanonicalBottom.pred rawzic is_bottomb a }
  | MaximallyReducedSubset.pred canonbot_rawzic a }.

Definition gamma_ne (x : non_empty) : propset concr := γ[nbzic] x.
Definition gamma_pe (x : possibly_empty) : propset concr := γ[zic] x.

Definition singleton (k : concr) : non_empty :=
  exist _ (ZIntervalCongruence.singleton k)
          (singleton_nonempty_maximally_reduced k).

Definition is_included (a b : non_empty) : bool :=
  ZIntervalCongruence.is_included (`a) (`b).

Definition is_non_empty (x : possibly_empty) : bool := ~~ is_bottomb (` (`x)).

(* The [Some] branch needs the negated bottom test as a proof, so it has to
   keep the equation that produced it; [sumbool_of_bool] is the plain-match way
   to have it, and unlike a dependent [match] on the boolean it needs no
   generalization to case-split on below.

   Written as a term rather than by tactics: an ssreflect [have] leaves an
   [ssr_have_upoly] in the body, and that constant blocks the beta-reduction
   [to_non_emptyP] is otherwise proved by conversion. *)
Definition to_non_empty (x : possibly_empty) : option non_empty :=
  match Sumbool.sumbool_of_bool (is_bottomb (` (`x))) with
  | left _ => None
  | right H =>
      Some (exist _ (` (`x))
              (canonbot_rawzic_maximally_reduced_nonempty
                 (`x) (zic_project_nonempty x (negbT H)) (proj2_sig x)))
  end.

(* Everything the laws need about [to_non_empty], proved once: the two carriers
   agree on [Some], and [None] is the bottom test. *)
Lemma to_non_emptyP x :
  if to_non_empty x is Some y then nb_car y = zic_car x
  else is_bottomb (zic_car x).
Proof.
  rewrite /to_non_empty.
  by case: (Sumbool.sumbool_of_bool (is_bottomb (` (`x)))) => H; rewrite ?H.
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
  ZIntervalCongruence.equiv (`a) (`b).

Definition join (a b : non_empty) : non_empty :=
  exist _ (ZIntervalCongruence.join (`a) (`b))
          (join_maximally_reduced _ _ (proj2_sig a) (proj2_sig b)).

(** The interval component, non-bottom by maximal reduction
    ([nb_itv_non_bottom]); the proof erases. *)
Definition to_nb_interval (x : non_empty) : nb_interval :=
  exist _ (fst (`x)) (nb_itv_non_bottom x).

Definition meet (a b : non_empty) : possibly_empty :=
  let m := ZIntervalCongruence.meet (`a) (`b) in
  let H := meet_zic_pred (`a) (`b) in
  exist _ (exist _ m (zic_pred_cbot m H)) (zic_pred_maximally_reduced m H).

(** The meet is γ-exact. [NONEMPTY_ABSTRACT_LATTICE] states no law for it, so
    this is stated here rather than being owed. *)
Lemma meet_gamma_exact (a b : non_empty) :
  gamma_pe (meet a b) ⊆⊇ gamma_ne a ∩ gamma_ne b.
Proof. rewrite /gamma_pe /gamma_ne zic_gamma_car !nb_gamma_car. exact: meet_gamma. Qed.
