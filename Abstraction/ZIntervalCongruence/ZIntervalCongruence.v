(* ZIntervalCongruence.v - Computational core of the reduced product of
   integer intervals and integer congruences: the raw carrier, the bottom
   test, the snap helpers and the reduction. This is the executable core,
   destined to be extracted 1:1 to OCaml. Its proofs are in
   [ZIntervalCongruenceTheory.v].

   The carrier is written here as the plain pair [interval * zcongruence]
   rather than through the [Conjunction] and [CollapsedBottom] domain
   bundles, which would drag their proof fields into this file. The two
   forms are definitionally equal, so [ZIntervalCongruenceTheory.v] needs
   no bridging lemmas. *)

From Stdlib Require Import ZArith Bool.
Require Import AbstractionCombination ZInterval ZCongruence.

Open Scope Z_scope.

(** Carrier: an interval paired with a congruence, both constraining the
    same concrete value. *)
Definition zintervalcongruence := (interval * zcongruence)%type.

(** Short name, for qualified use from other modules. *)
Definition t := zintervalcongruence.

(** Canonical bottom. The interval component is γ-empty
    ([1 > 0]); the congruence component is [(0, 0)]. The conjunction
    is γ-empty regardless, so (via [CollapsedBottom]) it is [⊑] every
    element. *)
Definition bottom : zintervalcongruence :=
  (ZInterval.bottom, ZCongruence.singleton 0).

Definition is_bottomb (p : zintervalcongruence) : bool :=
  let '(i, _) := p in negb (non_bottomb i).

(** [singleton k] is the product element concretizing to exactly [{k}],
    built from the component singletons. Already reduced. *)
Definition singleton (k : Z) : zintervalcongruence :=
  (ZInterval.singleton k, ZCongruence.singleton k).

(** ** Snap helpers.

    For [m' > 0], the smallest [k ≥ lz] with [k ≡ r (mod m')] is
    [lz + (r - lz) mod m']; the largest [k ≤ hz] with [k ≡ r (mod m')]
    is [hz - (hz - r) mod m']. *)

Definition snap_low_z (lz r m' : Z) : Z := lz + (r - lz) mod m'.
Definition snap_high_z (hz r m' : Z) : Z := hz - (hz - r) mod m'.

(** ** WithTop-lifted snap. *)

Definition snap_low (l : WithTop.with_top Z) (r m' : Z) : WithTop.with_top Z :=
  match l with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop lz => WithTop.NotTop (snap_low_z lz r m')
  end.

Definition snap_high (h : WithTop.with_top Z) (r m' : Z) : WithTop.with_top Z :=
  match h with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop hz => WithTop.NotTop (snap_high_z hz r m')
  end.

(** ** Reduction.

    Given an interval [(l, h)] and a congruence [(r, m)]:
    - if [m = 0], the cong is the singleton [{r}]; produce the
      singleton interval (or bottom if [r ∉ [l, h]]);
    - otherwise, snap each finite endpoint to the nearest element of
      [r + |m|Z], then return the singleton (if it collapsed to one
      point) or the snapped pair.

    [reduce_ne] is the form for a γ-non-empty argument and [reduce] the
    general one. They differ only in the [m = 0] branch; the [m ≠ 0]
    rule is [reduce_snap], shared verbatim. *)

(** Build a result from snapped bounds. If both are [NotTop] and equal,
    lift the singleton into the congruence. No emptiness test: when the
    snapped bounds cross, the pair [((l, h), _)] with [l > h] is already
    [is_bottom], which is a predicate on the interval alone. *)
Definition build_snapped (l h : WithTop.with_top Z) (r m' : Z) : zintervalcongruence :=
  match l, h with
  | WithTop.NotTop lz, WithTop.NotTop hz =>
      if Z.eqb lz hz
        then singleton lz
        else ((l, h), (r, m'))
  | _, _ => ((l, h), (r, m'))
  end.

(** The [m ≠ 0] rule, shared by [reduce_ne] and [reduce]. [m'] is the
    modulus already made positive by the caller. *)
Definition reduce_snap (l h : WithTop.with_top Z) (r m' : Z) : zintervalcongruence :=
  build_snapped (snap_low l r m') (snap_high h r m') r m'.

(** Reduction of a γ-non-empty argument. Neither of [reduce]'s emptiness
    tests is performed: both are provably dead here, and the total forward
    operations are sound on non-empty operands, so their callers already
    hold the proof.

    [is_singleton c = Some r] means [c = (r, 0)], so the congruence half of
    the result is [c] itself; only the interval is rebuilt. *)
Definition reduce_ne (p : zintervalcongruence) : zintervalcongruence :=
  let (i, c) := p in
  let (l,h) := i in
  match ZCongruence.is_singleton c with
  | Some r => (ZInterval.singleton r, c)
  | None => let (r, m) := c in
      (* Note: [Z.abs] could be removed if congruence guaranteed m >= 0. *)
      reduce_snap l h r (Z.abs m)
  end.

(** Reduction of an arbitrary element. Only the [m = 0] branch differs from
    [reduce_ne]: there the congruence pins the value to [r], so emptiness is
    a membership test that the result cannot record. *)
Definition reduce (p : zintervalcongruence) : zintervalcongruence :=
  let (i, c) := p in
  let (l,h) := i in
  match ZCongruence.is_singleton c with
  | Some r =>
      if itv_gammab (l, h) r then (ZInterval.singleton r, c) else bottom
  | None => let (r, m) := c in
      (* Note: [Z.abs] could be removed if congruence guaranteed m >= 0. *)
      reduce_snap l h r (Z.abs m)
  end.
