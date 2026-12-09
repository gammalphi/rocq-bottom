(* ZIntervalCongruence.v - Computational core of the reduced product of
   integer intervals and integer congruences: the raw carrier, the bottom
   test, the bound reductions and the two directional reductions. This is
   the executable core,
   destined to be extracted 1:1 to OCaml. Its proofs are in
   [ZIntervalCongruenceTheory.v].

   The carrier is written here as the plain pair [interval * zcongruence]
   rather than through the [Conjunction] and [CollapsedBottom] domain
   bundles, which would drag their proof fields into this file. The two
   forms are definitionally equal, so [ZIntervalCongruenceTheory.v] needs
   no bridging lemmas. *)

From Stdlib Require Import ZArith Bool Lia.
Require Import AbstractionCombination ZInterval ZCongruence Split.
(* [base] for the [`x] notation on [proj1_sig]. *)
Require Import base.

Open Scope Z_scope.

(** Carrier: an interval paired with a congruence, both constraining the
    same concrete value. *)
Definition t := (interval * zcongruence)%type.

(** Canonical bottom. The interval component is γ-empty
    ([1 > 0]); the congruence component is [(0, 0)]. The conjunction
    is γ-empty regardless, so (via [CollapsedBottom]) it is [⊑] every
    element. *)
Definition bottom : t :=
  (ZInterval.bottom, ZCongruence.singleton 0).

Definition is_bottomb (p : t) : bool :=
  let '(i, _) := p in negb (non_bottomb i).

(** [singleton k] is the product element concretizing to exactly [{k}],
    built from the component singletons. Already reduced. *)
Definition singleton (k : Z) : t :=
  (ZInterval.singleton k, ZCongruence.singleton k).

(** ** Order and equivalence, componentwise.

    Sound on any pair, and complete on maximally reduced ones: there each
    component *is* that component's α of the pair's γ
    ([Conjunction.is_alpha_pair_iff]), and α is monotone, so a γ-inclusion
    descends to both components. *)
Definition is_included (a2 a1 : t) : bool :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  ZInterval.is_included i2 i1 && ZCongruence.is_included c2 c1.

Definition equiv (a2 a1 : t) : bool :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  ZInterval.equiv i2 i1 && ZCongruence.equiv c2 c1.

(** The componentwise join, spelled out rather than read off [rawzic]'s
    [ajsl_join] field: for cleaned extraction. Its agreement
    with the field is [ZIntervalCongruenceTheory.join_E].

    No reduction: it is a no-op here. The interval bounds are attained in
    the operands' γ, hence in the join's, and the joined class has two of
    its own points there whenever the operands differ. *)
Definition join (a2 a1 : t) : t :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  (ZInterval.join i2 i1, ZCongruence.cong_join c2 c1).

(** A failed singleton test is exactly a positive modulus, the carrier's [0 <= m]
    doing the rest. This is what discharges [ZPrimitives.mod_positive]'s
    obligation below, whose only guard against a zero modulus is that test. *)
Lemma modulus_pos (m : Z) : 0 <= m -> Z.eqb m 0 = false -> 0 < m.
Proof. intros Hge Hnz. apply Z.eqb_neq in Hnz. lia. Qed.

(** ** Bound reduction.

    For [m' > 0], the smallest [k ≥ lz] with [k ≡ r (mod m')] is
    [lz + (r - lz) mod m']; the largest [k ≤ hz] with [k ≡ r (mod m')]
    is [hz - (hz - r) mod m'].

    The [0 < m'] side condition is in the type, not tested at run time: it is
    what [ZPrimitives.mod_positive] wants, and the two callers below establish
    it once, from the zero-modulus test they already perform. That test is
    dispatched through [Sumbool.sumbool_of_bool] so that the branch *carries*
    its equation without a dependent [match] on the boolean: the match stays
    non-dependent, which is what keeps [case:] usable in the proofs, and the
    sumbool is inlined away at extraction. *)

Definition low_bound_reduce_z (lz r m' : Z) (Hm : 0 < m') : Z :=
  lz + ZPrimitives.mod_positive (r - lz) m' Hm.
Definition high_bound_reduce_z (hz r m' : Z) (Hm : 0 < m') : Z :=
  hz - ZPrimitives.mod_positive (hz - r) m' Hm.

(** ** WithTop-lifted bound reduction. *)

Definition low_bound_reduce (l : WithTop.with_top Z) (r m' : Z) (Hm : 0 < m')
  : WithTop.with_top Z :=
  match l with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop lz => WithTop.NotTop (low_bound_reduce_z lz r m' Hm)
  end.

Definition high_bound_reduce (h : WithTop.with_top Z) (r m' : Z) (Hm : 0 < m')
  : WithTop.with_top Z :=
  match h with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop hz => WithTop.NotTop (high_bound_reduce_z hz r m' Hm)
  end.

(** ** Reduction.

    Reduction propagates in two independent directions, and this file
    keeps them apart so that a caller pays only the one it needs:

    - [itv_reduce_from_cong] moves each finite endpoint onto the class
      [r + m'ℤ]. Two [mod]s — the expensive direction, and provably the
      identity whenever both bounds are already [bound_reduced]
      ([ZIntervalCongruenceTheory.v]).
    - [cong_reduce_from_itv] drops the modulus to [0] when the interval
      has collapsed to a point. One compare.

    The component being refined comes first and last in each signature,
    so the name reads off the type.

    [reduce_ne] is the form for a γ-non-empty argument and [reduce] the
    general one. They differ only in the singleton branch of the
    cong → itv direction, so [cong_reduce_from_itv] is shared verbatim. *)

(** The cong → itv direction, for a γ-non-empty argument. Neither of
    [reduce]'s emptiness tests is performed: both are provably dead here,
    and the total forward operations are sound on non-empty operands, so
    their callers already hold the proof.

    Not typed [nb_interval -> _ -> nb_interval]. Non-emptiness of the
    *pair* is what justifies skipping the tests, and it is strictly
    stronger than [nb_interval]. *)
Definition itv_reduce_from_cong_ne (i : interval) (c : zcongruence) : interval :=
  let (l, h) := i in
  let '(exist _ (r, m) Hmge) := c in
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ => ZInterval.singleton r
  | right Hnz =>
      (low_bound_reduce l r m (modulus_pos m Hmge Hnz),
       high_bound_reduce h r m (modulus_pos m Hmge Hnz))
  end.

(** The cong → itv direction on an arbitrary element. Only the singleton
    branch differs from [itv_reduce_from_cong_ne]: there the congruence
    pins the value to [r], so emptiness is a membership test. *)
Definition itv_reduce_from_cong (i : interval) (c : zcongruence) : interval :=
  let (l, h) := i in
  let '(exist _ (r, m) Hmge) := c in
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ =>
      if itv_gammab (l, h) r then ZInterval.singleton r else ZInterval.bottom
  | right Hnz =>
      (low_bound_reduce l r m (modulus_pos m Hmge Hnz),
       high_bound_reduce h r m (modulus_pos m Hmge Hnz))
  end.

(** The itv → cong direction. No emptiness test: when the reduced bounds
    cross, the pair [((l, h), _)] with [l > h] is already [is_bottom],
    which is a predicate on the interval alone. *)
Definition cong_reduce_from_itv (c : zcongruence) (i : interval) : zcongruence :=
  match i with
  | (WithTop.NotTop lz, WithTop.NotTop hz) =>
      if Z.eqb lz hz then ZCongruence.singleton lz else c
  | _ => c
  end.

Definition reduce_ne (p : t) : t :=
  let (i, c) := p in
  let i' := itv_reduce_from_cong_ne i c in (i', cong_reduce_from_itv c i').

Definition reduce (p : t) : t :=
  let (i, c) := p in
  let i' := itv_reduce_from_cong i c in (i', cong_reduce_from_itv c i').

(** Reduction for a caller that has *proved* the cong → itv direction is
    the identity on its argument, so only the itv → cong direction runs:
    one compare instead of two [mod]s. The obligation is discharged
    statically at the call site and erases; it is never tested. *)
Definition reduce_ne_cong_only (p : t) : t :=
  (fst p, cong_reduce_from_itv (snd p) (fst p)).

(** ** Meet.

    γ of a pair is the intersection of the components' γ's, so the meet is
    componentwise ([ZInterval.meet] and [ZCongruence.cong_meet]), followed by
    a full [reduce], to find more bottom elements and tighten the result.
    The operation is exact.

    The tests run cheapest first, in [disjointb]'s order below: disjoint ranges
    answer [bottom] before any [Z.gcd], and a fortiori before the [Z.gcdext]
    that [cong_meet]'s general path spends on a CRT solution nothing would then
    read. Sharing the order is also what makes [disjointb] this function's
    bottom test by computation ([ZIntervalCongruenceTheory.disjointb_E]). *)
Definition meet (a2 a1 : t) : t :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  let i := ZInterval.meet i2 i1 in
  if non_bottomb i
  then match ZCongruence.cong_meet c2 c1 with
       | WithBottom.Bot => bottom
       | WithBottom.NotBot c => reduce (i, c)
       end
  else bottom.

(** [meet]'s bottom test, without computing the result for efficiency.

    Mostly we avoid performing a cross-reduction between both components,
    and use cheaper tests instead, in that order:

    1. the intervals: [non_bottomb (meet i2 i1)] decides it outright whenever
       the ranges do not overlap, without a [Z.gcd];
    2. the classes, through [cong_meet], whose [WithBottom.Bot] is already the
       "no common residue" answer;
    3. only then, both bounds snapped onto the combined class.

    Step 3 reuses [itv_reduce_from_cong] rather than snapping by hand: the
    singleton class is a membership test there.

    Nothing here depends on which representative [cong_meet] returns —
    snapping a bound onto a class is invariant under moving the residue by a
    multiple of the modulus — so unlike [meet], this needs no normalization.
    [ZIntervalCongruenceTheory.disjointb_E] ties the two together. *)
Definition disjointb (a2 a1 : t) : bool :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  let i := ZInterval.meet i2 i1 in
  if non_bottomb i
  then match ZCongruence.cong_meet c2 c1 with
       | WithBottom.Bot => true
       | WithBottom.NotBot c => negb (non_bottomb (itv_reduce_from_cong i c))
       end
  else true.

(** ** Deciding maximal reduction.

    By the shape of the pair, without reducing: crossed bounds, a
    singleton interval on a singleton class, or finite bounds in a class
    of positive modulus with [l < h]. *)

Definition bound_reducedb (r m : Z) (Hm : m <> 0) (b : WithTop.with_top Z) : bool :=
  match b with
  | WithTop.Top => true
  | WithTop.NotTop z => ZPrimitives.divisible (z - r) m Hm
  end.

Definition lt_with_topb (l h : WithTop.with_top Z) : bool :=
  match l, h with
  | WithTop.NotTop lz, WithTop.NotTop hz => lz <? hz
  | _, _ => true
  end.

Definition reduced_shapeb (a : t) : bool :=
  is_bottomb a ||
  let '((l, h), exist _ (r, m) _) := a in
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ =>
      match l, h with
      | WithTop.NotTop lz, WithTop.NotTop hz => (lz =? r) && (hz =? r)
      | _, _ => false
      end
  | right Hnz =>
      let Hm := proj1 (Z.eqb_neq m 0) Hnz in
      bound_reducedb r m Hm l && bound_reducedb r m Hm h && lt_with_topb l h
  end.

(** Crossed bounds are γ-empty, and not maximally reduced in the raw order. *)
Definition rawzic_maximally_reducedb (a : t) : bool :=
  negb (is_bottomb a) && reduced_shapeb a.

(** [CollapsedBottom] adds every γ-empty element; deciding emptiness takes
    [reduce]. *)
Definition collapsbot_rawzic_maximally_reducedb (a : t) : bool :=
  is_bottomb (reduce a) || rawzic_maximally_reducedb a.

(** [CanonicalBottom] adds only the [is_bottomb] elements: exactly the
    shape. *)
Definition canonbot_rawzic_maximally_reducedb (a : t) : bool :=
  reduced_shapeb a.

(** * The sign split on the class.

    [zic_split l h r m] cuts the members of [[l, h]] in the class [r + mℤ] at
    zero: the negative piece runs from [l] to the greatest member [≤ -1], the
    non-negative one from the least member [≥ 0] to [h], and a side with no
    member is absent. The inner bounds are members, which is what a scan
    over the pieces relies on ([zic_split_bounds]); the outer ones are the
    operand's, members when it is reduced.

    This is [Split.split_at] at the [(-1, 0)] cut, and the snaps are the
    bound reduction above, taken at the cut point instead of at the
    operand's bound. *)

(** The greatest member at or below [-1], kept inside [[l, h]] by
    [snap_strictly_negative]. The singleton class [m = 0] is [{r}]: it has a
    member below zero exactly when [r] is, and that member is [r]. A positive
    modulus always has one, hence no test. *)
Definition zic_snap_strictly_negative (l h r m : Z) (Hm : 0 <= m)
  : WithBottom.with_bottom Z :=
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ => if r <? 0 then snap_strictly_negative l h r else WithBottom.Bot
  | right Hnz =>
      snap_strictly_negative l h
        (high_bound_reduce_z (-1) r m (modulus_pos m Hm Hnz))
  end.

(** The least member at or above [0], symmetrically. *)
Definition zic_snap_positive_or_zero (l h r m : Z) (Hm : 0 <= m)
  : WithBottom.with_bottom Z :=
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ => if 0 <=? r then snap_positive_or_zero l h r else WithBottom.Bot
  | right Hnz =>
      snap_positive_or_zero l h
        (low_bound_reduce_z 0 r m (modulus_pos m Hm Hnz))
  end.

Definition zic_split (l h r m : Z) (Hm : 0 <= m) : sign_split (Z * Z) (Z * Z) :=
  split_at l h (zic_snap_strictly_negative l h r m Hm)
               (zic_snap_positive_or_zero l h r m Hm).

(** Readable names for the fields of a pair, as abbreviations so that proofs
    still see [fst] / [snd]. Imported where the bounds and the modulus are
    read field by field. *)
Module Fields.
  Notation lo a := (fst (fst a)).
  Notation hi a := (snd (fst a)).
  Notation modulus a := (snd (proj1_sig (snd a))).
End Fields.
