(* ZIntervalKnownBits.v - Computational core of the reduced product of
   integer intervals and known bits: the raw carrier, the point element and
   the componentwise join. This is the executable core, destined to be
   extracted 1:1 to OCaml. Its proofs are in [ZIntervalKnownBitsTheory.v].

   The carrier is written here as the plain pair [interval * must0_must1]
   rather than through the [Conjunction] domain bundle, which would drag its
   proof fields into this file. The two forms are definitionally equal, so
   [ZIntervalKnownBitsTheory.v] needs no bridging lemmas. *)

From Stdlib Require Import ZArith.
Require Import Primitives ZInterval KnownBits Split AbstractionCombination.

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

(** The top element, at the carrier type. Naming it here rather than at
    [rawzikb] is what keeps it out of the [abstraction] coercion, which
    extraction cannot see through. [ZIntervalKnownBitsTheory.zikb_top] is the
    same value read at the domain. *)
Definition top : t := (ZInterval.itv_top, KnownBits.kb_top).

(** * The sign split, cut on members.

    Several algorithms (digit DP, interval quot) require splitting around
    zero. Naive splitting cuts at bounds [-1] and [0], which need not be members
    of γ; the two mask fields [must0,must1] are the exact cut points instead,
    and are members of the set ([KnownBitsTheory]'s [kb_must0_greatest] /
    [kb_must1_least]). This means, in particular, that an expensive scan of the
    best known-bit bound is not needed when snapping around 0. *)
Definition zikb_snap_strictly_negative (l h : Z) (kb : must0_must1)
  : WithBottom.with_bottom Z :=
  if kb.(must0) <? 0 then Split.snap_strictly_negative l h kb.(must0)
  else WithBottom.Bot.

Definition zikb_snap_positive_or_zero (l h : Z) (kb : must0_must1)
  : WithBottom.with_bottom Z :=
  if 0 <=? kb.(must1) then Split.snap_positive_or_zero l h kb.(must1)
  else WithBottom.Bot.

Definition zikb_split (l h : Z) (kb : must0_must1) : sign_split (Z * Z) (Z * Z) :=
  split_at l h (zikb_snap_strictly_negative l h kb) (zikb_snap_positive_or_zero l h kb).

(** The number of low bits that differ between members of [[l, h]]. From that
    position up, every member has the same bits as [l] and [h]; each bit
    below it is 0 in some member and 1 in another. Defined for bounds of one
    sign, which is what [0 <= Z.lxor l h] says: across zero the members differ
    in every bit, and there is no count to give.

    Computed as the length of [Z.lxor l h] in binary: [Z.log2] plus one, [0]
    when [l = h]. [Z.log2] is unrealized, on the [Z.log2] rule: the [left]
    branch supplies its positivity. *)
Definition span_width (l h : Z) (H : 0 <= Z.lxor l h) : nat :=
  match Z_lt_le_dec 0 (Z.lxor l h) with
  | left Hd => S (log2_nat_positive (Z.lxor l h) Hd)
  | right _ => O
  end.

(** The bits every member of [i] shares. Above [span_width] each member has
    [l]'s bits, so they are known; below it each bit takes both values, so
    none is — a singleton has width [0] and comes out as [singleton l]. With
    an unbounded side, or across zero, no bit is shared: [kb_top]. *)
Definition kb_of_itv (i : interval) : must0_must1 :=
  match i with
  | (WithTop.NotTop l, WithTop.NotTop h) =>
      match Z_le_dec 0 (Z.lxor l h) with
      | left H =>
          let m := ones_nat (span_width l h H) in
          {| must0 := Z.lor l m; must1 := Z.ldiff l m |}
      | right _ => kb_top
      end
  | _ => kb_top
  end.

(** Bit [i] is set exactly when [z] violates the mask at [i], from either
    field: [z] has a [1] where [must0] has a [0], or a [0] where [must1] has a
    [1]. Zero exactly on members. *)
Definition kb_violations (kb : must0_must1) (z : Z) : Z :=
  Z.lor (Z.ldiff z kb.(must0)) (Z.ldiff kb.(must1) z).

(** * Snapping a bound to the mask: the kb → itv half of the reduction. *)

(** Bit by bit: bit [i] of the result is bit [i] of [l] for [i > p], [1] for
    [i = p], and bit [i] of [must1] for [i < p]. It is the least value that
    agrees with [l] on the bits above [p], has a [1] at [p], and has [must1]'s
    [1]s below [p]. *)
Definition kb_raise_at (kb : must0_must1) (l : Z) (p : nat) : Z :=
  Z.lor (Z.ldiff l (ones_nat p))
        (Z.lor (pow2_nat p) (Z.land kb.(must1) (ones_nat p))).

(** The answer when no member at or above [l] has [l]'s sign. If [l] is
    negative, the members above it are the non-negative ones. They exist iff
    [0 <= must1], i.e. the mask does not force the sign bit to [1], and then
    the least is [must1] itself ([kb_must1_least]). Otherwise there is none. *)
Definition kb_snap_escape (kb : must0_must1) (l : Z) : WithBottom.with_bottom Z :=
  if ((l <? 0) && (0 <=? kb.(must1)))%bool then WithBottom.NotBot kb.(must1)
  else WithBottom.Bot.

(** [kb_snap_up kb l] is the least member of [γ kb] at or above [l], or [Bot]
    if there is none, computed in constant time.

    - If [l] is a member, it is the answer.
    - Otherwise let [t] be the most significant violated bit, the [log2] of
      [kb_violations]. The answer must change [l] at or above [t], since
      keeping [l]'s bits from [t] up keeps the violation. It cannot lower a
      bit there without dropping below [l], so the most significant bit where
      it departs from [l] is a [0] of [l] turned into a [1]. The least such
      member departs at the least significant such bit [p >= t] that [must0]
      allows to be [1], and is [kb_raise_at kb l p].
    - With no such [p], or no highest violation ([kb_violations] negative: the
      mask fixes the sign against [l]'s), see [kb_snap_escape].

    For example, with [must0 = 0b1011] and [must1 = 0b0001] the members are
    [1, 3, 9, 11]. From [l = 6 = 0b0110], bits 2 and 0 are violated, so
    [t = 2]; bit 3 is the lowest [0] of [l] at or above it that [must0]
    allows, so [p = 3], and the answer is [0b1001 = 9]. *)
Definition kb_snap_up_ne (kb : must0_must1) (l : Z) : WithBottom.with_bottom Z :=
  let viol := kb_violations kb l in
  match Z_lt_le_dec 0 viol with
  | right _ => if viol =? 0 then WithBottom.NotBot l else kb_snap_escape kb l
  | left Hv =>
      let cand := Z.ldiff (Z.ldiff kb.(must0) l)
                          (ones_nat (log2_nat_positive viol Hv)) in
      match Z.eq_dec cand 0 with
      | left _ => kb_snap_escape kb l
      | right Hc => WithBottom.NotBot (kb_raise_at kb l (trailing_zeros_nonzero cand Hc))
      end
  end.

(** The total form: [kb_snap_up_ne] assumes a non-empty [γ kb]. *)
Definition kb_snap_up (kb : must0_must1) (l : Z) : WithBottom.with_bottom Z :=
  if negb (kb_non_bottomb kb) then WithBottom.Bot else kb_snap_up_ne kb l.

(** [Z.lnot] reverses the order and maps [γ kb] onto the mask with the fields
    complemented and swapped, so the greatest member at or below [h] is the
    conjugate of [kb_snap_up]. *)
Definition kb_lnot (kb : must0_must1) : must0_must1 :=
  {| must0 := Z.lnot kb.(must1); must1 := Z.lnot kb.(must0) |}.

Definition kb_snap_down_ne (kb : must0_must1) (h : Z) : WithBottom.with_bottom Z :=
  match kb_snap_up_ne (kb_lnot kb) (Z.lnot h) with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot v => WithBottom.NotBot (Z.lnot v)
  end.

Definition kb_snap_down (kb : must0_must1) (h : Z) : WithBottom.with_bottom Z :=
  if negb (kb_non_bottomb kb) then WithBottom.Bot else kb_snap_down_ne kb h.

(** The mask allows members of both signs: they are then unbounded on both
    sides, and an infinite bound stays infinite. *)
Definition kb_both_signsb (kb : must0_must1) : bool :=
  ((kb.(must0) <? 0) && (0 <=? kb.(must1)))%bool.

(** The least member of [γ kb] within the lower bound [l], as a lower bound;
    [Bot] if there is none. Under [Top], the least member overall: [must1],
    unless the mask allows both signs. Assumes a non-empty [γ kb]. *)
Definition kb_reduce_low_ne (kb : must0_must1) (l : WithTop.with_top Z)
  : WithBottom.with_bottom (WithTop.with_top Z) :=
  match l with
  | WithTop.NotTop l =>
      match kb_snap_up_ne kb l with
      | WithBottom.Bot => WithBottom.Bot
      | WithBottom.NotBot v => WithBottom.NotBot (WithTop.NotTop v)
      end
  | WithTop.Top =>
      if kb_both_signsb kb then WithBottom.NotBot WithTop.Top
      else WithBottom.NotBot (WithTop.NotTop kb.(must1))
  end.

(** Dually, the greatest member within the upper bound [h]. *)
Definition kb_reduce_high_ne (kb : must0_must1) (h : WithTop.with_top Z)
  : WithBottom.with_bottom (WithTop.with_top Z) :=
  match h with
  | WithTop.NotTop h =>
      match kb_snap_down_ne kb h with
      | WithBottom.Bot => WithBottom.Bot
      | WithBottom.NotBot v => WithBottom.NotBot (WithTop.NotTop v)
      end
  | WithTop.Top =>
      if kb_both_signsb kb then WithBottom.NotBot WithTop.Top
      else WithBottom.NotBot (WithTop.NotTop kb.(must0))
  end.

(** The kb → itv half of the reduction: each bound moved in to the nearest
    member of [γ kb]. A γ-empty meet comes out crossed, or as
    [ZInterval.bottom] when a side has no member at all.

    [itv_reduce_from_kb_ne] assumes a non-empty [γ kb], which the operands of
    a total operation give for free; [itv_reduce_from_kb] tests it. *)
Definition itv_reduce_from_kb_ne (i : interval) (kb : must0_must1) : interval :=
  let (l, h) := i in
  match kb_reduce_low_ne kb l, kb_reduce_high_ne kb h with
  | WithBottom.NotBot l', WithBottom.NotBot h' => (l', h')
  | _, _ => ZInterval.bottom
  end.

Definition itv_reduce_from_kb (i : interval) (kb : must0_must1) : interval :=
  if negb (kb_non_bottomb kb) then ZInterval.bottom else itv_reduce_from_kb_ne i kb.

(** The itv → kb half: the mask refined by the bits every member of the
    interval shares. *)
Definition kb_reduce_from_itv (kb : must0_must1) (i : interval) : must0_must1 :=
  kb_meet kb (kb_of_itv i).

(** The reduction: the interval snapped to the mask, then the mask refined by
    the snapped interval. One pass of each half is best
    ([ZIntervalKnownBitsTheory.reduce_best]). *)
Definition reduce (p : t) : t :=
  let (i, kb) := p in
  let i' := itv_reduce_from_kb i kb in (i', kb_reduce_from_itv kb i').

(** [reduce] for a γ-non-empty pair, which the results of total operations
    are: the mask's emptiness test is skipped. *)
Definition reduce_ne (p : t) : t :=
  let (i, kb) := p in
  let i' := itv_reduce_from_kb_ne i kb in (i', kb_reduce_from_itv kb i').
