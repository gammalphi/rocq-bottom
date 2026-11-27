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
  if must0 kb <? 0 then Split.snap_strictly_negative l h (must0 kb)
  else WithBottom.Bot.

Definition zikb_snap_positive_or_zero (l h : Z) (kb : must0_must1)
  : WithBottom.with_bottom Z :=
  if 0 <=? must1 kb then Split.snap_positive_or_zero l h (must1 kb)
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
