(** * BitopSplitOps.v - forward [lor] / [land] / [lxor] on interval x
    congruence: the interval from [raw] or the boxes, per pair of pieces; the
    congruence from the operands' known bits.

    **Guarded on finite bounds.** The split and the boxes need both bounds; a
    [Top] operand declines ([None]) and the caller keeps [raw]'s interval.

    **Split at zero on the class.** Each operand is cut into its sign-uniform
    halves at the extreme *class members* ([ZIntervalCongruence.zic_split]),
    each pair of pieces goes to [raw] where the valuations agree and to the
    boxes where they differ ([zic_cell]), and the answers are joined. The
    halves are *tighter* than the sign cut: a class can have a hole straddling
    zero, which cutting at [-1] and [0] would fill.

    **The boxes are the digit DP without the scan.** Both are best for the
    pieces relaxed to their known low bits, which is all a congruence tells
    the DP ([ZIntervalKnownBits/UnsignedBitwiseForwardOps.v]) about the bits,
    so they agree; the boxes cost at most nine pairs of [raw] calls instead of
    a scan over the width. Known bits higher up would need the DP.

    **What the split asks of the caller.** That both bounds sit on the class —
    [bound_reduced], the reduced product's cong → itv invariant, which is why a
    maximally-reduced operand pays nothing. It is a hypothesis of
    [zic_bitop_split_sound], not a runtime test. *)

From Stdlib Require Import ZArith Bool Lia List.
Import ListNotations.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Split AbstractLattice
  AbstractionCombination BoundAbstraction
  ZInterval ZCongruence ZIntervalCongruence ZTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.
Require KnownBits ZIntervalKnownBits ZCongruenceKnownBits
  Transfer_function.KnownBits.KnownBitsOps.

Open Scope Z_scope.

Module Private.

(** [zic_valuations_differ c2 c1] is false where [raw]'s interval needs
    no boxes: the moduli have the same lowest set bit or one is [0]. Proved
    on the fragment ([raw_best_unneeded]), measured elsewhere. *)
Definition zic_valuations_differ (c2 c1 : zcongruence) : bool :=
  let m2 := snd (`c2) in
  let m1 := snd (`c1) in
  negb (Z.eqb m2 0) && negb (Z.eqb m1 0)
  && negb (Z.eqb (low_mask m2) (low_mask m1)).

(** A singleton piece is its own class, modulus [0]: the split often leaves
    one, and against it [raw] needs no boxes. *)
Definition zic_piece_cong (c : zcongruence) (p : Z * Z) : zcongruence :=
  if Z.eqb (fst p) (snd p) then ZCongruence.singleton (fst p) else c.

(** * The boxes.

    An operand whose class fixes its low [K] bits is [2^K·h + t] for [h] in an
    interval. An operand with fewer known bits, cut at bit [K], is at most
    three *boxes* [2^K·h + l] in which [h] and [l] range independently: the
    first high part, the middle ones, the last. A digitwise operation acts on
    the two halves separately, so on a pair of boxes it is [raw] on the high
    parts (modulus [1]) and [raw] on the low parts (one of them a singleton):
    both pairs [raw] answers best, with no scan. *)

(** The 2-adic valuation of the modulus; [0] for a singleton, which
    [zic_cut] keeps whole. *)
Definition zic_val (c : zcongruence) : InBits.t :=
  match Sumbool.sumbool_of_bool (Z.eqb (snd (`c)) 0) with
  | left _ => InBits.zero
  | right Hnz => ZInBits.trailing_zeros_nonzero (snd (`c)) (proj1 (Z.eqb_neq _ _) Hnz)
  end.

(** A box: the high part's interval, and the low part as a pair. *)
Definition zic_box : Type := interval * ZIntervalCongruence.t.

(** A piece cut at bit [K]. A singleton, or a class with at least [K] known
    bits, is one box with a constant low part. Otherwise the low parts are the
    class's members below [2^K], from [bot] to [top]. *)
Definition zic_cut (K : InBits.t) (c : zcongruence) (p : Z * Z) : list zic_box :=
  let lh := ZInBits.shiftr (fst p) K in
  let hh := ZInBits.shiftr (snd p) K in
  let mK := ZInBits.ones K in
  let ll := Z.land (fst p) mK in
  let hl := Z.land (snd p) mK in
  if Z.eqb (snd (`c)) 0 || InBits.leb K (zic_val c) then
    [((WithTop.NotTop lh, WithTop.NotTop hh),
      ((WithTop.NotTop ll, WithTop.NotTop ll), ZCongruence.singleton ll))]
  else
    let k := zic_val c in
    let bot := Z.land (fst p) (ZInBits.ones k) in
    let top := bot + (ZInBits.pow2 K - ZInBits.pow2 k) in
    let cls := mk_cong bot (ZInBits.pow2 k) (ZInBits.pow2_nonneg k) in
    let box hlo hhi llo lhi : zic_box :=
      ((WithTop.NotTop hlo, WithTop.NotTop hhi),
       ((WithTop.NotTop llo, WithTop.NotTop lhi), cls)) in
    if Z.eqb lh hh then [box lh hh ll hl]
    else box lh lh ll top :: box hh hh bot hl
         :: (if Z.succ lh <? hh then [box (Z.succ lh) (Z.pred hh) bot top] else nil).

(** [raw] on the two halves, recombined: [h ↦ 2^K·h + l] is monotone in
    both arguments, so the bounds combine bound by bound. *)
Definition zic_box_pair
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (K : InBits.t) (b2 b1 : zic_box) : interval :=
  let ih := fst (raw (fst b2, top_cong) (fst b1, top_cong)) in
  let il := fst (raw (snd b2) (snd b1)) in
  let f h l := ZInBits.pow2 K * h + l in
  (WithTop.lift2 f (fst ih) (fst il), WithTop.lift2 f (snd ih) (snd il)).

(** The join of every pair of boxes, folded to the right with no list built.
    The join of nothing is [None], not [bottom]: [bottom] is no unit of
    [ZInterval.join], and [itv] has no best abstraction of [∅]. *)
Definition zic_join_opt (x : interval) (o : option interval) : interval :=
  match o with None => x | Some y => ZInterval.join x y end.

Fixpoint zic_box_row
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (K : InBits.t) (b2 : zic_box) (bs1 : list zic_box) (rest : option interval)
  : option interval :=
  match bs1 with
  | nil => rest
  | b1 :: bs1' => Some (zic_join_opt (zic_box_pair raw K b2 b1) (zic_box_row raw K b2 bs1' rest))
  end.

Fixpoint zic_box_grid
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (K : InBits.t) (bs2 bs1 : list zic_box) : option interval :=
  match bs2 with
  | nil => None
  | b2 :: bs2' => zic_box_row raw K b2 bs1 (zic_box_grid raw K bs2' bs1)
  end.

Definition zic_box_cell
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (K : InBits.t) (bs2 bs1 : list zic_box) : interval :=
  match zic_box_grid raw K bs2 bs1 with
  | None => ZInterval.bottom
  | Some i => i
  end.

(** One cell of the quadrant grid: [raw] on the two pieces where their
    valuations agree, the boxes cut at the larger one otherwise. *)
Definition zic_cell
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (c2 c1 : zcongruence) (p2 p1 : Z * Z) : interval :=
  let c2' := zic_piece_cong c2 p2 in
  let c1' := zic_piece_cong c1 p1 in
  if zic_valuations_differ c2' c1' then
    let K := InBits.max (zic_val c2') (zic_val c1') in
    zic_box_cell raw K (zic_cut K c2' p2) (zic_cut K c1' p1)
  else fst (raw ((WithTop.NotTop (fst p2), WithTop.NotTop (snd p2)), c2')
                ((WithTop.NotTop (fst p1), WithTop.NotTop (snd p1)), c1')).

Definition zic_bitop_split
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (a2 a1 : ZIntervalCongruence.t) : option interval :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  match fst i2, snd i2, fst i1, snd i1 with
  | WithTop.NotTop l2, WithTop.NotTop h2, WithTop.NotTop l1, WithTop.NotTop h1 =>
      let cell p2 := zic_cell raw c2 c1 p2 in
      let d2 := zic_split l2 h2 (fst (`c2)) (snd (`c2)) (proj2_sig c2) in
      let d1 := zic_split l1 h1 (fst (`c1)) (snd (`c1)) (proj2_sig c1) in
      let quadrants p2 :=
        split_join ZInterval.join (cell p2) (cell p2) ZInterval.bottom d1 in
      Some (split_join ZInterval.join quadrants quadrants ZInterval.bottom d2)
  | _, _, _, _ => None
  end.

Definition zic_lor_split  (a2 a1 : ZIntervalCongruence.t) :=
  zic_bitop_split ZIntervalCongruenceOps.lor_raw a2 a1.
Definition zic_land_split (a2 a1 : ZIntervalCongruence.t) :=
  zic_bitop_split ZIntervalCongruenceOps.land_raw a2 a1.
Definition zic_lxor_split (a2 a1 : ZIntervalCongruence.t) :=
  zic_bitop_split ZIntervalCongruenceOps.lxor_raw a2 a1.

(** * The raw result of a transfer function.

    [zic_boxes_needed a2 a1] is false where [raw]'s interval is already the
    split's: the valuations agree ([zic_valuations_differ]) and no operand
    crosses zero with a modulus other than a power of two. Such a crossing is
    where the split, which snaps on the whole class, can beat [raw]; each
    piece pair then takes [raw] or the boxes ([zic_cell]). Proved on the
    fragment ([raw_itv_best_unneeded]), measured elsewhere. *)
Definition zic_crosses_off_pow2 (i : interval) (c : zcongruence) : bool :=
  match i with
  | (WithTop.NotTop l, WithTop.NotTop h) =>
      (l <? 0) && (0 <=? h) && negb (Z.eqb (snd (`c)) (low_mask (snd (`c))))
  | _ => false
  end.

Definition zic_boxes_needed (a2 a1 : ZIntervalCongruence.t) : bool :=
  zic_valuations_differ (snd a2) (snd a1)
  || zic_crosses_off_pow2 (fst a2) (snd a2)
  || zic_crosses_off_pow2 (fst a1) (snd a1).

(** * The congruence of the result.

    Each operand's known bits — its class's low ones met with its interval's
    common prefix ([zic_kb]) — go through the known-bits operation, and the
    result's low known run is the class ([cong_of_kb]). Known zeros extend
    the run as well as known ones, and a bit the *interval* pins counts: [24..30
    lor 7] knows its five low bits, [31 mod 32], where the residues alone know
    none. Best for the operands relaxed to their known bits
    ([zic_bitop_cong_best_kb]): the known-bits operation is exact there, and
    [cong_of_kb] best. Computed once per call, not per cell. *)
Definition zic_kb (a : ZIntervalCongruence.t) : KnownBits.must0_must1 :=
  ZIntervalKnownBits.kb_reduce_from_itv (ZCongruenceKnownBits.kb_from_cong (snd a)) (fst a).

Definition zic_bitop_cong
    (kb_op : KnownBits.must0_must1 -> KnownBits.must0_must1 -> KnownBits.must0_must1)
    (a2 a1 : ZIntervalCongruence.t) : zcongruence :=
  ZCongruenceKnownBits.cong_of_kb (kb_op (zic_kb a2) (zic_kb a1)).

(** The split's interval where it is needed and answers, [raw]'s otherwise (a
    [Top] bound makes the split decline); the congruence is [zic_bitop_cong]'s.
    Not reduced: neither need sit on the other, so a caller goes through
    [reduce_ne]. *)
Definition zic_bitop_split_raw (split : ZIntervalCongruence.t -> ZIntervalCongruence.t -> option interval)
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (kb_op : KnownBits.must0_must1 -> KnownBits.must0_must1 -> KnownBits.must0_must1)
    (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let i :=
    if zic_boxes_needed a2 a1 then
      match split a2 a1 with
      | Some j => j
      | None => fst (raw a2 a1)
      end
    else fst (raw a2 a1) in
  (i, zic_bitop_cong kb_op a2 a1).

Definition zic_lor_split_raw :=
  zic_bitop_split_raw zic_lor_split ZIntervalCongruenceOps.lor_raw KnownBitsOps.kb_lor.
Definition zic_land_split_raw :=
  zic_bitop_split_raw zic_land_split ZIntervalCongruenceOps.land_raw KnownBitsOps.kb_land.
Definition zic_lxor_split_raw :=
  zic_bitop_split_raw zic_lxor_split ZIntervalCongruenceOps.lxor_raw KnownBitsOps.kb_lxor.

End Private.

#[local] Definition zic_kb := Private.zic_kb.
#[local] Definition zic_bitop_cong := Private.zic_bitop_cong.
#[local] Definition zic_bitop_split_raw := Private.zic_bitop_split_raw.
#[local] Definition zic_lor_split_raw := Private.zic_lor_split_raw.
#[local] Definition zic_land_split_raw := Private.zic_land_split_raw.
#[local] Definition zic_lxor_split_raw := Private.zic_lxor_split_raw.
