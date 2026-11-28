(** * BitopDpOps.v - the forward digit DP as a transfer function on
    interval x congruence.

    The DP is best on an interval x known-bits window
    ([ZIntervalKnownBits/UnsignedBitwiseForwardTheory.v]) and the masks a congruence
    induces are [Abstraction/ZCongruenceKnownBits/]'s. This file joins the
    two: derive a window from the pair, run the signed finite DP, read the
    answer back as an interval.

    **Guarded on finite bounds.** [BitwiseForwardTheory.v]'s [Top] layer
    compares against the mask-free scans, so it is available for
    [interval_lor_dp] and not for a masked window: truncating [Top] is sound
    only with a cofinality argument, and none is proved with masks in play. A
    [Top] operand therefore declines ([None]) and the caller keeps its
    existing route. That is the "DP as fallback" shape of
    [todo/bitop_forward_dp_as_bounded_fallback.md], with the guard on the
    other side.

    **Split at zero on the class, and only then scan.** Each operand is cut
    into its sign-uniform halves at the extreme *class members*
    ([ZIntervalCongruence.zic_split]) and every combination is scanned, or
    handed to [raw] where the scan cannot beat it ([zic_cell]), the answers
    joined. Two things follow, and the second is why the split is here rather
    than inside the scan:

    - The scan never sees a sign-crossing operand, so [fsplit_fin] never fires
      and the manufactured bounds [-1] / [0] never exist. A manufactured bound
      need not be on the class, which is what used to force a full-width scan
      through a guard; the early start ([bitop_forward_fin_early]) is now
      unconditional, its obligation discharged by the piece's low bound being
      a member ([BitopDpTheory.zic_cellE]).
    - The halves are *tighter* than the sign cut. A class can have a hole
      straddling zero, and the derived mask cannot see it when the modulus has
      an odd part ([ZCongruenceKnownBitsTheory.cong_kb_not_exact_odd]) — so
      cutting at [-1] and [0] leaves the scan walking through values the class
      excludes.

    **What the split asks of the caller.** That both bounds sit on the class —
    [bound_reduced], the reduced product's cong → itv invariant, which is why a
    maximally-reduced operand pays nothing. It is a hypothesis of
    [zic_bitop_dp_sound], not a runtime test.

    Not in the extraction closure: no root in [extract.v] reaches it. *)

From Stdlib Require Import ZArith Bool Lia List.
Import ListNotations.
Require Import
  base Primitives Split AbstractLattice
  AbstractionCombination BoundAbstraction
  ZInterval KnownBits ZCongruence ZCongruenceKnownBits
  ZIntervalCongruence ZTheory
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps.

Open Scope Z_scope.

(** * The window.

    [ZIntervalKnownBits/UnsignedBitwiseForwardOps.v]'s digit DP takes a bound pair and a
    mask pair per operand and is indifferent to where the masks came from.
    Here they are the congruence's known bits ([kb_from_cong], its low [v2 m]
    bits). The interval's own known bits ([kb_of_itv], its common high prefix)
    would add nothing: the scan never reads them, its early start skipping
    exactly that prefix, and where it does read one the tight bounds force
    the same digit. *)

(**     Bounds are plain [Z]: only a finite box has a window at all, and
    truncating [Top] is the caller's job — the forward counterpart of
    [ZInterval/BitOpBackwardTheory.v]'s [Top] layer, which does not exist yet.
    So this takes the two bound pairs already split and truncated. *)
Definition fwin_of_zic (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence)
  : FWin :=
  let kb2 := kb_from_cong c2 in
  let kb1 := kb_from_cong c1 in
  {| fw_lo2 := l2; fw_hi2 := h2; fw_may2 := kb2.(must0); fw_mst2 := kb2.(must1);
     fw_lo1 := l1; fw_hi1 := h1; fw_may1 := kb1.(must0); fw_mst1 := kb1.(must1) |}.

(** The window width. [bitw_exp] is [BitwiseOps]' choice and is reused
    unchanged: [2 ^ bitw_exp] exceeds every finite bound in absolute value,
    and the DP wants one more bit for the sign and one for the quadrant
    encoding. *)
Definition zic_dp_width (i2 i1 : interval) : nat := (bitw_exp i2 i1 + 2)%nat.

(** [zic_dp_valuations_differ c2 c1] is false where [raw]'s interval is
    already the scan's on a sign-uniform pair: the moduli have the same
    lowest set bit or one is [0]. The scan reads a modulus through that bit
    only ([kb_from_cong]). Proved on the fragment, measured elsewhere. *)
Definition zic_dp_valuations_differ (c2 c1 : zcongruence) : bool :=
  let m2 := snd (`c2) in
  let m1 := snd (`c1) in
  negb (Z.eqb m2 0) && negb (Z.eqb m1 0)
  && negb (Z.eqb (low_mask m2) (low_mask m1)).

(** A singleton piece is its own class, modulus [0]: the split often leaves
    one, and against it [raw] needs no scan. *)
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
Definition zic_val (c : zcongruence) : nat :=
  match Sumbool.sumbool_of_bool (Z.eqb (snd (`c)) 0) with
  | left _ => O
  | right Hnz => trailing_zeros_nonzero (snd (`c)) (proj1 (Z.eqb_neq _ _) Hnz)
  end.

(** A box: the high part's interval, and the low part as a pair. *)
Definition zic_box : Type := interval * ZIntervalCongruence.t.

(** A piece cut at bit [K]. A singleton, or a class with at least [K] known
    bits, is one box with a constant low part. Otherwise the low parts are the
    class's members below [2^K], from [bot] to [top]. *)
Definition zic_cut (K : nat) (c : zcongruence) (p : Z * Z) : list zic_box :=
  let lh := shiftr_nat (fst p) K in
  let hh := shiftr_nat (snd p) K in
  let ll := Z.land (fst p) (ones_nat K) in
  let hl := Z.land (snd p) (ones_nat K) in
  if Z.eqb (snd (`c)) 0 || Nat.leb K (zic_val c) then
    [((WithTop.NotTop lh, WithTop.NotTop hh),
      ((WithTop.NotTop ll, WithTop.NotTop ll), ZCongruence.singleton ll))]
  else
    let k := zic_val c in
    let bot := Z.land (fst p) (ones_nat k) in
    let top := bot + (pow2_nat K - pow2_nat k) in
    let cls := mk_cong bot (pow2_nat k) (pow2_nat_nonneg k) in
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
    (K : nat) (b2 b1 : zic_box) : interval :=
  let ih := fst (raw (fst b2, top_cong) (fst b1, top_cong)) in
  let il := fst (raw (snd b2) (snd b1)) in
  let f h l := pow2_nat K * h + l in
  (WithTop.lift2 f (fst ih) (fst il), WithTop.lift2 f (snd ih) (snd il)).

(** A non-empty join: [itv] has no best abstraction of [∅], so the fold
    starts from an element, not from [bottom]. *)
Fixpoint zic_join_list (x : interval) (xs : list interval) : interval :=
  match xs with
  | nil => x
  | y :: ys => ZInterval.join x (zic_join_list y ys)
  end.

Definition zic_box_cell
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (K : nat) (bs2 bs1 : list zic_box) : interval :=
  match map (fun b => zic_box_pair raw K (fst b) (snd b)) (list_prod bs2 bs1) with
  | nil => ZInterval.bottom
  | x :: xs => zic_join_list x xs
  end.

(** One cell of the quadrant grid: [raw] on the two pieces where the scan
    cannot beat it, the scan otherwise.

    The concrete operation joins the truth table for the same reason
    [bitop_forward_early] takes both: the skipped prefix is [opZ] of the two
    bounds' prefixes, and rebuilding it from the table would re-scan the bits
    being skipped.

    [None] means the masks emptied the window, which on a reduced pair cannot
    happen — the piece's low bound is in the window. *)
Definition zic_cell
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
    (c2 c1 : zcongruence) (p2 p1 : Z * Z) : interval :=
  let c2' := zic_piece_cong c2 p2 in
  let c1' := zic_piece_cong c1 p1 in
  if zic_dp_valuations_differ c2' c1' then
    match bitop_forward_fin_early opZ op W
            (fwin_of_zic (fst p2) (snd p2) c2 (fst p1) (snd p1) c1) with
    | Some (lo, hi) => (WithTop.NotTop lo, WithTop.NotTop hi)
    | None => ZInterval.bottom
    end
  else fst (raw ((WithTop.NotTop (fst p2), WithTop.NotTop (snd p2)), c2')
                ((WithTop.NotTop (fst p1), WithTop.NotTop (snd p1)), c1')).

Definition zic_bitop_dp
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
    (a2 a1 : ZIntervalCongruence.t) : option interval :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  match fst i2, snd i2, fst i1, snd i1 with
  | WithTop.NotTop l2, WithTop.NotTop h2, WithTop.NotTop l1, WithTop.NotTop h1 =>
      let cell p2 := zic_cell raw opZ op (zic_dp_width i2 i1) c2 c1 p2 in
      let d2 := zic_split l2 h2 (fst (`c2)) (snd (`c2)) (proj2_sig c2) in
      let d1 := zic_split l1 h1 (fst (`c1)) (snd (`c1)) (proj2_sig c1) in
      let quadrants p2 :=
        split_join ZInterval.join (cell p2) (cell p2) ZInterval.bottom d1 in
      Some (split_join ZInterval.join quadrants quadrants ZInterval.bottom d2)
  | _, _, _, _ => None
  end.

Definition zic_lor_dp  (a2 a1 : ZIntervalCongruence.t) :=
  zic_bitop_dp lor_raw  Z.lor  orb  a2 a1.
Definition zic_land_dp (a2 a1 : ZIntervalCongruence.t) :=
  zic_bitop_dp land_raw Z.land andb a2 a1.
Definition zic_lxor_dp (a2 a1 : ZIntervalCongruence.t) :=
  zic_bitop_dp lxor_raw Z.lxor xorb a2 a1.

(** * The raw result of a transfer function.

    [zic_dp_needed a2 a1] is false where [raw]'s interval is already the
    DP's: the valuations agree ([zic_dp_valuations_differ]) and no operand
    crosses zero with a modulus other than a power of two. Such a crossing is
    where the split, which snaps on the whole class, can beat [raw]; each
    piece pair then takes [raw] or the scan ([zic_cell]). Proved on the
    fragment ([raw_itv_best_unneeded]), measured elsewhere. *)
Definition zic_crosses_off_pow2 (i : interval) (c : zcongruence) : bool :=
  match i with
  | (WithTop.NotTop l, WithTop.NotTop h) =>
      (l <? 0) && (0 <=? h) && negb (Z.eqb (snd (`c)) (low_mask (snd (`c))))
  | _ => false
  end.

Definition zic_dp_needed (a2 a1 : ZIntervalCongruence.t) : bool :=
  zic_dp_valuations_differ (snd a2) (snd a1)
  || zic_crosses_off_pow2 (fst a2) (snd a2)
  || zic_crosses_off_pow2 (fst a1) (snd a1).

(** The DP's interval where it is needed and answers, [raw]'s otherwise (a
    [Top] bound makes the DP decline); the congruence is [raw]'s either way.
    Not reduced: the DP's bounds need not sit on that class, so a caller goes
    through [reduce_ne]. *)
Definition zic_bitop_dp_raw (dp : ZIntervalCongruence.t -> ZIntervalCongruence.t -> option interval)
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let r := raw a2 a1 in
  if zic_dp_needed a2 a1 then
    match dp a2 a1 with
    | Some j => (j, snd r)
    | None => r
    end
  else r.

Definition zic_lor_dp_raw  := zic_bitop_dp_raw zic_lor_dp  lor_raw.
Definition zic_land_dp_raw := zic_bitop_dp_raw zic_land_dp land_raw.
Definition zic_lxor_dp_raw := zic_bitop_dp_raw zic_lxor_dp lxor_raw.
