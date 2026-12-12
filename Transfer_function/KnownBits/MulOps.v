(* MulOps.v - Computational multiplication on the KnownBits single-value
   abstraction. This is the executable core, destined to be extracted 1:1
   to OCaml. Its proofs are in [MulColumnTheory.v], [MulKernelTheory.v] and
   [MulTheory.v], which concludes [kb_mul_best].

   The algorithm is Algorithm 2 of Jan Onderka and Stefan Ratschan, "Fast
   Three-Valued Abstract Bit-Vector Arithmetic", VMCAI 2022 (CC0 research
   artifact: https://doi.org/10.6084/m9.figshare.16622983). The popcount/carry
   reconstruction is the improvement in Carl Friedrich Bolz-Tereick's (cfbolz)
   gist https://gist.github.com/cfbolz/763ffaf6e40f54d7cc7a346b6a082f51.

   [kb_mul_wrap] is the unsigned [w]-bit wrapping kernel; [kb_mul] computes its
   width from the eventually-constant mask tails, so the public statement is
   on integers and has no width parameter. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require ssrbool.
From FastExtraction Require InBits.
Import InBits.Notations.
From FastExtraction Require Import ZPrimitives.
Require Import base Quadrivalent KnownBits ZTheory.

Open Scope Z_scope.

(** The kernel width with what every column reads from it, computed once
    per multiplication: the [max 1 w] bits a column extracts, positive without
    a test, and [mul_depth w]. *)
Record mul_width := {
  width : InBits.t;
  span : InBits.t;
  depth : InBits.t;
  span_pos : InBits.lt InBits.zero span
}.

(** An operand truncated to the kernel width, with the [w]-bit reversals
    that every column reads, and its masks moved up by [w], halved: shifted
    right by [k], they are the reversals of the diagonal of column [k]. None
    depends on the column, so they are computed once per multiplication. *)
Record mul_operand := {
  unknown : Z;
  known1 : Z;
  unknown_rev : Z;
  known1_rev : Z;
  unknown_hi : Z;
  known1_hi : Z
}.

(** The operand pairs that minimise and maximise the block of a column,
    with the reversals of the left operands that [fast_block] reads. *)
Record mul_extremes := {
  min2 : Z;
  min1 : Z;
  max2 : Z;
  max1 : Z;
  min2_rev : Z;
  max2_rev : Z
}.

Module Private.

(** * Multiplication

    The input masks are truncated to [w] bits. [kb_mul_wrap] is the unsigned
    [w]-bit wrapping kernel: every result bit at position [>= w] is known
    zero. The public [kb_mul] computes a width from the eventually-constant
    tails of the two masks and sign-extends the kernel result; see
    [MulTheory.v]. *)

Definition kb_unknown_w (w : InBits.t) (kb : must0_must1) : Z :=
  Z.land (unknown_bits kb) (ZInBits.ones w).

Definition kb_value_w (w : InBits.t) (kb : must0_must1) : Z :=
  Z.land kb.(must1) (ZInBits.ones w).

(** [mul_depth w] is [ceil(log2 w)], the number of lower columns the popcount
    block reads: [floor(log2 (2w - 1))], clamped to zero for [w <= 1]. *)
Definition mul_depth (w : InBits.t) : InBits.t :=
  ZInBits.log2_positive (Z.max 1 (Z.pred (Z.double (InBits.to_Z w)))) ltac:(lia).

(** Reverse the low [w] bits of [x], leaving all higher bits zero. The
    multiplication popcount kernel reverses its operand once and reads the
    diagonal through shifts. Horner form: each step doubles [acc] and moves
    bit [i] of [x] into it, so no bit index is ever subtracted. A
    fixed-width version can reverse in [log2 w] SWAR stages instead. *)
Definition reverse_bits (w : InBits.t) (x : Z) : Z :=
  InBits.for_up w (fun i acc =>
    if ZInBits.testbit x i then Z.succ (Z.double acc) else Z.double acc) 0.

(** Column indices are carried as [shift = w - 1 - j]: with [rx] the [w]-bit
    reversal of [x], bit [i] of [ZInBits.shiftr rx shift] is [x_{j-i}], so the
    diagonal of column [j] is one shift away and no index is subtracted. *)


Definition mul_width_of (w : InBits.t) : mul_width :=
  {| width := w; span := InBits.max InBits.one w; depth := mul_depth w;
     span_pos := ltac:(lia) |}.

(** One packed diagonal column: bit [i] of the column is [x_{j-i} y_i]. The
    result is counted with popcount; extracting the shifted reversal also
    makes it non-negative, as [ZInBits.popcount] needs. The reversal has [w]
    bits, so extracting [max 1 w] reads the same value. *)
Definition packed_col (kw : mul_width) (rx y : Z) (shift : InBits.t) : InBits.t :=
  let bits := Z.land (ZInBits.extract_positive rx shift kw.(span) kw.(span_pos)) y in
  ZInBits.popcount bits
    (proj2 (Z.land_nonneg _ _) (or_introl (ZInBits.extract_positive_nonneg _ _ _ _))).

(** The [d] columns below the one at [shift], packed from weight [2^(d-1)]
    at the column just below to weight [1] at the [d]-th one below, in
    Horner form. The loop runs over the columns' own shifts, so it adds
    nothing per column. *)
Definition recent_columns (kw : mul_width) (rx y : Z) (shift d : InBits.t)
  (H : InBits.le (InBits.add (InBits.add shift InBits.one) d) kw.(width)) : Z :=
  let lo := InBits.add_checked shift InBits.one kw.(width)
              (N.le_trans _ _ _ (N.le_add_r _ (InBits.to_N d)) H) in
  InBits.for_range lo (InBits.add_checked lo d kw.(width) H) (fun j acc =>
    Z.double acc + InBits.to_Z (packed_col kw rx y j)) 0.

(** Whether bits [off] to [off + d - 1] of [a] are below the low [d] bits of
    [b]. At [d = 0] both are [0]: [false], decided here since
    [extract_positive] needs [0 < d]. *)
Definition low_ltb (a b : Z) (off d : InBits.t) : bool :=
  (if InBits.ltb InBits.zero d as t return InBits.ltb InBits.zero d = t -> bool
   then fun H =>
     let Hd := ssrbool.elimT (InBits.ltP _ _) H in
     Z.ltb (ZInBits.extract_positive a off d Hd)
           (ZInBits.extract_positive b InBits.zero d Hd)
   else fun _ => false) eq_refl.

(** Signed block at output bit [k], reconstructed from popcounts. The
    comparison of the low [d] residue bits detects the one possible wrap
    from the omitted lower columns. [rx] is the [w]-bit reversal of [x]. *)
Lemma recent_columns_bound (k shift m w : InBits.t) :
  InBits.succ (InBits.add k shift) = w ->
  InBits.le (InBits.add (InBits.add shift InBits.one) (InBits.min k m)) w.
Proof. lia. Qed.

Definition fast_block (kw : mul_width) (x rx y : Z) (k shift : InBits.t)
  (H : InBits.succ (InBits.add k shift) = kw.(width)) : Z :=
  let d := InBits.min k kw.(depth) in
  let recent := recent_columns kw rx y shift d (recent_columns_bound _ _ _ _ H) in
  let wrapped := low_ltb (Z.mul x y) recent (InBits.sub k d (N.le_min_l _ _)) d in
  ZInBits.shiftr recent d + (if wrapped then 1 else 0)
    - InBits.to_Z (packed_col kw rx y shift).


Definition mul_operand_of (w : InBits.t) (kb : must0_must1) : mul_operand :=
  let m := kb_unknown_w w kb in
  let v := kb_value_w w kb in
  {| unknown := m; known1 := v;
     unknown_rev := reverse_bits w m; known1_rev := reverse_bits w v;
     unknown_hi := Z.div2 (Z.mul m (ZInBits.pow2 w));
     known1_hi := Z.div2 (Z.mul v (ZInBits.pow2 w)) |}.


(** [a]'s known ones, and its unknown bits whose diagonal partner is known
    (outside [pm]) set as in [target]. *)
Definition fill (a : mul_operand) (pm target : Z) : Z :=
  Z.lor a.(known1) (Z.land (Z.land a.(unknown) (Z.lnot pm)) target).

(** [fill] on the reversals, for reversed [pm] and [target]. *)
Definition fill_rev (a : mul_operand) (pm target : Z) : Z :=
  Z.lor a.(known1_rev) (Z.land (Z.land a.(unknown_rev) (Z.lnot pm)) target).

(** The operand selection of Algorithm 2. [da] (resp. [db]) has bit [i] set
    when [a2]'s bit [i] (resp. [a1]'s) and its diagonal partner are both
    unknown. [None] means at least two such pairs, hence an unknown output
    bit; with exactly one, [da = 2^i] and [db = 2^(k-i)] are its two
    positions as masks, so neither index is ever computed. *)
Definition kb_mul_config (a2 a1 : mul_operand) (k shift : InBits.t)
  : option mul_extremes :=
  let bms := ZInBits.shiftr a1.(unknown_rev) shift in
  let da := Z.land a2.(unknown) bms in
  if da =? 0 then
    let avs := ZInBits.shiftr a2.(known1_rev) shift in
    let ams := ZInBits.shiftr a2.(unknown_rev) shift in
    let bvs := ZInBits.shiftr a1.(known1_rev) shift in
    let rbms := ZInBits.shiftr a1.(unknown_hi) k in
    let rbvs := ZInBits.shiftr a1.(known1_hi) k in
    Some {| min2 := fill a2 bms bvs; min1 := fill a1 ams avs;
            max2 := fill a2 bms (Z.lnot bvs); max1 := fill a1 ams (Z.lnot avs);
            min2_rev := fill_rev a2 rbms rbvs; max2_rev := fill_rev a2 rbms (Z.lnot rbvs) |}
  else if Z.land da (Z.pred da) =? 0 then
    let avs := ZInBits.shiftr a2.(known1_rev) shift in
    let ams := ZInBits.shiftr a2.(unknown_rev) shift in
    let bvs := ZInBits.shiftr a1.(known1_rev) shift in
    let rbms := ZInBits.shiftr a1.(unknown_hi) k in
    let rbvs := ZInBits.shiftr a1.(known1_hi) k in
    let amin0 := fill a2 bms bvs in
    let amax0 := fill a2 bms (Z.lnot bvs) in
    let bmin0 := fill a1 ams avs in
    let bmax0 := fill a1 ams (Z.lnot avs) in
    let db := Z.land a1.(unknown) ams in
    (* setting the pair's [x_i] adds [alpha], its [y_(k-i)] adds [beta],
       and setting both also subtracts [2^k] *)
    let alpha_min := Z.land (Z.mul bmin0 da) (ZInBits.ones k) in
    let beta_min := Z.land (Z.mul amin0 db) (ZInBits.ones k) in
    let le_min := Z.leb (alpha_min + beta_min) (ZInBits.pow2 k) in
    let alpha_max := Z.land (Z.mul bmax0 da) (ZInBits.ones k) in
    let beta_max := Z.land (Z.mul amax0 db) (ZInBits.ones k) in
    let le_max := Z.leb beta_max alpha_max in
    let ramin0 := fill_rev a2 rbms rbvs in
    let ramax0 := fill_rev a2 rbms (Z.lnot rbvs) in
    let rda := Z.land a2.(unknown_rev) rbms in
    Some {| min2 := if le_min then Z.lor amin0 da else amin0;
            min1 := if le_min then Z.lor bmin0 db else bmin0;
            max2 := if le_max then Z.lor amax0 da else amax0;
            max1 := if le_max then bmax0 else Z.lor bmax0 db;
            min2_rev := if le_min then Z.lor ramin0 rda else ramin0;
            max2_rev := if le_max then Z.lor ramax0 rda else ramax0 |}
  else None.

(** Output bit [k]: known exactly when the two extreme blocks agree. *)
Definition kb_mul_bit (kw : mul_width) (a2 a1 : mul_operand) (k shift : InBits.t)
  (H : InBits.succ (InBits.add k shift) = kw.(width)) : quadrivalent :=
  match kb_mul_config a2 a1 k shift with
  | None => QTop
  | Some e =>
      let zmin := fast_block kw e.(min2) e.(min2_rev) e.(min1) k shift H in
      let zmax := fast_block kw e.(max2) e.(max2_rev) e.(max1) k shift H in
      if Z.eqb zmin zmax then Quadrivalent.singleton (ZInBits.testbit zmin InBits.zero)
      else QTop
  end.

(** Overwrite with [q] the bits of [m] that [kb] has at known 0. *)
Definition kb_or_mask (kb : must0_must1) (m : Z) (q : quadrivalent)
  : must0_must1 :=
  match q with
  | QFalse => kb
  | QTrue => {| must0 := Z.lor kb.(must0) m; must1 := Z.lor kb.(must1) m |}
  | QTop => {| must0 := Z.lor kb.(must0) m; must1 := kb.(must1) |}
  | QBottom => {| must0 := kb.(must0); must1 := Z.lor kb.(must1) m |}
  end.

(** The unsigned [w]-bit wrapping kernel: bits above [w] are known zero.
    Column [k] reads its diagonal at [shift = w - 1 - k]. *)
Definition kb_mul_wrap (w : InBits.t) (a2 a1 : must0_must1) : must0_must1 :=
  let o2 := mul_operand_of w a2 in
  let o1 := mul_operand_of w a1 in
  let kw := mul_width_of w in
  InBits.for_up_down w (fun k shift acc =>
    kb_or_mask acc (ZInBits.pow2 k) (kb_mul_bit kw o2 o1 k (`shift) (proj2_sig shift)))
    {| must0 := 0; must1 := 0 |}.

(** * Tail classification for the unbounded public statement *)

(** The mixed-sign tail: zero allowed and a positive value allowed gives
    both 0 and negative products, hence unknown; otherwise the product is
    strictly negative. *)
Definition mixed_tail (nonneg : must0_must1) : quadrivalent :=
  if nonneg.(must1) =? 0 then QTop else QTrue.

(** Neither operand is zero: [kb_mul] handles that case first. *)
Definition mul_tail (a2 a1 : must0_must1) : quadrivalent :=
  match tail a2, tail a1 with
  | QFalse, QFalse | QTrue, QTrue => QFalse
  | QFalse, QTrue => mixed_tail a2
  | QTrue, QFalse => mixed_tail a1
  | _, _ => QTop
  end.

(** A non-bottom value whose [must0] is zero is the singleton [0]. *)
Definition is_zero (kb : must0_must1) : bool := kb.(must0) =? 0.

(** Public multiplication on integers. The width is computed from the
    eventually-constant mask tails, so no [w] appears in the statement. *)
Definition kb_mul (a2 a1 : must0_must1) : must0_must1 :=
  if orb (is_zero a2) (is_zero a1) then KnownBits.singleton 0
  else
    let w := InBits.add (InBits.add (tail_start a2) (tail_start a1)) 2%inbits in
    kb_or_mask (kb_mul_wrap w a2 a1) (Z.lnot (ZInBits.ones w)) (mul_tail a2 a1).

End Private.

#[local] Definition kb_mul := Private.kb_mul.
#[local] Definition kb_mul_wrap := Private.kb_mul_wrap.
