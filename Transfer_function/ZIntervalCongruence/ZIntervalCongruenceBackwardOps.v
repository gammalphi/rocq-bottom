(* ZIntervalCongruenceBackwardOps.v - Backward (refinement) transfer
   functions for [Z.add], [Z.sub], [Z.mul], [Z.rem], [Z.land], [Z.lor], [Z.lxor], [Z.shiftl],
   [Z.shiftr], [Z.quot], [Z.leb], [Z.ltb] and [Z.eqb] on the
   interval × congruence product: the executable core, on the raw pair.
   Packaging is [ZIntervalCongruenceBackwardInterface.v], the glue
   [ZIntervalCongruenceTransferAPI.v]; the proofs are [AddBackwardTheory.v],
   [MulBackwardTheory.v], [RemBackwardTheory.v], [BitopBackwardTheory.v], [LandBackwardTheory.v],
   [LeBackwardTheory.v] and
   [EqbBackwardTheory.v].

   Each one refines an operand by a solve set. For [Z.leb] / [Z.ltb] it is the
   interval step's answer paired with [top_cong]: the constraint bounds the
   operand and says nothing about its class. [Z.add], [Z.sub], [Z.mul] by a
   point and [Z.eqb] at [QTrue] solve on whole pairs, so the meet intersects
   the classes too. *)

From Stdlib Require Import ZArith Bool Lia.
From Stdlib Require Import ssreflect.
From FastExtraction Require Import Fuel.
Import Fuel.Notations.
From FastExtraction Require Import ZPrimitives.
Require Import
  base AbstractionCombination
  ZInterval
  Quadrivalent
  ZCongruence ZIntervalCongruence KnownBits ZCongruenceKnownBits
  Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.KnownBits.KnownBitsOps
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.BackwardMulOps
  Transfer_function.ZInterval.BackwardRemOps
  Transfer_function.ZInterval.BackwardShiftOps
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface.
Require Backward ZIntervalCongruenceAPI.
Require Transfer_function.ZIntervalCongruence.BitopSplitOps.
Import ZIntervalCongruence.Fields.

Open Scope Z_scope.

Module Private.

(** * [Z.add] / [Z.sub].

    Both are invertible in each argument, so an operand is met with the
    forward image of the inverse: [c2 + c1 = c0] refines [a2] by [a0 - a1].
    The forward step is best but not γ-exact, and α does not commute with
    [∩]: exact against a point, not best in general. *)
Definition solve_zic_add_left (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  ZIntervalCongruenceOps.sub_raw (`a0) (`a1).
Definition solve_zic_add_right (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  ZIntervalCongruenceOps.sub_raw (`a0) (`a2).
Definition solve_zic_sub_left (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  ZIntervalCongruenceOps.add_raw (`a0) (`a1).
Definition solve_zic_sub_right (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  ZIntervalCongruenceOps.sub_raw (`a2) (`a0).

(** * [Z.mul] by a constant, and [Z.mul].

    [c · k = c0] has the solution set [{ z | z·k ∈ γ a0 }], and each component
    computes its own half exactly: [mul_block] the interval, rounding inward,
    and [cong_times_preimage] the class. γ of a pair is the intersection of
    its components', so the pair is exact, and so is the meet with the
    operand. At [k = 0] the set is everything or nothing, as [0 ∈ γ a0]. *)
Definition solve_zic_times (k : Z) (a0 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  match Z.eq_dec k 0 with
  | left _ =>
      if ZInterval.itv_gammab (fst a0) 0 && ZCongruence.gammab (snd a0) 0
      then zic_top else ZIntervalCongruence.bottom
  | right Hk =>
      match ZCongruenceOps.cong_times_preimage (snd a0) k Hk with
      | WithBottom.Bot => ZIntervalCongruence.bottom
      | WithBottom.NotBot c => (BackwardMulOps.mul_block (fst a0) k Hk, c)
      end
  end.

Definition impl_backward_zic_times (k : Z) (a a0 : non_empty) : zic_unary_result :=
  zic_operand_result a (solve_zic_times k (`a0)).

(** A point operand makes [Z.mul] a [times]; the point itself has nothing left
    to learn but emptiness, which [Backward.pair] hoists from the other
    answer. On [nbzic] a point is a point interval, maximal reduction having
    snapped the bounds onto the class. Otherwise the interval step. *)
Definition impl_backward_zic_mul (a2 a1 a0 : non_empty) : zic_binary_result :=
  match ZInterval.is_singleton (fst (`a1)) with
  | Some k => Backward.pair (impl_backward_zic_times k a2 a0) (WithBottom.NotBot None)
  | None =>
      match ZInterval.is_singleton (fst (`a2)) with
      | Some k => Backward.pair (WithBottom.NotBot None) (impl_backward_zic_times k a1 a0)
      | None => impl_backward_zic_of_itv BackwardMulOps.impl_backward_interval_mul a2 a1 a0
      end
  end.

(** * [Z.rem] by a constant.

    [c rem k = c0] says [c ≡ c0 (mod k)], with [c] of [c0]'s sign and
    [|c0| < |k|] ([Z_rem_char]). So against the point [k] the dividend is met
    with the class [γ a0 + kℤ], with the sign of [γ a0], and with the interval
    step, after [a0] is cut to the window [|c0| < |k|]: the cut is what lets
    the class and the sign be read off the remainders that can occur. Exact
    when [a0] is a point too, where the class and the sign are the whole
    condition. A divisor of [0] makes the relation empty. *)
Definition rem_window (k : Z) : ZIntervalCongruence.t :=
  ((WithTop.NotTop (- Z.pred (Z.abs k)), WithTop.NotTop (Z.pred (Z.abs k))),
   ZCongruence.top_cong).

(** The dividends of the remainders [i0]: the sign half-line [i0] lies in,
    [⊤] if it straddles [0]. *)
Definition rem_sign_below (h : WithTop.with_top Z) : interval :=
  match h with
  | WithTop.NotTop h => if Z.ltb h 0 then (WithTop.Top, WithTop.NotTop 0) else ZInterval.itv_top
  | WithTop.Top => ZInterval.itv_top
  end.

Definition rem_sign_itv (i0 : interval) : interval :=
  let '(l, h) := i0 in
  match l with
  | WithTop.NotTop l => if Z.ltb 0 l then (WithTop.NotTop 0, WithTop.Top) else rem_sign_below h
  | WithTop.Top => rem_sign_below h
  end.

(** [d] is the interval step's dividend. *)
Definition solve_zic_rem_left (k : Z) (d : interval) (a0 : non_empty) : ZIntervalCongruence.t :=
  if Z.eqb k 0 then ZIntervalCongruence.bottom
  else
    let w := ZIntervalCongruence.meet (`a0) (rem_window k) in
    if ZIntervalCongruence.is_bottomb w then ZIntervalCongruence.bottom
    else (ZInterval.meet d (rem_sign_itv (fst w)),
          ZCongruenceOps.cong_add (snd w) (ZCongruence.mk_cong 0 (Z.abs k) (Z.abs_nonneg k))).

(** A point divisor learns nothing but emptiness, as for [Z.mul], and the
    interval step is run once for both: its dividend is met in, and an empty
    divisor answer is [Bot] — which keeps the step at least as precise as the
    interval step lifted ([impl_backward_zic_rem_le_lift]). Otherwise the
    interval step. *)
Definition impl_backward_zic_rem (a2 a1 a0 : non_empty) : zic_binary_result :=
  match ZInterval.is_singleton (fst (`a1)) with
  | Some k =>
      let p := BackwardRemOps.rem_bwd_pair (ZIntervalCongruenceAPI.to_nb_interval a2)
                 (ZIntervalCongruenceAPI.to_nb_interval a1) (ZIntervalCongruenceAPI.to_nb_interval a0) in
      if ZInterval.non_bottomb (snd p)
      then Backward.pair (zic_operand_result a2 (solve_zic_rem_left k (fst p) a0))
                         (WithBottom.NotBot None)
      else WithBottom.Bot
  | None => impl_backward_zic_of_itv BackwardRemOps.impl_backward_interval_rem a2 a1 a0
  end.

(** * Bitwise operations.

    The operands of a commutative bitwise operation solved as known bits
    ([zic_kb]: the class's met with the interval's common prefix), by [bl]
    for the left one and [bl] swapped for the right, and read back as the
    class of the low known run ([cong_of_kb], best). A contradictory bit is
    the empty relation; one side is tested, the two being empty together. *)
Definition kb_classes (bl : must0_must1 -> must0_must1 -> must0_must1 -> must0_must1)
  (a2 a1 a0 : non_empty) : WithBottom.with_bottom (zcongruence * zcongruence) :=
  let k2 := BitopSplitOps.zic_kb (`a2) in
  let k1 := BitopSplitOps.zic_kb (`a1) in
  let k0 := BitopSplitOps.zic_kb (`a0) in
  let x2 := bl k2 k1 k0 in
  if kb_non_bottomb x2 then WithBottom.NotBot (cong_of_kb x2, cong_of_kb (bl k1 k2 k0))
  else WithBottom.Bot.

(** * [Z.land].

    The interval step, met with a class per operand. A class is per bit only
    in its 2-power part, so the operands are solved as known bits
    ([kb_classes]: [x & y ∈ [2, 3]] knows bit 1), by [kb_backward_land_left]
    (exact there). The meet happens on known bits, before the projection:
    [x & 6 = 2] leaves [x mod 8 ∈ {2, 3}], no class, but with [x] odd it is
    [3].

    Against a point mask [m = 2^k − 1], [x & m] is [x mod 2^k], so
    [x ∈ (γ a0 ∩ [0, m]) + 2^kℤ], as for [Z.rem]. This reads what known bits
    cannot, [a0]'s interval and odd moduli ([a0 = 3 + 6ℤ], [m = 7]: [x ≡ 3]
    mod [8], where known bits give [x] odd), and is met into the class. *)
Definition low_mask_window (m : Z) : ZIntervalCongruence.t :=
  ((WithTop.NotTop 0, WithTop.NotTop m), ZCongruence.top_cong).

(** [m] is [2^k − 1]: [m + 1] is its own lowest set bit. *)
Definition is_low_maskb (m : Z) : bool := (0 <=? m) && (low_mask (Z.succ m) =? Z.succ m).

Definition land_low_mask_class (m : Z) (a0 : non_empty) (c : zcongruence)
  : WithBottom.with_bottom zcongruence :=
  if is_low_maskb m then
    let w := ZIntervalCongruence.meet (`a0) (low_mask_window m) in
    if ZIntervalCongruence.is_bottomb w then WithBottom.Bot
    else cong_meet c (ZCongruenceOps.cong_add (snd w)
           (ZCongruence.mk_cong 0 (low_mask (Z.succ m)) (low_mask_nonneg _)))
  else WithBottom.NotBot c.

(** The class of the operand [&]-ed with [a1]. *)
Definition land_class (a1 a0 : non_empty) (c : zcongruence) : WithBottom.with_bottom zcongruence :=
  match ZInterval.is_singleton (fst (`a1)) with
  | Some m => land_low_mask_class m a0 c
  | None => WithBottom.NotBot c
  end.

Definition land_classes (a2 a1 a0 : non_empty) : WithBottom.with_bottom (zcongruence * zcongruence) :=
  match kb_classes kb_backward_land_left a2 a1 a0 with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot (c2, c1) =>
      match land_class a1 a0 c2, land_class a2 a0 c1 with
      | WithBottom.NotBot c2', WithBottom.NotBot c1' => WithBottom.NotBot (c2', c1')
      | _, _ => WithBottom.Bot
      end
  end.

(** The forward image the result is narrowed by. *)
Definition land_forward (a2 a1 : non_empty) : ZIntervalCongruence.t :=
  BitopSplitOps.zic_land_split_raw (`a2) (`a1).

Definition land_round : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  product_round land_forward ZIntervalBackwardOps.impl_backward_interval_iand land_classes.

(** Rounds are rerun until one learns nothing, at most [land_rounds] more
    times. They need not stop ([Backward.iterate]), and more often without the
    narrowing: [x ∈ (-∞, 2] ∩ 2 + 4ℤ], [x & 6 ≤ 0] walks [x]'s bound down by 8
    forever, where the forward image [x & 6 ∈ [2, 6]] answers [Bot] at once.
    With it, the fixpoint takes at most 4 rounds over 33600 small bounded
    operand triples, and 3 over 191880 half-bounded ones. *)
Definition land_rounds : Fuel.t := 3%fuel.

Definition impl_backward_zic_land : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  Backward.iterate land_rounds land_round.

(** * [Z.lor] / [Z.lxor].

    The round with the known-bits class step only: for [Z.lor] a low mask
    [m = 2^k − 1] fixes only the high part, which a class cannot hold; for
    [Z.lxor], [x = c0 ^ y] is exact on known bits. The rounds' bound is
    [land]'s. *)
Definition lor_forward (a2 a1 : non_empty) : ZIntervalCongruence.t :=
  BitopSplitOps.zic_lor_split_raw (`a2) (`a1).

Definition impl_backward_zic_lor : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  Backward.iterate land_rounds
    (product_round lor_forward ZIntervalBackwardOps.impl_backward_interval_ior
       (kb_classes kb_backward_lor_left)).

Definition lxor_forward (a2 a1 : non_empty) : ZIntervalCongruence.t :=
  BitopSplitOps.zic_lxor_split_raw (`a2) (`a1).

Definition impl_backward_zic_lxor : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  Backward.iterate land_rounds
    (product_round lxor_forward ZIntervalBackwardOps.impl_backward_interval_ixor
       (kb_classes kb_backward_lxor_left)).

(** * [Z.shiftl] / [Z.shiftr].

    Against a singleton count [n] in [[0, shiftl_alloc_limit]],
    [x << n = x · 2^n]: [times], exact, as [mul] against a singleton.
    Otherwise, for both shifts, the interval step, then the class step over
    the counts [l1 + m1·t <= h1]. At non-negative counts [e + m1·t] the class
    is [cong_times_progression_preimage] (left) or
    [cong_div_progression_preimage] (right) at [2^e], ratio [2^m1], best for
    up to [shift_count_fuel + 1] counts; a negative count is the other shift
    ([x << -n = x >> n]), so arbitrary counts split at zero and join. A singleton count ([m1 = 0]) is the one piece, at
    step [1]. A count past the allocation cap, more counts a side than the
    fuel covers, or an unbounded count set, keeps the interval step's
    answer. *)
Definition shift_count_fuel : Fuel.t := 64%fuel.

(** How many counts a side [shift_count_fuel] covers. *)
Definition shift_count_span : Z := 65.

(** The counts [e + m·t <= e + k] fit the fuel and stay under the
    allocation cap: checked before the scan, which would otherwise build
    [2^(e + k)] and drop its work when the fuel runs out. *)
Definition scan_fits (e k m : Z) : bool :=
  (e + k <=? shiftl_alloc_limit) && (k <? m * shift_count_span).

(** The classes over non-negative counts [e + m1·t], [max 1 m1 · t <= k],
    given as [r = (e, k)]. *)
Definition shiftl_nonneg_class (c2 c0 : zcongruence) (r : Z * Z) (m1 : Z)
    (Hm : 0 <= m1 <= shiftl_alloc_limit) : WithBottom.with_bottom zcongruence :=
  let '(e, k) := r in
  match Sumbool.sumbool_of_bool ((0 <=? e) && (e <=? shiftl_alloc_limit)) with
  | left He =>
      if scan_fits e k (Z.max 1 m1) then
        ZCongruenceOps.cong_times_progression_preimage shift_count_fuel c2 c0
          (ZInBits.pow2
             (ZInBits.of_Z e (shift_count_to_int e (ZIntervalCongruenceOps.count_in_range e He))))
          (ZInBits.pow2 (ZInBits.of_Z m1 (shift_count_to_int m1 Hm)))
          (strictly_positive_non_zero _ (ZInBits.pow2_pos _))
          (strictly_positive_non_zero _ (ZInBits.pow2_pos _)) k (Z.max 1 m1)
      else WithBottom.NotBot c2
  | right _ => WithBottom.NotBot c2
  end.

Definition shiftr_nonneg_class (c2 c0 : zcongruence) (r : Z * Z) (m1 : Z)
    (Hm : 0 <= m1 <= shiftl_alloc_limit) : WithBottom.with_bottom zcongruence :=
  let '(e, k) := r in
  match Sumbool.sumbool_of_bool ((0 <=? e) && (e <=? shiftl_alloc_limit)) with
  | left He =>
      if scan_fits e k (Z.max 1 m1) then
        ZCongruenceOps.cong_div_progression_preimage shift_count_fuel c2 c0
          (ZInBits.pow2
             (ZInBits.of_Z e (shift_count_to_int e (ZIntervalCongruenceOps.count_in_range e He))))
          (ZInBits.pow2 (ZInBits.of_Z m1 (shift_count_to_int m1 Hm)))
          (ZInBits.pow2_pos _) (ZInBits.pow2_pos _) k (Z.max 1 m1)
      else WithBottom.NotBot c2
  | right _ => WithBottom.NotBot c2
  end.

(** The greatest member [<= c] of [l1 + m1ℤ], for [l1 <= c]. *)
Definition top_count_below (l1 m1 c : Z) (Hm : 0 <= m1) : Z :=
  match Sumbool.sumbool_of_bool (Z.eqb m1 0) with
  | left _ => l1
  | right Hnz => c - mod_positive (c - l1) m1 (modulus_pos m1 Hm Hnz)
  end.

(** The counts [l1 + m1·t <= h1] cut at zero: the negative ones by their
    magnitudes, from the greatest [hn], then the non-negative ones, each
    side as [(e, k)]. *)
Definition count_split (l1 h1 m1 : Z) (Hm : 0 <= m1) : option (Z * Z) * option (Z * Z) :=
  if 0 <=? l1 then (None, Some (l1, h1 - l1))
  else
    let hn := top_count_below l1 m1 (Z.min h1 (-1)) Hm in
    let lp := hn + m1 in
    (Some (- hn, hn - l1), if (0 <=? lp) && (lp <=? h1) then Some (lp, h1 - lp) else None).

(** Arbitrary counts: [x << -n = x >> n] and back, each side its own
    non-negative class, joined. *)
Definition shiftl_class (c2 c0 : zcongruence) (l1 h1 m1 : Z)
    (Hm : 0 <= m1 <= shiftl_alloc_limit) : WithBottom.with_bottom zcongruence :=
  match count_split l1 h1 m1 (proj1 Hm) with
  | (None, None) => WithBottom.Bot
  | (Some rn, None) => shiftr_nonneg_class c2 c0 rn m1 Hm
  | (None, Some rp) => shiftl_nonneg_class c2 c0 rp m1 Hm
  | (Some rn, Some rp) =>
      WithBottom.join cong_join (shiftr_nonneg_class c2 c0 rn m1 Hm) (shiftl_nonneg_class c2 c0 rp m1 Hm)
  end.

Definition shiftr_class (c2 c0 : zcongruence) (l1 h1 m1 : Z)
    (Hm : 0 <= m1 <= shiftl_alloc_limit) : WithBottom.with_bottom zcongruence :=
  match count_split l1 h1 m1 (proj1 Hm) with
  | (None, None) => WithBottom.Bot
  | (Some rn, None) => shiftl_nonneg_class c2 c0 rn m1 Hm
  | (None, Some rp) => shiftr_nonneg_class c2 c0 rp m1 Hm
  | (Some rn, Some rp) =>
      WithBottom.join cong_join (shiftl_nonneg_class c2 c0 rn m1 Hm) (shiftr_nonneg_class c2 c0 rp m1 Hm)
  end.

Definition shiftl_class_step (a2 a1 a0 : non_empty) : zic_binary_result :=
  match fst (`a1) with
  | (WithTop.NotTop l1, WithTop.NotTop h1) =>
      match Sumbool.sumbool_of_bool ((0 <=? modulus (`a1)) && (modulus (`a1) <=? shiftl_alloc_limit)) with
      | left Hm =>
          left_class_answer a2 (shiftl_class (snd (`a2)) (snd (`a0)) l1 h1 _
            (ZIntervalCongruenceOps.count_in_range _ Hm))
      | right _ => WithBottom.NotBot (None, None)
      end
  | _ => WithBottom.NotBot (None, None)
  end.

Definition shiftl_counts : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  Backward.seq
    (impl_backward_zic_of_itv BackwardShiftOps.impl_backward_interval_shiftl_capped)
    shiftl_class_step.

Definition impl_backward_zic_shiftl (a2 a1 a0 : non_empty) : zic_binary_result :=
  match ZInterval.is_singleton (fst (`a1)) with
  | Some n =>
      match Sumbool.sumbool_of_bool ((0 <=? n) && (n <=? shiftl_alloc_limit)) with
      | left Hn =>
          Backward.pair
            (impl_backward_zic_times
               (ZInBits.pow2
                  (ZInBits.of_Z n (shift_count_to_int n
                     (ZIntervalCongruenceOps.count_in_range n Hn)))) a2 a0)
            (WithBottom.NotBot None)
      | right _ => shiftl_counts a2 a1 a0
      end
  | None => shiftl_counts a2 a1 a0
  end.

(** * [Z.shiftr]: the interval step, then the class step. The forward
    narrowing would add nothing: the interval step already reads every
    image, and the class step the operand's class itself. *)
Definition shiftr_class_step (a2 a1 a0 : non_empty) : zic_binary_result :=
  match fst (`a1) with
  | (WithTop.NotTop l1, WithTop.NotTop h1) =>
      match Sumbool.sumbool_of_bool ((0 <=? modulus (`a1)) && (modulus (`a1) <=? shiftl_alloc_limit)) with
      | left Hm =>
          left_class_answer a2 (shiftr_class (snd (`a2)) (snd (`a0)) l1 h1 _
            (ZIntervalCongruenceOps.count_in_range _ Hm))
      | right _ => WithBottom.NotBot (None, None)
      end
  | _ => WithBottom.NotBot (None, None)
  end.

Definition impl_backward_zic_shiftr : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  Backward.seq
    (impl_backward_zic_of_itv BackwardShiftOps.impl_backward_interval_shiftr_capped)
    shiftr_class_step.

(** * [Z.quot].

    The interval step, then, against a nonzero singleton divisor [k], the
    dividend's class. On [x >= 0] truncation is floor, on [x <= 0] it is
    [cong_quot_preimage_nonpos]; a dividend of one sign keeps that half, one
    across zero joins both. A negative [k] is [x ÷ k = −(x ÷ (−k))]. A divisor
    of [{0}] leaves no pair. *)
Definition quot_class_by (i2 : interval) (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k)
  : WithBottom.with_bottom zcongruence :=
  if ZIntervalCongruenceOps.itv_positive_or_zerob i2
  then ZCongruenceOps.cong_div_preimage_in c2 c0 k Hk
  else if ZIntervalCongruenceOps.itv_negative_or_zerob i2
       then ZCongruenceOps.cong_quot_preimage_nonpos c2 c0 k Hk
       else WithBottom.join cong_join
              (ZCongruenceOps.cong_div_preimage_in c2 c0 k Hk)
              (ZCongruenceOps.cong_quot_preimage_nonpos c2 c0 k Hk).

Definition quot_class_step (a2 a1 a0 : non_empty) : zic_binary_result :=
  match ZInterval.is_singleton (fst (`a1)) with
  | Some k =>
      match Z_lt_dec 0 k with
      | left Hk => left_class_answer a2 (quot_class_by (fst (`a2)) (snd (`a2)) (snd (`a0)) k Hk)
      | right _ =>
          match Z_lt_dec k 0 with
          | left Hk =>
              left_class_answer a2 (quot_class_by (fst (`a2)) (snd (`a2))
                                      (ZCongruenceOps.cong_opp (snd (`a0)))
                                      (- k) (proj2 (Z.opp_pos_neg k) Hk))
          | right _ => WithBottom.Bot
          end
      end
  | None => WithBottom.NotBot (None, None)
  end.

Definition impl_backward_zic_quot : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  Backward.seq (impl_backward_zic_of_itv ZIntervalBackwardOps.impl_backward_interval_quot)
    quot_class_step.

(** * [Z.leb] / [Z.ltb]. *)
Definition solve_zic_leb_left (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  (ZIntervalBackwardOps.solve_leb_left (ZIntervalCongruenceAPI.to_nb_interval a2)
                  (ZIntervalCongruenceAPI.to_nb_interval a1) q0, ZCongruence.top_cong).

Definition solve_zic_leb_right (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  (ZIntervalBackwardOps.solve_leb_right (ZIntervalCongruenceAPI.to_nb_interval a2)
                   (ZIntervalCongruenceAPI.to_nb_interval a1) q0, ZCongruence.top_cong).

(** [Z.ltb c2 c1 = negb (Z.leb c1 c2)], so [<] is [<=] on the swapped
    operands under the abstract negation — mirroring [solve_ltb_*] on
    intervals, with no bound arithmetic and no second congruence rule. *)
Definition solve_zic_ltb_left (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  solve_zic_leb_right a1 a2 (nb_abs_negb q0).

Definition solve_zic_ltb_right (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  solve_zic_leb_left a1 a2 (nb_abs_negb q0).

(** * [Z.eqb].

    [QTrue] asks [c2 = c1]: the operand is met with the other one's whole
    pair, so the classes intersect too. [QTop] learns nothing. [QFalse] learns
    nothing unless the other operand is a point [{x}] — on [nbzic], a point
    interval, maximal reduction having snapped the bounds onto the class — and
    then the backward set is [γ a2 \\ {x}].

    Removing [x] from a progression [{l, l+m, …, h}] changes the best
    abstraction in two ways only.
    - [x] is an endpoint: the bound moves to the next class point. The interval
      domain's [itv_remove_point] moves it by one, and the meet's [reduce]
      snaps it onto the class.
    - [x] is the middle of exactly three points, [{l, l+m, l+2m}]: what is
      left, [{l, l+2m}], is again a class, of modulus [2m], and that is the
      best abstraction. With four points or more an interior hole is lost:
      two members one step apart remain, and any class holding them holds [x].
    Any other [x] leaves the operand unchanged. *)

(** The class [r + 2mℤ] of a congruence of modulus [m]. [cong_join] of the
    two endpoint singletons is the same class, at the price of two [Z.gcd]s
    recovering a modulus the caller already holds; [m + m] rather than
    [2 * m] keeps the literal out of the extracted code. The carrier's
    [0 <= m] discharges the new modulus' obligation, so nothing is tested. *)
Lemma cong_double_nonneg (c : ZCongruence.zcongruence) :
  0 <= snd (`c) + snd (`c).
Proof. have H := proj2_sig c. cbn [snd proj1_sig] in H. lia. Qed.

Definition cong_double (c : ZCongruence.zcongruence) (r : Z)
  : ZCongruence.zcongruence :=
  ZCongruence.mk_cong r (snd (`c) + snd (`c)) (cong_double_nonneg c).

(** The three-point test. [l + m = x] and [x + m = h] say [x] is the middle
    of [{l, l+m, l+2m}] without ever forming [2 * m]; [0 < m] rules out the
    degenerate [l = x = h]. The modulus test comes first, being the one that
    fails on a point operand. *)
Definition three_pointb (m l x h : Z) : bool :=
  (0 <? m) && (l + m =? x) && (x + m =? h).

(** [QFalse] against the point [x]: the doubled class directly on the
    three-point shape, otherwise the interval minus the point, whose moved
    bound the meet snaps onto the class. *)
Definition eqb_refine_qfalse (a2 : ZIntervalCongruence.t) (x : Z) : zic_refinement :=
  let hull := Meet (ZInterval.itv_remove_point (fst a2) x, ZCongruence.top_cong) in
  match lo a2, hi a2 with
  | WithTop.NotTop l, WithTop.NotTop h =>
      if three_pointb (modulus a2) l x h
      then Refined ((WithTop.NotTop l, WithTop.NotTop h), cong_double (snd a2) l)
      else hull
  | _, _ => hull
  end.

(** The two [QBottom] branches are unreachable through [nb_quadrivalent]; they
    meet with the canonical [bottom], so the function stays sound on a raw
    [quadrivalent]. *)
Definition eqb_refine_left (a2 a1 : ZIntervalCongruence.t) (q0 : quadrivalent)
  : zic_refinement :=
  match q0 with
  | QTrue   => Meet a1
  | QFalse  => match ZInterval.is_singleton (fst a1) with
               | Some x => eqb_refine_qfalse a2 x
               | None   => Keep
               end
  | QTop    => Keep
  | QBottom => Meet ZIntervalCongruence.bottom
  end.

End Private.

#[local] Definition solve_zic_add_left := Private.solve_zic_add_left.
#[local] Definition solve_zic_add_right := Private.solve_zic_add_right.
#[local] Definition solve_zic_sub_left := Private.solve_zic_sub_left.
#[local] Definition solve_zic_sub_right := Private.solve_zic_sub_right.
#[local] Definition impl_backward_zic_times := Private.impl_backward_zic_times.
#[local] Definition impl_backward_zic_mul := Private.impl_backward_zic_mul.
#[local] Definition impl_backward_zic_rem := Private.impl_backward_zic_rem.
#[local] Definition is_low_maskb := Private.is_low_maskb.
#[local] Definition impl_backward_zic_land := Private.impl_backward_zic_land.
#[local] Definition impl_backward_zic_lor := Private.impl_backward_zic_lor.
#[local] Definition impl_backward_zic_lxor := Private.impl_backward_zic_lxor.
#[local] Definition impl_backward_zic_shiftl := Private.impl_backward_zic_shiftl.
#[local] Definition impl_backward_zic_shiftr := Private.impl_backward_zic_shiftr.
#[local] Definition impl_backward_zic_quot := Private.impl_backward_zic_quot.
#[local] Definition solve_zic_leb_left := Private.solve_zic_leb_left.
#[local] Definition solve_zic_leb_right := Private.solve_zic_leb_right.
#[local] Definition solve_zic_ltb_left := Private.solve_zic_ltb_left.
#[local] Definition solve_zic_ltb_right := Private.solve_zic_ltb_right.
#[local] Definition eqb_refine_left := Private.eqb_refine_left.
