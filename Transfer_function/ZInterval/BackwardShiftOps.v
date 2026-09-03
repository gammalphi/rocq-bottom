(** BackwardShiftOps.v - Computational backward (refinement) transfer functions
   for [Z.shiftl] and [Z.shiftr] on the ZInterval single-value abstraction.
   This is the executable core, extracted 1:1 to OCaml; the proofs are in
   [ShiftBackwardTheory.v].

    Unlike backward [Z.mul], this one carries **no fuel and runs no scan**:
    both refinements are closed form. The reason is that a count
    [n] is feasible exactly when the preimage of [i0] at [n] meets [i2], and
    that meet's bound comparisons split into five half-lines in [n], each
    solved by one [Z.log2]

    Three of the five constrain a left shift ([0 <= n]) and two a right shift;
    the right-shift side has no divisibility condition, because a right-shift
    preimage is a full block and is never empty. The forward direction's
    section header in [ZIntervalOps.v] has the rest of the background. *)

From Stdlib Require Import ZArith Lia.
Require Import
  base                       (* the [`x] notation for [proj1_sig] *)
  AbstractionCombination
  Primitives                 (* [fdiv_non_zero] / [cdiv_non_zero], for shift *)
  ZInterval.                 (* [bound_succ] / [bound_pred] *)
Require Import Transfer_function.ZInterval.ZIntervalOps.   (* [interval_opp] *)
Require Import Transfer_function.ZInterval.BackwardInterface.

Open Scope Z_scope.


(** Smallest [e >= 0] with [b <= 2^e].

    The test is [Z_lt_le_dec] rather than [b <=? 1] so that the branch carries
    its own proof: [1 < b] gives [0 < b - 1] on the nose, which is what
    [log2_positive] wants. The comparison is the same one at run time — the
    [sumbool] is realized as [bool] — but the positivity is now established
    statically instead of re-tested inside a clamp. *)
Definition log2_ge (b : Z) : Z :=
  match Z_lt_le_dec 1 b with
  | left Hb => log2_positive (b - 1) ltac:(lia) + 1
  | right _ => 0
  end.

(** [X * 2^e <= Y] as a region of exponents [e]. [X] is read as a *lower*
    bound and [Y] as an *upper* one, so [Top] means -inf resp. +inf and either
    makes the constraint vacuous. Each sign of [X] puts the bound on a
    different side: a positive [X] caps [e], a negative one floors it. *)
Definition pow_le_region (X Y : WithTop.with_top Z) : interval :=
  match X, Y with
  | WithTop.Top, _ | _, WithTop.Top => itv_top
  | WithTop.NotTop x, WithTop.NotTop y =>
      match Z_lt_le_dec 0 x with
      | left Hx =>
          match Z_lt_le_dec y x with
          | left _ => ZInterval.bottom
          | right Hxy =>
              (WithTop.Top,
               WithTop.NotTop
                 (log2_positive (fdiv_non_zero y x ltac:(lia))
                    ltac:(unfold fdiv_non_zero; apply Z.div_str_pos; lia)))
          end
      | right Hx =>
          match Z_lt_le_dec x 0 with
          | left Hx' =>
              if x <=? y then itv_top
              else (WithTop.NotTop (log2_ge (cdiv_non_zero y x ltac:(lia))), WithTop.Top)
          | right _ => if y <? 0 then ZInterval.bottom else itv_top
          end
      end
  end.

(** [Y <= X * 2^e], the mirror. *)
Definition pow_ge_region (X Y : WithTop.with_top Z) : interval :=
  match X, Y with
  | WithTop.Top, _ | _, WithTop.Top => itv_top
  | WithTop.NotTop x, WithTop.NotTop y =>
      match Z_lt_le_dec 0 x with
      | left Hx =>
          if y <=? 0 then itv_top
          else (WithTop.NotTop (log2_ge (cdiv_non_zero y x ltac:(lia))), WithTop.Top)
      | right Hx =>
          match Z_lt_le_dec x 0 with
          | left Hx' =>
              let d := fdiv_non_zero y x ltac:(lia) in
              match Z_lt_le_dec d 1 with
              | left _ => ZInterval.bottom
              | right Hd =>
                  (WithTop.Top, WithTop.NotTop (log2_positive d ltac:(lia)))
              end
          | right _ => if 0 <? y then ZInterval.bottom else itv_top
          end
      end
  end.

(** Some multiple of [2^e] lies in [i0]. Vacuous when [i0] straddles zero
    ([0] is a multiple of every [2^e]) or is unbounded on either side;
    otherwise it caps [e] at the highest bit where [l - 1] and [h] differ,
    which is the same highest-differing-bit idiom [max_lor_free] uses. *)
Definition pow_dvd_region (L0 H0 : WithTop.with_top Z) : interval :=
  match L0, H0 with
  | WithTop.Top, _ | _, WithTop.Top => itv_top
  | WithTop.NotTop l, WithTop.NotTop h =>
      if andb (l <=? 0) (0 <=? h) then itv_top
      else let d := Z.lxor (l - 1) h in
           match Z_lt_le_dec 0 d with
           | left H => (WithTop.Top, WithTop.NotTop (log2_positive d H))
           | right _ => (WithTop.Top, WithTop.NotTop 0)
           end
  end.

(** [Z.lxor (l-1) h] can be zero (adjacent bounds) or negative (a bound
    straddling the other side of zero), so the test cannot be eliminated — but
    it is the branch, and the surviving [Z.log2] carries its precondition.
    [Z.log2] answers [0] on the other side, which is what the [right] branch
    returns; [pow_dvd_region_E] in [ShiftBackwardTheory.v] says so. *)

Definition shiftl_count_nonneg (i2 i0 : interval) : interval :=
  ZInterval.meet (WithTop.NotTop 0, WithTop.Top)
    (ZInterval.meet (pow_le_region (fst i2) (snd i0))
      (ZInterval.meet (pow_ge_region (snd i2) (fst i0))
                      (pow_dvd_region (fst i0) (snd i0)))).

(** The right-shift half, in [k = -n >= 1]. No divisibility condition: a
    right-shift preimage is a full block and is never empty. *)
Definition shiftl_count_neg_k (i2 i0 : interval) : interval :=
  ZInterval.meet (WithTop.NotTop 1, WithTop.Top)
    (ZInterval.meet (pow_le_region (fst i0) (snd i2))
                    (pow_ge_region (bound_succ (snd i0)) (bound_succ (fst i2)))).

(** The feasible counts of each sign, as intervals: the left-shift half in
    [n] directly, the right-shift half computed in [k = -n] and negated. Each
    is *exact* for its side of the split, which is what lets the refinement
    below meet inside each half and join afterwards. *)
Definition shiftl_count_pos_side (i2 i0 : interval) : interval :=
  shiftl_count_nonneg i2 i0.

Definition shiftl_count_neg_side (i2 i0 : interval) : interval :=
  interval_opp (shiftl_count_neg_k i2 i0).

(** The preimage endpoints at a finite count. [- Z.shiftr (- l) n] is the
    *ceiling* of [l / 2^n] when [n >= 0] and [l * 2^(-n)] when [n < 0] — the
    same expression at both signs, which is why the low end needs no case
    split and the high end does. *)
Definition shiftl_pre_lo (l n : Z) : Z := - Z.shiftr (- l) n.
Definition shiftl_pre_hi (h n : Z) : Z :=
  if 0 <=? n then Z.shiftr h n else Z.shiftl (h + 1) (- n) - 1.

Definition shiftl_value_lo (L0 : WithTop.with_top Z) (C : interval) : WithTop.with_top Z :=
  match L0 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop l =>
      if l =? 0 then WithTop.NotTop 0
      else if 0 <? l
        then match snd C with
             | WithTop.Top => WithTop.NotTop 1
             | WithTop.NotTop n => WithTop.NotTop (shiftl_pre_lo l n)
             end
        else match fst C with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n => WithTop.NotTop (shiftl_pre_lo l n)
             end
  end.

Definition shiftl_value_hi (H0 : WithTop.with_top Z) (C : interval) : WithTop.with_top Z :=
  match H0 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop h =>
      if 0 <=? h
        then match fst C with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n => WithTop.NotTop (shiftl_pre_hi h n)
             end
        else match snd C with
             | WithTop.Top => WithTop.NotTop (-1)
             | WithTop.NotTop n => WithTop.NotTop (shiftl_pre_hi h n)
             end
  end.

(** The value contribution of one sign half of the count. [C] here is a
    *half*, whose γ is exactly that half's feasible counts, so its two corners
    are feasible and the two-corner formula is attained.

    The empty case meets [i2] with [bottom] rather than returning [bottom]
    outright, so that the result is a meet with [i2] on *every* branch. The
    backward interface asks unconditionally that a refinement not grow its
    operand ([impl_backward_itv]'s [HleL]), and a bare [bottom] does not
    satisfy that -- [(1,0)] is not below [[5,10]]. Both are γ-empty, so
    nothing about the answer changes. *)
Definition shiftl_value_half (i2 i0 C : interval) : interval :=
  ZInterval.meet i2
    (if ZInterval.non_bottomb C
     then (shiftl_value_lo (fst i0) C, shiftl_value_hi (snd i0) C)
     else ZInterval.bottom).

(** The count refinement. The meet with the incoming count happens *inside*
    each sign half and the join comes after, exactly as
    [interval_quot_solve_divisor_split] does and for the same reason: each
    half is then the meet of two exact things, hence exact, and
    [join_possibly_bottom_most_precise] needs nothing else. Meeting after the
    join would need the feasible set's convexity as a separate argument. *)
Definition shiftl_count_refine (i2 i1 i0 : interval) : interval :=
  ZInterval.join_possibly_bottom
    (ZInterval.meet i1 (shiftl_count_pos_side i2 i0))
    (ZInterval.meet i1 (shiftl_count_neg_side i2 i0)).

Definition backward_interval_shiftl_count (i2 i1 i0 : nb_interval) : interval :=
  shiftl_count_refine (`i2) (`i1) (`i0).

(** The value refinement, per sign half and joined afterwards — the same
    shape as the count refinement above, and for the same reason: within a
    half the count interval is exact, so [itv_meet_is_alpha_covered] applies
    directly and no reasoning about the join's corners is needed. *)
Definition shiftl_value_refine (i2 i1 i0 : interval) : interval :=
  ZInterval.join_possibly_bottom
    (shiftl_value_half i2 i0 (ZInterval.meet i1 (shiftl_count_pos_side i2 i0)))
    (shiftl_value_half i2 i0 (ZInterval.meet i1 (shiftl_count_neg_side i2 i0))).

Definition backward_interval_shiftl_value (i2 i1 i0 : nb_interval) : interval :=
  shiftl_value_refine (`i2) (`i1) (`i0).

(** * Backward [Z.shiftr].

    [Z.shiftr c n] *is* [Z.shiftl c (- n)] — Rocq's definition, not a lemma —
    so both refinements are the left-shift ones run on the negated count. The
    count answer comes back in the negated variable and is negated again;
    the value answer needs no adjustment, since the value operand is not the
    one that moved. *)
Definition backward_interval_shiftr_count (i2 i1 i0 : nb_interval) : interval :=
  interval_opp (shiftl_count_refine (`i2) (interval_opp (`i1)) (`i0)).

Definition backward_interval_shiftr_value (i2 i1 i0 : nb_interval) : interval :=
  shiftl_value_refine (`i2) (interval_opp (`i1)) (`i0).

(** * The extracted refinements: the same endpoints, count capped.

    [shiftl_pre_lo] and [shiftl_pre_hi] above are the mathematics; they are
    not runnable — they shift a value bound *by* a bound of the count
    interval, and zarith raises on a large one. The capped endpoints below are
    those expressions with the count dispatched to [shiftl_positive_or_zero] /
    [shiftr_positive_or_zero] — nothing that can raise — and a fallback used
    when it is out of range.

    Both endpoints were already split on the sign of [n] ([shiftl_pre_hi]
    visibly, [shiftl_pre_lo] because [Z.shiftr x (- k)] is [Z.shiftl x k]), so
    each branch has the primitive it needs and only the magnitude test is new.
    The sign picks the *opposite* direction from the forward case: inverting
    [x << n] shifts back by [n], so [0 <= n] is a right shift, capped at
    [z_to_int_limit], and [n < 0] a left shift capped at [shiftl_alloc_limit].
    Hence the exactness condition is [ShiftTheory.bound_in_shiftr_range].

    Each endpoint therefore takes two fallbacks. [fallback_lshift] is the
    branch's own unbounded-count answer ([Top], or the sign fixpoints [1] and
    [-1]); [fallback_rshift] is the sharper [shiftl_pre_{lo,hi}_at_limit], the
    endpoint at [z_to_int_limit]. [ZIntervalOps.v] argues how sharp both are.

    The count refinement is untouched: it is built from [Z.log2] and division
    and never shifts. *)
Definition shiftl_pre_lo_at_limit (l : Z) : Z :=
  - shiftr_positive_or_zero (- l) z_to_int_limit (ltac:(unfold z_to_int_limit; lia)).

Definition shiftl_pre_hi_at_limit (h : Z) : Z :=
  shiftr_positive_or_zero h z_to_int_limit (ltac:(unfold z_to_int_limit; lia)).

Definition shiftl_pre_lo_capped (l n : Z)
  (fallback_lshift fallback_rshift : WithTop.with_top Z) : WithTop.with_top Z :=
  match Z_le_dec 0 n with
  | left Hnn =>
      match Z_le_dec n z_to_int_limit with
      | left Hlim => WithTop.NotTop (- shiftr_positive_or_zero (- l) n (conj Hnn Hlim))
      | right _ => fallback_rshift
      end
  | right Hneg =>
      match Z_le_dec (- n) shiftl_alloc_limit with
      | left Hlim =>
          WithTop.NotTop
            (- shiftl_positive_or_zero (- l) (- n) (conj (not_nonneg_opp_nonneg n Hneg) Hlim))
      | right _ => fallback_lshift
      end
  end.

Definition shiftl_pre_hi_capped (h n : Z)
  (fallback_lshift fallback_rshift : WithTop.with_top Z) : WithTop.with_top Z :=
  match Z_le_dec 0 n with
  | left Hnn =>
      match Z_le_dec n z_to_int_limit with
      | left Hlim => WithTop.NotTop (shiftr_positive_or_zero h n (conj Hnn Hlim))
      | right _ => fallback_rshift
      end
  | right Hneg =>
      match Z_le_dec (- n) shiftl_alloc_limit with
      | left Hlim =>
          WithTop.NotTop
            (shiftl_positive_or_zero (h + 1) (- n)
               (conj (not_nonneg_opp_nonneg n Hneg) Hlim) - 1)
      | right _ => fallback_lshift
      end
  end.

Definition shiftl_value_lo_capped (L0 : WithTop.with_top Z) (C : interval)
  : WithTop.with_top Z :=
  match L0 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop l =>
      if l =? 0 then WithTop.NotTop 0
      else if 0 <? l
        then match snd C with
             | WithTop.Top => WithTop.NotTop 1
             | WithTop.NotTop n =>
                 shiftl_pre_lo_capped l n (WithTop.NotTop 1) (WithTop.NotTop 1)
             end
        else match fst C with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n =>
                 shiftl_pre_lo_capped l n WithTop.Top
                   (WithTop.NotTop (shiftl_pre_lo_at_limit l))
             end
  end.

Definition shiftl_value_hi_capped (H0 : WithTop.with_top Z) (C : interval)
  : WithTop.with_top Z :=
  match H0 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop h =>
      if 0 <=? h
        then match fst C with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n =>
                 shiftl_pre_hi_capped h n WithTop.Top
                   (WithTop.NotTop (shiftl_pre_hi_at_limit h))
             end
        else match snd C with
             | WithTop.Top => WithTop.NotTop (-1)
             | WithTop.NotTop n =>
                 shiftl_pre_hi_capped h n (WithTop.NotTop (-1)) (WithTop.NotTop (-1))
             end
  end.

Definition shiftl_value_half_capped (i2 i0 C : interval) : interval :=
  ZInterval.meet i2
    (if ZInterval.non_bottomb C
     then (shiftl_value_lo_capped (fst i0) C, shiftl_value_hi_capped (snd i0) C)
     else ZInterval.bottom).

Definition shiftl_value_refine_capped (i2 i1 i0 : interval) : interval :=
  ZInterval.join_possibly_bottom
    (shiftl_value_half_capped i2 i0 (ZInterval.meet i1 (shiftl_count_pos_side i2 i0)))
    (shiftl_value_half_capped i2 i0 (ZInterval.meet i1 (shiftl_count_neg_side i2 i0))).

Definition backward_interval_shiftl_value_capped (i2 i1 i0 : nb_interval)
  : interval := shiftl_value_refine_capped (`i2) (`i1) (`i0).

Definition backward_interval_shiftr_value_capped (i2 i1 i0 : nb_interval)
  : interval := shiftl_value_refine_capped (`i2) (interval_opp (`i1)) (`i0).

(** * Packaging.

    Through [impl_backward_itv] and not [impl_backward_itv_solve]: both
    answers are joins of meets rather than a single meet with a solve set,
    which is the fork the interface's own comment describes. Operand order is
    the file's: [left] is the value, [right] the count. *)
Definition impl_backward_interval_shiftl_unopt :=
  impl_backward_itv backward_interval_shiftl_value backward_interval_shiftl_count.

Definition impl_backward_interval_shiftr_unopt :=
  impl_backward_itv backward_interval_shiftr_value backward_interval_shiftr_count.

(** The extracted pair, which computes the two count halves **once** and builds
    both refinements from them. Same move as [impl_backward_interval_quot]
    above, and the same reason: the value refinement's [C] argument *is* the
    count refinement, so computing the two independently evaluates
    [shiftl_count_pos_side] / [_neg_side] — three [pow_*_region]s, each a
    [Z.log2] or a division — and their meets with the count operand twice
    over.

    Equal to [_unopt] on the nose ([impl_backward_interval_shift{l,r}_eq],
    [ShiftBackwardTheory.v]): there is no dispatch to line up, only two [let]s,
    so the two sides are the same term. *)
Definition impl_backward_interval_shiftl (i2 i1 i0 : nb_interval)
  : itv_binary_result :=
  let Cp := ZInterval.meet (`i1) (shiftl_count_pos_side (`i2) (`i0)) in
  let Cn := ZInterval.meet (`i1) (shiftl_count_neg_side (`i2) (`i0)) in
  hoist_itv i2 i1
    (ZInterval.join_possibly_bottom
       (shiftl_value_half (`i2) (`i0) Cp)
       (shiftl_value_half (`i2) (`i0) Cn))
    (ZInterval.join_possibly_bottom Cp Cn).

(** [Z.shiftr c n] is [Z.shiftl c (- n)], so the count operand arrives negated
    and the count answer is negated back — the value operand did not move. *)
Definition impl_backward_interval_shiftr (i2 i1 i0 : nb_interval)
  : itv_binary_result :=
  let k := interval_opp (`i1) in
  let Cp := ZInterval.meet k (shiftl_count_pos_side (`i2) (`i0)) in
  let Cn := ZInterval.meet k (shiftl_count_neg_side (`i2) (`i0)) in
  hoist_itv i2 i1
    (ZInterval.join_possibly_bottom
       (shiftl_value_half (`i2) (`i0) Cp)
       (shiftl_value_half (`i2) (`i0) Cn))
    (interval_opp (ZInterval.join_possibly_bottom Cp Cn)).

(** The capped pair, and what [ZIntervalTransferAPI.Backward.shiftl] / [shiftr] are. Same shape as
    the two above with [shiftl_value_half_capped] in place of
    [shiftl_value_half]; the count side is shared unchanged. *)
Definition impl_backward_interval_shiftl_capped_unopt :=
  impl_backward_itv backward_interval_shiftl_value_capped
                    backward_interval_shiftl_count.

Definition impl_backward_interval_shiftr_capped_unopt :=
  impl_backward_itv backward_interval_shiftr_value_capped
                    backward_interval_shiftr_count.

Definition impl_backward_interval_shiftl_capped (i2 i1 i0 : nb_interval)
  : itv_binary_result :=
  let Cp := ZInterval.meet (`i1) (shiftl_count_pos_side (`i2) (`i0)) in
  let Cn := ZInterval.meet (`i1) (shiftl_count_neg_side (`i2) (`i0)) in
  hoist_itv i2 i1
    (ZInterval.join_possibly_bottom
       (shiftl_value_half_capped (`i2) (`i0) Cp)
       (shiftl_value_half_capped (`i2) (`i0) Cn))
    (ZInterval.join_possibly_bottom Cp Cn).

Definition impl_backward_interval_shiftr_capped (i2 i1 i0 : nb_interval)
  : itv_binary_result :=
  let k := interval_opp (`i1) in
  let Cp := ZInterval.meet k (shiftl_count_pos_side (`i2) (`i0)) in
  let Cn := ZInterval.meet k (shiftl_count_neg_side (`i2) (`i0)) in
  hoist_itv i2 i1
    (ZInterval.join_possibly_bottom
       (shiftl_value_half_capped (`i2) (`i0) Cp)
       (shiftl_value_half_capped (`i2) (`i0) Cn))
    (interval_opp (ZInterval.join_possibly_bottom Cp Cn)).
