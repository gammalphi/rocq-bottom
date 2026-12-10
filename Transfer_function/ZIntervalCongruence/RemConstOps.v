(** * RemConstOps.v - [Z.rem] by a constant divisor on interval x
    congruence: the hull of the residues of a progression.

    [mod_walk_min t n s b] is [min_{0 <= k < t} (b + k s) mod n], for
    [0 <= b, s < n]: with [b = x mod n] and [s = m mod n], the least
    residue mod [n] of [[x, x + (t-1) m] ∩ (x + m ℤ)], hence the low bound
    of [Z.rem _ n] on a non-negative dividend. It runs Euclid on the
    modulus. Climbing by [s <= n/2], the
    walk wraps at [n]; its minimum is [b] or a value just past a wrap, and
    those values form a walk modulo [s]. Climbing by [s > n/2] is falling
    by [n - s]: the minimum is the last value or one just before a wrap,
    a walk modulo [n - s]. Either way the modulus at least halves, so
    the depth is [O(log n)]; the recursion is on an [Acc] proof, which
    erases. The walk is proved in [ModWalkTheory.v], the hull in
    [RemTheory.v]. *)

From Stdlib Require Import ZArith Zwf Lia ssreflect.
From FastExtraction Require Import ZPrimitives.
Require Import
  AbstractionCombination ZInterval ZCongruence ZIntervalCongruence
  Transfer_function.ZInterval.ZIntervalOps.

Open Scope Z_scope.

(** The helpers live in [Private], the interface below it: callers name
    [RemConstOps.hull]; the theory files [Import RemConstOps.Private]. *)
Module Private.

Lemma mod_walk_up_ne0 (n s : Z) : (0 <? s) = true -> (s <=? n - s) = true -> n <> 0.
Proof. move=> /Z.ltb_lt ? /Z.leb_le ?. lia. Qed.

Lemma mod_walk_up_wf (n s : Z) : (0 <? s) = true -> (s <=? n - s) = true -> Zwf 0 s n.
Proof. move=> /Z.ltb_lt ? /Z.leb_le ?. rewrite /Zwf. lia. Qed.

Lemma mod_walk_s_pos (s : Z) : (0 <? s) = true -> 0 < s.
Proof. by move=> /Z.ltb_lt. Qed.

Lemma mod_walk_down_n (n s : Z) : (0 <? s) = true -> s < n -> 0 < n.
Proof. move=> /Z.ltb_lt ? ?. lia. Qed.

Lemma mod_walk_down_d (n s : Z) : s < n -> 0 < n - s.
Proof. lia. Qed.

Lemma mod_walk_down_wf (n s : Z) : (0 <? s) = true -> s < n -> Zwf 0 (n - s) n.
Proof. move=> /Z.ltb_lt ? ?. rewrite /Zwf. lia. Qed.

Lemma mod_positive_lt (x y : Z) (Hy : 0 < y) : mod_positive x y Hy < y.
Proof. rewrite /mod_positive. have := Z.mod_pos_bound x y Hy. lia. Qed.

Fixpoint mod_walk_min_acc (t n s b : Z) (Hsn : s < n) (ACC : Acc (Zwf 0) n)
  {struct ACC} : Z :=
  match Sumbool.sumbool_of_bool (0 <? s) with
  | right _ => b
  | left Hs =>
      match Sumbool.sumbool_of_bool (s <=? n - s) with
      | left Hup =>
          let j := fdiv_non_zero (b + (t - 1) * s) n (mod_walk_up_ne0 n s Hs Hup) in
          if j <=? 0 then b
          else Z.min b
                 (mod_walk_min_acc j s (mod_positive (- n) s (mod_walk_s_pos s Hs))
                    (mod_positive (b - n) s (mod_walk_s_pos s Hs))
                    (mod_positive_lt (- n) s (mod_walk_s_pos s Hs))
                    (Acc_inv ACC (mod_walk_up_wf n s Hs Hup)))
      | right _ =>
          let d := n - s in
          let last := mod_positive (b + (t - 1) * s) n (mod_walk_down_n n s Hs Hsn) in
          if t * d <=? b then last
          else Z.min last
                 (mod_walk_min_acc
                    (fdiv_non_zero (t * d - 1 - b) n
                       (not_eq_sym (Z.lt_neq _ _ (mod_walk_down_n n s Hs Hsn))) + 1)
                    d (mod_positive n d (mod_walk_down_d n s Hsn))
                    (mod_positive b d (mod_walk_down_d n s Hsn))
                    (mod_positive_lt n d (mod_walk_down_d n s Hsn))
                    (Acc_inv ACC (mod_walk_down_wf n s Hs Hsn)))
      end
  end.

(** The [Acc] proof is never inspected; [Acc_intro_generator] only lets
    [vm_compute] unfold the recursion. *)
Definition mod_walk_min (t n s b : Z) (Hsn : s < n) : Z :=
  mod_walk_min_acc t n s b Hsn (Acc_intro_generator 64 (Zwf_well_founded 0) n).

Lemma mod_walk_mirror_lt (n s : Z) : 0 < n -> s < n -> (if 0 <? s then n - s else 0) < n.
Proof. case: (Z.ltb_spec 0 s); lia. Qed.

(** The maximum is the minimum of the mirrored walk [n - 1 - _]. *)
Definition mod_walk_max (t n s b : Z) (Hn : 0 < n) (Hsn : s < n) : Z :=
  n - 1 - mod_walk_min t n (if 0 <? s then n - s else 0) (n - 1 - b)
                       (mod_walk_mirror_lt n s Hn Hsn).

(** The least member [>= 0] of [r + m ℤ]. *)
Definition prog_start (r m : Z) : Z :=
  match Sumbool.sumbool_of_bool (0 <? m) with
  | left Hm => mod_positive r m (proj1 (Z.ltb_lt 0 m) Hm)
  | right _ => r
  end.

(** How many members [x0 + k m] lie below [h]; with no bound, [N] is a
    full period of the residues mod [N]. *)
Definition prog_count (x0 m : Z) (h : WithTop.with_top Z) (N : Z) : Z :=
  match h with
  | WithTop.Top => N
  | WithTop.NotTop h =>
      match Sumbool.sumbool_of_bool (0 <? m) with
      | left Hm => fdiv_non_zero (h - x0) m
                     (not_eq_sym (Z.lt_neq _ _ (proj1 (Z.ltb_lt 0 m) Hm))) + 1
      | right _ => 1
      end
  end.

(** A non-negative dividend from [x0] up to [h2]: [Z.rem x n = x mod N]. *)
Definition hull_nonneg (x0 m2 : Z) (h2 : WithTop.with_top Z) (N : Z) (HN : 0 < N)
  : interval :=
  let s := mod_positive m2 N HN in
  let t := prog_count x0 m2 h2 N in
  let b := mod_positive x0 N HN in
  (WithTop.NotTop (mod_walk_min t N s b (mod_positive_lt m2 N HN)),
   WithTop.NotTop (mod_walk_max t N s b HN (mod_positive_lt m2 N HN))).

(** A non-positive dividend: [Z.rem x n = - ((- x) mod N)], the mirrored
    progression from [y0] up to [- l2]. *)
Definition hull_nonpos (y0 m2 : Z) (l2 : WithTop.with_top Z) (N : Z) (HN : 0 < N)
  : interval :=
  let s := mod_positive m2 N HN in
  let t := prog_count y0 m2 (ZIntervalOps.bound_opp l2) N in
  let b := mod_positive y0 N HN in
  (WithTop.NotTop (- mod_walk_max t N s b HN (mod_positive_lt m2 N HN)),
   WithTop.NotTop (- mod_walk_min t N s b (mod_positive_lt m2 N HN))).

(** Across zero: the low bound from the non-positive half, the high one
    from the non-negative half, each starting at its member nearest zero. *)
Definition hull_mixed (r2 m2 : Z) (l2 h2 : WithTop.with_top Z) (N : Z) (HN : 0 < N)
  : interval :=
  let s := mod_positive m2 N HN in
  let x0 := prog_start r2 m2 in
  let y0 := prog_start (- r2) m2 in
  (WithTop.NotTop (- mod_walk_max (prog_count y0 m2 (ZIntervalOps.bound_opp l2) N) N s
                                  (mod_positive y0 N HN) HN (mod_positive_lt m2 N HN)),
   WithTop.NotTop (mod_walk_max (prog_count x0 m2 h2 N) N s
                                (mod_positive x0 N HN) HN (mod_positive_lt m2 N HN))).

Definition hull_below (r2 m2 : Z) (l2 h2 : WithTop.with_top Z) (N : Z) (HN : 0 < N)
  : interval :=
  match h2 with
  | WithTop.NotTop h =>
      if h <=? 0 then hull_nonpos (- h) m2 l2 N HN
      else hull_mixed r2 m2 l2 h2 N HN
  | WithTop.Top => hull_mixed r2 m2 l2 h2 N HN
  end.

(** [Z.rem _ n] on a reduced dividend, [N = |n|]: the hull of its
    residues, exactly. A finite bound of a reduced pair is a member, so it
    starts its half; an infinite one leaves [prog_start] to find it. *)
Definition hull (a2 : ZIntervalCongruence.t) (N : Z) (HN : 0 < N) : interval :=
  let '((l2, h2), c2) := a2 in
  let '(r2, m2) := proj1_sig c2 in
  match l2 with
  | WithTop.NotTop l =>
      if 0 <=? l then hull_nonneg l m2 h2 N HN
      else hull_below r2 m2 l2 h2 N HN
  | WithTop.Top => hull_below r2 m2 l2 h2 N HN
  end.

End Private.

#[local] Definition hull := Private.hull.
