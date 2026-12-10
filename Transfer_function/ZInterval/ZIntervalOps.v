(* ZIntervalOps.v - Computational forward transfer functions for the
   ZInterval single-value abstraction. This is the executable core,
   destined to be extracted 1:1 to OCaml. Their proofs are in the matching
   [*Theory.v] files of this directory. The backward (refinement) transfer
   functions are in [ZIntervalBackwardOps.v].

   The file is split for size: the bitwise triple (lnot, lor, land, lxor) is
   in [BitwiseOps.v] and forward rem in [RemOps.v]. The sections below are
   opp, add_const, add/sub, mul, shiftl/shiftr, quot, leb/ltb and eqb.

   STATUS: opp (OppTheory), add, sub (AddTheory), mul (MulTheory),
   quot (QuotTheory), le, lt (LeTheory), eqb (EqbTheory),
   shiftl, shiftr (ShiftTheory). *)

From Stdlib Require Import ZArith Lia.
From FastExtraction Require Import ZPrimitives.   (* [quot_non_zero], for quot *)
Require Import
  Abstraction AbstractionCombination
  Quadrivalent
  ZInterval.
Require Import Transfer_function.Quadrivalent.QuadrivalentOps. (* [abs_negb], for ltb *)

Open Scope Z_scope.

Module Private.

(** * Z.opp. See [OppTheory.v]. *)

Definition bound_opp (b : WithTop.with_top Z) : WithTop.with_top Z :=
  match b with WithTop.Top => WithTop.Top | WithTop.NotTop z => WithTop.NotTop (-z) end.

Definition interval_opp (i : interval) : interval :=
  let (l, h) := i in (bound_opp h, bound_opp l).

(** * Adding a constant to an interval. See [AddTheory.v].  *)

Definition add_const_bound (K : Z) (b : WithTop.with_top Z) : WithTop.with_top Z :=
  match b with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop z => WithTop.NotTop (z + K)
  end.

Definition itv_add_const (K : Z) (i : interval) : interval :=
  (add_const_bound K (fst i), add_const_bound K (snd i)).

(** Magnitude lower bound of a single-signed interval: [Some B] guarantees
    [0 < B <= Z.abs c] for every [c] in the interval. *)
Definition itv_abs_min (i : interval) : option Z :=
  match i with
  | (WithTop.NotTop l, WithTop.NotTop h) =>
      if 0 <? l then Some l else if h <? 0 then Some (- h) else None
  | (WithTop.NotTop l, WithTop.Top) => if 0 <? l then Some l else None
  | (WithTop.Top, WithTop.NotTop h) => if h <? 0 then Some (- h) else None
  | (WithTop.Top, WithTop.Top) => None
  end.

(** * Z.add and Z.sub. See [AddTheory.v]. *)

Definition interval_add (i2 i1: interval) : interval :=
  let (l2,h2) := i2 in
  let (l1,h1) := i1 in
  (WithTop.lift2 Z.add l2 l1, WithTop.lift2 Z.add h2 h1).

Definition interval_sub (i1 i2 : interval) : interval :=
  let (l1,h1) := i1 in
  let (l2,h2) := i2 in
  (WithTop.lift2 Z.sub l1 h2, WithTop.lift2 Z.sub h1 l2).

(** * Z.mul. See [MulTheory.v]. *)

Definition bound_mul a b :=
  match a with
  | WithTop.NotTop x =>
    if Z.eqb x 0 then WithTop.NotTop 0
    else match b with
         | WithTop.NotTop y =>
           if Z.eqb y 0 then WithTop.NotTop 0 else WithTop.NotTop (x * y)
         | WithTop.Top => WithTop.Top
         end
  | WithTop.Top =>
    match b with
    | WithTop.NotTop y => if Z.eqb y 0 then WithTop.NotTop 0 else WithTop.Top
    | WithTop.Top => WithTop.Top
    end
  end.

Definition interval_mul (i2 i1: interval) : interval :=
  let (l1,h1) := i1 in
  let (l2,h2) := i2 in
  let m := bound_mul in
  match classify i1, classify i2 with
  | Pos, Pos => (m l1 l2, m h1 h2)
  | Neg, Neg => (m h1 h2, m l1 l2)
  | Pos, Neg => (m h1 l2, m l1 h2)
  | Neg, Pos => (m l1 h2, m h1 l2)
  | Pos, Across => (m h1 l2, m h1 h2)
  | Across, Pos => (m l1 h2, m h1 h2)
  | Neg, Across => (m l1 h2, m l1 l2)
  | Across, Neg => (m h1 l2, m l1 l2)
  | Across, Across => ZInterval.join (m l1 h2, m l1 l2) (m h1 l2, m h1 h2)
  end.

(** * Z.shiftl and Z.shiftr. See [ShiftTheory.v].

    In [Z.shiftl x n], [x] is the *value* and [n] the *count*, the bit
    positions moved; [i2] below is the value operand and [i1] the count.

    [Z.shiftl] is total: [x * 2^n] for [0 <= n], [x / 2^(-n)] (floor) for
    [n < 0]; [Z.shiftr x n = Z.shiftl x (- n)]. A client wanting a negative
    count undefined meets the count with [(NotTop 0, Top)] first.

    It grows with the value at every count, and with the count for [0 <= x],
    shrinking for [x <= 0] ([ShiftTheory.shiftl_mono_count_{nonneg,nonpos}]).
    So each bound of the image is one bound of [i2] shifted by one end of
    [i1], the sign of that bound choosing the end.

    An unbounded count answers with the shift's limit: shifting right far
    enough is a fixpoint at the sign bit ([0] positive, [-1] negative), so
    those two sides are finite (the [0]/[-1] literals below); the other two
    are [Top].

    Both test [Z.eqb x 0] first, not as an optimisation: [0] is not
    *positive*, so without it zero takes the negative branch and answers [-1]
    against an unbounded count, where [Z.shiftl 0 n = 0]. *)

Definition bound_shiftl_hi (h2 l1 h1 : WithTop.with_top Z) : WithTop.with_top Z :=
  match h2 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop x =>
      if Z.eqb x 0 then WithTop.NotTop 0
      else if Z.ltb 0 x
        then match h1 with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n => WithTop.NotTop (Z.shiftl x n)
             end
        else match l1 with
             | WithTop.Top => WithTop.NotTop (-1)
             | WithTop.NotTop n => WithTop.NotTop (Z.shiftl x n)
             end
  end.

Definition bound_shiftl_lo (l2 l1 h1 : WithTop.with_top Z) : WithTop.with_top Z :=
  match l2 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop x =>
      if Z.eqb x 0 then WithTop.NotTop 0
      else if Z.ltb 0 x
        then match l1 with
             | WithTop.Top => WithTop.NotTop 0
             | WithTop.NotTop n => WithTop.NotTop (Z.shiftl x n)
             end
        else match h1 with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n => WithTop.NotTop (Z.shiftl x n)
             end
  end.

Definition interval_shiftl (i2 i1 : interval) : interval :=
  let (l2, h2) := i2 in
  let (l1, h1) := i1 in
  (bound_shiftl_lo l2 l1 h1, bound_shiftl_hi h2 l1 h1).

Definition interval_shiftr (i2 i1 : interval) : interval :=
  interval_shiftl i2 (interval_opp i1).

(** ** The extracted shifts: the same formula, with the count capped.

    [interval_shiftl] is the mathematics; it may not be runnable — it shifts a
    value bound *by* a count bound, which can be large. Thus, each
    [Z.shiftl x n] below becomes [shiftl_capped_bound x n fl]: a right shift
    ([n < 0]) is exact at every count ([ZInBits.shiftr_Z]); a left shift is
    exact within [shiftl_alloc_limit], and outside it [fl] answers, the
    branch's [Top]-count arm, sound at every count. The two functions differ
    only there.

    [fl] could be finite — the branch at [shiftl_alloc_limit], sound and
    affordable — but it fires only when the whole count interval is past
    65536, where the other end is [Top] regardless. *)

(** The sign of [n] picks the direction: [0 <= n] a left shift, capped at
    [shiftl_alloc_limit] with [fallback_left] past it; [n < 0] a right shift
    by [- n]. *)
Definition shiftl_capped_bound (x n : Z) (fallback_left : WithTop.with_top Z)
  : WithTop.with_top Z :=
  match Z_le_dec 0 n with
  | left Hnn =>
      match Z_le_dec n shiftl_alloc_limit with
      | left Hlim =>
          WithTop.NotTop (ZInBits.shiftl x (ZInBits.of_Z n (shift_count_to_int n (conj Hnn Hlim))))
      | right _ => fallback_left
      end
  | right Hneg => WithTop.NotTop (ZInBits.shiftr_Z x (- n) (not_nonneg_opp_nonneg n Hneg))
  end.

Definition bound_shiftl_hi_capped (h2 l1 h1 : WithTop.with_top Z)
  : WithTop.with_top Z :=
  match h2 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop x =>
      if Z.eqb x 0 then WithTop.NotTop 0
      else if Z.ltb 0 x
        then match h1 with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n =>
                 shiftl_capped_bound x n WithTop.Top
             end
        else match l1 with
             | WithTop.Top => WithTop.NotTop (-1)
             | WithTop.NotTop n =>
                 shiftl_capped_bound x n (WithTop.NotTop (-1))
             end
  end.

Definition bound_shiftl_lo_capped (l2 l1 h1 : WithTop.with_top Z)
  : WithTop.with_top Z :=
  match l2 with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop x =>
      if Z.eqb x 0 then WithTop.NotTop 0
      else if Z.ltb 0 x
        then match l1 with
             | WithTop.Top => WithTop.NotTop 0
             | WithTop.NotTop n =>
                 shiftl_capped_bound x n (WithTop.NotTop 0)
             end
        else match h1 with
             | WithTop.Top => WithTop.Top
             | WithTop.NotTop n =>
                 shiftl_capped_bound x n WithTop.Top
             end
  end.

Definition interval_shiftl_capped (i2 i1 : interval) : interval :=
  let (l2, h2) := i2 in
  let (l1, h1) := i1 in
  (bound_shiftl_lo_capped l2 l1 h1, bound_shiftl_hi_capped h2 l1 h1).

(** [interval_opp] negates the count bounds, so the cap is on the right
    shift's negative counts. *)
Definition interval_shiftr_capped (i2 i1 : interval) : interval :=
  interval_shiftl_capped i2 (interval_opp i1).

(** * Z.quot. See [QuotTheory.v]. *)

(** Division Z: a/b with Top handling.
  Top / b = Top (unbounded dividend -> unbounded quotient)
  a / Top = 0  (finite dividend / unbounded divisor -> 0) *)
Program Definition quot_bound (a b : WithTop.with_top Z) (Hb : b <> WithTop.NotTop 0)
  : WithTop.with_top Z :=
  match b with
  | WithTop.Top => WithTop.NotTop 0
  | WithTop.NotTop b =>
    match a with
    | WithTop.Top => WithTop.Top
    | WithTop.NotTop a => WithTop.NotTop (quot_non_zero a b _)
    end
  end.
Next Obligation. congruence. Qed.

(** The obligations [quot_bound] leaves behind are all of the form "this
    divisor bound is not [0]" — or, in the unoptimized chain of
    [QuotTheory.v], "this split half has the sign its type claims" — and
    follow from the divisor's own [proj2_sig]. The work is to expose the
    equation the [let '] pattern generalised by, and split the sigma.

    Not [Local]: [QuotTheory.v]'s chain has the same obligations and reuses
    this. *)
Ltac nz_obligation :=
  intros;
  repeat match goal with x := _ |- _ => unfold x in *; clear x end;
  repeat match goal with
         | i : strictly_positive_interval    |- _ => destruct i as [[[|?] [|?]] [? ?]]
         | i : strictly_negative_interval    |- _ => destruct i as [[[|?] [|?]] [? ?]]
         | i : across_interval |- _ => destruct i as [[[|?] [|?]] [? ?]]
         end;
  simpl in *;
  repeat match goal with
         | H : (_, _) = (_, _) |- _ => injection H; clear H; intros; subst
         end;
  repeat split;
  solve [ exact I | discriminate | contradiction | lia
        | let H := fresh in intro H; injection H; intros; subst; lia ].

#[local] Obligation Tactic := nz_obligation.

(** [i2 ÷ i1], dispatching on the sign of the divisor [i1], where
    [classify_divisor] has already removed [0] from the bounds, and then on the
    sign of the dividend [i2]. A divisor crossing zero contains ±1, so the
    quotient is bounded by [±h2] (or [±l2]) and no division happens at all.

    [Program] is here for the division-by-zero obligations, discharged by
    [nz_obligation] above. The [return interval] is not decoration: without it
    [Program] also generalises each obligation by [DivPos p = classify_divisor
    i1], pinning its type to the scrutinee, and
    [QuotTheory.interval_quot_unopt_eq] — the proof that this agrees with the
    unoptimized chain — can then no longer case on it. *)
Program Definition interval_quot (i2 : interval) (i1 : nb_interval) : interval :=
  let (l2, h2) := i2 in
  match classify_divisor i1 return interval with
  | DivZero => ZInterval.bottom
  | DivPos p =>
      let '(l1, h1) := p in
      match classify i2 with
      | Pos    => (quot_bound l2 h1 _, quot_bound h2 l1 _)
      | Neg    => (quot_bound l2 l1 _, quot_bound h2 h1 _)
      | Across => (quot_bound l2 l1 _, quot_bound h2 l1 _)
      end
  | DivNeg n =>
      let '(l1, h1) := n in
      match classify i2 with
      | Pos    => (quot_bound h2 h1 _, quot_bound l2 l1 _)
      | Neg    => (quot_bound h2 l1 _, quot_bound l2 h1 _)
      | Across => (quot_bound h2 h1 _, quot_bound l2 h1 _)
      end
  | DivAcross _ _ =>
      match classify i2 with
      | Pos    => (bound_opp h2, h2)
      | Neg    => (l2, bound_opp l2)
      | Across => ZInterval.join (l2, bound_opp l2) (bound_opp h2, h2)
      end
  end.


(** * Z.leb. See [LeTheory.v]. *)

(** Whether [Z.leb c2 c1 = true] is possible for [c2 ∈ γ i2], [c1 ∈ γ i1]:
    need some [c2 ≤ c1], i.e. the lower bound of [i2] ≤ the upper bound of [i1].  *)
Definition may_be_true_leb (l2 h1 : WithTop.with_top Z) : bool :=
  match l2, h1 with
  | WithTop.Top, _ => true
  | _, WithTop.Top => true
  | WithTop.NotTop l2', WithTop.NotTop h1' => Z.leb l2' h1'
  end.

(** Whether [Z.leb c2 c1 = false] is possible: need some [c1 < c2],
    i.e. the lower bound of [i1] < the upper bound of [i2]. *)
Definition may_be_false_leb (h2 l1 : WithTop.with_top Z) : bool :=
  match h2, l1 with
  | WithTop.Top, _ => true
  | _, WithTop.Top => true
  | WithTop.NotTop h2', WithTop.NotTop l1' => negb (Z.leb h2' l1')
  end.

Definition interval_leb (i2 i1 : interval) : quadrivalent :=
  let (l2, h2) := i2 in
  let (l1, h1) := i1 in
  to_quadrivalent (may_be_true_leb l2 h1) (may_be_false_leb h2 l1).


(** * Z.ltb, as Z.leb swapped and negated. See [LeTheory.v].

    [Z.ltb c2 c1 = negb (Z.leb c1 c2)], so no bound is computed twice and no
    new [may_be_*] test is needed. The same definition as backward [<]
    ([solve_ltb_left], [ZIntervalBackwardOps.v]), and exact for the same
    reason: an encoding such as [c2 <= c1 - 1] needs a bound arithmetic that
    [Top] does not have, and [c2 <= c1 /\ c2 <> c1] loses the [QFalse] case to
    [interval_eqb]'s singleton hole. *)
Definition interval_ltb (i2 i1 : interval) : quadrivalent :=
  abs_negb (interval_leb i1 i2).


(** * Z.eqb. See [EqbTheory.v]. *)

(** Whether Z.eqb c2 c1 = true is possible: need c2 = c1,
    i.e. the intervals [l1,h1] and [l2,h2] overlap.
    Disjoint iff h1 < l2 or h2 < l1. *)
Definition may_be_true_eqb (l1 h1 l2 h2 : WithTop.with_top Z) : bool :=
  match l2, h1 with
  | WithTop.NotTop l2', WithTop.NotTop h1' => Z.leb l2' h1'
  | _, _ => true
  end &&
  match l1, h2 with
  | WithTop.NotTop l1', WithTop.NotTop h2' => Z.leb l1' h2'
  | _, _ => true
  end.

Definition may_be_false_eqb (l1 h1 l2 h2 : WithTop.with_top Z) : bool :=
  match ZInterval.is_singleton (l1, h1), ZInterval.is_singleton (l2, h2) with
  | Some x1, Some x2 => negb (Z.eqb x1 x2)
  | _, _ => true
  end. 

(** Naive [interval_eqb]: just combine [may_be_true_eqb] and
    [may_be_false_eqb] via [to_quadrivalent]. Easy to prove correct,
    but evaluates both sides even when the result is forced. A more
    efficient [interval_eqb] (decision tree with shortcuts) can
    be defined separately and proved equivalent by case analysis. *)
Definition interval_eqb_unopt (i2 i1 : interval) : quadrivalent :=
  let (l2, h2) := i2 in
  let (l1, h1) := i1 in
  to_quadrivalent (may_be_true_eqb l1 h1 l2 h2) (may_be_false_eqb l1 h1 l2 h2).


(** Optimized [interval_eqb]: skip the [may_be_false_eqb] machinery
    (i.e. the singleton-equality test) when at least one side is not
    a singleton — in that situation [may_be_false_eqb] is always
    [true], so the result is fully determined by the overlap test. *)
Definition interval_eqb (i2 i1 : interval) : quadrivalent :=
  let (l2, h2) := i2 in
  let (l1, h1) := i1 in
  match ZInterval.is_singleton (l1, h1), ZInterval.is_singleton (l2, h2) with
  | Some x1, Some x2 => if Z.eqb x1 x2 then QTrue else QFalse
  | _, _ => if may_be_true_eqb l1 h1 l2 h2 then QTop else QFalse
  end.

End Private.

#[local] Definition bound_opp := Private.bound_opp.
#[local] Definition interval_opp := Private.interval_opp.
#[local] Definition itv_add_const := Private.itv_add_const.
#[local] Definition itv_abs_min := Private.itv_abs_min.
#[local] Definition interval_add := Private.interval_add.
#[local] Definition interval_sub := Private.interval_sub.
#[local] Definition bound_mul := Private.bound_mul.
#[local] Definition interval_mul := Private.interval_mul.
#[local] Definition interval_shiftl := Private.interval_shiftl.
#[local] Definition interval_shiftr := Private.interval_shiftr.
#[local] Definition interval_shiftl_capped := Private.interval_shiftl_capped.
#[local] Definition interval_shiftr_capped := Private.interval_shiftr_capped.
#[local] Definition quot_bound := Private.quot_bound.
#[local] Definition interval_quot := Private.interval_quot.
#[local] Definition may_be_true_leb := Private.may_be_true_leb.
#[local] Definition may_be_false_leb := Private.may_be_false_leb.
#[local] Definition interval_leb := Private.interval_leb.
#[local] Definition interval_ltb := Private.interval_ltb.
#[local] Definition interval_eqb := Private.interval_eqb.
