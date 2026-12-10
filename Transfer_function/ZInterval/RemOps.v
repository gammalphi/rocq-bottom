(* RemOps.v - Computational forward transfer function for [Z.rem] on the
   ZInterval single-value abstraction. This is the executable core, extracted
   1:1 to OCaml; the proofs are in [RemTheory.v].

   Split out of [ZIntervalOps.v] because forward rem is one of the largest
   forward operations. *)

From Stdlib Require Import ZArith Lia.
From FastExtraction Require Import Fuel.
Import Fuel.Notations.
From FastExtraction Require Import ZPrimitives.   (* [quot_non_zero] / [rem_non_zero] *)
Require Import
  Abstraction (* the [`x] notation for [proj1_sig] *)
  AbstractionCombination
  ZInterval.
Require Import Transfer_function.ZInterval.ZIntervalOps.
   (* [interval_opp], [bound_opp]. *)

Open Scope Z_scope.

Module Private.

(** * Z.rem. See [RemTheory.v]. *)

(** ** The cases, named once.

    Write [c2] for a dividend value in [[l2, h2]] and [c1] for a divisor value
    in [[l1, h1]].  The envelope is exact on the quadrant [0 <= l2], [0 < l1],
    with both operands non-empty; there the image's hull is one of five cases,
    and they partition:

    - [narrow]   [h2 < l1]: every divisor exceeds every dividend, [Z.rem] is
                 the identity, the answer is the dividend [[l2, h2]].
    - [below]    [l1 <= h2 < h1]: the dividend top is inside the divisor
                 range, hull exactly [[0, h2]].
    - [spanning] [h1 <= h2] and ([l2 < h1] or [h1 <= h2 - l2]): the dividend
                 reaches the divisor's top block, either by starting below
                 [h1] or by being a full block wide; hull exactly [[0, h1-1]].
    - [high]     [h1 <= l2] and [h2 - l2 < h1] and [h2 < 2*l1]: every divisor
                 sits in the upper half of every dividend, the truncating
                 quotient is 1 and the hull is exactly [[l2-h1, h2-l1]].
    - [residual] [h1 <= l2] and [h2 - l2 < h1] and [2*l1 <= h2]: what is left,
                 answered by the two fuel-capped scans below.

    A [Top] bound is the same case read with that bound at infinity:
    [h1 = Top] is [narrow]/[below] ([h2 < h1] always, and [h2 = Top] gives
    [[0, Top]]), [h2 = Top] with [h1] finite is [spanning].  A constant
    divisor [l1 = h1 = n] with the dividend inside one [Z.quot _ n] block is
    *not* a case: [narrow] answers it when the block is [0], [high] when it is
    [1], and [residual] — whose scans then run a single step — when it is
    higher ([RemTheory.interval_rem_const_shift_best]).

    The quadrant, the non-emptiness of both operands, and hence the whole
    partition are the *caller's* facts: [rem_split_divisor] cuts the divisor
    at ∓1 and [rem_split_dividend] cuts the dividend at [0], so each half
    arrives with its low bound a non-negative (resp. positive) [Z] and its
    non-emptiness already decided.  They are passed down as [Prop]s, which
    erase, so the dispatch below tests nothing but the shape of the two high
    bounds. *)

(** *** Residual remainder: [min,max] over the last non-O(1) region.

    The positive/positive quarter is closed except the *residual* region — the
    divisor range no higher than the dividend's bottom, narrower than a block,
    non-singleton, and disjoint:

        [0 <= l2], [0 < l1], [l1 <= h1], [h1 <= l2], [l2 <= h2],
        [d := h2 - l2 < h1], [2 * l1 <= h2]   (the last excludes [high_div])

    The image's hull is exactly [[mn, mx]], both endpoints attained — *best*
    ([RemTheory.interval_rem_residual_best]).  The per-divisor answers are
    [rem_min_c1] / [rem_max_c1]; two independent fuel-capped scans fold them
    over the divisor range, each with its own early exit; the maximum has an
    O(1) fast path on top ([rem_max_result], when [h2 < 2 * h1]).  A scan that
    runs out of fuel returns [None] and the builder degrades the answer to
    the sound [[0, h1-1]].  The design narrative and the cost model are
    [RemTheory]'s "algorithm, in one place" section. *)

(** Largest remainder the dividend range [l2..h2] admits modulo the positive
    divisor [c1], when [c1] sits entirely below the dividend bottom and the
    range spans fewer than [c1] values ([d := h2 - l2 < c1]... the residual
    has [d < h1 <= l2]).  The remainder at the dividend top is [h2 rem c1];
    as the dividend descends [d] steps, the remainder descends too until it
    wraps at a multiple of [c1] to [c1-1].  So if [h2 rem c1 < d] the range
    wraps and reaches [c1-1]; otherwise the maximum is [h2 rem c1] (the top
    value itself, never wrapped). *)
(** The scanned divisor is positive by construction.  Both scans carry the
    order facts that make it so in their types and hand them to the
    primitives, so the loop body has no clamp and no per-call test.  Every
    step from those facts to what the primitive asks for is linear
    arithmetic on the bounds, so it is written [_] and left to [Program];
    this tactic discharges the lot.  The proofs are [Prop] and erase, so the
    extracted scans still take their six values. *)
#[local] Obligation Tactic :=
  intros;
  repeat match goal with b : WithTop.with_top Z |- _ => destruct b end;
  cbn in *; unfold two in *; lia.

(* [Program]'s own case compilation would decorate every [match] below with
   the equation between the scrutinee and the branch pattern, which changes
   the definition's shape and defeats the plain [case:] the [_E] bridges in
   [RemTheory.v] do.  We only want the holes filled, so: ordinary matches. *)
#[local] Unset Program Cases.

Program Definition rem_max_c1 (h2 d c1 : Z) (Hc1 : 0 < c1) : Z :=
  let r := rem_non_zero h2 c1 _ in
  if r <? d then c1 - 1 else r.

(** Smallest remainder the dividend range [l2,h2] can take modulo the positive
    divisor [c1].  If some multiple of [c1] lies inside [l2,h2], the minimum
    is [0]; otherwise the range sits strictly between two consecutive
    multiples, where the remainder increases with the dividend, so the minimum
    is [l2 rem c1] (at the bottom). *)
Program Definition rem_min_c1 (l2 h2 c1 : Z) (Hc1 : 0 < c1) : Z :=
  let m := quot_non_zero (l2 + c1 - 1) c1 _ * c1 in
  if m <=? h2 then 0 else rem_non_zero l2 c1 _.

(** The max scan walks [c1] down to [l1] and so needs the range end too:
    [0 < l1] and [l1 <= c1] together give the [0 < c1] the divisor wants, and
    the recursive call re-establishes [l1 <= c1 - 1] from the exit test having
    failed.

    Descending scan for the maximum remainder.  [c1] starts at [h1] and walks
    down to [l1], accumulating the largest [rem_max_c1] seen.  It exits with
    [Some] the running maximum as soon as it is *unbeatable*: when the running
    max [a] already reaches [c1 - 1], no smaller divisor [c' <= c1 - 1] can
    exceed it (its [rem_max_c1] is at most [c' - 1 < c1 - 1 <= a]), so [a] is
    the true maximum over the whole window.  It also exits once it has passed
    [l1]; running out of fuel returns [None] (caller degrades to the sound
    [[0, h1-1]]).  That exit is [Z.eq_dec] rather than [c1 =? l1] — same
    single comparison, but its [right] branch carries the [c1 <> l1] the
    recursive call's [l1 <= c1 - 1] is built from. *)
Program Fixpoint rem_max_scan (fuel : Fuel.t) (h2 d l1 c1 acc : Z)
                              (Hl1 : 0 < l1) (Hc1 : l1 <= c1)
                              {struct fuel} : option Z :=
  match fuel with
  | Fuel.Stop => None
  | Fuel.More k =>
      let a := Z.max acc (rem_max_c1 h2 d c1 _) in
      if a >=? c1 - 1 then Some a
      else match Z.eq_dec c1 l1 with
           | left _ => Some a
           | right Hne => rem_max_scan k h2 d l1 (c1 - 1) a Hl1 _
           end
  end.

(* TODO: For the scan: we could just lower the fuel to l1-h1. Likewise for max. *)

(** Ascending scan for the minimum remainder; walking [c1] up preserves the
    [0 < c1] the divisor wants on its own.  [c1] starts at [l1] and walks up
    to [h1], accumulating the smallest [rem_min_c1]; exits at the first [0]
    (the absolute minimum), or once [c1] passes [h1]; fuel exhaustion returns
    [None]. *)
Program Fixpoint rem_min_scan (fuel : Fuel.t) (l2 h2 h1 c1 acc : Z) (Hc1 : 0 < c1)
                              {struct fuel} : option Z :=
  match fuel with
  | Fuel.Stop => None
  | Fuel.More k =>
      let a := Z.min acc (rem_min_c1 l2 h2 c1 Hc1) in
      if a =? 0 then Some a
      else if c1 =? h1 then Some a
      else rem_min_scan k l2 h2 h1 (c1 + 1) a _
  end.

(** Max/min scan fuel policies.  A **policy**, not a bound derived from the
    operands — the honest bound is the divisor range width, which is where the
    scans live, and there is nowhere to pass one in the envelope.  A derived
    fuel would also be a [Z.to_nat] of an operand magnitude, and [nat] is
    realized as OCaml [int] ([ExtrOcamlNatProofOnly.v]), which does not
    detect overflow — the [Z.log2] rule's value-position ban.  Exhaustion is
    sound at any value, so these only ever cost precision.

    The two must stay equal, and are held so by construction:
    [rem_max_fuel] *is* [rem_min_fuel]. *)
Definition rem_min_fuel : Fuel.t := 65536%fuel.
Definition rem_max_fuel : Fuel.t := rem_min_fuel.

(** O(1) maximum-remainder fast path for the residual region, valid when the
    divisor range reaches the *top* quotient-block of [h2] ([h2 < 2 * h1]):
    the answer is [h2 - max l1 (h2/2 + 1)], one division.  Why the top block
    and its low edge are where the maximum sits: [RemTheory]'s "O(1) top-block
    maximum" section. *)
Program Definition rem_max_top (h2 l1 : Z) : Z :=
  (* [ZPrimitives.two], not the literal [2]: a literal is rebuilt from its bits
     on every call ([ExtrOcamlZarith.v]). *)
  h2 - Z.max l1 (quot_non_zero h2 two _ + 1).

(** The residual maximum: [rem_max_top] when the divisor range reaches [h2]'s
    top block ([h2 < 2 * h1], O(1)); the [rem_max_scan] fallback otherwise. *)
Definition rem_max_result (h2 d l1 h1 : Z) (Hl1 : 0 < l1) (Hh1 : l1 <= h1)
  : option Z :=
  if h2 <? two * h1 then Some (rem_max_top h2 l1)
  else rem_max_scan rem_max_fuel h2 d l1 h1 0 Hl1 Hh1.


(** The residual builder: run both scans, keep [[min, max]] if neither
    exhausted, else degrade the whole window to the sound [[0, h1-1]]. *)
Definition interval_rem_residual (l2 h2 l1 h1 : Z)
                                 (Hl1 : 0 < l1) (Hh1 : l1 <= h1) : interval :=
  let d := h2 - l2 in
  match rem_min_scan rem_min_fuel l2 h2 h1 l1 (h1 - 1) Hl1 with
  | Some mn =>
      match rem_max_result h2 d l1 h1 Hl1 Hh1 with
      | Some mx => (WithTop.NotTop mn, WithTop.NotTop mx)
      | None => (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))
      end
  | None => (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))
  end.
(** The five cases, all four bounds finite.  Each comparison is made at most
    once and each leaf names its case; the fuel scan is reached only on the
    residual leaf. *)
Definition interval_rem_quadrant (l2 h2 l1 h1 : Z)
                                 (Hl1 : 0 < l1) (Hh1 : l1 <= h1) : interval :=
  if h2 <? h1 then
    if h2 <? l1
    then (WithTop.NotTop l2, WithTop.NotTop h2)                (* narrow *)
    else (WithTop.NotTop 0, WithTop.NotTop h2)                 (* below *)
  else if l2 <? h1
  then (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))             (* spanning, low block *)
  else if h1 <=? h2 - l2
  then (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))             (* spanning, full block *)
  else if h2 <? two * l1
  then (WithTop.NotTop (l2 - h1), WithTop.NotTop (h2 - l1))    (* high *)
  else interval_rem_residual l2 h2 l1 h1 Hl1 Hh1.              (* residual *)

(** [Z.rem] on a non-negative dividend [[l2, h2]] by a positive divisor
    [[l1, h1]], both non-empty — the quadrant the envelope is exact on, and
    the only one its callers reach.  The four facts are theirs and all erase,
    so what is left to decide is the shape of [h1] and then of [h2]: [h1]
    first, because [l1 <= h1] is the one extra fact and it is wanted exactly
    where [h1] is finite.  [Hn1] is what the residual scans' [l1 <= h1] is
    read off, which is why it is the argument the match is dependent on.

    Best on every one of the three shapes, whenever the shipped fuel covers
    the divisor range ([RemTheory.interval_rem_pos_pos_best]). *)
Definition interval_rem_pos_pos
    (l2 : Z) (h2 : WithTop.with_top Z) (l1 : Z) (h1 : WithTop.with_top Z)
    (Hl2 : 0 <= l2) (Hl1 : 0 < l1)
    (Hn2 : ZInterval.non_bottom (WithTop.NotTop l2, h2))
  : ZInterval.non_bottom (WithTop.NotTop l1, h1) -> interval :=
  match h1 as b
    return ZInterval.non_bottom (WithTop.NotTop l1, b) -> interval
  with
  | WithTop.Top => fun _ =>          (* divisor unbounded above: [h2 < h1] *)
      match h2 with
      | WithTop.Top => (WithTop.NotTop 0, WithTop.Top)               (* below *)
      | WithTop.NotTop h2 =>
          if h2 <? l1
          then (WithTop.NotTop l2, WithTop.NotTop h2)                (* narrow *)
          else (WithTop.NotTop 0, WithTop.NotTop h2)                 (* below *)
      end
  | WithTop.NotTop h1 => fun Hh1 =>
      match h2 with
      | WithTop.Top => (WithTop.NotTop 0, WithTop.NotTop (h1 - 1))   (* spanning *)
      | WithTop.NotTop h2 => interval_rem_quadrant l2 h2 l1 h1 Hl1 Hh1
      end
  end.

(** ** [Z.rem] at arbitrary signs: two sign splits over the envelope.

    [interval_rem_pos_pos] is exact only on a non-negative dividend × positive
    divisor.  The two sign identities of truncating remainder reach the other
    quadrants, and neither costs anything on the one the envelope already
    covers: a sign-definite operand leaves one half γ-empty, and the guards
    below skip it — so a non-negative dividend and a positive divisor still
    evaluate exactly one envelope, scans included.

    - [Z.rem (-c) d = -(Z.rem c d)] ([Z.rem_opp_l]): cut the dividend and
      negate the negative half on the way in and on the way out.  The cut is
      at [0], not at ∓1, because [Z.rem 0 d = 0] has to land somewhere.
    - [Z.rem c (-d) = Z.rem c d] ([Z.rem_opp_r]): cut the divisor at ∓1 —
      which is also the cut that removes the zero divisors [collecting_rem]
      discards — and replace the negative half by its negation.  Nothing is
      negated on the way out.

    Each half is built as a [Z] low bound and a bound high bound, not as an
    interval: the clamp that makes the cut is exactly what pins the low bound
    to a value of known sign ([ZInterval.positive_or_zero_part_low] and
    friends), so the sign travels in the value rather than being re-tested at
    the leaf.  Why the cuts lose no precision and the result is best wherever
    the leaves are: [RemTheory]'s "Reaching the other quadrants". *)

(** The dividend split, for a divisor half [[l1, h1]] with [0 < l1].  A
    dividend with no values at all gives [bottom]. *)
Program Definition rem_split_dividend (l2 h2 : WithTop.with_top Z)
                              (l1 : Z) (h1 : WithTop.with_top Z) (Hl1 : 0 < l1)
  : ZInterval.non_bottom (WithTop.NotTop l1, h1) -> interval :=
  fun Hn1 =>
  let ln := - ZInterval.negative_or_zero_part_high h2 in
  let hn := ZIntervalOps.bound_opp l2 in
  let lp := ZInterval.positive_or_zero_part_low l2 in
  match ZInterval.half_non_bottom_dec ln hn, ZInterval.half_non_bottom_dec lp h2 with
  | right _, right _ => ZInterval.bottom
  | left Hnn, right _ =>
      ZIntervalOps.interval_opp (interval_rem_pos_pos ln hn l1 h1 _ Hl1 Hnn Hn1)
  | right _, left Hnp => interval_rem_pos_pos lp h2 l1 h1 _ Hl1 Hnp Hn1
  | left Hnn, left Hnp =>
      ZInterval.join
        (ZIntervalOps.interval_opp (interval_rem_pos_pos ln hn l1 h1 _ Hl1 Hnn Hn1))
        (interval_rem_pos_pos lp h2 l1 h1 _ Hl1 Hnp Hn1)
  end.

(** The divisor split.  A divisor with no non-zero value — the [{0}] divisor,
    and the γ-empty ones — gives [bottom], matching [collecting_rem]'s
    discarding of zero divisors. *)
Program Definition rem_split_divisor (i2 i1 : interval) : interval :=
  let (l2, h2) := i2 in
  let (l1, h1) := i1 in
  let ln := - ZInterval.strictly_negative_part_high h1 in
  let hn := ZIntervalOps.bound_opp l1 in
  let lp := ZInterval.strictly_positive_part_low l1 in
  match ZInterval.half_non_bottom_dec ln hn, ZInterval.half_non_bottom_dec lp h1 with
  | right _, right _ => ZInterval.bottom
  | left Hnn, right _ => rem_split_dividend l2 h2 ln hn _ Hnn
  | right _, left Hnp => rem_split_dividend l2 h2 lp h1 _ Hnp
  | left Hnn, left Hnp =>
      ZInterval.join (rem_split_dividend l2 h2 ln hn _ Hnn)
                     (rem_split_dividend l2 h2 lp h1 _ Hnp)
  end.

(** [Z.rem] on intervals, at every sign.  Best on all four quadrants whenever
    the shipped fuel covers the divisor range ([RemTheory.interval_rem_best]),
    and sound unconditionally ([RemTheory.interval_rem_sound]). *)
Definition interval_rem (i2 : interval) (i1 : nb_interval) : interval :=
  rem_split_divisor i2 (`i1).

End Private.

#[local] Definition rem_max_c1 := Private.rem_max_c1.
#[local] Definition rem_min_c1 := Private.rem_min_c1.
#[local] Definition rem_min_fuel := Private.rem_min_fuel.
#[local] Definition rem_max_fuel := Private.rem_max_fuel.
#[local] Definition rem_split_dividend := Private.rem_split_dividend.
#[local] Definition rem_split_divisor := Private.rem_split_divisor.
#[local] Definition interval_rem := Private.interval_rem.
