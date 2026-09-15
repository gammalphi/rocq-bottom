(** * BitwiseOps.v

    Forward transfer functions for [Z.lnot], [Z.lor], [Z.land], [Z.lxor] on the
    ZInterval abstraction. Executable core, extracted 1:1 to OCaml; proofs in
    [BitwiseTheory.v].

    [Z.lnot] is an antitone involution: swap the bounds, map each one. The three
    binary ops share a pipeline:

    - non-negative core. For [0 <= a <= b], [0 <= c <= d] the max is a Warren
      scan ([max_lor], [max_land], [max_lxor], fuelled by [scan_fuel]); the min
      comes from the windowed complement [wcompl] (De Morgan for OR/AND,
      argument-complement for XOR). With both lower bounds 0 the OR scan is the
      closed form [max_lor_free].
    - quadrants. On an interval of constant sign the offset [qoff] shifts it
      into a [2^W] window where the core applies; the result shifts back.
    - split at zero. An operand straddling 0 splits its image; the two quadrant
      answers are joined ([split_quadrant], then [split_fin]). Right operand
      first, then left - 3+3 branches instead of 9.
    - infinite bounds. A [Top] bound is truncated to a window edge
      ([bitw_exp], [trunc_lo]/[trunc_hi]) and each component computed on its
      own, or overridden with [Top] when the boundedness flags ([lor_low_top]
      ... [lxor_high_top]) say the image is unbounded - both flags set skips
      the finite layer outright ([bitw_interval]). Cofinality
      ([BitwiseTheory.v], [*_cofinal]) keeps the truncated extreme exact when
      the flag fails.

    Optimality is proved once, in the non-negative core: a [covers] fact -
    both bounds attained in the image, and bracketing it - is all
    [is_alpha_itv_attained] needs. The three layers above only transport it.

    Worked example. [interval_lor (-3,2) (0,2)]: the right operand is one
    quadrant; the left straddles, so answers for [[-3,-1]] and [[0,2]] are
    joined: [[-3,-1] | [[0,2]] = [-3,-1]], [[0,2] | [[0,2]] = [0,3]], join
    [[-3,3]] - the [3] from [1|2], wasting one of two OR'd 1s on the low bits.
    Over [[0,4]] x [[0,4]] the max is [7] = [3|4], not [4] = [b|d]: the shared
    bit 2 is dropped on one side ([lower_at 4 4 = 3]) and its waste fills the
    low bits.

    Conventions. Operand bounds are [(a, b)] (left) and [(c, d)] (right), lower
    then upper; [p] and [W] are bit indices / window exponents, [k] the same
    index as the [nat] a scan counts down, [pv] is the place value [2^p]
    threaded down a scan, [fuel] bounds a scan. A
    "[*_feasible]" predicate tests one scan move: [shared_feasible a b c d bd k pv]
    asks whether bit [p] - set in both upper bounds [b] and [d], i.e. in
    [bd = b land d] - can be cleared in at least one without leaving its
    interval. "Free" (as in [max_lor_free]) means both lower bounds pinned at 0. *)

From Stdlib Require Import ZArith Lia.
Require Import
  Primitives
  AbstractionCombination
  ZInterval.

Open Scope Z_scope.

(** * Z.lnot. See [BitwiseTheory.v].

    [Z.lnot] is [-x-1], an antitone involution, so like [interval_opp] this
    swaps the two bounds and maps each one. *)

Definition bound_lnot (b : WithTop.with_top Z) : WithTop.with_top Z :=
  match b with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop z => WithTop.NotTop (Z.lnot z)
  end.

Definition interval_lnot (i : interval) : interval :=
  let (l, h) := i in (bound_lnot h, bound_lnot l).

(** * Z.lor. See [BitwiseTheory.v].

    For [0 <= a <= b], [0 <= c <= d], the max is [b|d] with every bit below the
    highest bit shared by [b] and [d] forced to 1; its closed form is
    [max_lor_free] below.

    The three scans of this file, and [BitOpBackwardOps.v]'s [dp_fold], walk
    the bit positions of a window downwards and need the place value [2^p] as a
    mask. Each *carries* that place value down its own recursion, halving it
    per step ([Z.div2], one shift), instead of recomputing [Z.pow] at every
    position: the [*_scan] fixpoints take it as an argument and the [max_*_aux]
    wrappers start it at [2^fuel]. The bit index [p] is passed too, for the
    [Z.testbit]s, as [Primitives.testbit_nat] — the index is the fuel itself,
    a [nat], which extracts to an [int], so that call carries no conversion and
    no sign guard. Testing the mask instead ([Z.land x pv <> 0]) is faster
    while the operand fits in a native int but 6x slower once zarith boxes it
    at [2^62], which is exactly where these scans do their work. (A shared
    higher-order fold over the four recursions was tried and reverted.) *)

(** [v] with the bit at place value [pv = 2^p] cleared and every lower bit set
    — the largest value below [v] whose bit [p] is 0. This is the move Warren's
    [maxOR] makes at a shared bit.

    Parameterised by the mask rather than the index: [Z.pred pv] is the
    [Z.ones p] of the older form ([Z.ones_equiv]), so threading [pv] removes
    both bignum computations at once. *)
Definition lower_at (v pv : Z) : Z := Z.lor (Z.ldiff v pv) (Z.pred pv).

(** Bit [p], of place value [pv], is shared by the two upper bounds, and
    lowering at least one of them there stays inside its interval. With
    [a = c = 0] every shared bit is feasible, so [max_lor_free] needs no
    search.

    [bd] is [Z.land b d], passed in rather than recomputed: it is invariant
    down the scan, so computing it here would cost one bignum [Z.land] per
    bit. [max_lor_aux] supplies it, exactly as it supplies the initial [pv]. *)
Definition shared_feasible (a b c d bd : Z) (k : nat) (pv : Z) : bool :=
  (testbit_nat bd k
   && ((a <=? lower_at b pv) || (c <=? lower_at d pv)))%bool.

(** Highest feasible shared bit below [fuel], scanning down; [0] when none.
    [0] is a safe default: [Z.ones 0 = 0] collapses the formula to [b|d], i.e.
    "no bit can be lowered".

    The scan stops at the first feasible bit — that is the highest one, and no
    lower bit can improve on it. This is not an infeasibility exit (a total
    sound forward transfer function has none); it is "the answer is already
    known". *)
Fixpoint lor_scan (fuel : nat) (pv a b c d bd : Z) : nat :=
  match fuel with
  | O => 0
  | S k => let pv := Z.div2 pv in
           if shared_feasible a b c d bd k pv then k
           else lor_scan k pv a b c d bd
  end.

(** The three scans share fuel and shape but differ in return: [max_lor_aux]
    returns the highest feasible bit index, [max_land_aux] the value itself,
    [max_lxor_aux] a (b, d) pair of adjusted bounds. [Z.ones (N + 1) > b, d] for
    [N = log2 (b|d)], so this fuel covers every bit either bound carries. *)
Definition max_lor_aux (fuel : nat) (a b c d : Z) : nat :=
  lor_scan fuel (pow2_nat fuel) a b c d (Z.land b d).

(** The test is [Z_lt_le_dec] and not a clamp: [Z.lor b d] can legitimately be
    [0] (both bounds zero), and [Z.log2] must not be called there, so *some*
    discrimination is unavoidable — but making it the branch means the [Z.log2]
    that survives it carries a proof of its own precondition instead of being
    handed a value some string massaged into range. The [right] branch returns
    the [1] that [S (Z.to_nat (Z.log2 v))] gives at [v <= 0], so this is the
    same function ([scan_fuel_E] in [BitwiseTheory.v]). *)
Definition scan_fuel_of (s : Z) : nat :=
  match Z_lt_le_dec 0 s with
  | left H => S (log2_nat_positive s H)
  | right _ => 1%nat
  end.

Definition scan_fuel (b d : Z) : nat := scan_fuel_of (Z.lor b d).

(** The largest [Z.lor] of two non-negative values bounded by [B] and [D], both
    lower bounds being 0 ("free" = both operand lower bounds pinned at 0):
    [B|D] with every bit below the highest bit shared by [B] and [D] forced to
    1. No case split is needed when [B] and [D] share no bit: [Z.log2 0 = 0]
    and [Z.ones 0 = 0], so that case falls out of the same formula. *)
Definition max_lor_free (B D : Z) : Z :=
  let s := Z.land B D in
  match Z_lt_le_dec 0 s with
  | left H => Z.lor (Z.lor B D) (ones_nat (log2_nat_positive s H))
  | right _ => Z.lor B D
  end.

(** The dispatch is on [0 < B land D] because that is the branch
    [log2_nat_positive] needs; [Z.log2] answers [0] on the other side, which is
    the [Z.ones 0 = 0] the comment above relies on. [max_lor_free_E] in
    [BitwiseTheory.v] states it in the plain [Z.log2] vocabulary. *)

(** Warren's [maxOR], for non-negative bounds: [b|d] with every bit below the
    highest *feasible* shared bit forced to 1. The [a = c = 0] case — where the
    highest shared bit is always feasible — is the closed form [max_lor_free],
    and it is worth dispatching on: two [Z.eqb]s buy the removal of a whole
    [log2(b|d) - log2(b&d)]-step scan. *)
Definition max_lor (a b c d : Z) : Z :=
  if ((a =? 0) && (c =? 0))%bool then max_lor_free b d
  else let s := Z.lor b d in
       Z.lor s (ones_nat (max_lor_aux (scan_fuel_of s) a b c d)).

(** Warren's [maxAND]. At a bit where one upper bound carries a 1 and the other
    a 0, the AND is 0 there no matter what, so lowering *that* bound costs
    nothing and gains every bit below — where the result then comes from the
    other operand.

    Unlike [max_lor], the two sides are not interchangeable: lowering [b]
    leaves the low bits of [d], and lowering [d] leaves those of [b], which are
    different answers. So this recursion returns the value directly instead of
    just the bit position. *)
Definition lower_b_feasible (a b d : Z) (k : nat) (pv : Z) : bool :=
  (testbit_nat b k && negb (testbit_nat d k) && (a <=? lower_at b pv))%bool.

Definition lower_d_feasible (b c d : Z) (k : nat) (pv : Z) : bool :=
  (negb (testbit_nat b k) && testbit_nat d k && (c <=? lower_at d pv))%bool.

Fixpoint land_scan (fuel : nat) (pv a b c d : Z) : Z :=
  match fuel with
  | O => Z.land b d
  | S k =>
      let pv := Z.div2 pv in
      if lower_b_feasible a b d k pv then Z.land (lower_at b pv) d
      else if lower_d_feasible b c d k pv then Z.land b (lower_at d pv)
      else land_scan k pv a b c d
  end.

Definition max_land_aux (fuel : nat) (a b c d : Z) : Z :=
  land_scan fuel (pow2_nat fuel) a b c d.

(** The both-free closed form, the [max_land] counterpart of [max_lor_free].
    With both operand lower bounds at 0 the two feasibility guards
    ([0 <= lower_at _ _]) are vacuous, so a bit is feasible exactly when [B] and
    [D] differ there — and the scan stops at the highest such bit, which is
    [Z.log2 (B lxor D)]. Which side is lowered is decided by which bound is
    larger: above that bit the two agree, so the one carrying the 1 there is the
    bigger. [B = D] means no bit differs and the scan never fires. *)
Definition max_land_free (B D : Z) : Z :=
  let s := Z.lxor B D in
  match Z_lt_le_dec 0 s with
  | right _ => Z.land B D
  | left H =>
      let p := pow2_nat (log2_nat_positive s H) in
      if D <? B then Z.land (lower_at B p) D else Z.land B (lower_at D p)
  end.

(** The dispatch is on [0 < B lxor D] rather than on [B =? D] because that is
    the test [log2_nat_positive] needs; on non-negative bounds the two agree,
    since [B lxor D] is then non-negative and zero exactly when [B = D].
    Outside that contract nothing is claimed — and nothing is computed there
    either. [max_land_free_E] in [BitwiseTheory.v] relates the two. *)

Definition max_land (a b c d : Z) : Z :=
  if ((a =? 0) && (c =? 0))%bool then max_land_free b d
  else max_land_aux (scan_fuel b d) a b c d.

(** Complement inside a [2^n] window: [x |-> 2^n-1-x], written bitwise. Like
    [Z.lnot] it is an antitone involution swapping [land] and [lor], but unlike
    [Z.lnot] it maps [[0,2^n)] to itself. That lets the [min] transfer functions
    be derived from the [max] ones without leaving the non-negative development
    — [Z.lnot] of a non-negative interval is negative, which the [max_*] lemmas
    do not accept. *)
Definition wcompl (k : nat) (x : Z) : Z := Z.lxor x (ones_nat k).

(** The window is a [nat] so that [ones_nat] applies: [Z.ones] must not be
    realized (see [Primitives.ones_nat]), and a [Z] width would have to be
    converted and sign-tested on every call. [BitwiseTheory.v]'s [wcompl_zE]
    reads it back at a [Z] index, which is the vocabulary its lemmas use. *)

(** [minOR], by De Morgan inside the window. The operand bounds both swap and
    complement, since [wcompl] reverses the order. *)
Definition min_lor (k : nat) (a b c d : Z) : Z :=
  wcompl k (max_land (wcompl k b) (wcompl k a) (wcompl k d) (wcompl k c)).

(** * Z.lxor on non-negatives. See [BitwiseTheory.v].

    Warren's [maxXOR]. The loop looks like [maxOR]'s — at a bit set in *both*
    upper bounds the result loses one of them, so lower one of them there — but
    it must **not** stop at the first feasible bit, and that is the whole
    difference. Lowering [b] at [p] leaves [b]'s bits below [p] all set, which
    creates fresh shared bits below, each worth another pass. (Stopping early
    returns [2] instead of [3] for [[0,3]] and [[0,3]]; both variants were
    checked against exhaustive min/max over all 4-bit and 5-bit box pairs, and
    only the scanning one is right.)

    So unlike [max_lor] there is no closed form to search for a single bit of:
    the recursion carries the adjusted bounds themselves. That costs nothing in
    the proof — [max_lxor] is *attained* by construction, since the recursion
    only ever moves a bound to another point of its own interval — and it is the
    upper bound that does the work. *)

Fixpoint lxor_scan (fuel : nat) (pv a b c d : Z) : Z * Z :=
  match fuel with
  | O => (b, d)
  | S k =>
      let pv := Z.div2 pv in
      if (testbit_nat b k && testbit_nat d k)%bool then
        if a <=? lower_at b pv then lxor_scan k pv a (lower_at b pv) c d
        else if c <=? lower_at d pv then lxor_scan k pv a b c (lower_at d pv)
        else lxor_scan k pv a b c d
      else lxor_scan k pv a b c d
  end.

Definition max_lxor_aux (fuel : nat) (a b c d : Z) : Z * Z :=
  lxor_scan fuel (pow2_nat fuel) a b c d.

Definition max_lxor (a b c d : Z) : Z :=
  let (b', d') := max_lxor_aux (scan_fuel b d) a b c d in
  Z.lxor b' d'.

(** [minXOR], from [maxXOR] by the windowed complement. [wcompl] leaves the
    *operation* alone and complements one argument —
    [wcompl n (x ^ y) = (wcompl n x) ^ y] — instead of swapping [lor] and
    [land] the way De Morgan does, so there is no second search to write. Only
    the left operand's interval is complemented, bounds swapped. *)
Definition min_lxor (k : nat) (a b c d : Z) : Z :=
  wcompl k (max_lxor (wcompl k b) (wcompl k a) c d).

(** The offset [qoff] applies across an interval of constant sign — the whole
    interval shifts by the same amount, which is what makes a quadrant an
    ordinary non-negative windowed problem. *)
Definition qoff (W : nat) (a : Z) : Z := if 0 <=? a then 0 else pow2_nat W.

(** The transfer functions on a single quadrant: encode, run the non-negative
    version, decode. The result's own offset is [Z.max] for [lor] (negative iff
    *either* operand is). *)
Definition max_lor_q (W : nat) (a b c d : Z) : Z :=
  max_lor (a + qoff W a) (b + qoff W a) (c + qoff W c) (d + qoff W c)
  - Z.max (qoff W a) (qoff W c).

Definition min_lor_q (W : nat) (a b c d : Z) : Z :=
  min_lor W (a + qoff W a) (b + qoff W a) (c + qoff W c) (d + qoff W c)
  - Z.max (qoff W a) (qoff W c).

(** [Z.lxor] is negative iff *exactly one* operand is, so the result's own
    offset is neither the [Z.max] of [lor] nor the [Z.min] of [land] but the
    [Z.lxor] of the two — which on the two-element set [{0, 2^W}] is exactly
    "differ or not". This is the only structural novelty in the sign handling. *)
Definition xoff (W : nat) (a c : Z) : Z := Z.lxor (qoff W a) (qoff W c).

Definition max_lxor_q (W : nat) (a b c d : Z) : Z :=
  max_lxor (a + qoff W a) (b + qoff W a) (c + qoff W c) (d + qoff W c)
  - xoff W a c.

Definition min_lxor_q (W : nat) (a b c d : Z) : Z :=
  min_lxor W (a + qoff W a) (b + qoff W a) (c + qoff W c) (d + qoff W c)
  - xoff W a c.

(** Splitting one operand at 0 (right operand first, then left) from a
    quadrant answer: a single quadrant when [c, d] has constant sign, otherwise
    the join of the two halves. One definition, two operations.

    The join is taken on a *single* bound — [Z.min] downwards, [Z.max] upwards,
    which is [ZInterval.join] read componentwise — so the two sides of the
    answer are never computed together, and [bitw_interval] can skip the one it
    is about to replace by [Top]. *)
Definition split_quadrant {A : Type} (join : A -> A -> A)
           (q : nat -> Z -> Z -> Z -> Z -> A) (W : nat) (a b c d : Z) : A :=
  if d <? 0 then q W a b c d
  else if 0 <=? c then q W a b c d
  else join (q W a b c (-1)) (q W a b 0 d).

Definition split_fin {A : Type} (join : A -> A -> A)
           (r : nat -> Z -> Z -> Z -> Z -> A) (W : nat) (a b c d : Z) : A :=
  if b <? 0 then r W a b c d
  else if 0 <=? a then r W a b c d
  else join (r W a (-1) c d) (r W 0 b c d).

Definition min_lor_r (W : nat) (a b c d : Z) : Z :=
  split_quadrant Z.min min_lor_q W a b c d.
Definition max_lor_r (W : nat) (a b c d : Z) : Z :=
  split_quadrant Z.max max_lor_q W a b c d.
Definition min_lor_fin (W : nat) (a b c d : Z) : Z :=
  split_fin Z.min min_lor_r W a b c d.
Definition max_lor_fin (W : nat) (a b c d : Z) : Z :=
  split_fin Z.max max_lor_r W a b c d.

Definition min_lxor_r (W : nat) (a b c d : Z) : Z :=
  split_quadrant Z.min min_lxor_q W a b c d.
Definition max_lxor_r (W : nat) (a b c d : Z) : Z :=
  split_quadrant Z.max max_lxor_q W a b c d.
Definition min_lxor_fin (W : nat) (a b c d : Z) : Z :=
  split_fin Z.min min_lxor_r W a b c d.
Definition max_lxor_fin (W : nat) (a b c d : Z) : Z :=
  split_fin Z.max max_lxor_r W a b c d.

(** ** Infinite bounds.

    [min_lor_fin] and [max_lor_fin] want four finite bounds inside a [2^(W-1)]
    window. A [Top] bound is *truncated* to the edge of a window chosen from the
    finite bounds, then the affected component of the result is overridden with
    [Top] again — and, being one-sided, is not computed at all.

    Both halves are sound because the two questions are independent: whether
    the image is unbounded on a given side is a predicate on the four bounds
    alone ([lor_low_top] / [lor_high_top]), and when it is *not*, the extreme
    is already attained inside the truncation ([lor_max_cofinal] /
    [lor_min_cofinal] in [BitwiseTheory.v]).

    [bitw_exp] picks the window exponent: [2^(bitw_exp i2 i1)] is strictly
    greater than every finite bound in absolute value, and the truncation
    doubles that again, which is the slack the attainment witnesses need. *)

Definition bound_absmax (x : WithTop.with_top Z) : Z :=
  match x with WithTop.Top => 0 | WithTop.NotTop z => Z.abs z end.

(** Both lemmas below are load-bearing: [bound_absmax_sum_pos] is the proof
    argument [bitw_exp] hands to [log2_nat_positive], so it has to live here
    rather than in [BitwiseTheory.v]. Its content is only that a sum of
    magnitudes plus one is positive — which is exactly why the sign test zarith
    would otherwise perform is dead code. *)
Lemma bound_absmax_nonneg (x : WithTop.with_top Z) : 0 <= bound_absmax x.
Proof. destruct x as [|v]; simpl; [lia | apply Z.abs_nonneg]. Qed.

Lemma bound_absmax_sum_pos (i2 i1 : interval) :
  0 < bound_absmax (fst i2) + bound_absmax (snd i2)
      + bound_absmax (fst i1) + bound_absmax (snd i1) + 1.
Proof.
  pose proof (bound_absmax_nonneg (fst i2)). pose proof (bound_absmax_nonneg (snd i2)).
  pose proof (bound_absmax_nonneg (fst i1)). pose proof (bound_absmax_nonneg (snd i1)).
  lia.
Qed.

Definition bitw_exp (i2 i1 : interval) : nat :=
  log2_nat_positive
    (bound_absmax (fst i2) + bound_absmax (snd i2)
     + bound_absmax (fst i1) + bound_absmax (snd i1) + 1)
    (bound_absmax_sum_pos i2 i1) + 1.

Definition trunc_lo (p : nat) (x : WithTop.with_top Z) : Z :=
  match x with WithTop.Top => - pow2_nat (p + 1) | WithTop.NotTop z => z end.

Definition trunc_hi (p : nat) (x : WithTop.with_top Z) : Z :=
  match x with WithTop.Top => pow2_nat (p + 1) - 1 | WithTop.NotTop z => z end.

(** The assembly, shared by [Z.lor] and [Z.lxor]: [Top] for a component the
    flags call unbounded, the one-sided finite answer on the truncation
    otherwise. Both flags set — the usual outcome once an operand is unbounded —
    answers without [bitw_exp] or either scan.

    Total on the raw carrier, like [interval_add] and [interval_mul]: a
    γ-emptiness test would be dead code, since [API]'s operands are
    [nb_interval] and soundness on a γ-empty operand is vacuous anyway. *)
Definition bitw_interval
           (min_fin max_fin : nat -> Z -> Z -> Z -> Z -> Z)
           (low_top high_top : interval -> interval -> bool)
           (i2 i1 : interval) : interval :=
  let lo := low_top i2 i1 in
  let hi := high_top i2 i1 in
  if (lo && hi)%bool then ZInterval.itv_top
  else
    let p := bitw_exp i2 i1 in
    let W := (p + 2)%nat in
    let a := trunc_lo p (fst i2) in
    let b := trunc_hi p (snd i2) in
    let c := trunc_lo p (fst i1) in
    let d := trunc_hi p (snd i1) in
    (if lo then WithTop.Top else WithTop.NotTop (min_fin W a b c d),
     if hi then WithTop.Top else WithTop.NotTop (max_fin W a b c d)).

(** The same assembly over a core that returns *both* extremes from one run.
    [split_quadrant]'s single-bound shape above is what lets [bitw_interval]
    skip the component it is about to replace by [Top]; a core that computes
    the pair anyway — the digit DP of
    [Transfer_function/ZIntervalKnownBits/UnsignedBitwiseForwardOps.v] — gains nothing
    from that skip and pays twice for it, so it gets this one instead. The
    doubly-[Top] fast path is unchanged: neither variant calls [bitw_exp]
    there. *)
Definition bitw_interval_pair
           (pair_fin : nat -> Z -> Z -> Z -> Z -> Z * Z)
           (low_top high_top : interval -> interval -> bool)
           (i2 i1 : interval) : interval :=
  let lo := low_top i2 i1 in
  let hi := high_top i2 i1 in
  if (lo && hi)%bool then ZInterval.itv_top
  else
    let p := bitw_exp i2 i1 in
    let W := (p + 2)%nat in
    let a := trunc_lo p (fst i2) in
    let b := trunc_hi p (snd i2) in
    let c := trunc_lo p (fst i1) in
    let d := trunc_hi p (snd i1) in
    let (m, M) := pair_fin W a b c d in
    (if lo then WithTop.Top else WithTop.NotTop m,
     if hi then WithTop.Top else WithTop.NotTop M).

Definition bound_topb (x : WithTop.with_top Z) : bool :=
  match x with WithTop.Top => true | WithTop.NotTop _ => false end.

(** "the non-negative part of this interval is non-empty". A negative operand
    of [Z.lor] clamps the result — it contributes its own infinite prefix of
    ones — so both unboundedness rules are conditioned on it. *)
Definition itv_nnb (i : interval) : bool :=
  match snd i with WithTop.Top => true | WithTop.NotTop h => 0 <=? h end.

(** The image is unbounded below iff one operand is, *and* the other can supply
    a value that does not clamp it: a non-negative one (then [x|y <= x + y]),
    or one as negative as the first (then [x|x = x]). *)
Definition lor_low_top (i2 i1 : interval) : bool :=
  (bound_topb (fst i2) && itv_nnb i1)
  || (bound_topb (fst i1) && itv_nnb i2)
  || (bound_topb (fst i2) && bound_topb (fst i1)).

(** Unbounded above iff one operand is and *both* have non-negative values:
    [x <= x|y] needs [0 <= y], and a negative [y] would cap the result at [-1]. *)
Definition lor_high_top (i2 i1 : interval) : bool :=
  itv_nnb i2 && itv_nnb i1 && (bound_topb (snd i2) || bound_topb (snd i1)).

Definition interval_lor (i2 i1 : interval) : interval :=
  bitw_interval min_lor_fin max_lor_fin lor_low_top lor_high_top i2 i1.

(** [Z.land] by De Morgan. [interval_lnot] is *exact* and unconditional, so
    conjugating [interval_lor] by it loses nothing: the result is again the best
    abstraction. (The min side is a different conjugation: [min_lor] is defined
    from [max_land] by De Morgan inside the window.) *)
Definition interval_land (i2 i1 : interval) : interval :=
  interval_lnot (interval_lor (interval_lnot i2) (interval_lnot i1)).

(** ** [Z.lxor], and its own boundedness rule.

    [Z.lxor] gets nothing from De Morgan — [x ^ y] is not [Z.lnot] of anything
    built from a single [lor] or [land] — so unlike [interval_land] it needs the
    whole assembly of its own. What it does reuse unchanged is the truncation
    machinery ([bitw_exp], [trunc_lo], [trunc_hi]): those are stated about
    arbitrary intervals, not about [Z.lor].

    The rule differs because the *sign* rule differs. [x ^ y] is large positive
    when [x] and [y] have the *same* sign and one of them runs away, and large
    negative when their signs *differ*; contrast [Z.lor], which is capped at
    [-1] by any negative operand. So each rule has four disjuncts rather than
    three, and the two rules are the same table with [itv_nnb] and [itv_negb]
    exchanged. (0 mismatches over all 1849 pairs of intervals with bounds in
    [[-3,3]] and [Top].) *)

(** "the negative part of this interval is non-empty", the companion of
    [itv_nnb]. *)
Definition itv_negb (i : interval) : bool :=
  match fst i with WithTop.Top => true | WithTop.NotTop l => l <? 0 end.

Definition lxor_high_top (i2 i1 : interval) : bool :=
  (bound_topb (snd i2) && itv_nnb i1) || (bound_topb (snd i1) && itv_nnb i2)
  || (bound_topb (fst i2) && itv_negb i1) || (bound_topb (fst i1) && itv_negb i2).

Definition lxor_low_top (i2 i1 : interval) : bool :=
  (bound_topb (snd i2) && itv_negb i1) || (bound_topb (snd i1) && itv_negb i2)
  || (bound_topb (fst i2) && itv_nnb i1) || (bound_topb (fst i1) && itv_nnb i2).

Definition interval_lxor (i2 i1 : interval) : interval :=
  bitw_interval min_lxor_fin max_lxor_fin lxor_low_top lxor_high_top i2 i1.
