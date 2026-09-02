(* BitOpBackwardOps.v - Computational backward (refinement) transfer functions
   for the ZInterval single-value abstraction on the bitwise operations
   [Z.lxor], [Z.land] and [Z.lor].

   The forward bitwise transfer functions are in [ZIntervalOps.v]
   ([interval_lxor] / [interval_land] / [interval_lor], proved best in
   [BitwiseTheory.v]). None of [Z.lxor], [Z.land], [Z.lor] is invertible and
   none of their solve sets is the forward image of anything already defined.
   So this file takes the third route of [Abstraction.v] ("The set of 
   solutions ... the three possibilities"): instead of approximating a solve
   set and meeting it, it computes the hull of the *intersection* of the incoming 
   operand with the solve set directly, one bit at a time.

   [Z.lxor]/[Z.land]/[Z.lor] are bitwise-independent, so the constraint
   [c2 op c1 = c0] factors into per-position truth-table constraints; the only
   coupling between bits is the range membership [lo <= c <= hi], which is the
   standard bounded-digit automaton. The three operations share ONE algorithm
   parameterised by the 4-bit truth table [op : bool -> bool -> bool]:
<<
       Z.land :  b2 && b1      (1 only if both)
       Z.lor  :  b2 || b1      (1 unless both 0)
       Z.lxor :  xorb b2 b1    (1 exactly when they differ)
>>
   The algorithm is a forward digit-DP. It processes the [W] bits high-to-low,
   keeping a table from tight-prefix flag states to an interval of reachable
   prefix values, one per input operand. A digit is accepted exactly when it keeps every
   number inside [[lo,hi]] given the prefix ([one_step]); the interval under
   each state is widened by merging ([table_add]). The reachable set under a
   state may have holes, but every recorded interval endpoint is a *real*
   reachable prefix (each merge's min/max of two reached values is itself
   reached), so the global min/max over the terminal states, which is what
   [reach_extremes] returns, is exactly the least and greatest feasible value
   of that operand. Because it is the hull of the *intersection* — not of a solve set —
   the answer is exact at γ and the transfer function is [ternary_best]
   (proved in [BitOpBackwardTheory.v]).

   Each operand also carries a **known-bits** mask pair, so the window is a
   point of the reduced product ZInterval × KnownBits rather than of ZInterval
   alone. This costs nothing structurally: an interval bound is a cross-bit
   constraint and is the reason the automaton has states at all, while a
   known-bits mask is per-bit and memoryless, so it enters as a digit filter
   ([digit_ok]) in front of the three [one_step]s and leaves [BitFlags]
   untouched. It can only reject digits, so the reachable table only shrinks.
   Pass [mkwin_itv] for the mask-free problem.

   Measured: using the masks narrows the resulting interval in 88-99% of
   feasible windows, by 37% (a quarter of the bits known) to 70% (half known),
   and makes the DP several times cheaper.

   Complexity is O([W] · #states): four merges per (bit, state), one scan of
   the table each, for both operands at once. #states is bounded by the 64 tight flags, and the reachable
   count is small in practice — max 18 observed up to [W = 64] — so the loop
   is linear in the width.
  
   Both operands come out of the *same* scan. Each transition already has the
   digits of both in hand, so a second aggregate quadruple in [Reach] costs
   eight accumulator updates per transition instead of four, against a whole
   second traversal of the table — measured at 1.5x ([status/zinterval.md],
   [todo/bitop_backward_fuse_passes.md]). *)

From Stdlib Require Import Bool ZArith Lia List.
(* [WithTop.with_top], for the [Top] layer at the end of the file. [ZInterval]
   already goes through this module, so it costs the extraction nothing. *)
Require Import Primitives.
Require Import AbstractionCombination.
Require Import ZInterval.
Require Import Transfer_function.ZInterval.BitwiseOps.

Open Scope Z_scope.

(** The three 4-bit truth tables. *)
Definition land_op (b2 b1 : bool) : bool := b2 && b1.
Definition lor_op  (b2 b1 : bool) : bool := b2 || b1.
Definition lxor_op (b2 b1 : bool) : bool := xorb b2 b1.

(** The same table at every position: an unsigned window. *)
Definition const_table (op : bool -> bool -> bool) : nat -> bool -> bool -> bool :=
  fun _ => op.

(** The De Morgan dual, which is what the operation looks like once all three
   operands have had one bit complemented. [land]'s dual is [lor], [lor]'s is
   [land], and [lxor]'s is XNOR. *)
Definition dual_op (op : bool -> bool -> bool) (b2 b1 : bool) : bool :=
  negb (op (negb b2) (negb b1)).

(** The table for a window whose operands are biased by [2^(nbits-1)], so that
   signed intervals map to intervals: every position keeps [op] except the sign
   bit, where the bias complements all three operands. *)
Definition signed_table (op : bool -> bool -> bool) (nbits : nat)
  : nat -> bool -> bool -> bool :=
  fun k => if Nat.eqb (S k) nbits then dual_op op else op.

(** The window: per operand, an interval bound and a known-bits mask pair.

   [w_may*] are the bits that MAY be one and [w_mst*] the bits that MUST be
   one. These are exactly the two fields of the known-bits carrier in
   [Abstraction/KnownBits/KnownBits.v] — its [must0] is "not must-be-zero",
   i.e. may be one, so [w_may = must0 kb] and [w_mst = must1 kb]. The
   all-unknown mask is [w_may = -1], [w_mst = 0] ([kb_top]).

   The interval bounds are the *cross-bit* part of the constraint and are why
   the automaton carries tight-prefix flags at all; the masks are per-bit and
   memoryless, so they cost no state — see [digit_ok]. *)
Record BitWin := {
  w_lo2 : Z; w_hi2 : Z; w_may2 : Z; w_mst2 : Z;
  w_lo1 : Z; w_hi1 : Z; w_may1 : Z; w_mst1 : Z;
  w_lo0 : Z; w_hi0 : Z; w_may0 : Z; w_mst0 : Z;
}.

(** The window's digit bits at one position. *)
Record BitDigits := {
  d_lo2 : bool; d_hi2 : bool; d_may2 : bool; d_mst2 : bool;
  d_lo1 : bool; d_hi1 : bool; d_may1 : bool; d_mst1 : bool;
  d_lo0 : bool; d_hi0 : bool; d_may0 : bool; d_mst0 : bool;
}.

Definition wdigits (w : BitWin) (k : nat) : BitDigits :=
  {| d_lo2 := testbit_nat (w_lo2 w) k; d_hi2 := testbit_nat (w_hi2 w) k;
     d_may2 := testbit_nat (w_may2 w) k; d_mst2 := testbit_nat (w_mst2 w) k;
     d_lo1 := testbit_nat (w_lo1 w) k; d_hi1 := testbit_nat (w_hi1 w) k;
     d_may1 := testbit_nat (w_may1 w) k; d_mst1 := testbit_nat (w_mst1 w) k;
     d_lo0 := testbit_nat (w_lo0 w) k; d_hi0 := testbit_nat (w_hi0 w) k;
     d_may0 := testbit_nat (w_may0 w) k; d_mst0 := testbit_nat (w_mst0 w) k |}.

(** Tight-prefix flags, one pair per operand, numbered like everything else in
   the window: [2] is the left operand, [1] the right, [0] the result.
   [f?_lo] says the prefix consumed so far still equals that operand's *low*
   bound's prefix, [f?_hi] the same for the high bound. Both start [true] (the
   empty prefix equals every prefix) and are monotonically weakened. *)
Record BitFlags := {
  f2_lo : bool; f2_hi : bool;
  f1_lo : bool; f1_hi : bool;
  f0_lo : bool; f0_hi : bool;
}.

Definition bitflags_init : BitFlags :=
  {| f2_lo := true; f2_hi := true;
     f1_lo := true; f1_hi := true;
     f0_lo := true; f0_hi := true |}.

(** Structural equality on [BitFlags]. *)
Definition flags_eqb (s1 s2 : BitFlags) : bool :=
  Bool.eqb (f2_lo s1) (f2_lo s2) && Bool.eqb (f2_hi s1) (f2_hi s2)
  && Bool.eqb (f1_lo s1) (f1_lo s2) && Bool.eqb (f1_hi s1) (f1_hi s2)
  && Bool.eqb (f0_lo s1) (f0_lo s2) && Bool.eqb (f0_hi s1) (f0_hi s2).

(** Consume one digit [b] of one number against the tight flags and the bound
   bits [lb]/[hb] at this position; [None] if [b] escapes the bounds, else the
   new flags. *)
Definition one_step (el eh lb hb b : bool) : option (bool * bool) :=
  if (el && negb b && lb) || (eh && b && negb hb)
  then None
  else Some (el && Bool.eqb lb b, eh && Bool.eqb hb b).

(** The known-bits guard at one position: the digit [b] is legal when it is
   allowed to be one ([may]) if it is one, and is one whenever it must be.

   This is the whole known-bits contribution to the automaton. Unlike an
   interval bound, whose legality at position [k] depends on every digit above
   [k] — which is why [one_step] threads the tight-prefix flags — a known-bits
   mask is per-bit and memoryless. So it enters as a pure filter and the state
   type [BitFlags] is untouched: adding known-bits to this DP costs no states,
   and can only shrink the reachable table. *)
Definition digit_ok (may mst b : bool) : bool :=
  (may || negb b) && (b || negb mst).

(** The three digits at once; the result bit [b0] is [op b2 b1]. The masks are
   checked first, as a guard; the rest is unchanged. *)
Definition three_step (op : bool -> bool -> bool) (s : BitFlags)
  (d : BitDigits) (b2 b1 : bool) : option BitFlags :=
  let b0 := op b2 b1 in
  if negb (digit_ok (d_may2 d) (d_mst2 d) b2
           && digit_ok (d_may1 d) (d_mst1 d) b1
           && digit_ok (d_may0 d) (d_mst0 d) b0)
  then None else
  match one_step (f2_lo s) (f2_hi s) (d_lo2 d) (d_hi2 d) b2 with
  | None => None
  | Some (e2, h2) =>
    match one_step (f1_lo s) (f1_hi s) (d_lo1 d) (d_hi1 d) b1 with
    | None => None
    | Some (e1, h1) =>
      match one_step (f0_lo s) (f0_hi s) (d_lo0 d) (d_hi0 d) b0 with
      | None => None
      | Some (e0, h0) =>
        Some {| f2_lo := e2; f2_hi := h2;
                f1_lo := e1; f1_hi := h1;
                f0_lo := e0; f0_hi := h0 |}
      end
    end
  end.

(** A reach interval: the least and greatest reachable prefix value at a
   state, together with the [OR] and the [AND] of the reachable values. The
   interior may have holes, but the two endpoints are always real reachable
   values, and — since the reachable set of a state is closed under
   min/max of its own elements but [OR]/[AND] need no such closure — every
   component is exact.

   Four aggregates per *input operand*, numbered as everywhere else: [r2_*] for
   the left, [r1_*] for the right. One transition has both digits in hand, so
   carrying both costs eight accumulator updates instead of four and saves the
   entire second traversal of the table. *)
Record Reach := { r2_lo : Z; r2_hi : Z; r2_or : Z; r2_and : Z;
                  r1_lo : Z; r1_hi : Z; r1_or : Z; r1_and : Z }.

(** The DP table: an association from [BitFlags] to [Reach]. *)
Definition Table := list (BitFlags * Reach).

(** The join of two reaches at the same state: the union's extremes, on each
    operand's four aggregates.

    Named rather than inlined so that adding further per-state aggregates
    changes this function and nothing else that builds a [Reach]. Both
    extensions anticipated by the original four-field version have since been
    made here: the [OR]/[AND] pair, which is what makes the answer best on the
    ZInterval x KnownBits *product* rather than on its interval component, and
    the right operand's copy of all four. *)
Definition reach_join (r0 r : Reach) : Reach :=
  {| r2_lo := Z.min (r2_lo r0) (r2_lo r); r2_hi := Z.max (r2_hi r0) (r2_hi r);
     r2_or := Z.lor (r2_or r0) (r2_or r); r2_and := Z.land (r2_and r0) (r2_and r);
     r1_lo := Z.min (r1_lo r0) (r1_lo r); r1_hi := Z.max (r1_hi r0) (r1_hi r);
     r1_or := Z.lor (r1_or r0) (r1_or r); r1_and := Z.land (r1_and r0) (r1_and r) |}.

(** Merge the reach [r] into the interval stored under [s]. *)
Fixpoint table_add (s : BitFlags) (r : Reach) (t : Table) : Table :=
  match t with
  | nil => (s, r) :: nil
  | (s', r0) :: tl =>
      if flags_eqb s' s
      then (s', reach_join r0 r) :: tl
      else (s', r0) :: table_add s r tl
  end.

(** The digit-extension of a reach interval: adding the digit [b2] to the
    left-prefix shifts both of its endpoints by [pv = 2^k] when the digit is
    set, and by nothing when it is clear; [b1] does the same to the right
    prefix. Both aggregates gain the digit's bit: the [OR] because the
    extension ORs it into every value, the [AND] because *every* extended value
    has the digit as its bit [k], while [r?_and]'s own bit [k] is [0] — all
    prefixes have their low bits zero ([Reaches_low_bits_zero]). The [if]/[0]
    sits *inside* the fields so that the projections reduce with the digits
    unknown — [Reaches_ext_of] unifies its goal's [(if b2 then pv else 0)]
    shape with [Reaches_digit]'s conclusion. *)
Definition ext_of (pv : Z) (b2 b1 : bool) (r : Reach) : Reach :=
  {| r2_lo := r2_lo r + (if b2 then pv else 0);
     r2_hi := r2_hi r + (if b2 then pv else 0);
     r2_or := Z.lor (r2_or r) (if b2 then pv else 0);
     r2_and := Z.lor (r2_and r) (if b2 then pv else 0);
     r1_lo := r1_lo r + (if b1 then pv else 0);
     r1_hi := r1_hi r + (if b1 then pv else 0);
     r1_or := Z.lor (r1_or r) (if b1 then pv else 0);
     r1_and := Z.lor (r1_and r) (if b1 then pv else 0) |}.

(** One digit pair [(b2,b1)] from one source entry: if the pair keeps all three
   numbers inside their bounds ([three_step] returns the successor state), merge
   the digit-extension of [r] there; otherwise leave the accumulator alone. *)
Definition trans_pair (op : bool -> bool -> bool) (d : BitDigits)
  (s : BitFlags) (r : Reach) (pv : Z) (b2 b1 : bool) (acc : Table) : Table :=
  match three_step op s d b2 b1 with
  | None => acc
  | Some s' => table_add s' (ext_of pv b2 b1 r) acc
  end.

(** Process the four digit pairs [b2,b1] from one entry, extending the state's
   reach interval by the digit and adding to the accumulator. [pv] is [2^k].
   Explicit four steps (false false, false true, true false, true true) so the
   theory unfolds each with a single [trans_pair] application. *)
Definition trans_digits (op : bool -> bool -> bool) (d : BitDigits)
  (s : BitFlags) (r : Reach) (pv : Z) (acc : Table) : Table :=
  trans_pair op d s r pv true true
    (trans_pair op d s r pv true false
      (trans_pair op d s r pv false true
        (trans_pair op d s r pv false false acc))).

(** One DP transition: consume one digit of the window, from the reach table
   [t]. Each entry's reach interval is extended through the four digit pairs
   and merged into the successor table.

   The position's digits [d] and place value [pv] are *arguments*, not
   recomputed here: they depend on the bit, not on the table entry, and an
   earlier version that took [k] and [w] rebuilt a twelve-field [BitDigits]
   and a [2 ^ k] once per entry — several times per bit, for nothing. *)
Fixpoint step_dp (op : bool -> bool -> bool) (d : BitDigits) (pv : Z)
  (t : Table) : Table :=
  match t with
  | nil => nil
  | (s, r) :: tl => trans_digits op d s r pv (step_dp op d pv tl)
  end.

(** Fold the DP over the [nbits] digits, high to low. This is where the
   per-position digits and place value are computed, once each.

   The truth table is indexed by the bit position. At every position of a
   plain unsigned window it is the same table, but the *signed* layer needs one
   exception: with operands biased by [2^(nbits-1)] so that signed intervals
   stay intervals, the sign bit of all three operands is complemented, and the
   table there is the De Morgan dual ([signed_table] below). Position-indexing
   is what buys a single DP run instead of a split into sign quadrants.

   The place value is *threaded* down the recursion rather than recomputed as
   [2 ^ Z.of_nat k] at each position: halving is one shift, [Z.pow] is a
   square-and-multiply on a growing bignum. [dp_scan] carries it; [dp_fold]
   starts it at [2^nbits].

   The fold stops as soon as the table is empty. An empty table is absorbing
   ([step_dp op d pv nil = nil]) and means the constraint is unsatisfiable,
   which is exactly what [reach_extremes nil = None] goes on to report — so
   the remaining bits cannot change the answer. Unlike the forward transfer
   functions, a backward one is partial by construction and reaching that
   contradiction is its job; a contradiction between the interval bounds and
   the result shows up in the *high* bits, so this skips essentially the whole
   fold rather than a tail of it. Testing the *input* table rather than the
   result of the step also skips the [step_dp] call itself. *)
Fixpoint dp_scan (op : nat -> bool -> bool -> bool) (nbits : nat)
  (win : BitWin) (pv : Z) (t : Table) : Table :=
  match nbits with
  | O => t
  | S k => match t with
           | nil => nil
           | _ :: _ => let pv := Z.div2 pv in
                       dp_scan op k win pv (step_dp (op k) (wdigits win k) pv t)
           end
  end.

Definition dp_fold (op : nat -> bool -> bool -> bool) (nbits : nat)
  (win : BitWin) (t : Table) : Table :=
  dp_scan op nbits win (pow2_nat nbits) t.

(** The aggregates the DP returns: per input operand, the exact least/greatest
    value and the OR/AND of the whole reachable set. A record, not a nested
    tuple, so the theory destructures it by field name — no injection ladders
    on [(lo, hi, o, a)]. *)
Record Result := { res2_lo : Z; res2_hi : Z; res2_or : Z; res2_and : Z;
                   res1_lo : Z; res1_hi : Z; res1_or : Z; res1_and : Z }.

(** The component-wise merge of two results. *)
Definition result_join (p q : Result) : Result :=
  {| res2_lo := Z.min (res2_lo p) (res2_lo q);
     res2_hi := Z.max (res2_hi p) (res2_hi q);
     res2_or := Z.lor (res2_or p) (res2_or q);
     res2_and := Z.land (res2_and p) (res2_and q);
     res1_lo := Z.min (res1_lo p) (res1_lo q);
     res1_hi := Z.max (res1_hi p) (res1_hi q);
     res1_or := Z.lor (res1_or p) (res1_or q);
     res1_and := Z.land (res1_and p) (res1_and q) |}.

(** The aggregates of a single entry's reach: all eight components are the
    entry's own fields. *)
Definition Result_of (r : Reach) : Result :=
  {| res2_lo := r2_lo r; res2_hi := r2_hi r; res2_or := r2_or r; res2_and := r2_and r;
     res1_lo := r1_lo r; res1_hi := r1_hi r; res1_or := r1_or r; res1_and := r1_and r |}.

(** Collect the global min and max, and the OR and AND, of each input operand
    over the reachable terminal states. *)
Fixpoint reach_extremes (t : Table) : option Result :=
  match t with
  | nil => None
  | (s, r) :: tl =>
      match reach_extremes tl with
      | None => Some (Result_of r)
      | Some q => Some (result_join (Result_of r) q)
      end
  end.

(** The window from three interval-and-mask triples. *)
Definition mkwin (lo2 hi2 may2 mst2 lo1 hi1 may1 mst1 lo0 hi0 may0 mst0 : Z)
  : BitWin :=
  {| w_lo2 := lo2; w_hi2 := hi2; w_may2 := may2; w_mst2 := mst2;
     w_lo1 := lo1; w_hi1 := hi1; w_may1 := may1; w_mst1 := mst1;
     w_lo0 := lo0; w_hi0 := hi0; w_may0 := may0; w_mst0 := mst0 |}.

(** The all-unknown mask pair, i.e. [kb_top]: every bit may be one, none must
   be. A window built with it is the pure-interval problem. *)
Definition mkwin_itv (lo2 hi2 lo1 hi1 lo0 hi0 : Z) : BitWin :=
  mkwin lo2 hi2 (-1) 0 lo1 hi1 (-1) 0 lo0 hi0 (-1) 0.

(** * The signed window.

   With [W = S m] the representable range is [[-2^m, 2^m)] and [bias m] shifts
   it onto [[0, 2^(S m))]. The shift is *monotone*, so a signed interval maps to
   an interval — which is why the signed layer needs no split into sign
   quadrants and only one DP run. The masks are left all-unknown ([kb_top]),
   which is invariant under the shift's complement of the sign bit; a product
   client that has real masks must complement that one bit itself. *)
Definition bias (m : nat) (x : Z) : Z := x + pow2_nat m.

Definition signed_win (m : nat) (a2 b2 a1 b1 a0 b0 : Z) : BitWin :=
  mkwin (bias m a2) (bias m b2) (-1) 0
        (bias m a1) (bias m b1) (-1) 0
        (bias m a0) (bias m b0) (-1) 0.

(** The empty prefix, and the initial table that records it at the initial
    state. *)
Definition reach_zero : Reach :=
  {| r2_lo := 0; r2_hi := 0; r2_or := 0; r2_and := 0;
     r1_lo := 0; r1_hi := 0; r1_or := 0; r1_and := 0 |}.

Definition dp_init : Table := (bitflags_init, reach_zero) :: nil.

(** The eight aggregates of the two refinements: the bounds pairs the interface
    consumes, plus the OR/AND of each solution set — the product-answer half
    ([todo/bitop_backward_product.md]). *)
Definition bitop_backward_full (op : nat -> bool -> bool -> bool)
  (nbits : nat) (win : BitWin) : option Result :=
  reach_extremes (dp_fold op nbits win dp_init).

(** The backward result for both input operands, from one scan: [Some (p2, p1)]
    where [p2] bounds the possible [c2] and [p1] the possible [c1], or [None]
    when no triple satisfies.

    This is the whole point of carrying eight aggregates. The two operands are
    the two projections of one solution set, and every transition of the
    automaton already has both digits in hand, so the second traversal the
    earlier "run the left one on the swapped window" formulation needed bought
    nothing but a second pass over the table. Measured at 1.5x
    ([status/zinterval.md]). *)
Definition bitop_backward_pair (op : nat -> bool -> bool -> bool)
  (nbits : nat) (win : BitWin) : option ((Z * Z) * (Z * Z)) :=
  match bitop_backward_full op nbits win with
  | Some q => Some ((res2_lo q, res2_hi q), (res1_lo q, res1_hi q))
  | None => None
  end.

(** * From [ZInterval] to a window: the [Top] layer.

   The window layer above wants six finite bounds. A [ZInterval] operand may
   carry [Top] on either side, and no window contains that. The way out is not
   a boundedness table like the forward development's ([lor_low_top] /
   [lxor_high_top] in [ZIntervalOps.v]) but a single width computation and a
   single test on the answer — see the [Top]-layer section of
   [BitOpBackwardTheory.v] for why it is exact.

   [bitop_width] returns an [n] with [2^n] strictly above every *finite*
   bound of the three operands. Below [2^n] the bounds decide everything;
   above it, a bound that could have excluded a value is not there, so the
   solution set is closed under maps that move a value further out. Hence:

   - a window of [n + 7] bits is enough to see every solution up to that
     closure (three extra bits for the contraction of the left operand, three
     more for the two witnesses it needs), and
   - the answer's bound is [Top] exactly when the window's extreme escapes
     [±2^n].

   The two operands other than the one being refined get the wider truncation:
   the contraction that brings a witness inside the window can cost three bits,
   and they are the ones paying it. *)

Definition itv_absmax (i : interval) : Z :=
  Z.max (bound_absmax (fst i)) (bound_absmax (snd i)).

(** Load-bearing, not spec: [bitop_width]'s argument has to be *proved*
    positive so that [log2_nat_positive] applies and no sign test survives into
    the extracted code. [bound_absmax] is [Z.abs]-valued, so the magnitude is
    non-negative and the [+ 1] does the rest. *)
Lemma itv_absmax_nonneg (i : interval) : 0 <= itv_absmax i.
Proof.
  unfold itv_absmax, bound_absmax.
  destruct (fst i); destruct (snd i); lia.
Qed.

Lemma bitop_width_arg_positive (i2 i1 i0 : interval) :
  0 < Z.max (itv_absmax i2) (Z.max (itv_absmax i1) (itv_absmax i0)) + 1.
Proof.
  pose proof (itv_absmax_nonneg i2). pose proof (itv_absmax_nonneg i1).
  pose proof (itv_absmax_nonneg i0).
  repeat (apply Z.max_case_strong; intros); lia.
Qed.

Definition bitop_width (i2 i1 i0 : interval) : nat :=
  S (log2_nat_positive
       (Z.max (itv_absmax i2) (Z.max (itv_absmax i1) (itv_absmax i0)) + 1)
       (bitop_width_arg_positive i2 i1 i0)).


(** Truncation of a [Top] bound to the edge of a [p]-bit signed window; a
   finite bound is already inside and is kept. *)
Definition trunc_lo_pow (p : nat) (b : WithTop.with_top Z) : Z :=
  match b with WithTop.Top => - pow2_nat p | WithTop.NotTop z => z end.

Definition trunc_hi_pow (p : nat) (b : WithTop.with_top Z) : Z :=
  match b with WithTop.Top => pow2_nat p - 1 | WithTop.NotTop z => z end.

(** The refinement of *both* input operands of [op] against the three
   intervals, with [Top] handled.

   Split in two so that the theory can case on the DP's answer without first
   unfolding three [let]s: [bitop_pack] builds the window and runs the DP,
   [bitop_unpack] reads one answer back as an interval. The [Top] test is the
   whole [Top] layer: a bound escapes to [Top] exactly when the window's
   extreme leaves [±2^n], which by the closure argument in
   [BitOpBackwardTheory.v] happens exactly when the solution set is unbounded
   on that side. [None] from the DP means the constraint is unsatisfiable,
   which is [ZInterval.bottom].

   All three operands are truncated at the *same* width [n + 6], the window's
   own half-width, so a [Top] bound is simply the edge of the window. The
   earlier one-operand-at-a-time version truncated the operand it was refining
   three bits tighter, at [n + 3], and gave the other two the extra room the
   contraction of a witness needs ([solution_contract]). That asymmetry cannot
   survive fusion — each operand is a witness for the other, so both would have
   to be the wider one — and it is not needed: [n + 3] survives in the proof as
   the range in which a solution is its own witness, and the endpoint the
   tighter truncation used to supply is supplied instead by the contracted
   representative, which lands inside [±2^(n+3)] anyway. *)
Definition bitop_pack (op : bool -> bool -> bool) (n : nat)
  (i2 i1 i0 : interval) : option ((Z * Z) * (Z * Z)) :=
  bitop_backward_pair (signed_table op (S (n + 6))) (S (n + 6))
    (signed_win (n + 6)
       (trunc_lo_pow (n + 6) (fst i2)) (trunc_hi_pow (n + 6) (snd i2))
       (trunc_lo_pow (n + 6) (fst i1)) (trunc_hi_pow (n + 6) (snd i1))
       (trunc_lo_pow (n + 6) (fst i0)) (trunc_hi_pow (n + 6) (snd i0))).

Definition bitop_unpack (n : nat) (r : Z * Z) : interval :=
  match r with
  | (lo, hi) =>
      (if lo - pow2_nat (n + 6) <? - pow2_nat n
       then WithTop.Top else WithTop.NotTop (lo - pow2_nat (n + 6)),
       if pow2_nat n <=? hi - pow2_nat (n + 6)
       then WithTop.Top else WithTop.NotTop (hi - pow2_nat (n + 6)))
  end.

(** Both refinements, from one scan. The pair is what the interface consumes:
   a backward step refines the two operands together, and a γ-empty answer on
   either side is the same unsatisfiability. *)
Definition itv_bitop_backward_pair (op : bool -> bool -> bool)
  (i2 i1 i0 : interval) : interval * interval :=
  let n := bitop_width i2 i1 i0 in
  match bitop_pack op n i2 i1 i0 with
  | None => (ZInterval.bottom, ZInterval.bottom)
  | Some (p2, p1) => (bitop_unpack n p2, bitop_unpack n p1)
  end.
