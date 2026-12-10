(** * UnsignedBitwiseForwardOps.v - Forward bitwise transfer function on interval ×
    known-bits, as a digit DP.

    The computation is the interval × known-bits one, and it is deliberately
    _independent of where the known bits come from_. An operand is a bound pair
    plus a mask pair, that can come either from an interval × known-bits domain,
    or derived from interval × congruence.

    Sign and infinite bounds are not the _scan's_ problem, exactly as for the
    scans in [ZInterval/BitwiseOps.v]: it runs on a non-negative box of width
    [nbits], and the quadrant split ([qoff], [fsplit_fin]) sits at the bottom
    of this file. Only [Top] is the caller's, and only the interval component
    can carry it — a mask pair is finite-state. [BitwiseForwardTheory.v] is
    that caller ([interval_lor_dp]) and proves the layer.

    TODO: The top-level comment should be quite clean and help understand the file,
    the rest should be improved for clarity. *)

(** ** The algorithm.

    Given two operands, each a pair of bounded interval and known bits inside
    width-[nbits] non-negative window (represented in [FWin], compute the exact
    least and greatest value of [op c2 c1] over the window's concrete pairs for
    [c2] and [c1]: [Some (lo, hi)], or [None] when there is none.

    TODO: None cannot open when the arguments are non-empty; we should improve
    the algorithm based on that.

    The algorithm is a digit-DP: it folds a table [FTable] from the
    most-significant to least-significant bits.  [FTable] is a map from boolean
    flags state [FFlags] to the min and max value reached in that state
    ([FReach]): the result bits as chosen at their place value, and the
    positions not yet processed left at 0. The table is sparse: unreachable
    states are absent from [FTable]. For instance, if the final answer is
    [0b1010,0b1111] and only the last bit remains to be processed, then one of
    the states will have 0b1110 as its max, and the state, or another state,
    will have 0b1010 as its min.

    At each position the step picks one digit per operand, [b2] and [b1]; the
    result digit is [op b2 b1], and the two mask pairs filter the choice
    ([digit_ok]). What the flags record is how each pick is constrained by the
    bounds. There are four, one per bound per operand: a flag is [true] while
    the digits chosen so far for that operand are exactly that bound's digits at
    the same positions — *tight* on it — and [false] once they are not. All four
    start [true], the empty prefix being equal to every prefix, and only ever
    weaken: a prefix that differs from a bound's is strictly inside it, and no
    later digit brings it back.

    Tightness is exactly the condition under which a bound can reject a digit.
    If an operand is tight on the low bound, we reject [0] when the bound has a
    [1]; if tight on the high bound, we reject [1] when the bound has a 0 (both
    in [one_step]). When the flag is loose, the bounds can no longer be used to
    reject possible bits (but the known-bit mask still can).


    ** Exemple run, on a four-bit window, with [op = orb].

      The window: [c2] ranges over [3..12] with bit 1 known set ([fw_mst2 = 2]),
      which is [{3, 6, 7, 10, 11}]; [c1] is fixed at [5]. Their five [Z.lor]s are
      [7, 7, 7, 15, 15], so the image is [{7, 15}] and the answer is
      [Some (7, 15)]. 

      Four bits, positions 3 down to 0. A column is the whole table after that
      position has been consumed; a row is one state [g2_lo g2_hi g1_lo g1_hi],
      and each cell is that state's [FReach].
  <<
        bit           3        2        1        0
        place         8        4        2        1
        lo2 = 3       0        0        1        1
        hi2 = 12      1        1        0        0
        c1  = 5       0        1        0        1

        state   init  after 3  after 2  after 1  after 0
        TTTT    [0,0]    -        -        -        -
        TFTT      -    [ 0, 0]  [ 4, 4]  [ 6, 6]  [ 7, 7]
        FTTT      -    [ 8, 8]  [12,12]   dead      -
        FFTT      -       -     [ 4,12]  [ 6,14]  [ 7,15]
  >>
      [c1] is a point, so [b1] is forced at every position and operand 1 is
      never anything but tight on both bounds: every row ends [TT], and the run
      is about operand 2 alone.

      Position 3: [TTTT] is the initial entry and appears in no later
      column. Tight on both bounds means the digits chosen for [c2] so far match
      both [lo2] and [hi2]'s leading digits], which needs those two to agree
      that far. Before any digit is picked they do — all three are empty — and
      that is why [TTTT] starts alive. After bit 3 they do not: [lo2=3] leads
      with [0] and [hi2=12] with [1], so choosing [c2]'s bit (named [b2]) at
      position 3 to be [0] matches [lo2] and loses the high flag ([TFTT]) while
      picking [1] matches [hi2] and loses the low one ([FTTT]). In general
      [TTTT] lives exactly as long as the two bounds share leading digits.
      In both cases, the corresponding min and max reachable values are computed
      (0 if b2=0, 8 if b2=1).

      Position 2 is the merge. [TFTT] taking [b2 = 1] leaves the low bound, and
      [FTTT] taking [b2 = 0] leaves the high one; both land in [FFTT], and
      [freach_join] fuses [4, 4] with [12, 12] into [4, 12] — a reach whose two
      endpoints come from different prefixes.

      Positions 1 and 0 are one rejection clause each. At bit 1 the mask forces
      [b2 = 1] while [hi2] has [0] there: [FTTT], still tight on [hi2], is
      rejected and the row dies, while [FFTT] takes the same forced digit
      unexamined. Same digit, same position, opposite outcomes — the flags are
      the whole difference. At bit 0 it is the low bound's turn: [lo2] has [1],
      so [TFTT] cannot take [b2 = 0] and keeps [7, 7]; [FFTT], loose, takes both
      digits and reaches [7, 15] either way.

      The answer is not any one cell: [freach_extremes] takes the least and the
      greatest over the final column — [7] from both [TFTT] and [FFTT], [15]
      from [FFTT], hence [Some (7, 15)]. Here [FFTT] carries both, but this is not
      the case in general.  Both are right: [3 | 5 = 7] is the
      minimum and [11 | 5 = 15] the maximum, [11] being the largest member of
      [3..12] with bit 1 set.  [dp_run_tables] and [dp_run_answer] in
      [UnsignedBitwiseForwardTheory.v] check this run by computation.


      The file is divied in four layers: the core scan ([fdp_fold]); the early start
      ([bitop_forward_early]), which begins at the highest bit where either
      operand's bounds differ and restores the constant prefix by hand; the sign
      wrapper ([fsplit_fin] on [bitop_forward_q]), which splits each operand at
      zero and decodes by one uniform sign rule ([ooff]); and the fixed-[op]
      wrappers ([lor_forward], [land_forward], [lxor_forward] and their [_early] /
      [_fin] variants). *)

From Stdlib Require Import Bool ZArith Lia List.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
(* For [span_width]. *)
Require Import ZIntervalKnownBits.
Require Import Transfer_function.ZInterval.BitwiseOps.
(* For [one_step] (the tight-prefix transition) and [digit_ok] (the
   known-bits digit filter). *)
Require Import Transfer_function.ZInterval.BitAutomatonOps.

Open Scope Z_scope.


(** ** The window: two operands, each a bound pair and a mask pair.

    One quadruple per operand — low bound, high bound, then the two masks —
    operand 2 first, per the library's downward operand numbering. Eight bare
    [Z]: the bounds are not [WithTop] and the masks are not the [KnownBits]
    carrier, the [Top] and sign layers having been stripped before the scan.
    It is a window, not a point of a domain, and what
    it means is one set of values per operand, [fwin_operand2] /
    [fwin_operand1] in [UnsignedBitwiseForwardTheory.v]. Built by [mkfwin_itv] mask-free,
    or by [fwin_of_zikb] ([BitwiseForwardProductOps.v]) with a known-bits
    pair's masks.

    Masks follow [BitOpBackwardOps.BitWin]'s convention — the two fields of
    [Abstraction/KnownBits/KnownBits.v]'s carrier read as _position masks_:
    [f_may = kb.(must0)], [f_mst = kb.(must1)], all-unknown being [f_may = -1],
    [f_mst = 0] ([kb_top]). No complement is taken: [f_may] is [must0]'s word
    unchanged, only renamed, because the field carries two readings — "may be
    1" as a position mask, which is what a digit filter wants, and the value
    reading that named it. [BitWin] has the full statement. *)
Record FWin := {
  fw_lo2 : Z; fw_hi2 : Z; fw_may2 : Z; fw_mst2 : Z;
  fw_lo1 : Z; fw_hi1 : Z; fw_may1 : Z; fw_mst1 : Z;
}.

(** The window's digit bits at one position. *)
Record FDigits := {
  fd_lo2 : bool; fd_hi2 : bool; fd_may2 : bool; fd_mst2 : bool;
  fd_lo1 : bool; fd_hi1 : bool; fd_may1 : bool; fd_mst1 : bool;
}.

(** ** State: one tight-prefix pair per operand.

    [true] while the prefix so far still equals that bound's prefix, [false]
    once it does not (see the algorithm above). Four booleans, so 16 states —
    and the masks add none, being per-bit and memoryless ([digit_ok]). Measured
    mean live states: 4.56 of 16, max 9, which is why the table is a sparse list
    rather than a 16-slot array. *)
Record FFlags := {
  g2_lo : bool; g2_hi : bool;
  g1_lo : bool; g1_hi : bool;
}.

(** ** Aggregate: the least and greatest result reachable at a state.

    The result digits chosen so far, read as a value at their place values. Only
    the two extremes are kept ([ftable_ok] in [UnsignedBitwiseForwardTheory.v] is why they
    suffice); both are carried in one table, since they never interact and one
    scan is cheaper than two. *)
Record FReach := { fr_lo : Z; fr_hi : Z }.

Module Private.



Definition fwdigits (w : FWin) (k : InBits.t) : FDigits :=
  {| fd_lo2 := ZInBits.testbit (fw_lo2 w) k; fd_hi2 := ZInBits.testbit (fw_hi2 w) k;
     fd_may2 := ZInBits.testbit (fw_may2 w) k; fd_mst2 := ZInBits.testbit (fw_mst2 w) k;
     fd_lo1 := ZInBits.testbit (fw_lo1 w) k; fd_hi1 := ZInBits.testbit (fw_hi1 w) k;
     fd_may1 := ZInBits.testbit (fw_may1 w) k; fd_mst1 := ZInBits.testbit (fw_mst1 w) k |}.


Definition fflags_init : FFlags :=
  {| g2_lo := true; g2_hi := true; g1_lo := true; g1_hi := true |}.

Definition fflags_eqb (s s' : FFlags) : bool :=
  Bool.eqb (g2_lo s) (g2_lo s') && Bool.eqb (g2_hi s) (g2_hi s') &&
  Bool.eqb (g1_lo s) (g1_lo s') && Bool.eqb (g1_hi s) (g1_hi s').


Definition freach_zero : FReach := {| fr_lo := 0; fr_hi := 0 |}.

Definition freach_join (r0 r : FReach) : FReach :=
  {| fr_lo := Z.min (fr_lo r0) (fr_lo r); fr_hi := Z.max (fr_hi r0) (fr_hi r) |}.

(** ** The table: the live states, as an association list.

    One entry per state that some prefix reaches, keyed by the flags; a state
    nothing reaches is absent rather than stored empty, so the list holds the
    live states only. [ftable_add] scans for the key ([fflags_eqb]), joining
    the aggregates on a hit and appending on a miss, so entry order is the
    order in which states were first reached and carries no meaning. *)
Definition FTable := list (FFlags * FReach).

Fixpoint ftable_add (s : FFlags) (r : FReach) (t : FTable) : FTable :=
  match t with
  | nil => (s, r) :: nil
  | (s', r0) :: tl =>
      if fflags_eqb s' s
      then (s', freach_join r0 r) :: tl
      else (s', r0) :: ftable_add s r tl
  end.

(** ** One transition.

    The masks are checked first, as a pure guard; then each operand's
    tight-prefix pair advances by [one_step]. [None] from any of the three is
    an illegal digit pair, and the entry is dropped. *)
Definition two_step (s : FFlags) (d : FDigits) (b2 b1 : bool) : option FFlags :=
  if negb (digit_ok (fd_may2 d) (fd_mst2 d) b2
           && digit_ok (fd_may1 d) (fd_mst1 d) b1)
  then None else
  match one_step (g2_lo s) (g2_hi s) (fd_lo2 d) (fd_hi2 d) b2 with
  | None => None
  | Some (e2l, e2h) =>
      match one_step (g1_lo s) (g1_hi s) (fd_lo1 d) (fd_hi1 d) b1 with
      | None => None
      | Some (e1l, e1h) =>
          Some {| g2_lo := e2l; g2_hi := e2h; g1_lo := e1l; g1_hi := e1h |}
      end
  end.

(** Extend one entry by one digit pair. The result digit is [op b2 b1] and
    contributes the place value when set, to both extremes alike. *)
Definition push (op : bool -> bool -> bool) (d : FDigits) (pv : Z)
  (s : FFlags) (r : FReach) (b2 b1 : bool) (t : FTable) : FTable :=
  match two_step s d b2 b1 with
  | None => t
  | Some s' =>
      let add := if op b2 b1 then pv else 0 in
      ftable_add s' {| fr_lo := fr_lo r + add; fr_hi := fr_hi r + add |} t
  end.

(** All four digit pairs of one entry. *)
Definition step_entry (op : bool -> bool -> bool) (d : FDigits) (pv : Z)
  (e : FFlags * FReach) (t : FTable) : FTable :=
  let (s, r) := e in
  push op d pv s r true true
    (push op d pv s r true false
      (push op d pv s r false true
        (push op d pv s r false false t))).

Fixpoint step_ftable (op : bool -> bool -> bool) (d : FDigits) (pv : Z)
  (t : FTable) : FTable :=
  match t with
  | nil => nil
  | e :: tl => step_entry op d pv e (step_ftable op d pv tl)
  end.

(** ** The scan.

    Position [k] contributes [2 ^ k], [ZInBits.pow2 k]: one shift, as in
    [BitwiseOps.v]'s scans. An empty table is absorbing and means the window
    is unsatisfiable; the step leaves it alone, and
    [freach_extremes nil = None] reports it. *)
Definition fdp_step (op : bool -> bool -> bool) (w : FWin) (k : InBits.t)
  (t : FTable) : FTable :=
  match t with
  | nil => nil
  | _ :: _ => step_ftable op (fwdigits w k) (ZInBits.pow2 k) t
  end.

Definition fdp_init : FTable := (fflags_init, freach_zero) :: nil.

(** The scan from scratch: the empty prefix, all flags tight, positions
    [nbits - 1] down to [0]. *)
Definition fdp_fold (op : bool -> bool -> bool) (nbits : InBits.t) (w : FWin)
  : FTable :=
  InBits.for_down nbits (fdp_step op w) fdp_init.

(** The extremes over every live state; [None] exactly when the table is
    empty. *)
Fixpoint freach_extremes (t : FTable) : option (Z * Z) :=
  match t with
  | nil => None
  | (_, r) :: tl =>
      match freach_extremes tl with
      | None => Some (fr_lo r, fr_hi r)
      | Some (lo, hi) => Some (Z.min lo (fr_lo r), Z.max hi (fr_hi r))
      end
  end.

(** The extremes of [op] over the window: [Some (lo, hi)], or [None] when no
    digit assignment satisfies it. *)
Definition bitop_forward (op : bool -> bool -> bool) (nbits : InBits.t) (w : FWin)
  : option (Z * Z) :=
  freach_extremes (fdp_fold op nbits w).

Definition lor_forward (nbits : InBits.t) (w : FWin) : option (Z * Z) :=
  bitop_forward orb nbits w.

Definition land_forward (nbits : InBits.t) (w : FWin) : option (Z * Z) :=
  bitop_forward andb nbits w.

Definition lxor_forward (nbits : InBits.t) (w : FWin) : option (Z * Z) :=
  bitop_forward xorb nbits w.

(** ** The early start.

    Above the highest bit at which an operand's _bounds_ differ that operand
    is constant: no digit choice is available, both tight flags stay set, and
    the reach is [op] of the two constant prefixes. So the scan may start
    there, and [bitop_forward_early] does — running [bitop_forward] on
    [fwin_weff] bits and putting the skipped prefix back. Measured, this is
    what makes the DP beat every other route on operands narrow in a wide word;
    it is exact, not an
    approximation ([bitop_forward_early_E] in [UnsignedBitwiseForwardTheory.v]).

    Exact only where the masks accept the skipped prefix: a mask rejecting a
    _forced_ digit empties a window the narrow run reports as non-empty. That
    is [bitop_forward_early_E]'s remaining obligation, discharged outright on a
    mask-free window and not on a derived one. *)

(** A value's bits below [k]. *)
Definition lo_part (k : InBits.t) (x : Z) : Z := Z.land x (ZInBits.ones k).

(** [span_width]'s obligation, met by construction: the scan reads only the
    bits below [nbits], and those are a non-negative pair. *)
Lemma lo_part_lxor_nonneg (k : InBits.t) (l h : Z) :
  0 <= Z.lxor (lo_part k l) (lo_part k h).
Proof.
  unfold lo_part.
  assert (Hm : 0 <= ZInBits.ones k).
  { apply ZInBits.ones_nonneg. }
  apply Z.lxor_nonneg. split; intros _; apply Z.land_nonneg; right; exact Hm.
Qed.

(** Where the early start cuts: the number of low bits that vary in either
    operand, counted on the [nbits] bits the scan reads. Counting there rather
    than on the whole bounds does two things: truncated bounds are
    non-negative, so [span_width]'s one-sign condition holds by construction
    ([lo_part_lxor_nonneg]); and the count cannot exceed [nbits], so the
    caller needs no [min]. On a window that fits in [nbits] bits the
    truncation changes nothing ([fwin_weff_fits]).

    The mask is bound once, since extraction shares no subexpression;
    [fwin_weffE] is the unshared form the proofs read. *)
Definition fwin_weff (nbits : InBits.t) (w : FWin) : InBits.t :=
  let m := ZInBits.ones nbits in
  InBits.max
    (span_width (Z.land (fw_lo2 w) m) (Z.land (fw_hi2 w) m)
       (lo_part_lxor_nonneg nbits (fw_lo2 w) (fw_hi2 w)))
    (span_width (Z.land (fw_lo1 w) m) (Z.land (fw_hi1 w) m)
       (lo_part_lxor_nonneg nbits (fw_lo1 w) (fw_hi1 w))).

(** A value's bits at [k] and above, left in place. *)
Definition hi_part (k : InBits.t) (x : Z) : Z := Z.ldiff x (ZInBits.ones k).

(** The concrete operation is an argument as well as its truth table: the
    skipped prefix is [op] of the two bounds' prefixes, and computing it from
    the table one bit at a time would re-scan exactly the bits being skipped. *)
Definition bitop_forward_early (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (nbits : InBits.t) (w : FWin) : option (Z * Z) :=
  let k := fwin_weff nbits w in
  match bitop_forward op k w with
  | None => None
  | Some (lo, hi) =>
      let c := hi_part k (opZ (fw_lo2 w) (fw_lo1 w)) in
      Some (c + lo, c + hi)
  end.

Definition lor_forward_early (nbits : InBits.t) (w : FWin) : option (Z * Z) :=
  bitop_forward_early Z.lor orb nbits w.

Definition land_forward_early (nbits : InBits.t) (w : FWin) : option (Z * Z) :=
  bitop_forward_early Z.land andb nbits w.

Definition lxor_forward_early (nbits : InBits.t) (w : FWin) : option (Z * Z) :=
  bitop_forward_early Z.lxor xorb nbits w.

(** * Sign, quadrants, and [Top].

    Everything above is a non-negative box of width [nbits]. A signed interval
    becomes one by encoding each operand into [2 ^ W] residues, which inside a
    quadrant is a translation by [qoff] ([ZInterval/BitwiseOps.v], reused as
    it stands). The shipped scans do the same and then subtract an offset that
    is [Z.max] of the two for [Z.lor], [Z.min] for [Z.land] and [Z.lxor] for
    [Z.lxor] — three formulas, one per operation.

    _There is only one formula._ Inside a quadrant every bit of an operand
    at or above [W - 1] is its sign bit, so the result's sign bit is [op] of
    the two signs, and the three shipped offsets are that read at three truth
    tables. The DP takes the table as an argument, so it gets the sign rule
    for free where the closed forms each needed their own. *)
Definition ooff (op : bool -> bool -> bool) (W : InBits.t) (a c : Z) : Z :=
  if op (a <? 0) (c <? 0) then ZInBits.pow2 W else 0.

(** Encoding shifts the bounds and leaves the masks alone: adding [2 ^ W]
    changes no bit below [W], and [kb_val W] reads no other. *)
Definition fwin_enc (W : InBits.t) (w : FWin) : FWin :=
  {| fw_lo2 := fw_lo2 w + BitwiseOps.qoff W (fw_lo2 w);
     fw_hi2 := fw_hi2 w + BitwiseOps.qoff W (fw_lo2 w);
     fw_may2 := fw_may2 w; fw_mst2 := fw_mst2 w;
     fw_lo1 := fw_lo1 w + BitwiseOps.qoff W (fw_lo1 w);
     fw_hi1 := fw_hi1 w + BitwiseOps.qoff W (fw_lo1 w);
     fw_may1 := fw_may1 w; fw_mst1 := fw_mst1 w |}.

(** Replacing one operand's bounds, for the split at zero. *)
Definition fwin_seg2 (lo hi : Z) (w : FWin) : FWin :=
  {| fw_lo2 := lo; fw_hi2 := hi; fw_may2 := fw_may2 w; fw_mst2 := fw_mst2 w;
     fw_lo1 := fw_lo1 w; fw_hi1 := fw_hi1 w;
     fw_may1 := fw_may1 w; fw_mst1 := fw_mst1 w |}.

Definition fwin_seg1 (lo hi : Z) (w : FWin) : FWin :=
  {| fw_lo2 := fw_lo2 w; fw_hi2 := fw_hi2 w;
     fw_may2 := fw_may2 w; fw_mst2 := fw_mst2 w;
     fw_lo1 := lo; fw_hi1 := hi; fw_may1 := fw_may1 w; fw_mst1 := fw_mst1 w |}.

(** The join of two answers. Unlike the shipped [split_quadrant], which joins
    one bound at a time because its two scans are separate functions, the DP
    returns both extremes from one run — and may return none at all, which a
    scan over an interval cannot: a mask can empty a half. *)
Definition fopt_join (o2 o1 : option (Z * Z)) : option (Z * Z) :=
  match o2 with
  | None => o1
  | Some (l2, h2) =>
      match o1 with
      | None => o2
      | Some (l1, h1) => Some (Z.min l2 l1, Z.max h2 h1)
      end
  end.

(** One quadrant: encode, run, decode. Two cores, the plain scan and the early
    start; [UnsignedBitwiseForwardTheory.v] proves them equal on a mask-free window and
    everything below is stated once, over the core.

    Encode and decode are the same for both, so they are taken once, over the
    core — the parameter [fsplit_r] and [fsplit_fin] already take. *)
Definition bitop_forward_decode (core : InBits.t -> FWin -> option (Z * Z))
  (op : bool -> bool -> bool) (W : InBits.t) (w : FWin) : option (Z * Z) :=
  match core W (fwin_enc W w) with
  | None => None
  | Some (lo, hi) =>
      let o := ooff op W (fw_lo2 w) (fw_lo1 w) in Some (lo - o, hi - o)
  end.

Definition bitop_forward_q (op : bool -> bool -> bool) (W : InBits.t) (w : FWin)
  : option (Z * Z) :=
  bitop_forward_decode (bitop_forward op) op W w.

Definition bitop_forward_q_early (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (W : InBits.t) (w : FWin) : option (Z * Z) :=
  bitop_forward_decode (bitop_forward_early opZ op) op W w.

(** Splitting an operand at zero, right first then left — the shape of
    [BitwiseOps.split_quadrant] / [split_fin], over a window instead of four
    bounds. *)
Definition fsplit_r (core : InBits.t -> FWin -> option (Z * Z))
    (W : InBits.t) (w : FWin) : option (Z * Z) :=
  if fw_hi1 w <? 0 then core W w
  else if 0 <=? fw_lo1 w then core W w
  else fopt_join (core W (fwin_seg1 (fw_lo1 w) (-1) w))
                 (core W (fwin_seg1 0 (fw_hi1 w) w)).

Definition fsplit_fin (core : InBits.t -> FWin -> option (Z * Z))
    (W : InBits.t) (w : FWin) : option (Z * Z) :=
  if fw_hi2 w <? 0 then fsplit_r core W w
  else if 0 <=? fw_lo2 w then fsplit_r core W w
  else fopt_join (fsplit_r core W (fwin_seg2 (fw_lo2 w) (-1) w))
                 (fsplit_r core W (fwin_seg2 0 (fw_hi2 w) w)).

Definition bitop_forward_fin (op : bool -> bool -> bool) (W : InBits.t) (w : FWin)
  : option (Z * Z) := fsplit_fin (bitop_forward_q op) W w.

Definition bitop_forward_fin_early (opZ : Z -> Z -> Z)
  (op : bool -> bool -> bool) (W : InBits.t) (w : FWin) : option (Z * Z) :=
  fsplit_fin (bitop_forward_q_early opZ op) W w.

End Private.

#[local] Definition bitop_forward := Private.bitop_forward.
#[local] Definition lor_forward := Private.lor_forward.
#[local] Definition land_forward := Private.land_forward.
#[local] Definition lxor_forward := Private.lxor_forward.
#[local] Definition fwin_weff := Private.fwin_weff.
#[local] Definition ooff := Private.ooff.
#[local] Definition fwin_enc := Private.fwin_enc.
#[local] Definition fwin_seg2 := Private.fwin_seg2.
#[local] Definition fwin_seg1 := Private.fwin_seg1.
#[local] Definition fopt_join := Private.fopt_join.
#[local] Definition bitop_forward_decode := Private.bitop_forward_decode.
#[local] Definition bitop_forward_q := Private.bitop_forward_q.
#[local] Definition bitop_forward_q_early := Private.bitop_forward_q_early.
#[local] Definition fsplit_r := Private.fsplit_r.
#[local] Definition fsplit_fin := Private.fsplit_fin.
#[local] Definition bitop_forward_fin := Private.bitop_forward_fin.
#[local] Definition bitop_forward_fin_early := Private.bitop_forward_fin_early.
