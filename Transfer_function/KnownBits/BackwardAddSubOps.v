(* Backward addition and subtraction for integer known bits.

   Given known bits for [x], [y] and [r], refine all three masks using
   [x + y = r]. At each bit position the masks determine which operand bits
   and sum bits are possible. The carry is the only information passed
   between positions. A choice of bits is possible in a solution if its
   carry-in can be reached from bit zero and its carry-out is consistent
   with all higher bits.

   [bw_lo] and [bw_hi] compute the smallest and largest reachable carries.
   [bw_coreach_of] scans down from the sign bits to check which carries are
   consistent with the higher positions. Subtraction uses the same
   calculation with the arguments permuted, since [x - y = r] is equivalent
   to [y + r = x].

   For example, suppose [x] is between 4 and 7, [y] is between 0 and 3, and
   [r = 4]. Only [x = 4] works. Computing [r - y] first gives the values 1
   through 4. Their known-bits abstraction leaves all three low bits
   unknown, so intersecting it with the original mask for [x] misses this
   refinement.

   See [BackwardAddSubTheory.v] for the proofs. *)

From Stdlib Require Import ZArith.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import KnownBits.
Require Import Transfer_function.KnownBits.MulOps.   (* [mask_start] *)

Open Scope Z_scope.

(** * Carry transitions

    Bit [i] of [t01], for example, is set if the masks allow a carry-in of 0
    and a carry-out of 1 at position [i]. Equal operand bits give a sum bit
    equal to the carry-in and a carry-out equal to the operand bits.
    Different operand bits complement the carry-in for the sum and leave it
    unchanged for the carry-out. *)
Record bw_transitions := {
  t00 : Z;
  t01 : Z;
  t10 : Z;
  t11 : Z
}.

Definition bw_transitions_of (kb2 kb1 kb0 : must0_must1) : bw_transitions :=
  let x1 := kb2.(must0) in let x0 := Z.lnot kb2.(must1) in
  let y1 := kb1.(must0) in let y0 := Z.lnot kb1.(must1) in
  let r1 := kb0.(must0) in let r0 := Z.lnot kb0.(must1) in
  let e0 := Z.land x0 y0 in
  let e1 := Z.land x1 y1 in
  let od := Z.lor (Z.land x0 y1) (Z.land x1 y0) in
  {| t00 := Z.lor (Z.land r0 e0) (Z.land r1 od);
     t01 := Z.land r0 e1;
     t10 := Z.land r1 e0;
     t11 := Z.lor (Z.land r1 e1) (Z.land r0 od) |}.

(** * Reachable carries

    Bit [i] of [carry_word a b] is the carry into position [i] in [a + b].
    We encode the three possible updates to a carry as pairs of addend bits.
    The pair [(0,0)] clears the carry, [(1,0)] preserves it, and [(1,1)]
    sets it. One integer addition applies these updates across all
    positions. *)
Definition carry_word (a b : Z) : Z := Z.lxor (a + b) (Z.lxor a b).

(** At a reachable position, the minimum and maximum carry specify the
    entire set of possible carries. Carry 0 is possible if [lo] is clear,
    and carry 1 is possible if [hi] is set. Where both carries have
    successors, the smallest and largest successors are monotone in the
    incoming carry. To update the minimum, take the smallest successor of
    the current minimum. For the maximum, take the largest successor of the
    current maximum. If an endpoint has no successor, use the transitions
    from the other carry. This works when both carries were reachable. If
    the only reachable carry has no transition, [bw_viol] records a
    contradiction. Its sign bit covers the infinitely repeated high bits. *)

Definition bw_empty0 (t : bw_transitions) : Z := Z.lnot (Z.lor t.(t00) t.(t01)).
Definition bw_empty1 (t : bw_transitions) : Z := Z.lnot (Z.lor t.(t10) t.(t11)).

(** Updates for the minimum reachable carry. Where carry 0 has an outgoing
    transition, [Z.lnot t00] gives its smallest possible carry-out. *)
Definition bw_g0 (t : bw_transitions) : Z :=
  Z.lor (Z.land (bw_empty0 t) (Z.lnot t.(t10)))
        (Z.land (Z.lnot (bw_empty0 t)) (Z.lnot t.(t00))).
Definition bw_g1 (t : bw_transitions) : Z :=
  Z.lor (Z.land (bw_empty1 t) (Z.lnot t.(t00)))
        (Z.land (Z.lnot (bw_empty1 t)) (Z.lnot t.(t10))).

(** Updates for the maximum reachable carry. [t01] and [t11] indicate
    whether carry-out 1 is possible for each carry-in. *)
Definition bw_h0 (t : bw_transitions) : Z :=
  Z.lor (Z.land (bw_empty0 t) t.(t11))
        (Z.land (Z.lnot (bw_empty0 t)) t.(t01)).
Definition bw_h1 (t : bw_transitions) : Z :=
  Z.lor (Z.land (bw_empty1 t) t.(t01))
        (Z.land (Z.lnot (bw_empty1 t)) t.(t11)).

Definition bw_lo (t : bw_transitions) : Z := carry_word (bw_g1 t) (bw_g0 t).
Definition bw_hi (t : bw_transitions) : Z := carry_word (bw_h1 t) (bw_h0 t).

(** A contradiction occurs when the only reachable carry has no outgoing
    transition. This happens when [lo] is 1 and carry 1 is blocked, or when
    [hi] is 0 and carry 0 is blocked. The transfer function passes its
    precomputed bounds to [bw_viol_w]. The proofs use [bw_viol t] for the
    same mask. *)
Definition bw_viol_w (t : bw_transitions) (lo hi : Z) : Z :=
  Z.lor (Z.land lo (bw_empty1 t))
        (Z.land (Z.lnot hi) (bw_empty0 t)).

Definition bw_viol (t : bw_transitions) : Z := bw_viol_w t (bw_lo t) (bw_hi t).

(** * Carries consistent with the higher bits

    Bit [i] of [nc0] is set if a carry of 0 into position [i + 1] permits a
    solution from there upwards. [nc1] gives the corresponding answer for
    carry 1. Above a finite bound, the four transition words repeat their
    sign bits. In this region a carry can continue indefinitely if it has a
    self-loop or can reach the other carry's self-loop in one step. This
    gives the starting values for the downward scan. *)
Record bw_coreach := {
  nc0 : Z;
  nc1 : Z
}.

(** Above this bound, and at the bound itself, each transition word repeats
    its sign bit. *)
Definition bw_bound (t : bw_transitions) : InBits.t :=
  InBits.max
    (InBits.max (mask_start t.(t00)) (mask_start t.(t01)))
    (InBits.max (mask_start t.(t10)) (mask_start t.(t11))).

(** A carry can continue through the constant tail if it has a self-loop or
    can reach one. *)
Definition bw_ct0 (t : bw_transitions) : bool :=
  orb (t.(t00) <? 0) (andb (t.(t01) <? 0) (t.(t11) <? 0)).
Definition bw_ct1 (t : bw_transitions) : bool :=
  orb (t.(t11) <? 0) (andb (t.(t10) <? 0) (t.(t00) <? 0)).

(** Store the two answers for position [i + 1] in bit [i] of the
    accumulators. Then use the transitions at [i] to compute the answers for
    the next iteration.

    The shift and OR implement [Z.setbit] using operations available in the
    OCaml extraction. For masks of significant width [w], the scan takes
    [O(w)] bigint operations. Setting individual bits in immutable integers
    can copy [O(w²)] bits in total. *)
Definition bw_costep (t : bw_transitions) (i : InBits.t)
    (st : Z * Z * bool * bool) : Z * Z * bool * bool :=
  let '(acc0, acc1, c0, c1) := st in
  (if c0 then Z.lor acc0 (ZInBits.shiftl 1 i) else acc0,
   if c1 then Z.lor acc1 (ZInBits.shiftl 1 i) else acc1,
   orb (andb (ZInBits.testbit t.(t00) i) c0)
       (andb (ZInBits.testbit t.(t01) i) c1),
   orb (andb (ZInBits.testbit t.(t10) i) c0)
       (andb (ZInBits.testbit t.(t11) i) c1)).

Definition bw_tail (ct : bool) (bound : InBits.t) : Z :=
  if ct then ZInBits.shiftl (-1) bound else 0.

Definition bw_coreach_of (t : bw_transitions) : bw_coreach :=
  let bound := bw_bound t in
  let '(acc0, acc1, _, _) :=
    InBits.for_down bound (bw_costep t)
      (bw_tail (bw_ct0 t) bound, bw_tail (bw_ct1 t) bound,
       bw_ct0 t, bw_ct1 t) in
  {| nc0 := acc0; nc1 := acc1 |}.

(** * Possible operand and result bits

    For a fixed addend bit [v], try both carry-ins and both bits of the
    other addend. [p0] and [p1] say which partner bits are allowed. [q0] and
    [q1] do the same for the sum. A choice must also have a reachable
    carry-in and a carry-out consistent with the higher bits. The caller
    supplies the reachability bounds [lo] and [hi]. *)
Definition addend_can0 (lo hi : Z) (co : bw_coreach) (p0 p1 q0 q1 : Z) : Z :=
  let in0 := Z.lnot lo in
  let in1 := hi in
  Z.lor (Z.lor (Z.land (Z.land in0 p0) (Z.land q0 co.(nc0)))
               (Z.land (Z.land in0 p1) (Z.land q1 co.(nc0))))
        (Z.lor (Z.land (Z.land in1 p0) (Z.land q1 co.(nc0)))
               (Z.land (Z.land in1 p1) (Z.land q0 co.(nc1)))).

Definition addend_can1 (lo hi : Z) (co : bw_coreach) (p0 p1 q0 q1 : Z) : Z :=
  let in0 := Z.lnot lo in
  let in1 := hi in
  Z.lor (Z.lor (Z.land (Z.land in0 p0) (Z.land q1 co.(nc0)))
               (Z.land (Z.land in0 p1) (Z.land q0 co.(nc1))))
        (Z.lor (Z.land (Z.land in1 p0) (Z.land q0 co.(nc1)))
               (Z.land (Z.land in1 p1) (Z.land q1 co.(nc1)))).

(** For a fixed sum bit [v], the left operand bit and carry-in determine the
    right bit by xor. [a0] and [a1] give the choices for the left operand,
    and [b0] and [b1] those for the right. *)
Definition sum_can0 (lo hi : Z) (co : bw_coreach) (a0 a1 b0 b1 : Z) : Z :=
  let in0 := Z.lnot lo in
  let in1 := hi in
  Z.lor (Z.lor (Z.land (Z.land in0 a0) (Z.land b0 co.(nc0)))
               (Z.land (Z.land in0 a1) (Z.land b1 co.(nc1))))
        (Z.lor (Z.land (Z.land in1 a0) (Z.land b1 co.(nc1)))
               (Z.land (Z.land in1 a1) (Z.land b0 co.(nc1)))).

Definition sum_can1 (lo hi : Z) (co : bw_coreach) (a0 a1 b0 b1 : Z) : Z :=
  let in0 := Z.lnot lo in
  let in1 := hi in
  Z.lor (Z.lor (Z.land (Z.land in0 a0) (Z.land b1 co.(nc0)))
               (Z.land (Z.land in0 a1) (Z.land b0 co.(nc0))))
        (Z.lor (Z.land (Z.land in1 a0) (Z.land b0 co.(nc0)))
               (Z.land (Z.land in1 a1) (Z.land b1 co.(nc1)))).

(** * Refining the three masks for [x + y = r]

    For each variable, intersect its original mask with the bit values
    allowed by the transitions. If the constraint is unsatisfiable, return
    [kb_bottom] for all three variables. *)
Definition kb_backward_add3 (kb2 kb1 kb0 : must0_must1)
  : must0_must1 * must0_must1 * must0_must1 :=
  let t := bw_transitions_of kb2 kb1 kb0 in
  let lo := bw_lo t in
  let hi := bw_hi t in
  if negb (bw_viol_w t lo hi =? 0) then (kb_bottom, kb_bottom, kb_bottom)
  else
    let co := bw_coreach_of t in
    let x1 := kb2.(must0) in let x0 := Z.lnot kb2.(must1) in
    let y1 := kb1.(must0) in let y0 := Z.lnot kb1.(must1) in
    let r1 := kb0.(must0) in let r0 := Z.lnot kb0.(must1) in
    let canx0 := Z.land x0 (addend_can0 lo hi co y0 y1 r0 r1) in
    let canx1 := Z.land x1 (addend_can1 lo hi co y0 y1 r0 r1) in
    let cany0 := Z.land y0 (addend_can0 lo hi co x0 x1 r0 r1) in
    let cany1 := Z.land y1 (addend_can1 lo hi co x0 x1 r0 r1) in
    let canr0 := Z.land r0 (sum_can0 lo hi co x0 x1 y0 y1) in
    let canr1 := Z.land r1 (sum_can1 lo hi co x0 x1 y0 y1) in
    let kbx := {| must0 := canx1; must1 := Z.lnot canx0 |} in
    let kby := {| must0 := cany1; must1 := Z.lnot cany0 |} in
    let kbr := {| must0 := canr1; must1 := Z.lnot canr0 |} in
    (* If any position allows neither bit value, the solution set is empty.
       All three projections then have the canonical representation
       [kb_bottom]. *)
    if andb (kb_non_bottomb kbx) (andb (kb_non_bottomb kby) (kb_non_bottomb kbr))
    then (kbx, kby, kbr)
    else (kb_bottom, kb_bottom, kb_bottom).

(** * Addition and subtraction

    Each function returns one component of the result. As in
    [kb_backward_land_left], the arguments are the left operand, the right
    operand and the result of the original operation, in that order. *)

Definition kb_backward_add_left (kb2 kb1 kb0 : must0_must1) : must0_must1 :=
  let '(l, _, _) := kb_backward_add3 kb2 kb1 kb0 in l.

Definition kb_backward_add_right (kb2 kb1 kb0 : must0_must1) : must0_must1 :=
  let '(_, r, _) := kb_backward_add3 kb2 kb1 kb0 in r.

(** Refine the sum using both operands and the given result mask. Taking
    [kb0 = kb_top] gives the best forward abstraction of addition. *)
Definition kb_add_narrow (kb2 kb1 kb0 : must0_must1) : must0_must1 :=
  let '(_, _, n) := kb_backward_add3 kb2 kb1 kb0 in n.

(** For subtraction use [y + r = x]. The first addend is the right operand,
    the second is the difference, and the sum is the left operand. *)

Definition kb_backward_sub_left (kb2 kb1 kb0 : must0_must1) : must0_must1 :=
  let '(_, _, l) := kb_backward_add3 kb1 kb0 kb2 in l.

Definition kb_backward_sub_right (kb2 kb1 kb0 : must0_must1) : must0_must1 :=
  let '(r, _, _) := kb_backward_add3 kb1 kb0 kb2 in r.

Definition kb_sub_narrow (kb2 kb1 kb0 : must0_must1) : must0_must1 :=
  let '(_, n, _) := kb_backward_add3 kb1 kb0 kb2 in n.
