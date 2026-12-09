(** ZCongruenceKnownBits.v - Exchanging information between congruence and known
   bits.

   A congruence and a known-bits element are different presentations of the same
   information on one fragment and incomparable off it: [(r, 2^n)] is exactly
   "the low [n] bits are [r]'s", while an odd factor in the modulus constrains
   no individual bit at all. This module owns that correspondence.

   This is the executable core, destined to be extracted 1:1 to OCaml. Its
   proofs are in [ZCongruenceKnownBitsTheory.v]. *)

From Stdlib Require Import ZArith Lia.
From FastExtraction Require Import ZPrimitives.
Require Import ZCongruence Quadrivalent KnownBits.
Open Scope Z_scope.

(** The [must1] field: the value is 1 exactly where the class knows the bit to
    be 1, i.e. the constant the bit is forced to. It doubles as the known-1
    *position mask*, since bit 1 there already means "known 1". This is
    [Z.land] of the residue with the low-[v2 m] mask. *)
Definition cong_must1 (r m : Z) : Z := Z.land r (Z.pred (low_mask m)).

(** The known-0 position mask: bit 1 exactly where the class knows the bit to
    be 0. [Z.lnot] is an involution carrying the class of [r] to the class of
    [Z.lnot r] with the modulus unchanged ([cong_lnot]), so this is
    [cong_must1] conjugated. *)
Definition cong_must0_position_mask (r m : Z) : Z := cong_must1 (Z.lnot r) m.

(** The [must0] field: the value is 0 exactly where the class knows the bit to
    be 0, i.e. the constant the bit is forced to. *)
Definition cong_must0 (r m : Z) : Z := Z.lnot (cong_must0_position_mask r m).

(** The known-bits element a class induces, in [KnownBits]'s carrier: the two
    fields, computed. The converse does not exist, and cannot: a mask pair is a
    per-bit object, so it recovers only the modulus's 2-power part — an odd
    factor is invisible to it ([cong_kb_not_exact_odd]). *)
Definition kb_from_cong (c : zcongruence) : must0_must1 :=
  let (r, m) := proj1_sig c in
  {| must0 := cong_must0 r m; must1 := cong_must1 r m |}.

(** The class of the low known run: modulo [2^T], [T] the lowest unknown
    bit, the residue [must1]'s bits below [T]; with no bit unknown, the point
    [must1]. One formula for both, [low_mask 0] being [0] — [cong_must1]'s
    mask read the other way. Best for every non-bottom element
    ([cong_of_kb_best]), odd moduli included: [must1] and [must1 + 2^T] are
    both members. *)
Definition cong_of_kb (kb : must0_must1) : zcongruence :=
  let m := low_mask (unknown_bits kb) in
  mk_cong (Z.land kb.(must1) (Z.pred m)) m (low_mask_nonneg (unknown_bits kb)).
