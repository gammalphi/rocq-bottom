(** * BitAutomatonOps.v - the bounded-digit automaton, shared.

    The bit-level core both bitwise transfer functions run on: the interval
    guard [one_step] and the known-bits filter [digit_ok]. This works for both
    the backward soldver [ZInterval/BitOpBackwardOps.v] and the forward one
    [ZIntervalKnownBits/BitopForwardOps.v]. *)

From Stdlib Require Import Bool ZArith.

Open Scope Z_scope.

(** Consume one digit [b] of one number against the tight flags [el]/[eh] and
   the bound bits [lb]/[hb] at this position. [None] if [b] escapes the bounds;
   otherwise [Some] of that same tight flag pair, updated for the next position.

   [el] says the prefix consumed so far is still exactly the low bound's
   prefix, [eh] the same for the high bound. Both start [true] — the empty
   prefix equals every prefix — and only ever weaken, since a prefix already
   strictly inside a bound stays inside whatever follows. Hence one rejection
   clause per bound: tight on the low bound and choosing 0 where it has 1 drops
   below it, tight on the high bound and choosing 1 where it has 0 rises above
   it. And the update keeps a flag set exactly when it was already set and [b]
   matched that bound's digit here. *)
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
   type is untouched — [BitFlags] backward, [FFlags] forward: adding known-bits
   to this DP costs no states, and can only shrink the reachable table. *)
Definition digit_ok (may mst b : bool) : bool :=
  (may || negb b) && (b || negb mst).
