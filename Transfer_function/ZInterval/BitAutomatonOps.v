(** * BitAutomatonOps.v - the bounded-digit automaton, shared.

    The bit-level core both bitwise transfer functions run on: the interval
    guard [one_step] and the known-bits filter [digit_ok]. This works for both
    the backward solver [ZInterval/BitOpBackwardOps.v] and the forward one
    [ZIntervalKnownBits/UnsignedBitwiseForwardOps.v]. *)

(** ** The automaton as a dynamic program.

    [one_step] is a transition on one operand at one position, and its state —
    the pair of tight-prefix flags, [BitFlags] backward and [FFlags] forward —
    is what makes a scan over the positions a dynamic program rather than an
    enumeration.

    Each candidate is written in binary and its digits are chosen most
    significant first, with the interval constraint carried as that state:
    whether the prefix chosen so far is still tight on each bound. While tight,
    a digit that steps outside the interval is rejected outright ([one_step]
    returns [None] and the entry is dropped); a digit that steps strictly
    inside frees the prefix of that bound for good — the flag turns [false],
    never [true] again, and no later digit is tested against that bound. That
    is a weakening of the state, not an exit: the scan runs to the last
    position either way, and an operand freed of both bounds accepts every
    digit, so entries whose flags all read [false] merge into one.

    What a position can still reach therefore depends on the tight flags, not
    on the digits that produced them, so prefixes are merged by state instead
    of tracked individually — each client's table keeps one entry per state and
    joins the aggregates of two prefixes that reach the same one. That merge is
    the dynamic program: its cost is linear in the number of positions at a
    fixed state count, against the [2 ^ nbits] of enumerating the interval. *)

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
   matched that bound's digit here.

   Split on [b], because each digit answers to one bound only: a 1 can rise
   above the high bound and never drop below the low one, a 0 the reverse. The
   vetoing bound's own flag is then a pass-through on the surviving path —
   surviving [b = 1] means [~~ eh || hb], so [eh && hb] is [eh] — which leaves
   one conjunction per branch. *)
Definition one_step (el eh lb hb b : bool) : option (bool * bool) :=
  if b
  then if eh && negb hb then None else Some (el && lb, eh)
  else if el && lb then None else Some (el, eh && negb hb).

(** The known-bits guard at one position: the digit [b] is legal when it is
   allowed to be one ([may]) if it is one, and is one whenever it must be.

   This is the whole known-bits contribution to the automaton. Unlike an
   interval bound, whose legality at position [k] depends on every digit above
   [k] — which is why [one_step] threads the tight-prefix flags — a known-bits
   mask is per-bit and memoryless. So it enters as a pure filter and the state
   type is untouched — [BitFlags] backward, [FFlags] forward: adding known-bits
   to this DP costs no states, and can only shrink the reachable table.

   Split on [b] like [one_step], and for the same reason: each digit answers to
   one mask only. The remaining [negb] goes away if the window carries "may be
   0" in place of "must be 1" — [todo/digit_ok_allow_masks.md]. *)
Definition digit_ok (may mst b : bool) : bool :=
  if b then may else negb mst.
