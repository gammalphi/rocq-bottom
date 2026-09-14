(* Split.v - the disjunction of two abstractions, at the shape a cut at zero
   produces. *)

(** [AbstractionCombination] has the ∩ of two abstractions ([Conjunction]) and
    not the ∪; this is the ∪, narrowed to the two-sided shape a cut leaves
    behind. [SplitTheory.v] has what is proved about it. *)

Require Import base.
Require Import Abstraction.
Require Import AbstractionCombination. (* WithBottom, for the snapped cut values *)
From Stdlib Require Import Bool Lia.
Require Import Stdlib.ZArith.ZArith.
Open Scope Z_scope.

(** * Splitting an operand at zero, generically.

    A scan that needs its operand sign-uniform cuts it at zero and joins the two
    answers. The cut points are domain-specific — where the two inner bounds go
    depends on what the domain knows — but the plumbing above them is
    not. [sign_split] is that plumbing's vocabulary.

    Every payload corresponds to an inhabited set: [SplitNeg n] means the Pos
    side is empty, and [n] is non-empty; [SplitBoth n p] means that both
    arguments are non-empty. Use [SplitNone] if both arguments are empty.

    MAYBE: that is prose, not an invariant. Nothing is unsound without it:
    [split_join_is_alpha] becomes inapplicable rather than wrong,
    since on [itv] nothing is the best abstraction of ∅. *)
Inductive sign_split (N P : Type) : Type :=
  | SplitPos  : P -> sign_split N P
  | SplitNeg  : N -> sign_split N P
  | SplitNone : sign_split N P
  | SplitBoth : N -> P -> sign_split N P.

Arguments SplitPos {N P} _.
Arguments SplitNeg {N P} _.
Arguments SplitNone {N P}.
Arguments SplitBoth {N P} _ _.

(** ** Concretization.

    [split_gamma] is γ of a split, parameterized by the γ of each side:
    [SplitNone] is ∅ and [SplitBoth] the union. [split_abs] builds an
    abstraction as a combination.

    TODO: unnamed [split_gamma] should disappear in favor of [split_abs].

    MAYBE: [split_abs] has no order and no join, so a split is transient here —
    built, consumed per side, collapsed by [split_join]. The other design is to
    give it both and let transfer functions run *on* it, keeping the sides
    apart across an operation rather than rejoining at each step; [split_join]
    would then be the way out of the domain, not the way it is consumed. *)
Definition split_gamma {N P C : Type} (gN : N -> propset C) (gP : P -> propset C)
    (d : sign_split N P) : propset C :=
  match d with
  | SplitPos p    => gP p
  | SplitNeg n    => gN n
  | SplitNone     => ∅
  | SplitBoth n p => gN n ∪ gP p
  end.

Definition split_abs {C : Type} (AN AP : abstraction C) : abstraction C :=
  BuildAbstraction (split_gamma (γ[AN] ) (γ[AP] )).

(** Force a split back into a single, unsplit lattice [A]: [fN] and [fP] send
    each side into [A], [join] combines them when both are there, [empty] should
    correspond to the the only case where [A] represent an empty set. *)
Definition split_join {N P A : Type} (join : A -> A -> A)
    (fN : N -> A) (fP : P -> A) (empty : A) (d : sign_split N P) : A :=
  match d with
  | SplitPos p    => fP p
  | SplitNeg n    => fN n
  | SplitNone     => empty
  | SplitBoth n p => join (fN n) (fP p)
  end.

(** ** Cutting on members.

    A cut is given by two points: the low side takes the members at or below
    [cut_low], the high side those at or above [cut_high]. At zero the two
    conventions are [(-1, 0)], which partitions, and [(-1, 1)], which leaves
    [{0}] in neither side.

    A raw cut point, like [-1] and [0], need not be a *member* of the set being
    cut: [0] need not satisfy the operand's congruence. So the cut is made at
    the extremal members around it instead: [snap_low] is the greatest member at
    or below [cut_low], [snap_high] the least at or above [cut_high], and
    [WithBottom.Bot] says that side holds no member at all.
    [SplitTheory.is_snap_low] / [is_snap_high] is the contract, and supplying
    values that meet it is the domain's job.

    [snap_low_in_bounds] and [snap_high_in_bounds] do the part of that job a
    product domain shares. The domain supplies the extremal member of its
    *non-interval* component alone — the congruence class, the bit mask, [M]
    in the lemmas — and these restrict it to the operand's bounds [l, h].
    For instance, for the congruence class 1+5Z and [cut_low=-1], [snap_low=-4].
    [snap_low] is therefore always [<= cut_low]: a domain whose class has no
    member past the cut does not call these at all, it answers [Bot] itself
    ([SplitTheory.snap_low_absent]). 

    Two cases here, then, explained for [cut_low = -1]:

    - a sign-uniform operand takes its own bound, the extremal member on the
      side it occupies. [snap_low] is of no use here: it is generally larger
      than [h]. Tested by [h <=? cut_low].
    - otherwise the class snap serves, and only its *lower* end needs a check,
      since [cut_low < h] while [snap_low <= cut_low], so [snap_low <= h]
      already. If [snap_low < l] the operand has no member on that side, since
      anything in range and past the cut would have to be at once at or below
      [snap_low], by maximality over the class, and at or above [l]. That
      happens exactly when the operand lies entirely above the cut — [5ℤ] on
      [[0,10]] snaps to [-5], so we return [Bot] for the negative interval. *)
Definition snap_low_in_bounds (l h cut_low snap_low : Z)
  : WithBottom.with_bottom Z :=
  if h <=? cut_low then WithBottom.NotBot h
  else if l <=? snap_low then WithBottom.NotBot snap_low else WithBottom.Bot.

Definition snap_high_in_bounds (l h cut_high snap_high : Z)
  : WithBottom.with_bottom Z :=
  if cut_high <=? l then WithBottom.NotBot l
  else if snap_high <=? h then WithBottom.NotBot snap_high else WithBottom.Bot.

(** The three cut points that occur, named after the part of the set each
    side then holds — the vocabulary [ZTheory] already uses for the sets
    themselves ([strictly_negative_part], [positive_or_zero_part],
    [strictly_positive_part]).

    The low side is always [-1]: zero has no sign bit, so it belongs with the
    non-negatives, and a cut that put it on the low side has no customer. The
    high side is [0] where the two sides partition — what a scan wants, since
    it must encode each piece as a contiguous unsigned range — and [1] where
    [{0}] is to fall in neither, which is what a divisor needs. *)
Definition snap_strictly_negative (l h snap_low : Z) :=
  snap_low_in_bounds l h (-1) snap_low.

Definition snap_positive_or_zero (l h snap_high : Z) :=
  snap_high_in_bounds l h 0 snap_high.

Definition snap_strictly_positive (l h snap_high : Z) :=
  snap_high_in_bounds l h 1 snap_high.

(** [split_at l h snap_low snap_high] cuts an operand with bounds [l, h] into
    the pieces [(l, snap_low)] and [(snap_high, h)]. The cut points do not
    appear: they enter only through the contract above.

    No clamping happens here — under that contract the snapped values are
    members, hence already inside [l, h], so a clamp would be dead code. A
    sign-uniform operand comes back whole, in one piece.

    MAYBE: [l] and [h] are finite, which is what a scan declining [Top] needs.
    An unbounded variant would change only them — a snapped value is a member,
    hence always an integer, so the *inner* bounds stay [Z] and only the outer
    ones become [WithTop]. The pieces are then asymmetric, [WithTop Z * Z] and
    [Z * WithTop Z], which is the shape [ZInterval.strictly_negative_interval]
    / [strictly_positive_interval] already have. No consumer yet: the scans
    decline [Top], and the divisor halves that would want it still go through
    [classify_divisor]. *)
Definition split_at (l h : Z) (snap_low snap_high : WithBottom.with_bottom Z)
  : sign_split (Z * Z) (Z * Z) :=
  match snap_low, snap_high with
  | WithBottom.NotBot x, WithBottom.NotBot y => SplitBoth (l, x) (y, h)
  | WithBottom.NotBot x, WithBottom.Bot      => SplitNeg  (l, x)
  | WithBottom.Bot,      WithBottom.NotBot y => SplitPos  (y, h)
  | WithBottom.Bot,      WithBottom.Bot      => SplitNone
  end.

(** A pair of bounds, concretized inside the domain's non-interval component
    [M] — a congruence class, a bit mask. Both product domains' piece is this,
    and stating the generic facts on it is what lets one exactness proof serve
    them. *)
Definition restrict_to_bounds (M : ℘ Z) (p : Z * Z) : ℘ Z :=
  M ∩ {[ c : Z | fst p <= c <= snd p ]}.
