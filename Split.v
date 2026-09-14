(* Split.v - the disjunction of two abstractions, at the shape a cut at zero
   produces. *)

(** [AbstractionCombination] has the ∩ of two abstractions ([Conjunction]) and
    not the ∪; this is the ∪, narrowed to the two-sided shape a cut leaves
    behind. [SplitTheory.v] has what is proved about it. *)

Require Import base.
Require Import Abstraction.
Require Import AbstractionCombination. (* WithBottom, for the snapped cut values *)
From Stdlib Require Import Lia.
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

    [split_at l h snap_low snap_high] cuts an operand with bounds [l, h] into
    the pieces [(l, snap_low)] and [(snap_high, h)]. The two snapped values are
    the extremal *members* around the cut — [snap_low] the greatest at or below
    the low cut point, [snap_high] the least at or above the high one — and
    [WithBottom.Bot] says that side has no member at all. The cut points
    themselves never appear here: they enter only through the contract,
    [SplitTheory.is_snap_low] / [is_snap_high].

    Cut points manufactured from the sign alone, like [-1] and [0], need not be
    members of the set being cut (e.g. it may not satisfy congruence information
    on the set). It is the caller's responsibility to provide snapped values
    instead, that are members of this set.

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
