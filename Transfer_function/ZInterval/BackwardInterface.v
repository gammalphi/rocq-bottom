(* BackwardInterface.v - The low-level refinement interface shared by every
   backward (refinement) transfer function on the ZInterval single-value
   abstraction. Extracted into [BackwardInterface.ml]; the executable core is
   split so that [ZIntervalBackwardOps.v] does not grow without bound (the
   mul transfer functions, the biggest backward operation, live in
   [BackwardMulOps.v]).

   Every backward transfer function has the same type: it takes its three
   operands as [nb_interval] and returns a raw [interval].  Note that the
   result can be empty, since a backward step that detects a contradiction must
   be able to report a γ-empty interval.

   Both operands are refined in one call, and the pair is then packaged by
   [Backward.pair] ([Backward.v]): a γ-empty result on *either* side
   means the whole constraint is unsatisfiable — the two refinements are the
   two projections of one relation — so it is reported once, as [Bot], and
   the refinements that survive are [nb_interval]. Each surviving side is
   [None] ("nothing learned, keep the incoming interval") or [Some i']
   ("refined to [i']").

   There are two ways in. [operand_result] takes the interval the operand was
   refined *to*; [refine_operand] takes the *solve set* it is to be met with,
   and is the faster one, because the comparison that decides "was anything
   learned?" also selects the meet and, when nothing was learned, makes the
   emptiness test unnecessary. Every function that ends in a plain meet — add,
   sub, lxor — goes through [refine_operand]; mul and quot cannot, theirs
   being joins of meets against sign halves, and use [operand_result]. *)

From Stdlib Require Import ZArith Lia.
Require Import
  base                       (* the [`x] notation for [proj1_sig] *)
  AbstractionCombination
  Quadrivalent               (* the result operand of backward [eqb] / [leb] *)
  ZInterval.
(* Qualified: [Backward.binary_result] and friends would otherwise shadow
   nothing in particular, but the qualifier is what says where to look. *)
Require Backward.
Require Import ZIntervalAPI.

Open Scope Z_scope.

Definition itv_unary_result : Type := Backward.unary_result nb_interval.
Definition itv_binary_result : Type := Backward.binary_result nb_interval nb_interval.

(** One operand's answer, from the interval it was refined to. Two decisions at
    once, and both are ZInterval's to make: γ-emptiness by
    [ZIntervalAPI.to_non_empty] (which also supplies the [non_bottom] proof),
    and "was anything learned?" by [ZInterval.is_included].

    The progress test compares by *order*, not by structural equality. Same cost
    either way: two bound comparisons.

    The caller owes [r ⊑[itv] `i]. Every backward function below establishes it,
    but not all of them by a meet: quot's two are a join of meets. *)
Definition operand_result (i : nb_interval) (r : interval) : itv_unary_result :=
  match ZIntervalAPI.to_non_empty r with
  | Some b => WithBottom.NotBot (if ZInterval.is_included (`i) r then None else Some b)
  | None => WithBottom.Bot
  end.

(** Both operands at once, [Bot] hoisted out of the pair. All the content is
    in [Backward.pair] ([Backward.v]) and in [operand_result]; this only names
    the composition, which the quot refinement below uses three times. *)
Definition hoist_itv (i2 i1 : nb_interval) (r2 r1 : interval) : itv_binary_result :=
  Backward.pair (operand_result i2 r2) (operand_result i1 r1).

(** Composition when the two functions compute REFINEMENTS, not solve sets: each
    returns an interval [r] with [r ⊑[itv] `i2] (resp. [`i1]). Nothing here
    meets [r] with the operand or checks it — [operand_result] trusts the caller. *)
Definition impl_backward_itv {I0 : Type}
  (bleft bright : nb_interval -> nb_interval -> I0 -> interval)
  (i2 i1 : nb_interval) (i0 : I0) : itv_binary_result :=
  hoist_itv i2 i1 (bleft i2 i1 i0) (bright i2 i1 i0).

(** [refine_operand] is like [operand_result], but takes the *solve set* to
    meet with instead of the interval it was refined to, and fuses the three
    steps of [operand_result] — the "was anything learned?" test, the meet
    (bounds picked, not computed, via [meet_lb_E] / [meet_ub_E]), and the
    γ-emptiness test ([to_non_empty]) — into one pass over the bounds.

    The [solve] set may itself be γ-empty (backward mul's block for
    [2 * c1 = 1] is [[1,0]]); no special case is needed, since [i] is
    non-empty and [i ⊑ solve] would force [solve] non-empty, so an empty
    [solve] fails the guard and is caught by [to_non_empty]. *)
Definition refine_operand (i : nb_interval) (solve : interval) : itv_unary_result :=
  let (il, ih) := `i in
  let (sl, sh) := solve in
  let kl := ZInterval.glbtop_is_includedb il sl in
  let kh := ZInterval.lubtop_is_includedb ih sh in
  if andb kl kh then WithBottom.NotBot None
  else
    match ZIntervalAPI.to_non_empty
            (if kl then il else sl, if kh then ih else sh) with
    | Some b => WithBottom.NotBot (Some b)
    | None => WithBottom.Bot
    end.

(** The two functions compute SOLVE SETS, to be met with the operand — the form
    for operations whose refinement is a single meet with a solve set. *)
Definition impl_backward_itv_solve {I0 : Type}
  (sleft sright : nb_interval -> nb_interval -> I0 -> interval)
  (i2 i1 : nb_interval) (i0 : I0) : itv_binary_result :=
  Backward.pair (refine_operand i2 (sleft i2 i1 i0))
                (refine_operand i1 (sright i2 i1 i0)).

(** One function computing BOTH solve sets, for an operation whose two
    refinements come out of the same computation. The bitwise triple is the
    case: its digit-DP produces the two operands' bounds from a single scan,
    and splitting that into two functions would run the scan twice
    ([todo/bitop_backward_fuse_passes.md]). *)
Definition impl_backward_itv_pair {I0 : Type}
  (solve : nb_interval -> nb_interval -> I0 -> interval * interval)
  (i2 i1 : nb_interval) (i0 : I0) : itv_binary_result :=
  let (s2, s1) := solve i2 i1 i0 in
  Backward.pair (refine_operand i2 s2) (refine_operand i1 s1).

(** Refine an operand by a *solve set* — the meet every backward transfer
    function below ends with. Note that this solve set and result can be empty,
    if there is an inconsistency. *)
Definition refine_by (i : nb_interval) (solve : interval) : interval :=
  ZInterval.meet (`i) solve.
