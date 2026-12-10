(** * ZIntervalTransferAPI.v - Export layer for the ZInterval single-value abstraction.

   The extraction target. [Forward] holds the transfer functions and
   [Backward] the backward refinements; each extracts to a nested OCaml
   module of the same name.

   Costs are counts of _zarith operations_ — a [Z.add], a [Z.shiftl] and a
   [Z.log2] each count as one. [W] is the bit width of the widest finite
   bound. Precision is one of _exact_ (the abstraction of the image, with no
   loss at all), α-_complete_ (the answer is α of the image of the
   concretizations, so composing transfer functions loses nothing), _best_
   (the least interval containing the image), or best under a stated
   condition.

   Argument order: [op a b] = [a] <op> [b], matching the collecting semantics
   [collecting_binary_forward f (γ a) (γ b) = { f ca cb }]. Backward,
   [op i2 i1 i0] refines the operands [i2] and [i1] against the result [i0].

   Types carry the non-bottom (i.e., non-empty) invariant: [nb_interval] is
   [{i : interval | non_bottom i}]. It is not decoration.

   - γ-emptiness is a fact about the whole abstract state rather than about
     one variable, and it is the fact a client most wants early: an empty
     interval means the path is dead. The type forces it to be reported where
     it arises instead of travelling as a bottom that every later operation
     re-tests.
   - Every operation then has fewer cases: no γ-emptiness guard in a forward
     op, no empty-operand branch in its proof.
   - Theoretically, non-bottom intervals behave better (e.g. the abstract
     order and the concrete order directly correspond).

   [quot] and [rem] are the exception: we view them as partial functions, so
   division by [{0}] returns a [bottom] value, testable in O(1) with
   [non_bottomb].

   None of this costs anything at extraction: [nb_interval] is a [sig] over a
   [Prop], so it erases to [type nb_interval = interval] and the generated
   OCaml is unchanged.  *)

From Stdlib Require Import ZArith.
From Stdlib Require Import ssreflect ssrbool.
Require Import Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory Quadrivalent.
Require QuadrivalentTheory.
Require Import Transfer_function.ZInterval.ZIntervalOps.
Require Import Transfer_function.ZInterval.BitwiseOps.
Require Import Transfer_function.ZInterval.RemOps.
(* The nb-typed operations live in the theory files: building an [nb_interval]
   means supplying a [non_bottom] proof, and we use the theory to help us (in
   particular, a sound abstraction of a total function.  taking non-empty
   arguments return a non-empty result).  *)
Require Import Transfer_function.ZInterval.AddTheory.
Require Import Transfer_function.ZInterval.MulTheory.
Require Import Transfer_function.ZInterval.BitwiseTheory.
Require Import Transfer_function.ZInterval.ShiftTheory.
Require Import Transfer_function.ZInterval.LeTheory.
Require Import Transfer_function.ZInterval.EqbTheory.
Require Import Transfer_function.ZInterval.ZIntervalBackwardOps.
Require Import Transfer_function.ZInterval.BackwardInterface.
Require Import Transfer_function.ZInterval.BackwardMulOps.
Require Import Transfer_function.ZInterval.BackwardRemOps.
Require Import Transfer_function.ZInterval.BackwardShiftOps.
Require Import Transfer_function.ZInterval.MulBackwardTheory.

Open Scope Z_scope.

(** * Non-bottom preservation.

    Most are of the same shape: a non-bottom interval has a non-empty
    concretization, for a total function it has a non-empty result, that if
    soundly abstracted must return a non-bottom abstraction. *)

Lemma interval_add_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZIntervalOps.interval_add a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (ca + cb)%Z.
  apply: interval_add_sound. by exists ca, cb.
Qed.

Lemma interval_sub_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZIntervalOps.interval_sub a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (ca - cb)%Z.
  apply: interval_sub_sound. by exists ca, cb.
Qed.

Lemma interval_mul_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZIntervalOps.interval_mul a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (ca * cb)%Z.
  apply: interval_mul_sound. by exists ca, cb.
Qed.

Lemma interval_lor_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (BitwiseOps.interval_lor a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (Z.lor ca cb).
  apply: interval_lor_sound. by exists ca, cb.
Qed.

Lemma interval_land_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (BitwiseOps.interval_land a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (Z.land ca cb).
  apply: interval_land_sound. by exists ca, cb.
Qed.

Lemma interval_lxor_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (BitwiseOps.interval_lxor a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (Z.lxor ca cb).
  apply: interval_lxor_sound. by exists ca, cb.
Qed.

Lemma interval_shiftl_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZIntervalOps.interval_shiftl a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (Z.shiftl ca cb).
  apply: interval_shiftl_sound. by exists ca, cb.
Qed.

Lemma interval_shiftr_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZIntervalOps.interval_shiftr a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (Z.shiftr ca cb).
  apply: interval_shiftr_sound. by exists ca, cb.
Qed.

Lemma interval_shiftl_capped_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZIntervalOps.interval_shiftl_capped a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (Z.shiftl ca cb).
  apply: interval_shiftl_capped_sound. by exists ca, cb.
Qed.

Lemma interval_shiftr_capped_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> non_bottom (ZIntervalOps.interval_shiftr_capped a b).
Proof.
  move=> /non_bottom_non_empty [ca Hca] /non_bottom_non_empty [cb Hcb].
  apply/non_bottom_non_empty. exists (Z.shiftr ca cb).
  apply: interval_shiftr_capped_sound. by exists ca, cb.
Qed.

(** The two comparisons are total, so on non-bottom operands the result is a
    well-defined boolean — never [QBottom]. *)
Lemma interval_leb_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> ZIntervalOps.interval_leb a b <> QBottom.
Proof.
  move=> /ZIntervalTheory.non_bottom_non_empty [w1 Hw1]
          /ZIntervalTheory.non_bottom_non_empty [w2 Hw2].
  apply/QuadrivalentTheory.non_bottom_non_empty. exists (Z.leb w1 w2).
  apply: (interval_leb_sound a b). by exists w1, w2.
Qed.

Lemma interval_eqb_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> ZIntervalOps.interval_eqb a b <> QBottom.
Proof.
  move=> /ZIntervalTheory.non_bottom_non_empty [w1 Hw1]
          /ZIntervalTheory.non_bottom_non_empty [w2 Hw2].
  apply/QuadrivalentTheory.non_bottom_non_empty. exists (Z.eqb w1 w2).
  apply: (interval_eqb_sound a b). by exists w1, w2.
Qed.

Lemma interval_ltb_non_bottom (a b : interval) :
  non_bottom a -> non_bottom b -> ZIntervalOps.interval_ltb a b <> QBottom.
Proof.
  move=> Ha Hb. rewrite /ZIntervalOps.interval_ltb /ZIntervalOps.Private.interval_ltb.
  move: (interval_leb_non_bottom b a Hb Ha).
  rewrite /ZIntervalOps.interval_leb.
  by case: (ZIntervalOps.Private.interval_leb b a).
Qed.

(** * Forward (abstract) transfer functions. *)

Module Forward.

  (** The point interval [{k}]. O(1), exact. *)
  Definition const (k : Z) : nb_interval :=
    exist _ (ZInterval.singleton k) (Z.le_refl k).

  (** O(1), α-complete and exact ([interval_add_alpha_complete],
      [nb_interval_add_exact]). *)
  Definition add (a b : nb_interval) : nb_interval :=
    exist _ (ZIntervalOps.interval_add (` a) (` b))
            (interval_add_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  (** O(1), α-complete and exact ([nb_interval_sub_exact]). *)
  Definition sub (a b : nb_interval) : nb_interval :=
    exist _ (ZIntervalOps.interval_sub (` a) (` b))
            (interval_sub_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  (** O(1) — four products and a min/max. α-complete
      ([interval_mul_alpha_complete]). *)
  Definition mul (a b : nb_interval) : nb_interval :=
    exist _ (ZIntervalOps.interval_mul (` a) (` b))
            (interval_mul_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  (** [k * a]. O(1), best: [mul] is α-complete and a singleton is an exact
      abstraction. *)
  Definition times (k : Z) (a : nb_interval) : nb_interval := mul (const k) a.

  (** [Z.quot], truncated toward zero (C99 division). O(1), best
      ([interval_quot_best]).

      Partial: a divisor of exactly [{0}] yields the bottom sentinel, which is
      why the result is a raw [interval]. *)
  Definition quot (a b : nb_interval) : interval :=
    ZIntervalOps.interval_quot (` a) b.

  (** [Z.rem], the truncated remainder matching [quot]. O(1) in five of its
      six cases; O(fuel) for the last, which early exits and is often O(1).
      Sound on every input, best when the fuel covers the divisor range or
      the dividend is narrower than every divisor ([interval_rem_best],
      [RemTheory.rem_fuel_suffices]). *)
  Definition rem (a b : nb_interval) : interval :=
    RemOps.interval_rem (` a) b.

  (** O(1), exact ([nb_interval_eqb_unopt_exact], and [interval_eqb_unopt_eq]
      for the optimized form equalling the naive one). *)
  Definition eqb (a b : nb_interval) : nb_quadrivalent :=
    exist _ (ZIntervalOps.interval_eqb (` a) (` b))
          (interval_eqb_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  (** O(1), exact ([nb_interval_leb_exact]). *)
  Definition leb (a b : nb_interval) : nb_quadrivalent :=
    exist _ (ZIntervalOps.interval_leb (` a) (` b))
          (interval_leb_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  (** O(1), exact ([nb_interval_ltb_exact]). *)
  Definition ltb (a b : nb_interval) : nb_quadrivalent :=
    exist _ (ZIntervalOps.interval_ltb (` a) (` b))
          (interval_ltb_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  (** [Z.land] / [Z.lor] / [Z.lxor], with negative integers read as prefixed by
      infinitely many ones. O(W), a bit scan — O(1) when an operand is
      unbounded on the side that decides, which answers without either scan.
      Best ([interval_land_best], [interval_lor_best], [interval_lxor_best]),
      infinite bounds included.

      [land], [lor] and [lxor] are OCaml infix keywords, so these three are
      the only names extraction does not preserve: it emits [coq_land],
      [coq_lor], [coq_lxor]. [GOAL]'s [INTEGER_BACKWARD] spells them
      [iand] / [ior] / [ixor] for that reason, and the OCaml wrapper has to
      bridge the two. *)
  Definition land (a b : nb_interval) : nb_interval :=
    exist _ (BitwiseOps.interval_land (` a) (` b))
            (interval_land_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  Definition lor (a b : nb_interval) : nb_interval :=
    exist _ (BitwiseOps.interval_lor (` a) (` b))
            (interval_lor_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  Definition lxor (a b : nb_interval) : nb_interval :=
    exist _ (BitwiseOps.interval_lxor (` a) (` b))
            (interval_lxor_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  (** [Z.shiftl] / [Z.shiftr] as Rocq defines them: _total_, a negative count
      shifting the other way. A client whose source language leaves a negative
      count undefined recovers the sharper answer by meeting the count operand
      with [(NotTop 0, Top)] first; the converse is not available, so the total
      reading is the one that loses nothing.

      O(1). These are the **capped** forms: a left shift, which allocates,
      past [ZPrimitives.shiftl_alloc_limit] takes an O(1) fallback; a right
      shift is exact at every count ([ZInBits.shiftr_Z]).

      Sound unconditionally ([interval_shift{l,r}_capped_sound]); α-complete,
      hence best, when no count bound is a left shift past the limit,
      the capped function being then the uncapped one
      ([bound_in_shift{l,r}_range], [interval_shift{l,r}_capped_best]). *)
  Definition shiftl (a b : nb_interval) : nb_interval :=
    exist _ (ZIntervalOps.interval_shiftl_capped (` a) (` b))
            (interval_shiftl_capped_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

  Definition shiftr (a b : nb_interval) : nb_interval :=
    exist _ (ZIntervalOps.interval_shiftr_capped (` a) (` b))
            (interval_shiftr_capped_non_bottom _ _ (proj2_sig a) (proj2_sig b)).

End Forward.

(** * Backward (refinement) transfer functions.

    A backward step asks "what values of an operand could have produced a
    given result against the other operand?" The answer is one of:

    - [Bot] — the constraint is unsatisfiable. This is a fact about the whole
      step rather than about one operand (the two refinements are the two
      projections of one relation, so they are empty together), so it is
      reported once.
    - [NotBot (o2, o1)] — a refinement per operand, each [None] ("nothing
      learned, keep the incoming operand") or [Some i'] ("refined to [i']",
      strictly below the operand). Neither is ever empty, which is why they
      are typed [nb_interval].

    Note that it is much more precise than the typical
    "intersection with the reverse operation". *)

Module Backward.

  (** O(1), exact ([impl_backward_interval_{add,sub}_exact],
      [AddBackwardTheory.v]). *)
  Definition add (i2 i1 i0 : nb_interval) : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_add i2 i1 i0.

  Definition sub (i2 i1 i0 : nb_interval) : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_sub i2 i1 i0.

  (** One scan from each end of the multiplier range, each stopping at the
      first feasible multiplier, so the cost is the run of infeasible ones at
      that end. O(√m) worst case, where [m] is the magnitude of the product;
      but likely O(1). *)
  Definition mul (i2 i1 i0 : nb_interval) : itv_binary_result :=
    BackwardMulOps.impl_backward_interval_mul i2 i1 i0.

  (** O(1), best ([impl_backward_interval_quot_most_precise]). *)
  Definition quot (i2 i1 i0 : nb_interval) : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_quot i2 i1 i0.

  (** [Z.rem], O(fuel) worst case, but often O(1).
      Sound unconditionally ([impl_backward_interval_rem_overapproximation]);
      best on both operands when the fuel covers the divisor range
      ([impl_backward_interval_rem_exhaustive_most_precise],
      [RemBackwardTheory.v]). *)
  Definition rem (i2 i1 i0 : nb_interval) : itv_binary_result :=
    BackwardRemOps.impl_backward_interval_rem i2 i1 i0.

  (** O(W) using a digit-DP (dynamic programming). Best on every input, [Top]
      bounds included ([impl_backward_interval_{iand,ior,ixor}_most_precise],
      [BitOpBackwardTheory.v]). *)
  Definition land (i2 i1 i0 : nb_interval) : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_iand i2 i1 i0.

  Definition lor (i2 i1 i0 : nb_interval) : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_ior i2 i1 i0.

  Definition lxor (i2 i1 i0 : nb_interval) : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_ixor i2 i1 i0.

  (** O(1). As for the forward [shiftl]/[shiftr], these are the **capped**
      forms: the preimage endpoints apply a shift to a count bound. Sound
      unconditionally ([impl_backward_interval_shift{l,r}_capped_over]); equal
      to the uncapped pair, hence best on both operands, when each sign half's
      count interval has both finite bounds within the limit for their direction
      ([impl_backward_interval_shift{l,r}_capped_uncapped]). *)
  Definition shiftl (i2 i1 i0 : nb_interval) : itv_binary_result :=
    BackwardShiftOps.impl_backward_interval_shiftl_capped i2 i1 i0.

  Definition shiftr (i2 i1 i0 : nb_interval) : itv_binary_result :=
    BackwardShiftOps.impl_backward_interval_shiftr_capped i2 i1 i0.

  (** O(1), best, provably not exact ([impl_backward_interval_eqb_most_precise],
      [backward_interval_eqb_not_exact]). *)
  Definition eqb (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
    : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_eqb i2 i1 q0.

  (** O(1), exact ([impl_backward_interval_leb_exact], [LeBackwardTheory.v]). *)
  Definition leb (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
    : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_leb i2 i1 q0.

  (** O(1), exact ([impl_backward_interval_ltb_exact]). *)
  Definition ltb (i2 i1 : nb_interval) (q0 : nb_quadrivalent)
    : itv_binary_result :=
    ZIntervalBackwardOps.impl_backward_interval_ltb i2 i1 q0.

End Backward.
