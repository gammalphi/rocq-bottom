(** * ZIntervalCongruenceTransferAPI.v - Export layer for the ZIntervalCongruence
    reduced product.

   The forward half of the interval × congruence transfer functions, packaged on
   the two user-facing carriers of [ZIntervalCongruenceTheory.v]:

   - [nbzic] — γ-non-empty and maximally reduced, both carried in
     the type. Total operations take and return it.
   - [zic] — the same, or the single [is_bottom] sentinel. The partial
     operations ([quot], [rem]) return it, so a divisor of [{0}] is
     reported once, testable in O(1) with [is_bottomb].

   Like in [Transfer_function/ZInterval/ZIntervalTransferAPI.v]: costs are counts
   of zarith operations, [W] is the bit width of the widest finite bound, [op a
   b] is [a] <op> [b], and precision is one of _exact_, α-_complete_, _best_, or
   best under a stated condition.

   The carriers are [ZIntervalCongruenceAPI.non_empty] / [possibly_empty], the
   plain [sig]s over [ZIntervalCongruence.t] — definitionally [nbzic] / [zic],
   but erasing to the raw pair instead of [Obj.t]. Each operation is built from
   the raw op plus the proof that it preserves maximal reduction (or, for the
   partial ops, the [zic] membership proof), never from a wrapper typed on
   [nbzic].

   Unlike [nb_interval], whose invariant [l <= h] a client can re-establish with
   one comparison, neither predicate is recoverable from the value — maximal
   reduction is a fact about how the value was produced.

   STATUS. Implemented below: [const], [add], [sub], [mul], [times], [land],
   [lor], [lxor], [shiftl], [shiftr], [quot], [rem], [eqb], [leb], [ltb];
   backward [add], [sub] (sound, exact against a point), [times] (exact),
   [mul] (sound, exact against a point operand), [rem] (sound, exact against
   a point divisor and result), [land] (sound, exact against a point low mask
   and result), [lor], [lxor] (sound), [shiftl] (sound, exact against a singleton count), [shiftr], [quot] (sound), [leb], [ltb] (exact)
   and [eqb] (best); all extracted. The abstraction level is complete: [ZIntervalCongruenceAPI.v] and its
   [APICheck.v] pin the domain to [NONEMPTY_ABSTRACT_LATTICE]. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import ssreflect ssrbool.
From FastExtraction Require Import ZPrimitives.
Require Import Abstraction AbstractLattice AbstractionCombination Quadrivalent ZTheory
  ZInterval ZCongruence ZIntervalCongruence ZIntervalCongruenceTheory
  ZIntervalCongruenceAPI.
Require Import Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.
(* Building a [nbzic] means supplying the non-emptiness and maximal-reduction
   proofs, and the theory is what discharges them. *)
Require Import Transfer_function.ZIntervalCongruence.ComponentwiseTheory.
Require Import Transfer_function.ZIntervalCongruence.CompareTheory.
Require Import Transfer_function.ZIntervalCongruence.BitwiseTheory.
Require Import Transfer_function.ZIntervalCongruence.ShiftTheory.
Require Import Transfer_function.ZIntervalCongruence.QuotTheory.
Require Import Transfer_function.ZIntervalCongruence.RemTheory.
Require Import Transfer_function.ZIntervalCongruence.BitopSplitOps.
Require Import Transfer_function.ZIntervalCongruence.BitopSplitTheory.
Require QuadrivalentTheory.
Require Import Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface.
Require Import Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory.
Require Import Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require Import Transfer_function.ZIntervalCongruence.AddBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.MulBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.RemBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.BitopBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.LandBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.ShiftBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.QuotBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.LeBackwardTheory.
Require Import Transfer_function.ZIntervalCongruence.EqbBackwardTheory.
Require BackwardTheory.

Open Scope Z_scope.

(** * Non-emptiness preservation.

    One shape: a total function applied to non-empty operand sets has a
    non-empty image, and a sound over-approximation of that image is therefore
    non-empty. The generic step is [NonEmpty.nonempty_lift_binary_sound]; only
    the soundness lemma changes. Some functions, like [add] does not appear
    here: [add_raw] is already maximally reduced
    ([add_raw_preserves_maximally_reduced]), so it lands in [nbzic] without
    passing through [reduce]. *)

Lemma lor_raw_nonempty (a2 a1 : rawzic) :
  nonempty_pred a2 -> nonempty_pred a1 -> nonempty_pred (ZIntervalCongruenceOps.lor_raw a2 a1).
Proof.
  exact: (NonEmpty.nonempty_lift_binary_sound rawzic nonempty_pred
            (fun a => iff_refl _) ZIntervalCongruenceOps.lor_raw Z.lor (Hsound:=lor_raw_sound)).
Qed.

Lemma land_raw_nonempty (a2 a1 : rawzic) :
  nonempty_pred a2 -> nonempty_pred a1 -> nonempty_pred (ZIntervalCongruenceOps.land_raw a2 a1).
Proof.
  exact: (NonEmpty.nonempty_lift_binary_sound rawzic nonempty_pred
            (fun a => iff_refl _) ZIntervalCongruenceOps.land_raw Z.land (Hsound:=land_raw_sound)).
Qed.

Lemma lxor_raw_nonempty (a2 a1 : rawzic) :
  nonempty_pred a2 -> nonempty_pred a1 -> nonempty_pred (ZIntervalCongruenceOps.lxor_raw a2 a1).
Proof.
  exact: (NonEmpty.nonempty_lift_binary_sound rawzic nonempty_pred
            (fun a => iff_refl _) ZIntervalCongruenceOps.lxor_raw Z.lxor (Hsound:=lxor_raw_sound)).
Qed.

(** * Forward (abstract) transfer functions. *)

(** The [possibly_empty] landing for the partial ops: [reduce] the raw
    result and package it with the [zic_pred] membership proof, inlined
    rather than through [reduce_zic] (which builds the [zic] record and
    would extract to [Obj.magic]). *)
Definition reduce_pe (p : ZIntervalCongruence.t) : possibly_empty :=
  let H := reduce_zic_pred p in
  exist _ (exist _ (reduce p) (zic_pred_cbot (reduce p) H))
          (zic_pred_maximally_reduced (reduce p) H).

(** The bottom sentinel, packaged as a [possibly_empty]. *)
Definition bottom_pe : possibly_empty :=
  exist _ (exist _ bottom (zic_pred_cbot bottom (or_intror is_bottom_bottom)))
          (zic_pred_maximally_reduced bottom (or_intror is_bottom_bottom)).

Module Forward.

  (** The point element [{k}]. O(1), exact ([singleton_nb_gamma]). *)
  Definition const (k : Z) : non_empty :=
    exist _ (ZIntervalCongruence.singleton k)
            (singleton_nonempty_maximally_reduced k).

  (** O(1), α-complete and best ([add_reduced_alpha_complete],
      [add_reduced_best]); provably not γ-exact ([add_reduced_not_gamma_exact]). *)
  Definition add (a b : non_empty) : non_empty :=
    exist _ (ZIntervalCongruenceOps.add_raw (`a) (`b))
            (add_raw_preserves_maximally_reduced (`a) (`b)
               (proj2_sig a) (proj2_sig b)).

  (** O(1), α-complete and best ([sub_reduced_alpha_complete],
      [sub_reduced_best]). *)
  Definition sub (a b : non_empty) : non_empty :=
    exist _ (ZIntervalCongruenceOps.sub_raw (`a) (`b))
            (sub_raw_preserves_maximally_reduced (`a) (`b)
               (proj2_sig a) (proj2_sig b)).

  (** O(1), α-complete and best ([mul_reduced_alpha_complete],
      [mul_reduced_best]); neither component is γ-exact
      ([cong_mul_not_gamma_exact]). *)
  Definition mul (a b : non_empty) : non_empty :=
    exist _ (ZIntervalCongruenceOps.mul_raw (`a) (`b))
            (mul_raw_preserves_maximally_reduced (`a) (`b)
               (proj2_sig a) (proj2_sig b)).

  (** [k * a]. O(1), best: [mul] is α-complete and a singleton is an exact
      abstraction. *)
  Definition times (k : Z) (a : non_empty) : non_empty := mul (const k) a.

  (** [Z.lor] / [Z.land], with negative integers read as prefixed by
      infinitely many ones. O(W) for the bit scan, plus one [Z.gcd] of
      the moduli and O(log m) halvings for its 2-adic valuation.

      The two components are used *jointly* rather than side by side: a
      congruence has no bitwise transfer function worth the name, so the
      congruence component alone would answer ⊤. Instead the common
      2-power part [2^k] of the moduli fixes the low [k] bits of both
      operands, the split at that bit is exact for [Z.lor], and the high
      halves go through [interval_lor] — see [ZIntervalCongruenceOps.v].
      [land] is the De Morgan conjugate, [Z.lnot] being exact on both
      components.

      With finite bounds the interval component is recomputed per pair of
      pieces ([BitopSplitOps.zic_bitop_split_raw]): each operand split at zero
      on its class, each pair [raw]'s or, where the valuations differ, at most
      nine pairs of boxes, two [raw] calls each. Its bounds need not sit on
      the class, so the result lands through the full [reduce_ne].

      The congruence component is the low known run of the known-bits
      operation on each operand's class and interval prefix
      ([BitopSplitOps.zic_bitop_cong]): [24..30 | 7] is [31 mod 32] where the
      residues alone know no bit.

      Sound on the reduced operands the carrier holds
      ([zic_lor_split_raw_sound], [zic_land_split_raw_sound]). The interval
      component is best when both moduli are [0] or powers of two
      ([zic_lor_split_itv_best], [zic_land_split_itv_best]) — where [lor_raw]
      alone was not: [{0,8} | {8,10}] returned [[8,14]] where the exact
      answer is [[8,10]]. The congruence component is best for the operands
      relaxed to their known bits, among all classes
      ([zic_lor_split_raw_cong_best_kb], [zic_land_split_raw_cong_best_kb]),
      and for the operands themselves among power-of-two classes when theirs
      are ([zic_lor_split_raw_cong_best_pow2], ...); not among all classes
      ([zic_lor_cong_not_best]). *)
  Definition lor (a b : non_empty) : non_empty :=
    exist _ (reduce_ne (BitopSplitOps.zic_lor_split_raw (`a) (`b)))
            (reduce_nonempty_maximally_reduced (BitopSplitOps.zic_lor_split_raw (`a) (`b))
               (zic_lor_split_raw_nonempty _ _ (proj2_sig a) (proj2_sig b))).

  Definition land (a b : non_empty) : non_empty :=
    exist _ (reduce_ne (BitopSplitOps.zic_land_split_raw (`a) (`b)))
            (reduce_nonempty_maximally_reduced (BitopSplitOps.zic_land_split_raw (`a) (`b))
               (zic_land_split_raw_nonempty _ _ (proj2_sig a) (proj2_sig b))).

  (** [Z.lxor] takes the same route and none of [Z.land]'s: De Morgan gives it
      nothing, since [x ^ y] is not [Z.lnot] of anything built from itself. But
      it splits at a power of two exactly as [Z.lor] does, so it is the same
      change of variables with [interval_lxor] in the middle — one instance of
      the generic [bitop_raw_sound] / [bitop_raw_itv_best_gen], not a separate
      development.

      Sound ([lxor_raw_sound]), best on the interval component when both moduli
      are the same power of two ([lxor_raw_itv_best]), and never worse than any
      sound interval answer for the unrestricted operands
      ([lxor_raw_itv_refines]). Unlike [lor] and [land] it gains nothing from
      the operands' *unequal* 2-adic valuations: a xor bit is known only where
      both inputs are, so the result's known low run stops at the common
      valuation.

      With finite bounds the interval component is the split's, as for
      [lor]: sound ([zic_lxor_split_raw_sound]), and best when both moduli are
      [0] or powers of two ([zic_lxor_split_itv_best]), not only when they are
      the same one; the congruence is the known bits', as for [lor]
      ([zic_lxor_split_raw_cong_best_kb]). *)
  Definition lxor (a b : non_empty) : non_empty :=
    exist _ (reduce_ne (BitopSplitOps.zic_lxor_split_raw (`a) (`b)))
            (reduce_nonempty_maximally_reduced (BitopSplitOps.zic_lxor_split_raw (`a) (`b))
               (zic_lxor_split_raw_nonempty _ _ (proj2_sig a) (proj2_sig b))).

  (** [Z.shiftl] / [Z.shiftr] as Rocq defines them — total, a negative count
      shifting the other way; a client whose source language leaves that
      undefined meets the count with [(NotTop 0, Top)] first. O(1): the
      two-corner formula on the interval side, one [Z.gcd], one multiply and
      three shifts on the congruence side.

      The congruence half is *not* componentwise. It needs an extreme of the
      count *set* — its minimum for a left shift, its maximum for a right one
      — which is an interval fact, read off by [count_min_witness] /
      [count_max_witness]. With it, the left rule is exact for every operand;
      the right shift has no such formula — flooring is not affine — and is
      exact only for a singleton count or a class containing zero, both under
      [2^k] dividing the modulus ([shiftr_no_alpha_complete]).

      Sound ([shiftl_raw_sound], [shiftr_raw_sound]), and [shiftl] is
      α-complete wherever it fits ([shiftl_raw_alpha_complete]), hence
      best ([shiftl_reduced_best]). *)
  Definition shiftl (a b : non_empty) : non_empty :=
    exist _ (reduce_ne (ZIntervalCongruenceOps.shiftl_raw (`a) (`b)))
            (reduce_nonempty_maximally_reduced (ZIntervalCongruenceOps.shiftl_raw (`a) (`b))
               (shiftl_raw_nonempty _ _ (proj2_sig b)
                  (rawzic_maximally_reduced_nonempty _ (proj2_sig a))
                  (rawzic_maximally_reduced_nonempty _ (proj2_sig b)))).

  Definition shiftr (a b : non_empty) : non_empty :=
    exist _ (reduce_ne (ZIntervalCongruenceOps.shiftr_raw (`a) (`b)))
            (reduce_nonempty_maximally_reduced (ZIntervalCongruenceOps.shiftr_raw (`a) (`b))
               (shiftr_raw_nonempty _ _ (rawzic_maximally_reduced_nonempty _ (proj2_sig a))
                                        (rawzic_maximally_reduced_nonempty _ (proj2_sig b)))).

  (** [Z.quot], truncated toward zero (C99 division). A constant number
      of divisions — two meets, two [reduce]s for the divisor's sign
      halves, two interval divisions, a final [reduce] — plus one [Z.gcd]
      on the fallback congruence path ([cong_quot]). The congruence walks
      the divisor's members, a few divisions and a join each, and stops
      at the first ⊤; its fuel is [4·numbits m + 65] steps, [m] the
      dividend's modulus.

      The divisor is split by sign and each half [reduce]d, which is what
      the congruence buys over a plain interval: the half's bounds are
      then the extremal divisors of that sign, the one nearest zero
      included, where an interval could only ever claim ∓1.

      Partial: a divisor of exactly [{0}] leaves both halves empty, the
      envelope is the bottom interval, and the result is the [possibly_empty]
      sentinel — no separate guard. Sound ([quot_final_sound]); best
      wherever the walk completes ([quot_final_best_walked]), which it does
      when every nonzero divisor divides the dividend's modulus
      ([quot_final_best]) and on a constant divisor
      ([quot_final_best_const]). *)
  Definition quot (a b : non_empty) : possibly_empty :=
    reduce_pe (ZIntervalCongruenceOps.quot_raw (`a) (`b)).

  (** [Z.rem], the truncated remainder matching [quot]: for a constant
      divisor, the hull of the dividend's residues; otherwise the interval
      domain's [interval_rem] on the interval components; and the gcd rule
      on the congruences. A constant divisor costs [O(log |n|)], a Euclid
      on the modulus; otherwise the cost is [interval_rem]'s, O(1) outside
      its residual case and a scan bounded by its fuel there. Plus the two
      [Z.gcd]s.

      Sound on every input ([rem_final_sound]). The interval component is
      best for every constant divisor ([rem_itv_envelope_singleton_best]),
      which the interval domain alone cannot reach, and on a dividend
      narrower than the smallest divisor magnitude
      ([rem_itv_envelope_narrow_best]). *)
  Definition rem (a b : non_empty) : possibly_empty :=
    reduce_pe (ZIntervalCongruenceOps.rem_raw (`a) (`b) (nb_itv_non_bottom b)).
    (* TODO: We can use reduce instead of reduce_pe here. *)

  (** The three comparisons. The result is a [quadrivalent], so nothing is
      reduced; [nb_quadrivalent] holds because non-empty operands realise at
      least one boolean.

      [leb] and [ltb] are O(1), α-complete, hence best
      ([leb_raw_alpha_complete], [ltb_raw_alpha_complete]).

      [eqb] is O(1) and best, and provably not α-complete
      ([eqb_raw_no_alpha_complete]).

      [ltb] is [leb] swapped and negated, mirroring [interval_ltb]; that saves a
      [cong_lt], which does not exist. *)
  Definition eqb (a b : non_empty) : nb_quadrivalent :=
    exist _ (ZIntervalCongruenceOps.eqb_raw (`a) (`b))
            (cmp_raw_non_bottom _ _ eqb_raw_sound _ _
               (rawzic_maximally_reduced_nonempty _ (proj2_sig a))
               (rawzic_maximally_reduced_nonempty _ (proj2_sig b))).

  Definition leb (a b : non_empty) : nb_quadrivalent :=
    exist _ (ZIntervalCongruenceOps.leb_raw (`a) (`b))
            (cmp_raw_non_bottom _ _ leb_raw_sound _ _
               (rawzic_maximally_reduced_nonempty _ (proj2_sig a))
               (rawzic_maximally_reduced_nonempty _ (proj2_sig b))).

  Definition ltb (a b : non_empty) : nb_quadrivalent :=
    exist _ (ZIntervalCongruenceOps.ltb_raw (`a) (`b))
            (cmp_raw_non_bottom _ _ ltb_raw_sound _ _
               (rawzic_maximally_reduced_nonempty _ (proj2_sig a))
               (rawzic_maximally_reduced_nonempty _ (proj2_sig b))).

End Forward.

(** * Backward.

    A refinement per operand, packaged as [Backward.binary_result]
    ([ZIntervalCongruenceBackwardInterface.v]). [eqb]'s three-point answer is built without a
    meet; its maximal reduction is the fact this layer supplies
    ([eqb_refine_left_reduced]). *)

Definition backward_eqb_left (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : zic_unary_result :=
  zic_answer a2 (ZIntervalCongruenceBackwardOps.eqb_refine_left (`a2) (`a1) (`q0))
    (eqb_refine_left_reduced (`a2) (`a1) (`q0)).

Definition backward_eqb (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : zic_binary_result :=
  Backward.pair (backward_eqb_left a2 a1 q0) (backward_eqb_left a1 a2 q0).

Module Backward.

  (** O(1), sound ([backward_add_overapproximation]); exact as soon as one of
      the three is a point ([backward_add_exact_at_point]); not best in general
      ([backward_zic_add_left_not_best_cong], [backward_zic_add_left_not_best_bounds]). *)
  Definition add : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    impl_backward_zic_solve ZIntervalCongruenceBackwardOps.solve_zic_add_left
      ZIntervalCongruenceBackwardOps.solve_zic_add_right.

  (** O(1), as [add] ([backward_sub_overapproximation], [backward_sub_exact_at_point]). *)
  Definition sub : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    impl_backward_zic_solve ZIntervalCongruenceBackwardOps.solve_zic_sub_left
      ZIntervalCongruenceBackwardOps.solve_zic_sub_right.

  (** [c · k = c0], refining [c]. O(1), exact ([backward_times_exact]). *)
  Definition times : Z -> non_empty -> non_empty -> zic_unary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_times.

  (** [times] when an operand is a point, and then exact
      ([backward_mul_exact_at_point]); otherwise the interval step, whose
      cost is [ZIntervalTransferAPI.Backward.mul]'s. Sound
      ([backward_mul_overapproximation]). *)
  Definition mul : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_mul.

  (** Against a point divisor [k], O(1): the dividend is met with the class
      [γ a0 + kℤ] and the sign of [a0], after [a0] is cut to [|c0| < |k|], and
      with the interval step. Exact when the result is a point too
      ([backward_rem_exact_at_point]). Otherwise the interval step, whose cost
      is [ZIntervalTransferAPI.Backward.rem]'s. Sound
      ([backward_rem_overapproximation]). *)
  Definition rem : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_rem.

  (** Up to [land_rounds] + 1 rounds, each the forward image met into the
      result, the interval step (cost [ZIntervalTransferAPI.Backward.land]'s),
      then the operands solved as known bits ([zic_kb]) and, against a point mask
      [m = 2^k − 1], as [(γ a0 ∩ [0, m]) + 2^kℤ]. Exact when the result is a
      point too ([backward_land_exact_at_low_mask]). Sound
      ([backward_land_overapproximation]). *)
  Definition land : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_land.

  (** As [land], with the operands solved as known bits only (cost
      [ZIntervalTransferAPI.Backward.lor]'s for the interval step). Sound
      ([backward_lor_overapproximation]). *)
  Definition lor : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_lor.

  (** As [lor], the interval step costing [ZIntervalTransferAPI.Backward.lxor]'s
      ([backward_lxor_overapproximation]). *)
  Definition lxor : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_lxor.

  (** Against a singleton count [n ∈ [0, shiftl_alloc_limit]], [times 2^n],
      O(1) and exact ([backward_shiftl_exact_at_count]); otherwise the
      interval step (cost [ZIntervalTransferAPI.Backward.shiftl]'s), then the
      operand's class joined over the counts (negative ones are right
      shifts), best in congruence for up to [shift_count_fuel + 1] counts a
      side ([shiftl_class_best]),
      two meets and a join per count ([scan_step]: once [gcd(2^n, m0)] has
      settled, it stops at the second non-empty piece, when that gcd does not
      divide the result's residue, or after [gcd(m2, m0)] empty pieces). Sound ([backward_shiftl_overapproximation]). *)
  Definition shiftl : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_shiftl.

  (** The interval step (cost [ZIntervalTransferAPI.Backward.shiftr]'s),
      then the operand's class joined over the counts, one
      [cong_div_preimage_in] per count, best in congruence for up to
      [shift_count_fuel + 1] counts a side ([shiftr_class_best]);
      negative counts are left shifts. Sound
      ([backward_shiftr_overapproximation]). *)
  Definition shiftr : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_shiftr.

  (** The interval step (cost [ZIntervalTransferAPI.Backward.quot]'s), then,
      against a nonzero singleton divisor, the dividend's class by sign
      half through [cong_div_preimage_in], O(1). Sound
      ([backward_quot_overapproximation]). *)
  Definition quot : non_empty -> non_empty -> non_empty -> zic_binary_result :=
    ZIntervalCongruenceBackwardOps.impl_backward_zic_quot.

  (** O(1), exact ([backward_leb_exact]). *)
  Definition leb : non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result :=
    impl_backward_zic_solve ZIntervalCongruenceBackwardOps.solve_zic_leb_left
      ZIntervalCongruenceBackwardOps.solve_zic_leb_right.

  (** O(1), exact ([backward_ltb_exact]). *)
  Definition ltb : non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result :=
    impl_backward_zic_solve ZIntervalCongruenceBackwardOps.solve_zic_ltb_left
      ZIntervalCongruenceBackwardOps.solve_zic_ltb_right.

  (** O(1) but for a meet on [QTrue] and on a removed endpoint; best, and
      provably not exact ([backward_eqb_most_precise],
      [backward_zic_eqb_left_not_exact]). *)
  Definition eqb : non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result :=
    backward_eqb.

End Backward.

Theorem backward_add_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.add) (collecting_binary_backward_right Z.add)
    Backward.add.
Proof.
  exact: (impl_backward_zic_solve_overapproximation nbzic _ _ _ _
            (collecting_binary_backward_empty_iff Z.add)
            backward_zic_add_left_over backward_zic_add_right_over).
Qed.

Theorem backward_sub_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.sub) (collecting_binary_backward_right Z.sub)
    Backward.sub.
Proof.
  exact: (impl_backward_zic_solve_overapproximation nbzic _ _ _ _
            (collecting_binary_backward_empty_iff Z.sub)
            backward_zic_sub_left_over backward_zic_sub_right_over).
Qed.

Theorem backward_add_exact_at_point (a2 a1 a0 : non_empty) :
  nbzic_point a2 \/ nbzic_point a1 \/ nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.add a2 a1 a0) a2 a1
    (collecting_binary_backward_left Z.add (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_binary_backward_right Z.add (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  exact: (impl_backward_zic_solve_exact_at_point Z.add _ _
            backward_zic_add_left_over backward_zic_add_right_over
            backward_zic_add_left_exact backward_zic_add_right_exact).
Qed.

Theorem backward_sub_exact_at_point (a2 a1 a0 : non_empty) :
  nbzic_point a2 \/ nbzic_point a1 \/ nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.sub a2 a1 a0) a2 a1
    (collecting_binary_backward_left Z.sub (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_binary_backward_right Z.sub (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  exact: (impl_backward_zic_solve_exact_at_point Z.sub _ _
            backward_zic_sub_left_over backward_zic_sub_right_over
            backward_zic_sub_left_exact backward_zic_sub_right_exact).
Qed.

Theorem backward_times_exact (k : Z) :
  BackwardTheory.unary_exact (A1:=nbzic) (A0:=nbzic)
    (fun S S0 => collecting_binary_backward_left Z.mul S {[ z | z = k ]} S0)
    (Backward.times k).
Proof. exact: impl_backward_zic_times_exact. Qed.

Theorem backward_mul_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.mul) (collecting_binary_backward_right Z.mul)
    Backward.mul.
Proof. exact: impl_backward_zic_mul_overapproximation. Qed.

Theorem backward_mul_exact_at_point (a2 a1 a0 : non_empty) :
  nbzic_point a2 \/ nbzic_point a1 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.mul a2 a1 a0) a2 a1
    (collecting_binary_backward_left Z.mul (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_binary_backward_right Z.mul (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof. exact: impl_backward_zic_mul_exact_at_point. Qed.

Theorem backward_rem_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    collecting_rem_backward_left collecting_rem_backward_right Backward.rem.
Proof. exact: impl_backward_zic_rem_overapproximation. Qed.

Theorem backward_rem_exact_at_point (a2 a1 a0 : non_empty) :
  nbzic_point a1 -> nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.rem a2 a1 a0) a2 a1
    (collecting_rem_backward_left (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_rem_backward_right (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof. exact: impl_backward_zic_rem_exact_at_point. Qed.

Theorem backward_land_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.land) (collecting_binary_backward_right Z.land)
    Backward.land.
Proof. exact: impl_backward_zic_land_overapproximation. Qed.

Theorem backward_land_exact_at_low_mask (a2 a1 a0 : non_empty) (m : Z) :
  ZInterval.is_singleton (fst (`a1)) = Some m ->
  ZIntervalCongruenceBackwardOps.is_low_maskb m -> nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.land a2 a1 a0) a2 a1
    (collecting_binary_backward_left Z.land (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_binary_backward_right Z.land (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof. exact: impl_backward_zic_land_exact_at_low_mask. Qed.

Theorem backward_lor_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.lor) (collecting_binary_backward_right Z.lor)
    Backward.lor.
Proof. exact: impl_backward_zic_lor_overapproximation. Qed.

Theorem backward_lxor_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.lxor) (collecting_binary_backward_right Z.lxor)
    Backward.lxor.
Proof. exact: impl_backward_zic_lxor_overapproximation. Qed.

Theorem backward_shiftl_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.shiftl) (collecting_binary_backward_right Z.shiftl)
    Backward.shiftl.
Proof. exact: impl_backward_zic_shiftl_overapproximation. Qed.

Theorem backward_shiftl_exact_at_count (a2 a1 a0 : non_empty) (n : Z) :
  ZInterval.is_singleton (fst (`a1)) = Some n -> 0 <= n <= shiftl_alloc_limit ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.shiftl a2 a1 a0) a2 a1
    (collecting_binary_backward_left Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0))
    (collecting_binary_backward_right Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof. move=> E1 Hn. exact: impl_backward_zic_shiftl_exact_at_singleton E1 Hn. Qed.

Theorem backward_shiftr_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.shiftr) (collecting_binary_backward_right Z.shiftr)
    Backward.shiftr.
Proof. exact: impl_backward_zic_shiftr_overapproximation. Qed.

Theorem backward_quot_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    collecting_quot_backward_left collecting_quot_backward_right Backward.quot.
Proof. exact: impl_backward_zic_quot_overapproximation. Qed.

Theorem backward_leb_exact :
  BackwardTheory.binary_exact (A2:=nbzic) (A1:=nbzic) (A0:=QuadrivalentTheory.nbqv)
    (collecting_binary_backward_left Z.leb) (collecting_binary_backward_right Z.leb)
    Backward.leb.
Proof.
  exact: (impl_backward_zic_solve_exact QuadrivalentTheory.nbqv _ _ _ _
            (collecting_binary_backward_empty_iff Z.leb)
            backward_zic_leb_left_exact backward_zic_leb_right_exact).
Qed.

Theorem backward_ltb_exact :
  BackwardTheory.binary_exact (A2:=nbzic) (A1:=nbzic) (A0:=QuadrivalentTheory.nbqv)
    (collecting_binary_backward_left Z.ltb) (collecting_binary_backward_right Z.ltb)
    Backward.ltb.
Proof.
  exact: (impl_backward_zic_solve_exact QuadrivalentTheory.nbqv _ _ _ _
            (collecting_binary_backward_empty_iff Z.ltb)
            backward_zic_ltb_left_exact backward_zic_ltb_right_exact).
Qed.

Theorem backward_eqb_most_precise :
  BackwardTheory.binary_most_precise (A2:=nbzic) (A1:=nbzic) (A0:=QuadrivalentTheory.nbqv)
    (collecting_binary_backward_left Z.eqb) (collecting_binary_backward_right Z.eqb)
    Backward.eqb.
Proof.
  rewrite /Backward.eqb /backward_eqb.
  apply: (BackwardTheory.pair_spec _ _ (collecting_binary_backward_empty_iff Z.eqb)).
  - move=> a2 a1 q0. exact: backward_zic_eqb_left_answer.
  - move=> a2 a1 q0. exact: backward_zic_eqb_right_answer.
Qed.
