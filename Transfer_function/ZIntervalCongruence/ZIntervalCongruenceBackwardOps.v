(* ZIntervalCongruenceBackwardOps.v - Backward (refinement) transfer
   functions for [Z.add], [Z.sub], [Z.mul], [Z.rem], [Z.leb], [Z.ltb] and [Z.eqb] on the
   interval × congruence product: the executable core, on the raw pair.
   Packaging is [BackwardInterface.v], the glue
   [ZIntervalCongruenceTransferAPI.v]; the proofs are [AddBackwardTheory.v],
   [MulBackwardTheory.v], [RemBackwardTheory.v], [LeBackwardTheory.v] and
   [EqbBackwardTheory.v].

   Each one refines an operand by a solve set. For [Z.leb] / [Z.ltb] it is the
   interval step's answer paired with [top_cong]: the constraint bounds the
   operand and says nothing about its class. [Z.add], [Z.sub], [Z.mul] by a
   point and [Z.eqb] at [QTrue] solve on whole pairs, so the meet intersects
   the classes too. *)

From Stdlib Require Import ZArith Bool Lia.
From Stdlib Require Import ssreflect.
Require Import
  base AbstractionCombination
  ZInterval
  Quadrivalent
  ZCongruence ZIntervalCongruence
  Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.BackwardMulOps
  Transfer_function.ZInterval.BackwardRemOps
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.BackwardInterface.
Require ZIntervalCongruenceAPI.
Import ZIntervalCongruence.Fields.

Open Scope Z_scope.

(** * [Z.add] / [Z.sub].

    Both are invertible in each argument, so an operand is met with the
    forward image of the inverse: [c2 + c1 = c0] refines [a2] by [a0 - a1].
    The forward step is best but not γ-exact, and α does not commute with
    [∩]: exact against a point, not best in general. *)
Definition solve_zic_add_left (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  sub_raw (`a0) (`a1).
Definition solve_zic_add_right (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  sub_raw (`a0) (`a2).
Definition solve_zic_sub_left (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  add_raw (`a0) (`a1).
Definition solve_zic_sub_right (a2 a1 a0 : non_empty) : ZIntervalCongruence.t :=
  sub_raw (`a2) (`a0).

(** * [Z.mul] by a constant, and [Z.mul].

    [c · k = c0] has the solution set [{ z | z·k ∈ γ a0 }], and each component
    computes its own half exactly: [mul_block] the interval, rounding inward,
    and [cong_times_preimage] the class. γ of a pair is the intersection of
    its components', so the pair is exact, and so is the meet with the
    operand. At [k = 0] the set is everything or nothing, as [0 ∈ γ a0]. *)
Definition solve_zic_times (k : Z) (a0 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  match Z.eq_dec k 0 with
  | left _ =>
      if ZInterval.itv_gammab (fst a0) 0 && ZCongruence.gammab (snd a0) 0
      then zic_top else ZIntervalCongruence.bottom
  | right Hk =>
      match cong_times_preimage (snd a0) k Hk with
      | WithBottom.Bot => ZIntervalCongruence.bottom
      | WithBottom.NotBot c => (mul_block (fst a0) k Hk, c)
      end
  end.

Definition impl_backward_zic_times (k : Z) (a a0 : non_empty) : zic_unary_result :=
  zic_operand_result a (solve_zic_times k (`a0)).

(** A point operand makes [Z.mul] a [times]; the point itself has nothing left
    to learn but emptiness, which [Backward.pair] hoists from the other
    answer. On [nbzic] a point is a point interval, maximal reduction having
    snapped the bounds onto the class. Otherwise the interval step. *)
Definition impl_backward_zic_mul (a2 a1 a0 : non_empty) : zic_binary_result :=
  match ZInterval.is_singleton (fst (`a1)) with
  | Some k => Backward.pair (impl_backward_zic_times k a2 a0) (WithBottom.NotBot None)
  | None =>
      match ZInterval.is_singleton (fst (`a2)) with
      | Some k => Backward.pair (WithBottom.NotBot None) (impl_backward_zic_times k a1 a0)
      | None => impl_backward_zic_of_itv impl_backward_interval_mul a2 a1 a0
      end
  end.

(** * [Z.rem] by a constant.

    [c rem k = c0] says [c ≡ c0 (mod k)], with [c] of [c0]'s sign and
    [|c0| < |k|] ([Z_rem_char]). So against the point [k] the dividend is met
    with the class [γ a0 + kℤ], with the sign of [γ a0], and with the interval
    step, after [a0] is cut to the window [|c0| < |k|]: the cut is what lets
    the class and the sign be read off the remainders that can occur. Exact
    when [a0] is a point too, where the class and the sign are the whole
    condition. A divisor of [0] makes the relation empty. *)
Definition rem_window (k : Z) : ZIntervalCongruence.t :=
  ((WithTop.NotTop (- Z.pred (Z.abs k)), WithTop.NotTop (Z.pred (Z.abs k))),
   ZCongruence.top_cong).

(** The dividends of the remainders [i0]: the sign half-line [i0] lies in,
    [⊤] if it straddles [0]. *)
Definition rem_sign_below (h : WithTop.with_top Z) : interval :=
  match h with
  | WithTop.NotTop h => if Z.ltb h 0 then (WithTop.Top, WithTop.NotTop 0) else ZInterval.itv_top
  | WithTop.Top => ZInterval.itv_top
  end.

Definition rem_sign_itv (i0 : interval) : interval :=
  let '(l, h) := i0 in
  match l with
  | WithTop.NotTop l => if Z.ltb 0 l then (WithTop.NotTop 0, WithTop.Top) else rem_sign_below h
  | WithTop.Top => rem_sign_below h
  end.

(** [d] is the interval step's dividend. *)
Definition solve_zic_rem_left (k : Z) (d : interval) (a0 : non_empty) : ZIntervalCongruence.t :=
  if Z.eqb k 0 then ZIntervalCongruence.bottom
  else
    let w := ZIntervalCongruence.meet (`a0) (rem_window k) in
    if ZIntervalCongruence.is_bottomb w then ZIntervalCongruence.bottom
    else (ZInterval.meet d (rem_sign_itv (fst w)),
          cong_add (snd w) (ZCongruence.mk_cong 0 (Z.abs k) (Z.abs_nonneg k))).

(** A point divisor learns nothing but emptiness, as for [Z.mul], and the
    interval step is run once for both: its dividend is met in, and an empty
    divisor answer is [Bot] — which keeps the step at least as precise as the
    interval step lifted ([impl_backward_zic_rem_le_lift]). Otherwise the
    interval step. *)
Definition impl_backward_zic_rem (a2 a1 a0 : non_empty) : zic_binary_result :=
  match ZInterval.is_singleton (fst (`a1)) with
  | Some k =>
      let p := rem_bwd_pair (ZIntervalCongruenceAPI.to_nb_interval a2)
                 (ZIntervalCongruenceAPI.to_nb_interval a1) (ZIntervalCongruenceAPI.to_nb_interval a0) in
      if ZInterval.non_bottomb (snd p)
      then Backward.pair (zic_operand_result a2 (solve_zic_rem_left k (fst p) a0))
                         (WithBottom.NotBot None)
      else WithBottom.Bot
  | None => impl_backward_zic_of_itv impl_backward_interval_rem a2 a1 a0
  end.

(** * [Z.leb] / [Z.ltb]. *)
Definition solve_zic_leb_left (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  (solve_leb_left (ZIntervalCongruenceAPI.to_nb_interval a2)
                  (ZIntervalCongruenceAPI.to_nb_interval a1) q0, ZCongruence.top_cong).

Definition solve_zic_leb_right (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  (solve_leb_right (ZIntervalCongruenceAPI.to_nb_interval a2)
                   (ZIntervalCongruenceAPI.to_nb_interval a1) q0, ZCongruence.top_cong).

(** [Z.ltb c2 c1 = negb (Z.leb c1 c2)], so [<] is [<=] on the swapped
    operands under the abstract negation — mirroring [solve_ltb_*] on
    intervals, with no bound arithmetic and no second congruence rule. *)
Definition solve_zic_ltb_left (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  solve_zic_leb_right a1 a2 (nb_abs_negb q0).

Definition solve_zic_ltb_right (a2 a1 : non_empty) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  solve_zic_leb_left a1 a2 (nb_abs_negb q0).

(** * [Z.eqb].

    [QTrue] asks [c2 = c1]: the operand is met with the other one's whole
    pair, so the classes intersect too. [QTop] learns nothing. [QFalse] learns
    nothing unless the other operand is a point [{x}] — on [nbzic], a point
    interval, maximal reduction having snapped the bounds onto the class — and
    then the backward set is [γ a2 \\ {x}].

    Removing [x] from a progression [{l, l+m, …, h}] changes the best
    abstraction in two ways only.
    - [x] is an endpoint: the bound moves to the next class point. The interval
      domain's [itv_remove_point] moves it by one, and the meet's [reduce]
      snaps it onto the class.
    - [x] is the middle of exactly three points, [{l, l+m, l+2m}]: what is
      left, [{l, l+2m}], is again a class, of modulus [2m], and that is the
      best abstraction. With four points or more an interior hole is lost:
      two members one step apart remain, and any class holding them holds [x].
    Any other [x] leaves the operand unchanged. *)

(** The class [r + 2mℤ] of a congruence of modulus [m]. [cong_join] of the
    two endpoint singletons is the same class, at the price of two [Z.gcd]s
    recovering a modulus the caller already holds; [m + m] rather than
    [2 * m] keeps the literal out of the extracted code. The carrier's
    [0 <= m] discharges the new modulus' obligation, so nothing is tested. *)
Lemma cong_double_nonneg (c : ZCongruence.zcongruence) :
  0 <= snd (`c) + snd (`c).
Proof. have H := proj2_sig c. cbn [snd proj1_sig] in H. lia. Qed.

Definition cong_double (c : ZCongruence.zcongruence) (r : Z)
  : ZCongruence.zcongruence :=
  ZCongruence.mk_cong r (snd (`c) + snd (`c)) (cong_double_nonneg c).

(** The three-point test. [l + m = x] and [x + m = h] say [x] is the middle
    of [{l, l+m, l+2m}] without ever forming [2 * m]; [0 < m] rules out the
    degenerate [l = x = h]. The modulus test comes first, being the one that
    fails on a point operand. *)
Definition three_pointb (m l x h : Z) : bool :=
  (0 <? m) && (l + m =? x) && (x + m =? h).

(** [QFalse] against the point [x]: the doubled class directly on the
    three-point shape, otherwise the interval minus the point, whose moved
    bound the meet snaps onto the class. *)
Definition eqb_refine_qfalse (a2 : ZIntervalCongruence.t) (x : Z) : zic_refinement :=
  let hull := Meet (ZInterval.itv_remove_point (fst a2) x, ZCongruence.top_cong) in
  match lo a2, hi a2 with
  | WithTop.NotTop l, WithTop.NotTop h =>
      if three_pointb (modulus a2) l x h
      then Refined ((WithTop.NotTop l, WithTop.NotTop h), cong_double (snd a2) l)
      else hull
  | _, _ => hull
  end.

(** The two [QBottom] branches are unreachable through [nb_quadrivalent]; they
    meet with the canonical [bottom], so the function stays sound on a raw
    [quadrivalent]. *)
Definition eqb_refine_left (a2 a1 : ZIntervalCongruence.t) (q0 : quadrivalent)
  : zic_refinement :=
  match q0 with
  | QTrue   => Meet a1
  | QFalse  => match ZInterval.is_singleton (fst a1) with
               | Some x => eqb_refine_qfalse a2 x
               | None   => Keep
               end
  | QTop    => Keep
  | QBottom => Meet ZIntervalCongruence.bottom
  end.
