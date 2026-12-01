(* ZIntervalCongruenceBackwardInterface.v - The refinement interface shared by the backward
   transfer functions of the interval × congruence product, on the
   extraction-friendly carrier [ZIntervalCongruenceAPI.non_empty]. The
   counterpart of [Transfer_function/ZInterval/BackwardInterface.v]; the
   theory is in [BackwardInterfaceTheory.v].

   An operand is refined by meeting it with a solve set. The product [meet]
   runs [reduce], so the result is in [zic] whatever the solve set
   ([meet_zic_pred]); [to_non_empty] then decides γ-emptiness. *)

From Stdlib Require Import ZArith.
Require Import base Abstraction AbstractLattice AbstractionCombination ZInterval ZCongruence
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.BackwardInterface.
Require Backward ZIntervalCongruenceAPI.

Open Scope Z_scope.

Notation non_empty := ZIntervalCongruenceAPI.non_empty.

Definition zic_unary_result : Type := Backward.unary_result non_empty.
Definition zic_binary_result : Type := Backward.binary_result non_empty non_empty.

(** [⊤] on the product: the whole of [Z]. *)
Definition zic_top : ZIntervalCongruence.t :=
  (ZInterval.itv_top, ZCongruence.top_cong).

Definition refine_zic (x : non_empty) (solve : ZIntervalCongruence.t)
  : ZIntervalCongruence.t :=
  ZIntervalCongruence.meet (`x) solve.

Definition refine_zic_pe (x : non_empty) (s : ZIntervalCongruence.t)
  : ZIntervalCongruenceAPI.possibly_empty :=
  let H := meet_zic_pred (`x) s in
  exist _ (exist _ (refine_zic x s) (zic_pred_cbot _ H)) (zic_pred_maximally_reduced _ H).

(** One operand's answer, [Backward.operand_result] on the product: the
    reference [zic_operand_result] is proved against. An operand already inside
    the solve set learns nothing, and that is decided on the bounds, without
    the meet; operands are maximally reduced, so otherwise the meet is a strict
    refinement, γ-emptiness by [to_non_empty]. *)
Definition zic_operand_result_ref (x : non_empty) (s : ZIntervalCongruence.t)
  : zic_unary_result :=
  Backward.operand_result (fun x s => ZIntervalCongruence.is_included (`x) s)
    (fun x s => ZIntervalCongruenceAPI.to_non_empty (refine_zic_pe x s)) x s.

(** [itv_reduce_from_cong], leaving alone the bounds [kl], [kh] mark as
    already in the class. *)
Definition itv_reduce_from_cong_except (kl kh : bool) (i : interval) (c : zcongruence)
  : interval :=
  let (l, h) := i in
  let '(exist _ (r, m) Hmge) := c in
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ =>
      if itv_gammab (l, h) r then ZInterval.singleton r else ZInterval.bottom
  | right Hnz =>
      (if kl then l else low_bound_reduce l r m (modulus_pos m Hmge Hnz),
       if kh then h else high_bound_reduce h r m (modulus_pos m Hmge Hnz))
  end.

Lemma itv_reduce_from_cong_except_E (kl kh : bool) (l h : WithTop.with_top Z) (r m : Z)
  (Hm : 0 <= m) :
  (0 < m -> kl = true -> bound_reduced r m l) ->
  (0 < m -> kh = true -> bound_reduced r m h) ->
  itv_reduce_from_cong_except kl kh (l, h) (exist _ (r, m) Hm)
  = itv_reduce_from_cong (l, h) (exist _ (r, m) Hm).
Proof.
  intros Hl Hh. unfold itv_reduce_from_cong_except, itv_reduce_from_cong.
  destruct (Sumbool.sumbool_of_bool (Z.eqb m 0)) as [E|E]; [reflexivity|].
  pose proof (modulus_pos m Hm E) as Hpos. f_equal.
  - destruct kl; [|reflexivity]. symmetry. apply low_bound_reduce_id. auto.
  - destruct kh; [|reflexivity]. symmetry. apply high_bound_reduce_id. auto.
Qed.

(** The meet of [x] with an interval, keeping [x]'s class: [x]'s bounds
    inside the interval are class points already, so only the interval's are
    snapped. *)
Definition meet_itv_keep_cong (x : non_empty) (i : interval) : ZIntervalCongruence.t :=
  let kl := ZInterval.glbtop_is_includedb (fst (fst (`x))) (fst i) in
  let kh := ZInterval.lubtop_is_includedb (snd (fst (`x))) (snd i) in
  let i' := itv_reduce_from_cong_except kl kh (ZInterval.meet (fst (`x)) i) (snd (`x)) in
  (i', cong_reduce_from_itv (snd (`x)) i').

Lemma meet_itv_keep_cong_E (x : non_empty) (i : interval) :
  meet_itv_keep_cong x i = reduce (ZInterval.meet (fst (`x)) i, snd (`x)).
Proof.
  destruct x as [[[l h] [[r m] Hm]] Hx], i as [sl sh].
  pose proof (nb_maximally_reduced (exist _ _ Hx)) as Hmr.
  unfold meet_itv_keep_cong, reduce. cbn [proj1_sig fst snd ZInterval.meet].
  rewrite (itv_reduce_from_cong_except_E _ _ _ _ r m Hm).
  - reflexivity.
  - intros Hpos Hk. rewrite ZIntervalTheory.meet_lb_E, Hk.
    exact (proj1 (maximally_reduced_bound_reduced _ _ _ _ _ Hmr Hpos)).
  - intros Hpos Hk. rewrite ZIntervalTheory.meet_ub_E, Hk.
    exact (proj2 (maximally_reduced_bound_reduced _ _ _ _ _ Hmr Hpos)).
Qed.

Definition meet_itv_keep_cong_pe (x : non_empty) (i : interval)
  : ZIntervalCongruenceAPI.possibly_empty :=
  let H := eq_ind_r zic_pred (reduce_zic_pred _) (meet_itv_keep_cong_E x i) in
  exist _ (exist _ (meet_itv_keep_cong x i) (zic_pred_cbot _ H))
    (zic_pred_maximally_reduced _ H).

(** One operand's answer. When [x]'s class is inside the solve set's — always
    against the lift's [top_cong] — the class meet is [x]'s class, and the
    meet is [meet_itv_keep_cong]; otherwise [zic_operand_result_ref]. *)
Definition zic_operand_result (x : non_empty) (s : ZIntervalCongruence.t)
  : zic_unary_result :=
  if ZCongruence.is_included (snd (`x)) (snd s) then
    if ZInterval.is_included (fst (`x)) (fst s) then WithBottom.NotBot None
    else
      match ZIntervalCongruenceAPI.to_non_empty (meet_itv_keep_cong_pe x (fst s)) with
      | Some b => WithBottom.NotBot (Some b)
      | None => WithBottom.Bot
      end
  else zic_operand_result_ref x s.

(** Both operands, each by its solve set. *)
Definition impl_backward_zic_solve {I0 : Type}
  (sleft sright : non_empty -> non_empty -> I0 -> ZIntervalCongruence.t)
  (a2 a1 : non_empty) (i0 : I0) : zic_binary_result :=
  Backward.pair (zic_operand_result a2 (sleft a2 a1 i0))
                (zic_operand_result a1 (sright a2 a1 i0)).

(** What a backward step computed for one operand, before packaging: nothing
    learned, a solve set to meet with, or the refined value itself, already
    maximally reduced. The last one skips the meet; its reducedness is a fact
    about the step, supplied by whoever packages it ([zic_answer]). *)
Inductive zic_refinement :=
| Keep
| Meet (s : ZIntervalCongruence.t)
| Refined (p : ZIntervalCongruence.t).

Definition zic_answer (x : non_empty) (r : zic_refinement)
  (H : forall p, r = Refined p -> MaximallyReducedSubset.pred rawzic p)
  : zic_unary_result :=
  match r as r0 return (r = r0 -> zic_unary_result) with
  | Keep => fun _ => WithBottom.NotBot None
  | Meet s => fun _ => zic_operand_result x s
  | Refined p => fun E => WithBottom.NotBot (Some (exist _ p (H p E)))
  end eq_refl.

(** * Backward steps inherited from the interval component.

    Run the interval step on the operands' interval components, and meet each
    operand with what it learned, paired with [top_cong]. Sound for every
    operation; the result operand's congruence is not read. *)

(** An interval operand that learned nothing leaves the product operand
    unchanged too: only its interval could have moved. *)
Definition lift_itv_operand (x : non_empty) (o : option nb_interval)
  : zic_unary_result :=
  match o with
  | None => WithBottom.NotBot None
  | Some i => zic_operand_result x (`i, ZCongruence.top_cong)
  end.

Definition impl_backward_zic_of_itv
  (f : nb_interval -> nb_interval -> nb_interval -> itv_binary_result)
  (a2 a1 a0 : non_empty) : zic_binary_result :=
  match f (ZIntervalCongruenceAPI.to_nb_interval a2) (ZIntervalCongruenceAPI.to_nb_interval a1)
    (ZIntervalCongruenceAPI.to_nb_interval a0) with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot (o2, o1) =>
      Backward.pair (lift_itv_operand a2 o2) (lift_itv_operand a1 o1)
  end.

(** A class step as a backward step: each operand met with its class. [cls]
    answers [Bot] when the relation is empty; it may read the whole operands,
    as [Z.land]'s low mask reads intervals. *)
Definition impl_backward_zic_of_cong
  (cls : non_empty -> non_empty -> non_empty -> WithBottom.with_bottom (zcongruence * zcongruence))
  (a2 a1 a0 : non_empty) : zic_binary_result :=
  match cls a2 a1 a0 with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot (c2, c1) =>
      Backward.pair (zic_operand_result a2 (fst (`a2), c2)) (zic_operand_result a1 (fst (`a1), c1))
  end.

(** A class for the left operand alone: [Bot] when the relation is empty,
    the right operand untouched. *)
Definition left_class_answer (a2 : non_empty) (r : WithBottom.with_bottom zcongruence)
  : zic_binary_result :=
  match r with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot c =>
      Backward.pair (zic_operand_result a2 (fst (`a2), c)) (WithBottom.NotBot None)
  end.

(** The result operand met with a forward image of the operands
    ([Backward.narrow_result]); [None] when nothing is left. *)
Definition narrow_zic (fwd : non_empty -> non_empty -> ZIntervalCongruence.t)
  (a2 a1 a0 : non_empty) : option non_empty :=
  ZIntervalCongruenceAPI.to_non_empty (refine_zic_pe a0 (fwd a2 a1)).

(** One round: the result narrowed by the forward image [fwd], then the
    interval step [itv], then the class step [cls] on what it left. *)
Definition product_round (fwd : non_empty -> non_empty -> ZIntervalCongruence.t)
  (itv : nb_interval -> nb_interval -> nb_interval -> itv_binary_result)
  (cls : non_empty -> non_empty -> non_empty -> WithBottom.with_bottom (zcongruence * zcongruence))
  : non_empty -> non_empty -> non_empty -> zic_binary_result :=
  Backward.narrow_result (narrow_zic fwd)
    (Backward.seq (impl_backward_zic_of_itv itv) (impl_backward_zic_of_cong cls)).
