(* BackwardInterface.v - The refinement interface shared by the backward
   transfer functions of the interval × congruence product, on the
   extraction-friendly carrier [ZIntervalCongruenceAPI.non_empty]. The
   counterpart of [Transfer_function/ZInterval/BackwardInterface.v]; the
   theory is in [BackwardInterfaceTheory.v].

   An operand is refined by meeting it with a solve set. The product [meet]
   runs [reduce], so the result is in [zic] whatever the solve set
   ([meet_zic_pred]); [to_non_empty] then decides γ-emptiness. *)

From Stdlib Require Import ZArith.
Require Import base Abstraction AbstractLattice AbstractionCombination ZInterval ZCongruence
  ZIntervalCongruence ZIntervalCongruenceTheory.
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

(** One operand's answer, as [refine_operand] on intervals. An operand already
    inside the solve set learns nothing, and that is decided on the bounds,
    without the meet. Otherwise γ-emptiness by [to_non_empty], and "nothing
    learned" by the order: a meet can come back equivalent to the operand
    even when the operand is not below the solve set, a solve-set bound
    falling between two class points. *)
Definition zic_operand_result (x : non_empty) (s : ZIntervalCongruence.t)
  : zic_unary_result :=
  if ZIntervalCongruence.is_included (`x) s then WithBottom.NotBot None
  else
    match ZIntervalCongruenceAPI.to_non_empty (refine_zic_pe x s) with
    | Some b =>
        WithBottom.NotBot
          (if ZIntervalCongruence.is_included (`x) (`b) then None else Some b)
    | None => WithBottom.Bot
    end.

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
