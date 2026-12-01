open AbstractionCombination
open Backward
open BackwardInterface
open ZCongruence
open ZInterval
open ZIntervalCongruence
open ZIntervalCongruenceAPI

type zic_unary_result = non_empty unary_result

type zic_binary_result = (non_empty, non_empty) binary_result

(** val zic_top : t **)

let zic_top =
  (itv_top, top_cong)

(** val refine_zic : non_empty -> t -> t **)

let refine_zic =
  ZIntervalCongruence.meet

(** val refine_zic_pe : non_empty -> t -> possibly_empty **)

let refine_zic_pe =
  refine_zic

(** val zic_operand_result_ref : non_empty -> t -> zic_unary_result **)

let zic_operand_result_ref x s =
  if ZIntervalCongruence.is_included x s
  then WithBottom.NotBot None
  else (match to_non_empty (refine_zic_pe x s) with
        | Some b -> WithBottom.NotBot (Some b)
        | None -> WithBottom.Bot)

(** val itv_reduce_from_cong_except :
    bool -> bool -> interval -> zcongruence -> interval **)

let itv_reduce_from_cong_except kl kh i c =
  let (l, h) = i in
  let (r, m) = c in
  if Z.equal m Z.zero
  then if itv_gammab (l, h) r then ZInterval.singleton r else ZInterval.bottom
  else ((if kl then l else low_bound_reduce l r m),
         (if kh then h else high_bound_reduce h r m))

(** val meet_itv_keep_cong : non_empty -> interval -> t **)

let meet_itv_keep_cong x i =
  let kl =
    match fst i with
    | WithTop.Top -> true
    | WithTop.NotTop a1 ->
      (match fst (fst x) with
       | WithTop.Top -> false
       | WithTop.NotTop a2 -> Z.leq a1 a2)
  in
  let kh =
    match snd i with
    | WithTop.Top -> true
    | WithTop.NotTop a1 ->
      (match snd (fst x) with
       | WithTop.Top -> false
       | WithTop.NotTop a2 -> Z.leq a2 a1)
  in
  let i' =
    itv_reduce_from_cong_except kl kh (ZInterval.meet (fst x) i) (snd x)
  in
  (i', (cong_reduce_from_itv (snd x) i'))

(** val meet_itv_keep_cong_pe : non_empty -> interval -> possibly_empty **)

let meet_itv_keep_cong_pe =
  meet_itv_keep_cong

(** val zic_operand_result : non_empty -> t -> zic_unary_result **)

let zic_operand_result x s =
  if ZCongruence.is_included (snd x) (snd s)
  then if ZInterval.is_included (fst x) (fst s)
       then WithBottom.NotBot None
       else (match to_non_empty (meet_itv_keep_cong_pe x (fst s)) with
             | Some b -> WithBottom.NotBot (Some b)
             | None -> WithBottom.Bot)
  else zic_operand_result_ref x s

(** val impl_backward_zic_solve :
    (non_empty -> non_empty -> 'a1 -> t) -> (non_empty -> non_empty -> 'a1 ->
    t) -> non_empty -> non_empty -> 'a1 -> zic_binary_result **)

let impl_backward_zic_solve sleft sright a2 a1 i0 =
  pair (zic_operand_result a2 (sleft a2 a1 i0))
    (zic_operand_result a1 (sright a2 a1 i0))

type zic_refinement =
| Keep
| Meet of t
| Refined of t

(** val zic_answer : non_empty -> zic_refinement -> zic_unary_result **)

let zic_answer x = function
| Keep -> WithBottom.NotBot None
| Meet s -> zic_operand_result x s
| Refined p -> WithBottom.NotBot (Some p)

(** val lift_itv_operand :
    non_empty -> nb_interval option -> zic_unary_result **)

let lift_itv_operand x = function
| Some i -> zic_operand_result x (i, top_cong)
| None -> WithBottom.NotBot None

(** val impl_backward_zic_of_itv :
    (nb_interval -> nb_interval -> nb_interval -> itv_binary_result) ->
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_of_itv f a2 a1 a0 =
  match f (to_nb_interval a2) (to_nb_interval a1) (to_nb_interval a0) with
  | WithBottom.Bot -> WithBottom.Bot
  | WithBottom.NotBot p ->
    let (o2, o1) = p in pair (lift_itv_operand a2 o2) (lift_itv_operand a1 o1)

(** val impl_backward_zic_of_cong :
    (non_empty -> non_empty -> non_empty -> (zcongruence * zcongruence)
    WithBottom.with_bottom) -> non_empty -> non_empty -> non_empty ->
    zic_binary_result **)

let impl_backward_zic_of_cong cls a2 a1 a0 =
  match cls a2 a1 a0 with
  | WithBottom.Bot -> WithBottom.Bot
  | WithBottom.NotBot p ->
    let (c2, c1) = p in
    pair (zic_operand_result a2 ((fst a2), c2))
      (zic_operand_result a1 ((fst a1), c1))

(** val left_class_answer :
    non_empty -> zcongruence WithBottom.with_bottom -> zic_binary_result **)

let left_class_answer a2 = function
| WithBottom.Bot -> WithBottom.Bot
| WithBottom.NotBot c ->
  pair (zic_operand_result a2 ((fst a2), c)) (WithBottom.NotBot None)

(** val narrow_zic :
    (non_empty -> non_empty -> t) -> non_empty -> non_empty -> non_empty ->
    non_empty option **)

let narrow_zic fwd a2 a1 a0 =
  to_non_empty (refine_zic_pe a0 (fwd a2 a1))

(** val product_round :
    (non_empty -> non_empty -> t) -> (nb_interval -> nb_interval ->
    nb_interval -> itv_binary_result) -> (non_empty -> non_empty -> non_empty
    -> (zcongruence * zcongruence) WithBottom.with_bottom) -> non_empty ->
    non_empty -> non_empty -> zic_binary_result **)

let product_round fwd itv cls =
  narrow_result (narrow_zic fwd)
    (seq (impl_backward_zic_of_itv itv) (impl_backward_zic_of_cong cls))
