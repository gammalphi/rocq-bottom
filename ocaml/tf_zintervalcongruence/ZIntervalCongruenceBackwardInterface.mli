open AbstractionCombination
open Backward
open BackwardInterface
open ZCongruence
open ZInterval
open ZIntervalCongruence
open ZIntervalCongruenceAPI

type zic_unary_result = non_empty unary_result

type zic_binary_result = (non_empty, non_empty) binary_result

val zic_top : t

val refine_zic : non_empty -> t -> t

val refine_zic_pe : non_empty -> t -> possibly_empty

val zic_operand_result_ref : non_empty -> t -> zic_unary_result

val itv_reduce_from_cong_except :
  bool -> bool -> interval -> zcongruence -> interval

val meet_itv_keep_cong : non_empty -> interval -> t

val meet_itv_keep_cong_pe : non_empty -> interval -> possibly_empty

val zic_operand_result : non_empty -> t -> zic_unary_result

val impl_backward_zic_solve :
  (non_empty -> non_empty -> 'a1 -> t) -> (non_empty -> non_empty -> 'a1 ->
  t) -> non_empty -> non_empty -> 'a1 -> zic_binary_result

type zic_refinement =
| Keep
| Meet of t
| Refined of t

val zic_answer : non_empty -> zic_refinement -> zic_unary_result

val lift_itv_operand : non_empty -> nb_interval option -> zic_unary_result

val impl_backward_zic_of_itv :
  (nb_interval -> nb_interval -> nb_interval -> itv_binary_result) ->
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_of_cong :
  (non_empty -> non_empty -> non_empty -> (zcongruence * zcongruence)
  WithBottom.with_bottom) -> non_empty -> non_empty -> non_empty ->
  zic_binary_result

val left_class_answer :
  non_empty -> zcongruence WithBottom.with_bottom -> zic_binary_result

val narrow_zic :
  (non_empty -> non_empty -> t) -> non_empty -> non_empty -> non_empty ->
  non_empty option

val product_round :
  (non_empty -> non_empty -> t) -> (nb_interval -> nb_interval -> nb_interval
  -> itv_binary_result) -> (non_empty -> non_empty -> non_empty ->
  (zcongruence * zcongruence) WithBottom.with_bottom) -> non_empty ->
  non_empty -> non_empty -> zic_binary_result
