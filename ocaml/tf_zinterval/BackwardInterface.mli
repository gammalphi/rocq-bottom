open AbstractionCombination
open Backward
open ZInterval
open ZIntervalAPI

type itv_unary_result = nb_interval unary_result

type itv_binary_result = (nb_interval, nb_interval) binary_result

val operand_result : nb_interval -> interval -> itv_unary_result

val hoist_itv :
  nb_interval -> nb_interval -> interval -> interval -> itv_binary_result

val impl_backward_itv :
  (nb_interval -> nb_interval -> 'a1 -> interval) -> (nb_interval ->
  nb_interval -> 'a1 -> interval) -> nb_interval -> nb_interval -> 'a1 ->
  itv_binary_result

val refine_operand : nb_interval -> interval -> itv_unary_result
