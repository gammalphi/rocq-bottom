open AbstractionCombination
open Backward
open ZInterval
open ZIntervalAPI

type itv_unary_result = nb_interval unary_result

type itv_binary_result = (nb_interval, nb_interval) binary_result

(** val operand_result : nb_interval -> interval -> itv_unary_result **)

let operand_result i r =
  if ZInterval.is_included i r
  then WithBottom.NotBot None
  else (match to_non_empty r with
        | Some b -> WithBottom.NotBot (Some b)
        | None -> WithBottom.Bot)

(** val hoist_itv :
    nb_interval -> nb_interval -> interval -> interval -> itv_binary_result **)

let hoist_itv i2 i1 r2 r1 =
  pair (operand_result i2 r2) (operand_result i1 r1)

(** val impl_backward_itv :
    (nb_interval -> nb_interval -> 'a1 -> interval) -> (nb_interval ->
    nb_interval -> 'a1 -> interval) -> nb_interval -> nb_interval -> 'a1 ->
    itv_binary_result **)

let impl_backward_itv bleft bright i2 i1 i0 =
  hoist_itv i2 i1 (bleft i2 i1 i0) (bright i2 i1 i0)

(** val refine_operand : nb_interval -> interval -> itv_unary_result **)

let refine_operand i solve =
  let (il, ih) = i in
  let (sl, sh) = solve in
  let kl =
    match sl with
    | WithTop.Top -> true
    | WithTop.NotTop a1 ->
      (match il with
       | WithTop.Top -> false
       | WithTop.NotTop a2 -> Z.leq a1 a2)
  in
  let kh =
    match sh with
    | WithTop.Top -> true
    | WithTop.NotTop a1 ->
      (match ih with
       | WithTop.Top -> false
       | WithTop.NotTop a2 -> Z.leq a2 a1)
  in
  if (&&) kl kh
  then WithBottom.NotBot None
  else (match to_non_empty ((if kl then il else sl), (if kh then ih else sh)) with
        | Some b -> WithBottom.NotBot (Some b)
        | None -> WithBottom.Bot)
