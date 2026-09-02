open BackwardInterface
open BackwardMulOps
open BackwardRemOps
open BackwardShiftOps
open BitwiseOps
open Quadrivalent
open RemOps
open ZInterval
open ZIntervalBackwardOps
open ZIntervalOps

module Forward =
 struct
  (** val const : Z.t -> nb_interval **)

  let const =
    singleton

  (** val add : nb_interval -> nb_interval -> nb_interval **)

  let add =
    interval_add

  (** val sub : nb_interval -> nb_interval -> nb_interval **)

  let sub =
    interval_sub

  (** val mul : nb_interval -> nb_interval -> nb_interval **)

  let mul =
    interval_mul

  (** val times : Z.t -> nb_interval -> nb_interval **)

  let times k a =
    mul (const k) a

  (** val quot : nb_interval -> nb_interval -> interval **)

  let quot =
    interval_quot

  (** val rem : nb_interval -> nb_interval -> interval **)

  let rem =
    interval_rem

  (** val eqb : nb_interval -> nb_interval -> nb_quadrivalent **)

  let eqb =
    interval_eqb

  (** val leb : nb_interval -> nb_interval -> nb_quadrivalent **)

  let leb =
    interval_leb

  (** val ltb : nb_interval -> nb_interval -> nb_quadrivalent **)

  let ltb =
    interval_ltb

  (** val coq_land : nb_interval -> nb_interval -> nb_interval **)

  let coq_land =
    interval_land

  (** val coq_lor : nb_interval -> nb_interval -> nb_interval **)

  let coq_lor =
    interval_lor

  (** val coq_lxor : nb_interval -> nb_interval -> nb_interval **)

  let coq_lxor =
    interval_lxor

  (** val shiftl : nb_interval -> nb_interval -> nb_interval **)

  let shiftl =
    interval_shiftl_capped

  (** val shiftr : nb_interval -> nb_interval -> nb_interval **)

  let shiftr =
    interval_shiftr_capped
 end

module Backward =
 struct
  (** val add :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let add =
    impl_backward_interval_add

  (** val sub :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let sub =
    impl_backward_interval_sub

  (** val mul :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let mul =
    impl_backward_interval_mul

  (** val quot :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let quot =
    impl_backward_interval_quot

  (** val rem :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let rem =
    impl_backward_interval_rem

  (** val coq_land :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let coq_land =
    impl_backward_interval_iand

  (** val coq_lor :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let coq_lor =
    impl_backward_interval_ior

  (** val coq_lxor :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let coq_lxor =
    impl_backward_interval_ixor

  (** val shiftl :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let shiftl =
    impl_backward_interval_shiftl_capped

  (** val shiftr :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let shiftr =
    impl_backward_interval_shiftr_capped

  (** val eqb :
      nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

  let eqb =
    impl_backward_interval_eqb

  (** val leb :
      nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

  let leb =
    impl_backward_interval_leb

  (** val ltb :
      nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

  let ltb =
    impl_backward_interval_ltb
 end
