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

module Forward :
 sig
  val const : Z.t -> nb_interval

  val add : nb_interval -> nb_interval -> nb_interval

  val sub : nb_interval -> nb_interval -> nb_interval

  val mul : nb_interval -> nb_interval -> nb_interval

  val times : Z.t -> nb_interval -> nb_interval

  val quot : nb_interval -> nb_interval -> interval

  val rem : nb_interval -> nb_interval -> interval

  val eqb : nb_interval -> nb_interval -> nb_quadrivalent

  val leb : nb_interval -> nb_interval -> nb_quadrivalent

  val ltb : nb_interval -> nb_interval -> nb_quadrivalent

  val coq_land : nb_interval -> nb_interval -> nb_interval

  val coq_lor : nb_interval -> nb_interval -> nb_interval

  val coq_lxor : nb_interval -> nb_interval -> nb_interval

  val shiftl : nb_interval -> nb_interval -> nb_interval

  val shiftr : nb_interval -> nb_interval -> nb_interval
 end

module Backward :
 sig
  val add : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val sub : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val mul : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val quot : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val rem : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val coq_land :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val coq_lor : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val coq_lxor :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val shiftl : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val shiftr : nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val eqb : nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result

  val leb : nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result

  val ltb : nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result
 end
