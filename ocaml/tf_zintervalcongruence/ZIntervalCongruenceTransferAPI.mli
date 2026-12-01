open Backward
open BitopSplitOps
open Quadrivalent
open ZIntervalCongruence
open ZIntervalCongruenceAPI
open ZIntervalCongruenceBackwardInterface
open ZIntervalCongruenceBackwardOps
open ZIntervalCongruenceOps

val reduce_pe : t -> possibly_empty

val bottom_pe : possibly_empty

module Forward :
 sig
  val const : Z.t -> non_empty

  val add : non_empty -> non_empty -> non_empty

  val sub : non_empty -> non_empty -> non_empty

  val mul : non_empty -> non_empty -> non_empty

  val times : Z.t -> non_empty -> non_empty

  val coq_lor : non_empty -> non_empty -> non_empty

  val coq_land : non_empty -> non_empty -> non_empty

  val coq_lxor : non_empty -> non_empty -> non_empty

  val shiftl : non_empty -> non_empty -> non_empty

  val shiftr : non_empty -> non_empty -> non_empty

  val quot : non_empty -> non_empty -> possibly_empty

  val rem : non_empty -> non_empty -> possibly_empty

  val eqb : non_empty -> non_empty -> nb_quadrivalent

  val leb : non_empty -> non_empty -> nb_quadrivalent

  val ltb : non_empty -> non_empty -> nb_quadrivalent
 end

val backward_eqb_left :
  non_empty -> non_empty -> nb_quadrivalent -> zic_unary_result

val backward_eqb :
  non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result

module Backward :
 sig
  val add : non_empty -> non_empty -> non_empty -> zic_binary_result

  val sub : non_empty -> non_empty -> non_empty -> zic_binary_result

  val times : Z.t -> non_empty -> non_empty -> zic_unary_result

  val mul : non_empty -> non_empty -> non_empty -> zic_binary_result

  val rem : non_empty -> non_empty -> non_empty -> zic_binary_result

  val coq_land : non_empty -> non_empty -> non_empty -> zic_binary_result

  val coq_lor : non_empty -> non_empty -> non_empty -> zic_binary_result

  val coq_lxor : non_empty -> non_empty -> non_empty -> zic_binary_result

  val shiftl : non_empty -> non_empty -> non_empty -> zic_binary_result

  val shiftr : non_empty -> non_empty -> non_empty -> zic_binary_result

  val quot : non_empty -> non_empty -> non_empty -> zic_binary_result

  val leb : non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result

  val ltb : non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result

  val eqb : non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result
 end
