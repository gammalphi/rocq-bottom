open BitopSplitOps
open Quadrivalent
open ZIntervalCongruence
open ZIntervalCongruenceAPI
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
