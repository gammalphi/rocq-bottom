open AbstractionCombination
open Quadrivalent
open ZCongruence
open ZCongruenceOps

module Forward :
 sig
  val const : Z.t -> zcongruence

  val add : zcongruence -> zcongruence -> zcongruence

  val opp : zcongruence -> zcongruence

  val sub : zcongruence -> zcongruence -> zcongruence

  val mul : zcongruence -> zcongruence -> zcongruence

  val times : Z.t -> zcongruence -> zcongruence

  val div : zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom

  val quot : zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom

  val eqb : zcongruence -> zcongruence -> nb_quadrivalent

  val leb : zcongruence -> zcongruence -> nb_quadrivalent
 end
