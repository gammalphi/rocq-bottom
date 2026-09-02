open AbstractionCombination
open Backward
open Quadrivalent

type qv_result1 = nb_quadrivalent unary_result

type qv_result2 = (nb_quadrivalent, nb_quadrivalent) binary_result

val abs_negb : quadrivalent -> quadrivalent

module Boolean_Forward :
 sig
  val andb : quadrivalent -> quadrivalent -> quadrivalent

  val orb : quadrivalent -> quadrivalent -> quadrivalent

  val negb : quadrivalent -> quadrivalent

  val xorb : quadrivalent -> quadrivalent -> quadrivalent
 end

module Boolean_Backward :
 sig
  val negb : nb_quadrivalent -> nb_quadrivalent -> qv_result1

  val andb :
    nb_quadrivalent -> nb_quadrivalent -> nb_quadrivalent -> qv_result2

  val orb :
    nb_quadrivalent -> nb_quadrivalent -> nb_quadrivalent -> qv_result2

  val xorb :
    nb_quadrivalent -> nb_quadrivalent -> nb_quadrivalent -> qv_result2
 end
