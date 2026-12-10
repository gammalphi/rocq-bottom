open AbstractionCombination
open BitwiseOps
open KnownBits
open KnownBitsOps
open Split
open UnsignedBitwiseForwardOps
open ZInterval
open ZIntervalKnownBits

module Private :
 sig
  val fwin_of_zikb :
    Z.t -> Z.t -> must0_must1 -> Z.t -> Z.t -> must0_must1 -> coq_FWin

  val zikb_dp_width : interval -> interval -> int

  val zikb_cell :
    (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> must0_must1 ->
    must0_must1 -> (Z.t * Z.t) -> (Z.t * Z.t) -> interval

  val zikb_bitop_dp :
    (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> (interval -> interval ->
    interval) -> (must0_must1 -> must0_must1 -> must0_must1) -> t -> t -> t

  val zikb_lor : t -> t -> t

  val zikb_land : t -> t -> t

  val zikb_lxor : t -> t -> t
 end

val zikb_lor : t -> t -> t

val zikb_land : t -> t -> t

val zikb_lxor : t -> t -> t
