open AbstractionCombination
open KnownBits
open KnownBitsOps
open Split
open ZCongruence
open ZCongruenceKnownBits
open ZInterval
open ZIntervalCongruence
open ZIntervalCongruenceOps
open ZIntervalKnownBits

module Private :
 sig
  val zic_valuations_differ : zcongruence -> zcongruence -> bool

  val zic_piece_cong : zcongruence -> (Z.t * Z.t) -> zcongruence

  val zic_val : zcongruence -> int

  type zic_box = interval * ZIntervalCongruence.t

  val zic_cut : int -> zcongruence -> (Z.t * Z.t) -> zic_box list

  val zic_box_pair :
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    -> int -> zic_box -> zic_box -> interval

  val zic_join_opt : interval -> interval option -> interval

  val zic_box_row :
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    -> int -> zic_box -> zic_box list -> interval option -> interval option

  val zic_box_grid :
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    -> int -> zic_box list -> zic_box list -> interval option

  val zic_box_cell :
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    -> int -> zic_box list -> zic_box list -> interval

  val zic_cell :
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    -> zcongruence -> zcongruence -> (Z.t * Z.t) -> (Z.t * Z.t) -> interval

  val zic_bitop_split :
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    -> ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option

  val zic_lor_split :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option

  val zic_land_split :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option

  val zic_lxor_split :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option

  val zic_crosses_off_pow2 : interval -> zcongruence -> bool

  val zic_boxes_needed :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> bool

  val zic_kb : ZIntervalCongruence.t -> must0_must1

  val zic_bitop_cong :
    (must0_must1 -> must0_must1 -> must0_must1) -> ZIntervalCongruence.t ->
    ZIntervalCongruence.t -> zcongruence

  val zic_bitop_split_raw :
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option) ->
    (ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
    -> (must0_must1 -> must0_must1 -> must0_must1) -> ZIntervalCongruence.t
    -> ZIntervalCongruence.t -> ZIntervalCongruence.t

  val zic_lor_split_raw :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t

  val zic_land_split_raw :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t

  val zic_lxor_split_raw :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t
 end

val zic_kb : ZIntervalCongruence.t -> must0_must1

val zic_lor_split_raw :
  ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t

val zic_land_split_raw :
  ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t

val zic_lxor_split_raw :
  ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t
