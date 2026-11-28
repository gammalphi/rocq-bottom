open AbstractionCombination
open Split
open ZCongruence
open ZInterval
open ZIntervalCongruence
open ZIntervalCongruenceOps

val zic_valuations_differ : zcongruence -> zcongruence -> bool

val zic_piece_cong : zcongruence -> (Z.t * Z.t) -> zcongruence

val zic_val : zcongruence -> int

type zic_box = interval * t

val zic_cut : int -> zcongruence -> (Z.t * Z.t) -> zic_box list

val zic_box_pair : (t -> t -> t) -> int -> zic_box -> zic_box -> interval

val zic_join_opt : interval -> interval option -> interval

val zic_box_row :
  (t -> t -> t) -> int -> zic_box -> zic_box list -> interval option ->
  interval option

val zic_box_grid :
  (t -> t -> t) -> int -> zic_box list -> zic_box list -> interval option

val zic_box_cell :
  (t -> t -> t) -> int -> zic_box list -> zic_box list -> interval

val zic_cell :
  (t -> t -> t) -> zcongruence -> zcongruence -> (Z.t * Z.t) -> (Z.t * Z.t)
  -> interval

val zic_bitop_split : (t -> t -> t) -> t -> t -> interval option

val zic_lor_split : t -> t -> interval option

val zic_land_split : t -> t -> interval option

val zic_lxor_split : t -> t -> interval option

val zic_crosses_off_pow2 : interval -> zcongruence -> bool

val zic_boxes_needed : t -> t -> bool

val zic_lor_split_raw : t -> t -> t

val zic_land_split_raw : t -> t -> t

val zic_lxor_split_raw : t -> t -> t
