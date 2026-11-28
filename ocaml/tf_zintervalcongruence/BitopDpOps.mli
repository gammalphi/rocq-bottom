open AbstractionCombination
open BitwiseOps
open KnownBits
open Split
open UnsignedBitwiseForwardOps
open ZCongruence
open ZCongruenceKnownBits
open ZInterval
open ZIntervalCongruence
open ZIntervalCongruenceOps

val fwin_of_zic :
  Z.t -> Z.t -> zcongruence -> Z.t -> Z.t -> zcongruence -> coq_FWin

val zic_dp_width : interval -> interval -> int

val zic_dp_valuations_differ : zcongruence -> zcongruence -> bool

val zic_piece_cong : zcongruence -> (Z.t * Z.t) -> zcongruence

val zic_cell :
  (t -> t -> t) -> (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int ->
  zcongruence -> zcongruence -> (Z.t * Z.t) -> (Z.t * Z.t) -> interval

val zic_bitop_dp :
  (t -> t -> t) -> (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> t -> t ->
  interval option

val zic_lor_dp : t -> t -> interval option

val zic_land_dp : t -> t -> interval option

val zic_lxor_dp : t -> t -> interval option

val zic_crosses_off_pow2 : interval -> zcongruence -> bool

val zic_dp_needed : t -> t -> bool

val zic_lor_dp_raw : t -> t -> t

val zic_land_dp_raw : t -> t -> t

val zic_lxor_dp_raw : t -> t -> t
