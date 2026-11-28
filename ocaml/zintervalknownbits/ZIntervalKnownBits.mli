open AbstractionCombination
open KnownBits
open Split
open ZInterval

type t = interval * must0_must1

val singleton : Z.t -> t

val join : t -> t -> t

val top : t

val zikb_snap_strictly_negative :
  Z.t -> Z.t -> must0_must1 -> Z.t WithBottom.with_bottom

val zikb_snap_positive_or_zero :
  Z.t -> Z.t -> must0_must1 -> Z.t WithBottom.with_bottom

val zikb_split :
  Z.t -> Z.t -> must0_must1 -> (Z.t * Z.t, Z.t * Z.t) sign_split

val span_width : Z.t -> Z.t -> int

val kb_of_itv : interval -> must0_must1

val kb_reduce_from_itv : must0_must1 -> interval -> must0_must1
