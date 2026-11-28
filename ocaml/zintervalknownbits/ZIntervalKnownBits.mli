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

val kb_violations : must0_must1 -> Z.t -> Z.t

val kb_raise_at : must0_must1 -> Z.t -> int -> Z.t

val kb_snap_escape : must0_must1 -> Z.t -> Z.t WithBottom.with_bottom

val kb_snap_up_ne : must0_must1 -> Z.t -> Z.t WithBottom.with_bottom

val kb_lnot : must0_must1 -> must0_must1

val kb_snap_down_ne : must0_must1 -> Z.t -> Z.t WithBottom.with_bottom

val kb_both_signsb : must0_must1 -> bool

val kb_reduce_low_ne :
  must0_must1 -> Z.t WithTop.with_top -> Z.t WithTop.with_top
  WithBottom.with_bottom

val kb_reduce_high_ne :
  must0_must1 -> Z.t WithTop.with_top -> Z.t WithTop.with_top
  WithBottom.with_bottom

val itv_reduce_from_kb_ne : interval -> must0_must1 -> interval

val kb_reduce_from_itv : must0_must1 -> interval -> must0_must1

val reduce_ne : t -> t
