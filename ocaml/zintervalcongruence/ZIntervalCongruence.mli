open AbstractionCombination
open Split
open ZCongruence
open ZInterval

type t = interval * zcongruence

val bottom : t

val is_bottomb : t -> bool

val singleton : Z.t -> t

val is_included : t -> t -> bool

val equiv : t -> t -> bool

val join : t -> t -> t

val low_bound_reduce_z : Z.t -> Z.t -> Z.t -> Z.t

val high_bound_reduce_z : Z.t -> Z.t -> Z.t -> Z.t

val low_bound_reduce :
  Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top

val high_bound_reduce :
  Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top

val itv_reduce_from_cong_ne : interval -> zcongruence -> interval

val itv_reduce_from_cong : interval -> zcongruence -> interval

val cong_reduce_from_itv : zcongruence -> interval -> zcongruence

val reduce_ne : t -> t

val reduce : t -> t

val meet : t -> t -> t

val disjointb : t -> t -> bool

val zic_snap_strictly_negative :
  Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom

val zic_snap_positive_or_zero :
  Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom

val zic_split : Z.t -> Z.t -> Z.t -> Z.t -> (Z.t * Z.t, Z.t * Z.t) sign_split
