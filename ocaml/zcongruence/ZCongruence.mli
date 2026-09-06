
type zcongruence = (Z.t * Z.t)

val singleton : Z.t -> zcongruence

val top_cong : zcongruence

val is_singleton : zcongruence -> Z.t option

val cong_join : zcongruence -> zcongruence -> zcongruence

val is_included : zcongruence -> zcongruence -> bool

val equiv : zcongruence -> zcongruence -> bool
