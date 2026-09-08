open AbstractionCombination

type zcongruence = (Z.t * Z.t)

val singleton : Z.t -> zcongruence

val top_cong : zcongruence

val is_singleton : zcongruence -> Z.t option

val cong_join : zcongruence -> zcongruence -> zcongruence

val gammab : zcongruence -> Z.t -> bool

val cong_meet :
  zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom

val is_included : zcongruence -> zcongruence -> bool

val equiv : zcongruence -> zcongruence -> bool
