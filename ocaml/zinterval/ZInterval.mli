open AbstractionCombination

type interval = Z.t WithTop.with_top * Z.t WithTop.with_top

type nb_interval = interval

val bottom : interval

val itv_top : interval

val is_included : interval -> interval -> bool

val join : interval -> interval -> interval

val meet : interval -> interval -> interval

val itv_strictly_negative_part : interval -> interval

val itv_strictly_positive_part : interval -> interval

val itv_negative_or_zero_part : interval -> interval

val itv_positive_or_zero_part : interval -> interval

val strictly_positive_part_low : Z.t WithTop.with_top -> Z.t

val strictly_negative_part_high : Z.t WithTop.with_top -> Z.t

val positive_or_zero_part_low : Z.t WithTop.with_top -> Z.t

val negative_or_zero_part_high : Z.t WithTop.with_top -> Z.t

val half_non_bottom_dec : Z.t -> Z.t WithTop.with_top -> bool

val equiv : interval -> interval -> bool

val non_bottomb : interval -> bool

val intersects : interval -> interval -> bool

val join_possibly_bottom : interval -> interval -> interval

val itv_gammab : interval -> Z.t -> bool

val singleton : Z.t -> interval

val is_singleton : interval -> Z.t option

val itv_remove_point : interval -> Z.t -> interval

type classification =
| Pos
| Neg
| Across

val classify : interval -> classification

type strictly_positive_interval = interval

type strictly_negative_interval = interval

type divisor_classification =
| DivPos of strictly_positive_interval
| DivNeg of strictly_negative_interval
| DivZero
| DivAcross

val classify_divisor : nb_interval -> divisor_classification
