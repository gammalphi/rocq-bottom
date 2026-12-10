open AbstractionCombination
open BackwardInterface
open ZInterval
open ZIntervalOps

module Private :
 sig
  val log2_ge : Z.t -> Z.t

  val pow_le_region : Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval

  val pow_ge_region : Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval

  val pow_dvd_region :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval

  val shiftl_count_nonneg : interval -> interval -> interval

  val shiftl_count_neg_k : interval -> interval -> interval

  val shiftl_count_pos_side : interval -> interval -> interval

  val shiftl_count_neg_side : interval -> interval -> interval

  val shiftl_pre_lo_capped :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top

  val shiftl_pre_hi_capped :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top

  val shiftl_value_lo_capped :
    Z.t WithTop.with_top -> interval -> Z.t WithTop.with_top

  val shiftl_value_hi_capped :
    Z.t WithTop.with_top -> interval -> Z.t WithTop.with_top

  val shiftl_value_half_capped : interval -> interval -> interval -> interval

  val impl_backward_interval_shiftl_capped :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val impl_backward_interval_shiftr_capped :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result
 end

val impl_backward_interval_shiftl_capped :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result

val impl_backward_interval_shiftr_capped :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result
