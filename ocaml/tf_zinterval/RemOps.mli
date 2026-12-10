open AbstractionCombination
open ZInterval
open ZIntervalOps

module Private :
 sig
  val rem_max_c1 : Z.t -> Z.t -> Z.t -> Z.t

  val rem_min_c1 : Z.t -> Z.t -> Z.t -> Z.t

  val rem_max_scan : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t option

  val rem_min_scan : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t option

  val rem_min_fuel : int

  val rem_max_fuel : int

  val rem_max_top : Z.t -> Z.t -> Z.t

  val rem_max_result : Z.t -> Z.t -> Z.t -> Z.t -> Z.t option

  val interval_rem_residual : Z.t -> Z.t -> Z.t -> Z.t -> interval

  val interval_rem_quadrant : Z.t -> Z.t -> Z.t -> Z.t -> interval

  val interval_rem_pos_pos :
    Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> interval

  val rem_split_dividend :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t -> Z.t
    WithTop.with_top -> interval

  val rem_split_divisor : interval -> interval -> interval

  val interval_rem : interval -> nb_interval -> interval
 end

val rem_min_fuel : int

val interval_rem : interval -> nb_interval -> interval
