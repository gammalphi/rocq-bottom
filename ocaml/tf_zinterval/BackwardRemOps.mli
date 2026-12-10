open AbstractionCombination
open BackwardInterface
open RemOps
open ZInterval
open ZIntervalOps

module Private :
 sig
  val rem_img_pieces :
    Z.t -> Z.t WithTop.with_top -> Z.t -> (Z.t * Z.t) * (Z.t * Z.t) option

  val rem_piece_meetsb : Z.t -> Z.t WithTop.with_top -> (Z.t * Z.t) -> bool

  val rem_img_meetsb :
    Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top -> bool

  val rem_window_hi : Z.t -> Z.t WithTop.with_top -> Z.t

  val rem_block_first :
    Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t
    option

  val rem_block_last :
    Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t
    option

  val rem_div_scan_lo :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> Z.t
    -> Z.t -> Z.t

  val rem_div_scan_hi :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> Z.t
    -> Z.t -> Z.t

  val rem_acc_min : Z.t option -> Z.t option -> Z.t option

  val rem_acc_max : Z.t option -> Z.t option -> Z.t option

  val rem_dvd_scan_lo :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> Z.t
    -> Z.t -> Z.t -> Z.t option -> Z.t option

  val rem_dvd_scan_hi :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> Z.t
    -> Z.t -> Z.t -> Z.t option -> Z.t option

  val rem_backward_fuel : int

  val rem_bwd_hi_ltb : Z.t WithTop.with_top -> Z.t -> bool

  val rem_bwd_bot : interval * interval

  val rem_bwd_meets :
    Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> bool

  val rem_bwd_d1lo :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> Z.t
    -> Z.t WithTop.with_top -> Z.t

  val rem_bwd_d1hi_at :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t -> Z.t
    WithTop.with_top -> Z.t -> Z.t WithTop.with_top

  val rem_bwd_div_at : Z.t -> Z.t WithTop.with_top -> interval

  val rem_bwd_dvd_at :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> Z.t
    -> Z.t WithTop.with_top -> interval

  val rem_bwd_leaf :
    int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> Z.t
    -> Z.t WithTop.with_top -> interval * interval

  val rem_bwd_leaf_itv :
    int -> interval -> interval -> interval -> interval * interval

  val rem_bwd_dividend_split :
    int -> interval -> interval -> interval -> interval * interval

  val rem_bwd_divisor_split :
    int -> interval -> interval -> interval -> interval * interval

  val rem_bwd_pair_at :
    int -> nb_interval -> nb_interval -> nb_interval -> interval * interval

  val rem_bwd_pair :
    nb_interval -> nb_interval -> nb_interval -> interval * interval

  val backward_interval_rem_dividend :
    nb_interval -> nb_interval -> nb_interval -> interval

  val backward_interval_rem_divisor :
    nb_interval -> nb_interval -> nb_interval -> interval

  val impl_backward_interval_rem :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result
 end

val rem_bwd_pair :
  nb_interval -> nb_interval -> nb_interval -> interval * interval

val impl_backward_interval_rem :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result
