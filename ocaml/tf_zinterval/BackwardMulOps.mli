open AbstractionCombination
open BackwardInterface
open ZInterval
open ZIntervalOps

module Private :
 sig
  val mul_solve_is_top : interval -> interval -> bool

  val fdiv_bound : Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top

  val cdiv_bound : Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top

  val mul_block : interval -> Z.t -> interval

  val mul_clamp_mag : interval -> Z.t option

  val mul_pos_hi : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t

  val mul_neg_lo : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t

  val mul_hull2 : interval -> Z.t -> Z.t -> interval

  val mul_div_hull_pos : interval -> interval -> interval

  val mul_div_hull_neg : interval -> interval -> interval

  val mul_fdiv_end_q : Z.t -> Z.t -> Z.t -> Z.t

  val mul_fdiv_start_q : Z.t -> Z.t -> Z.t

  val mul_blk_end_blk : interval -> interval -> Z.t -> Z.t

  val mul_blk_start_blk : interval -> interval -> Z.t

  val mul_snap_threshold : interval -> Z.t

  val mul_snap_next_blk : interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t

  val mul_snap_prev_blk : interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t

  val mul_snap_out : int -> interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t

  val mul_snap_in : int -> interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t

  val mul_snap_fuel : int

  val mul_hull2_or_bot : interval -> Z.t -> Z.t -> interval

  val mul_hull2_or_bot_neg : interval -> Z.t -> Z.t -> interval

  val mul_scan_hull_pos : int -> interval -> interval -> interval -> interval

  val mul_scan_hull_neg : int -> interval -> interval -> interval -> interval

  val mul_refine_quadrant :
    interval -> (interval -> interval -> interval -> interval) -> (interval
    -> interval -> interval -> interval) -> interval -> interval -> interval
    -> interval

  val mul_quadrant_join : int -> interval -> interval -> interval -> interval

  val backward_interval_mul_right :
    nb_interval -> nb_interval -> nb_interval -> interval

  val backward_interval_mul_left :
    nb_interval -> nb_interval -> nb_interval -> interval

  val impl_backward_interval_mul :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result
 end

val mul_block : interval -> Z.t -> interval

val impl_backward_interval_mul :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result
