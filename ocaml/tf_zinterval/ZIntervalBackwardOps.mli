open AbstractionCombination
open Backward
open BackwardInterface
open BitOpBackwardOps
open Quadrivalent
open QuadrivalentOps
open ZInterval
open ZIntervalOps

module Private :
 sig
  val solve_add_left : nb_interval -> nb_interval -> nb_interval -> interval

  val solve_add_right : nb_interval -> nb_interval -> nb_interval -> interval

  val solve_sub_left : nb_interval -> nb_interval -> nb_interval -> interval

  val solve_sub_right : nb_interval -> nb_interval -> nb_interval -> interval

  val impl_backward_interval_add :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val impl_backward_interval_sub :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val quot_remainder_window_sym : interval -> interval

  val quot_remainder_window : interval -> interval -> interval -> interval

  val interval_quot_solve_dividend : interval -> interval -> interval

  val quot_bound_nz : Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top

  val quot_divisor_pos_qlow :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval

  val quot_divisor_pos_qhigh :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval

  val interval_quot_solve_divisor_pos : interval -> interval -> interval

  val quot_divisor_neg_qhigh :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval

  val quot_divisor_neg_qlow :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval

  val interval_quot_solve_divisor_neg : interval -> interval -> interval

  val interval_quot_dividend_from_divisor_half :
    interval -> interval -> interval -> interval

  val impl_backward_interval_quot :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val solve_iand :
    nb_interval -> nb_interval -> nb_interval -> interval * interval

  val solve_ior :
    nb_interval -> nb_interval -> nb_interval -> interval * interval

  val solve_ixor :
    nb_interval -> nb_interval -> nb_interval -> interval * interval

  val impl_backward_interval_iand :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val impl_backward_interval_ior :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val impl_backward_interval_ixor :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result

  val solve_leb_left :
    nb_interval -> nb_interval -> nb_quadrivalent -> interval

  val solve_leb_right :
    nb_interval -> nb_interval -> nb_quadrivalent -> interval

  val solve_eqb_left :
    nb_interval -> nb_interval -> nb_quadrivalent -> interval

  val solve_eqb_right :
    nb_interval -> nb_interval -> nb_quadrivalent -> interval

  val impl_backward_interval_leb :
    nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result

  val solve_ltb_left :
    nb_interval -> nb_interval -> nb_quadrivalent -> interval

  val solve_ltb_right :
    nb_interval -> nb_interval -> nb_quadrivalent -> interval

  val impl_backward_interval_ltb :
    nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result

  val impl_backward_interval_eqb :
    nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result
 end

val impl_backward_interval_add :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result

val impl_backward_interval_sub :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result

val impl_backward_interval_quot :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result

val impl_backward_interval_iand :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result

val impl_backward_interval_ior :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result

val impl_backward_interval_ixor :
  nb_interval -> nb_interval -> nb_interval -> itv_binary_result

val impl_backward_interval_leb :
  nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result

val impl_backward_interval_ltb :
  nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result

val impl_backward_interval_eqb :
  nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result
