open AbstractionCombination
open Backward
open BackwardMulOps
open BackwardRemOps
open BackwardShiftOps
open BitopSplitOps
open KnownBits
open KnownBitsOps
open Quadrivalent
open QuadrivalentOps
open ZCongruence
open ZCongruenceKnownBits
open ZCongruenceOps
open ZInterval
open ZIntervalBackwardOps
open ZIntervalCongruence
open ZIntervalCongruenceAPI
open ZIntervalCongruenceBackwardInterface
open ZIntervalCongruenceOps

module Private :
 sig
  val solve_zic_add_left : non_empty -> non_empty -> non_empty -> t

  val solve_zic_add_right : non_empty -> non_empty -> non_empty -> t

  val solve_zic_sub_left : non_empty -> non_empty -> non_empty -> t

  val solve_zic_sub_right : non_empty -> non_empty -> non_empty -> t

  val solve_zic_times : Z.t -> t -> t

  val impl_backward_zic_times :
    Z.t -> non_empty -> non_empty -> zic_unary_result

  val impl_backward_zic_mul :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val rem_window : Z.t -> t

  val rem_sign_below : Z.t WithTop.with_top -> interval

  val rem_sign_itv : interval -> interval

  val solve_zic_rem_left : Z.t -> interval -> non_empty -> t

  val impl_backward_zic_rem :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val kb_classes :
    (must0_must1 -> must0_must1 -> must0_must1 -> must0_must1) -> non_empty
    -> non_empty -> non_empty -> (zcongruence * zcongruence)
    WithBottom.with_bottom

  val low_mask_window : Z.t -> t

  val is_low_maskb : Z.t -> bool

  val land_low_mask_class :
    Z.t -> non_empty -> zcongruence -> zcongruence WithBottom.with_bottom

  val land_class :
    non_empty -> non_empty -> zcongruence -> zcongruence
    WithBottom.with_bottom

  val land_classes :
    non_empty -> non_empty -> non_empty -> (zcongruence * zcongruence)
    WithBottom.with_bottom

  val land_forward : non_empty -> non_empty -> t

  val land_round : non_empty -> non_empty -> non_empty -> zic_binary_result

  val land_rounds : int

  val impl_backward_zic_land :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val lor_forward : non_empty -> non_empty -> t

  val impl_backward_zic_lor :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val lxor_forward : non_empty -> non_empty -> t

  val impl_backward_zic_lxor :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val shift_count_fuel : int

  val scan_fits : Z.t -> Z.t -> Z.t -> bool

  val shiftl_nonneg_class :
    zcongruence -> zcongruence -> (Z.t * Z.t) -> Z.t -> zcongruence
    WithBottom.with_bottom

  val shiftr_nonneg_class :
    zcongruence -> zcongruence -> (Z.t * Z.t) -> Z.t -> zcongruence
    WithBottom.with_bottom

  val top_count_below : Z.t -> Z.t -> Z.t -> Z.t

  val count_split :
    Z.t -> Z.t -> Z.t -> (Z.t * Z.t) option * (Z.t * Z.t) option

  val shiftl_class :
    zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> zcongruence
    WithBottom.with_bottom

  val shiftr_class :
    zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> zcongruence
    WithBottom.with_bottom

  val shiftl_class_step :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val shiftl_counts : non_empty -> non_empty -> non_empty -> zic_binary_result

  val impl_backward_zic_shiftl :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val shiftr_class_step :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val impl_backward_zic_shiftr :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val quot_class_by :
    interval -> zcongruence -> zcongruence -> Z.t -> zcongruence
    WithBottom.with_bottom

  val quot_class_step :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val impl_backward_zic_quot :
    non_empty -> non_empty -> non_empty -> zic_binary_result

  val solve_zic_leb_left : non_empty -> non_empty -> nb_quadrivalent -> t

  val solve_zic_leb_right : non_empty -> non_empty -> nb_quadrivalent -> t

  val solve_zic_ltb_left : non_empty -> non_empty -> nb_quadrivalent -> t

  val solve_zic_ltb_right : non_empty -> non_empty -> nb_quadrivalent -> t

  val cong_double : zcongruence -> Z.t -> zcongruence

  val three_pointb : Z.t -> Z.t -> Z.t -> Z.t -> bool

  val eqb_refine_qfalse : t -> Z.t -> zic_refinement

  val eqb_refine_left : t -> t -> quadrivalent -> zic_refinement
 end

val solve_zic_add_left : non_empty -> non_empty -> non_empty -> t

val solve_zic_add_right : non_empty -> non_empty -> non_empty -> t

val solve_zic_sub_left : non_empty -> non_empty -> non_empty -> t

val solve_zic_sub_right : non_empty -> non_empty -> non_empty -> t

val impl_backward_zic_times :
  Z.t -> non_empty -> non_empty -> zic_unary_result

val impl_backward_zic_mul :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_rem :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_land :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_lor :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_lxor :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_shiftl :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_shiftr :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val impl_backward_zic_quot :
  non_empty -> non_empty -> non_empty -> zic_binary_result

val solve_zic_leb_left : non_empty -> non_empty -> nb_quadrivalent -> t

val solve_zic_leb_right : non_empty -> non_empty -> nb_quadrivalent -> t

val solve_zic_ltb_left : non_empty -> non_empty -> nb_quadrivalent -> t

val solve_zic_ltb_right : non_empty -> non_empty -> nb_quadrivalent -> t

val eqb_refine_left : t -> t -> quadrivalent -> zic_refinement
