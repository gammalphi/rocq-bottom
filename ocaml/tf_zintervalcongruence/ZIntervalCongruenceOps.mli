open AbstractionCombination
open BitwiseOps
open Quadrivalent
open QuadrivalentOps
open RemConstOps
open RemOps
open ZCongruence
open ZCongruenceOps
open ZInterval
open ZIntervalCongruence
open ZIntervalOps

module Private :
 sig
  val add_raw : t -> t -> t

  val sub_raw : t -> t -> t

  val mul_raw : t -> t -> t

  val eqb_raw : t -> t -> quadrivalent

  val leb_raw : t -> t -> quadrivalent

  val ltb_raw : t -> t -> quadrivalent

  val lor_shift : Z.t -> Z.t -> int

  val bound_shiftr : int -> Z.t WithTop.with_top -> Z.t WithTop.with_top

  val bound_scale : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top

  val itv_shiftr : int -> interval -> interval

  val itv_scale : Z.t -> Z.t -> interval -> interval

  val lor_raw : t -> t -> t

  val cong_lnot : zcongruence -> zcongruence

  val zic_lnot : t -> t

  val land_raw : t -> t -> t

  val lxor_raw : t -> t -> t

  val itv_positive_or_zerob : interval -> bool

  val itv_negative_or_zerob : interval -> bool

  val rem_itv_envelope : t -> t -> interval

  val rem_cong : zcongruence -> zcongruence -> zcongruence

  val rem_raw : t -> t -> t

  val interval_quot_tot : interval -> interval -> interval

  val divisor_strictly_negative_half : t -> t

  val divisor_strictly_positive_half : t -> t

  val quot_itv_envelope : t -> t -> interval

  val quot_cong : zcongruence -> zcongruence -> zcongruence

  type dividend_part = { part_base : Z.t; part_modulus : Z.t;
                         part_steps : Z.t option; part_neg : bool }

  val part_base : dividend_part -> Z.t

  val part_modulus : dividend_part -> Z.t

  val part_steps : dividend_part -> Z.t option

  val part_neg : dividend_part -> bool

  val single_part : Z.t -> dividend_part

  val prog_part : Z.t -> Z.t -> bool -> Z.t WithTop.with_top -> dividend_part

  val dividend_parts_across :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top ->
    dividend_part option * dividend_part option

  val dividend_parts_below :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top ->
    dividend_part option * dividend_part option

  val dividend_parts : t -> dividend_part option * dividend_part option

  val magnitude_quot_modulus : Z.t -> Z.t -> Z.t -> Z.t option -> Z.t

  val part_piece : dividend_part -> Z.t -> zcongruence

  val dividend_piece :
    (dividend_part option * dividend_part option) -> Z.t -> zcongruence

  type divisor_walk =
  | WalkAt of Z.t * zcongruence option
  | Walked of zcongruence option

  val walkingb : divisor_walk -> bool

  val join_piece : zcongruence option -> zcongruence -> zcongruence

  val walk_next : Z.t -> Z.t -> Z.t -> zcongruence option -> divisor_walk

  val walk_step :
    (dividend_part option * dividend_part option) -> Z.t -> Z.t ->
    divisor_walk -> divisor_walk

  val walk_budget : int

  val walk_fuel : Z.t -> int

  val divisor_walk_cong :
    (dividend_part option * dividend_part option) -> Z.t -> t -> zcongruence
    option

  val quot_cong_unopt : t -> t -> zcongruence

  val quot_raw : t -> t -> t

  val count_min_witness : t -> Z.t option

  val count_max_witness : t -> Z.t option

  val shiftl_cong : t -> t -> zcongruence

  val shiftr_cong : t -> t -> zcongruence

  val shiftl_raw : t -> t -> t

  val shiftr_raw : t -> t -> t
 end

val add_raw : t -> t -> t

val sub_raw : t -> t -> t

val mul_raw : t -> t -> t

val eqb_raw : t -> t -> quadrivalent

val leb_raw : t -> t -> quadrivalent

val ltb_raw : t -> t -> quadrivalent

val lor_raw : t -> t -> t

val land_raw : t -> t -> t

val lxor_raw : t -> t -> t

val itv_positive_or_zerob : interval -> bool

val itv_negative_or_zerob : interval -> bool

val rem_raw : t -> t -> t

val quot_raw : t -> t -> t

val shiftl_raw : t -> t -> t

val shiftr_raw : t -> t -> t
