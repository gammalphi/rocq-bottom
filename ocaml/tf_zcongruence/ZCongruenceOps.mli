open AbstractionCombination
open Quadrivalent
open ZCongruence

module Private :
 sig
  val cong_add : zcongruence -> zcongruence -> zcongruence

  val cong_opp : zcongruence -> zcongruence

  val cong_sub : zcongruence -> zcongruence -> zcongruence

  val cong_mul : zcongruence -> zcongruence -> zcongruence

  val cong_shiftl_at : zcongruence -> Z.t -> Z.t -> zcongruence

  val cong_shiftl_at_coarse : zcongruence -> Z.t -> zcongruence

  val cong_shiftl_gcd : zcongruence -> zcongruence

  val cong_shiftr_at : zcongruence -> Z.t -> zcongruence

  val modulus_quot : Z.t -> Z.t -> Z.t

  val cong_div :
    zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom

  val cong_times_preimage :
    zcongruence -> Z.t -> zcongruence WithBottom.with_bottom

  val cong_div_preimage_in :
    zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom

  val cong_quot_preimage_nonpos :
    zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom

  val cong_times_piece :
    zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom

  val notbotb : 'a1 WithBottom.with_bottom -> bool

  type scan_phase =
  | Unsettled of Z.t
  | Searching of Z.t
  | Found

  val scan_step :
    zcongruence -> zcongruence -> Z.t -> Z.t -> zcongruence
    WithBottom.with_bottom -> scan_phase -> scan_phase option

  val cong_times_progression_scan :
    int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
    scan_phase -> zcongruence WithBottom.with_bottom -> zcongruence
    WithBottom.with_bottom

  val cong_times_progression_preimage :
    int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
    zcongruence WithBottom.with_bottom

  val cong_div_progression_preimage :
    int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
    zcongruence WithBottom.with_bottom

  val quot_gcd_progression : Z.t -> Z.t -> Z.t -> Z.t

  val quot_gcd_compute : Z.t -> Z.t -> Z.t -> Z.t

  val cong_quot :
    zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom

  val cong_le : zcongruence -> zcongruence -> quadrivalent

  val may_be_true_eqb : Z.t -> Z.t -> Z.t -> Z.t -> bool

  val may_be_false_eqb : Z.t -> Z.t -> Z.t -> Z.t -> bool

  val cong_eqb : zcongruence -> zcongruence -> quadrivalent
 end

val cong_add : zcongruence -> zcongruence -> zcongruence

val cong_opp : zcongruence -> zcongruence

val cong_sub : zcongruence -> zcongruence -> zcongruence

val cong_mul : zcongruence -> zcongruence -> zcongruence

val cong_shiftl_at : zcongruence -> Z.t -> Z.t -> zcongruence

val cong_shiftl_at_coarse : zcongruence -> Z.t -> zcongruence

val cong_shiftr_at : zcongruence -> Z.t -> zcongruence

val cong_div :
  zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom

val cong_times_preimage :
  zcongruence -> Z.t -> zcongruence WithBottom.with_bottom

val cong_div_preimage_in :
  zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom

val cong_quot_preimage_nonpos :
  zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom

val cong_times_progression_preimage :
  int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
  zcongruence WithBottom.with_bottom

val cong_div_progression_preimage :
  int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
  zcongruence WithBottom.with_bottom

val cong_quot :
  zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom

val cong_le : zcongruence -> zcongruence -> quadrivalent

val cong_eqb : zcongruence -> zcongruence -> quadrivalent
