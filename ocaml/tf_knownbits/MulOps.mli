open KnownBits
open Quadrivalent

type mul_width = { width : int; span : int; depth : int }

type mul_operand = { unknown : Z.t; known1 : Z.t; unknown_rev : Z.t;
                     known1_rev : Z.t; unknown_hi : Z.t; known1_hi : 
                     Z.t }

type mul_extremes = { min2 : Z.t; min1 : Z.t; max2 : Z.t; max1 : Z.t;
                      min2_rev : Z.t; max2_rev : Z.t }

module Private :
 sig
  val kb_unknown_w : int -> must0_must1 -> Z.t

  val kb_value_w : int -> must0_must1 -> Z.t

  val mul_depth : int -> int

  val reverse_bits : int -> Z.t -> Z.t

  val mul_width_of : int -> mul_width

  val packed_col : mul_width -> Z.t -> Z.t -> int -> int

  val recent_columns : mul_width -> Z.t -> Z.t -> int -> int -> Z.t

  val low_ltb : Z.t -> Z.t -> int -> int -> bool

  val fast_block : mul_width -> Z.t -> Z.t -> Z.t -> int -> int -> Z.t

  val mul_operand_of : int -> must0_must1 -> mul_operand

  val fill : mul_operand -> Z.t -> Z.t -> Z.t

  val fill_rev : mul_operand -> Z.t -> Z.t -> Z.t

  val kb_mul_config :
    mul_operand -> mul_operand -> int -> int -> mul_extremes option

  val kb_mul_bit :
    mul_width -> mul_operand -> mul_operand -> int -> int -> quadrivalent

  val kb_or_mask : must0_must1 -> Z.t -> quadrivalent -> must0_must1

  val kb_mul_wrap : int -> must0_must1 -> must0_must1 -> must0_must1

  val mixed_tail : must0_must1 -> quadrivalent

  val mul_tail : must0_must1 -> must0_must1 -> quadrivalent

  val is_zero : must0_must1 -> bool

  val kb_mul : must0_must1 -> must0_must1 -> must0_must1
 end

val kb_mul : must0_must1 -> must0_must1 -> must0_must1

val kb_mul_wrap : int -> must0_must1 -> must0_must1 -> must0_must1
