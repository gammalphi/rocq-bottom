open KnownBits
open Quadrivalent

module Private :
 sig
  val kb_unknown_w : int -> must0_must1 -> Z.t

  val kb_value_w : int -> must0_must1 -> Z.t

  val mul_depth : int -> int

  val reverse_bits : int -> Z.t -> Z.t

  type mul_width = { width : int; ones : Z.t; depth : int }

  val ones : mul_width -> Z.t

  val depth : mul_width -> int

  val mul_width_of : int -> mul_width

  val packed_col : mul_width -> Z.t -> Z.t -> int -> int

  val recent_columns : mul_width -> Z.t -> Z.t -> int -> int -> Z.t

  val fast_block : mul_width -> Z.t -> Z.t -> Z.t -> int -> int -> Z.t

  type mul_operand = { unknown : Z.t; known1 : Z.t; unknown_rev : Z.t;
                       known1_rev : Z.t; unknown_hi : Z.t; known1_hi : 
                       Z.t }

  val unknown : mul_operand -> Z.t

  val known1 : mul_operand -> Z.t

  val unknown_rev : mul_operand -> Z.t

  val known1_rev : mul_operand -> Z.t

  val unknown_hi : mul_operand -> Z.t

  val known1_hi : mul_operand -> Z.t

  val mul_operand_of : int -> must0_must1 -> mul_operand

  type mul_extremes = { min2 : Z.t; min1 : Z.t; max2 : Z.t; max1 : Z.t;
                        min2_rev : Z.t; max2_rev : Z.t }

  val min2 : mul_extremes -> Z.t

  val min1 : mul_extremes -> Z.t

  val max2 : mul_extremes -> Z.t

  val max1 : mul_extremes -> Z.t

  val min2_rev : mul_extremes -> Z.t

  val max2_rev : mul_extremes -> Z.t

  val fill : mul_operand -> Z.t -> Z.t -> Z.t

  val fill_rev : mul_operand -> Z.t -> Z.t -> Z.t

  val kb_mul_config :
    mul_operand -> mul_operand -> int -> int -> mul_extremes option

  val kb_mul_bit :
    mul_width -> mul_operand -> mul_operand -> int -> int -> quadrivalent

  val kb_or_mask : must0_must1 -> Z.t -> quadrivalent -> must0_must1

  val kb_mul_w : int -> must0_must1 -> must0_must1 -> must0_must1

  val tail : must0_must1 -> quadrivalent

  val mask_start : Z.t -> int

  val tail_start : must0_must1 -> int

  val mixed_tail : must0_must1 -> quadrivalent

  val mul_tail : must0_must1 -> must0_must1 -> quadrivalent

  val is_zero : must0_must1 -> bool

  val kb_mul : must0_must1 -> must0_must1 -> must0_must1
 end

val kb_mul : must0_must1 -> must0_must1 -> must0_must1
