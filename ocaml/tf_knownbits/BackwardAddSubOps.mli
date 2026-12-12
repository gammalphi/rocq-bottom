open KnownBits
open MulOps

type bw_transitions = { t00 : Z.t; t01 : Z.t; t10 : Z.t; t11 : Z.t }

val bw_transitions_of :
  must0_must1 -> must0_must1 -> must0_must1 -> bw_transitions

val carry_word : Z.t -> Z.t -> Z.t

val bw_empty0 : bw_transitions -> Z.t

val bw_empty1 : bw_transitions -> Z.t

val bw_g0 : bw_transitions -> Z.t

val bw_g1 : bw_transitions -> Z.t

val bw_h0 : bw_transitions -> Z.t

val bw_h1 : bw_transitions -> Z.t

val bw_lo : bw_transitions -> Z.t

val bw_hi : bw_transitions -> Z.t

val bw_viol_w : bw_transitions -> Z.t -> Z.t -> Z.t

type bw_coreach = { nc0 : Z.t; nc1 : Z.t }

val bw_bound : bw_transitions -> int

val bw_ct0 : bw_transitions -> bool

val bw_ct1 : bw_transitions -> bool

val bw_costep :
  bw_transitions -> int -> (((Z.t * Z.t) * bool) * bool) ->
  ((Z.t * Z.t) * bool) * bool

val bw_tail : bool -> int -> Z.t

val bw_coreach_of : bw_transitions -> bw_coreach

val addend_can0 : Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

val addend_can1 : Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

val sum_can0 : Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

val sum_can1 : Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

val kb_backward_add3 :
  must0_must1 -> must0_must1 -> must0_must1 ->
  (must0_must1 * must0_must1) * must0_must1

val kb_backward_add_left :
  must0_must1 -> must0_must1 -> must0_must1 -> must0_must1

val kb_backward_add_right :
  must0_must1 -> must0_must1 -> must0_must1 -> must0_must1

val kb_add_narrow : must0_must1 -> must0_must1 -> must0_must1 -> must0_must1

val kb_backward_sub_left :
  must0_must1 -> must0_must1 -> must0_must1 -> must0_must1

val kb_backward_sub_right :
  must0_must1 -> must0_must1 -> must0_must1 -> must0_must1

val kb_sub_narrow : must0_must1 -> must0_must1 -> must0_must1 -> must0_must1
