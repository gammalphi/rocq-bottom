open Quadrivalent

type must0_must1 = { must0 : Z.t; must1 : Z.t }

val kb_top : must0_must1

val kb_bottom : must0_must1

val kb_non_bottomb : must0_must1 -> bool

val singleton : Z.t -> must0_must1

val join : must0_must1 -> must0_must1 -> must0_must1

val kb_meet : must0_must1 -> must0_must1 -> must0_must1

val unknown_bits : must0_must1 -> Z.t

val tail_start : must0_must1 -> int

val tail : must0_must1 -> quadrivalent
