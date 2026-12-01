open KnownBits

val kb_lor : must0_must1 -> must0_must1 -> must0_must1

val kb_land : must0_must1 -> must0_must1 -> must0_must1

val kb_lxor : must0_must1 -> must0_must1 -> must0_must1

val kb_backward_land_left :
  must0_must1 -> must0_must1 -> must0_must1 -> must0_must1

val kb_backward_lor_left :
  must0_must1 -> must0_must1 -> must0_must1 -> must0_must1

val kb_backward_lxor_left :
  must0_must1 -> must0_must1 -> must0_must1 -> must0_must1
