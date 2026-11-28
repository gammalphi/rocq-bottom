open KnownBits
open ZCongruence

val cong_must1 : Z.t -> Z.t -> Z.t

val cong_must0_position_mask : Z.t -> Z.t -> Z.t

val cong_must0 : Z.t -> Z.t -> Z.t

val kb_from_cong : zcongruence -> must0_must1

val cong_of_kb : must0_must1 -> zcongruence
