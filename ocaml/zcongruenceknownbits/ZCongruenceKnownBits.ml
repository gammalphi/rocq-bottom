open KnownBits
open ZCongruence

(** val cong_must1 : Z.t -> Z.t -> Z.t **)

let cong_must1 r m =
  Z.logand r (Z.pred (Z.logand m (Z.neg m)))

(** val cong_must0_position_mask : Z.t -> Z.t -> Z.t **)

let cong_must0_position_mask r m =
  cong_must1 (Z.lognot r) m

(** val cong_must0 : Z.t -> Z.t -> Z.t **)

let cong_must0 r m =
  Z.lognot (cong_must0_position_mask r m)

(** val kb_from_cong : zcongruence -> must0_must1 **)

let kb_from_cong = function
| (r, m) -> { must0 = (cong_must0 r m); must1 = (cong_must1 r m) }

(** val cong_of_kb : must0_must1 -> zcongruence **)

let cong_of_kb kb =
  let m = let m = unknown_bits kb in Z.logand m (Z.neg m) in
  ((Z.logand kb.must1 (Z.pred m)), m)
