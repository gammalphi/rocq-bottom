
type zcongruence = (Z.t * Z.t)

(** val singleton : Z.t -> zcongruence **)

let singleton k =
  (k, Z.zero)

(** val top_cong : zcongruence **)

let top_cong =
  (Z.zero, Z.one)

(** val is_singleton : zcongruence -> Z.t option **)

let is_singleton = function
| (r, m) -> if Z.equal m Z.zero then Some r else None

(** val cong_join : zcongruence -> zcongruence -> zcongruence **)

let cong_join a1 a2 =
  let (r1, m1) = a1 in
  let (r2, m2) = a2 in (r1, (Z.gcd (Z.gcd m1 m2) (Z.sub r1 r2)))

(** val is_included : zcongruence -> zcongruence -> bool **)

let is_included a b =
  let (ra, ma) = a in
  let (rb, mb) = b in
  if Z.equal mb Z.zero
  then (&&) (Z.equal ma Z.zero) (Z.equal ra rb)
  else (&&) (Z.divisible ma mb) (Z.divisible (Z.sub ra rb) mb)

(** val equiv : zcongruence -> zcongruence -> bool **)

let equiv a b =
  let (r1, m1) = a in
  let (r2, m2) = b in
  if Z.equal m1 Z.zero
  then (&&) (Z.equal m2 Z.zero) (Z.equal r1 r2)
  else (&&) (Z.equal m1 m2) (Z.divisible (Z.sub r1 r2) m1)
