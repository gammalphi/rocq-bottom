open AbstractionCombination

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

(** val gammab : zcongruence -> Z.t -> bool **)

let gammab a z =
  let (r, m) = a in
  if Z.equal m Z.zero then Z.equal z r else Z.divisible (Z.sub z r) m

(** val cong_meet :
    zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

let cong_meet a2 a1 =
  let (r2, m2) = a2 in
  let (r1, m1) = a1 in
  if Z.equal m2 Z.zero
  then if Z.equal m1 Z.zero
       then if Z.equal r2 r1 then WithBottom.NotBot a2 else WithBottom.Bot
       else if gammab a1 r2 then WithBottom.NotBot a2 else WithBottom.Bot
  else if Z.equal m1 Z.zero
       then if gammab a2 r1 then WithBottom.NotBot a1 else WithBottom.Bot
       else let g = Z.gcd m2 m1 in
            let dr = Z.sub r1 r2 in
            if Z.divisible dr g
            then if Z.equal g m1
                 then WithBottom.NotBot a2
                 else if Z.equal g m2
                      then WithBottom.NotBot a1
                      else let n = Z.fdiv m1 g in
                           let d = Z.fdiv dr g in
                           WithBottom.NotBot
                           (((fun m2 m1 r2 d mm -> let (_, u, _) = Z.gcdext m2 m1 in Z.erem (Z.add r2 (Z.mul (Z.mul m2 u) d)) mm)
                              m2 m1 r2 d (Z.mul m2 n)),
                           (Z.mul m2 n))
            else WithBottom.Bot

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
