open AbstractionCombination
open Quadrivalent
open ZCongruence

(** val cong_add : zcongruence -> zcongruence -> zcongruence **)

let cong_add a2 a1 =
  let (r2, m2) = a2 in let (r1, m1) = a1 in ((Z.add r2 r1), (Z.gcd m2 m1))

(** val cong_opp : zcongruence -> zcongruence **)

let cong_opp = function
| (r, m) -> ((Z.neg r), m)

(** val cong_sub : zcongruence -> zcongruence -> zcongruence **)

let cong_sub a1 a2 =
  cong_add a1 (cong_opp a2)

(** val cong_mul : zcongruence -> zcongruence -> zcongruence **)

let cong_mul a1 a2 =
  let (r1, m1) = a1 in
  let (r2, m2) = a2 in
  ((Z.mul r1 r2), (Z.gcd (Z.gcd (Z.mul r1 m2) (Z.mul r2 m1)) (Z.mul m1 m2)))

(** val cong_shiftl_at : zcongruence -> Z.t -> Z.t -> zcongruence **)

let cong_shiftl_at c2 k m1 =
  let (r2, m2) = c2 in
  (((fun x n -> Z.shift_left x (Z.to_int n)) r2 k),
  ((fun x n -> Z.shift_left x (Z.to_int n))
    (Z.gcd m2
      (Z.mul r2 (Z.pred ((fun x n -> Z.shift_left x (Z.to_int n)) Z.one m1))))
    k))

(** val cong_shiftl_at_coarse : zcongruence -> Z.t -> zcongruence **)

let cong_shiftl_at_coarse c2 k =
  let (r2, m2) = c2 in
  (((fun x n -> Z.shift_left x (Z.to_int n)) r2 k),
  ((fun x n -> Z.shift_left x (Z.to_int n)) (Z.gcd m2 r2) k))

(** val cong_shiftr_at : zcongruence -> Z.t -> zcongruence **)

let cong_shiftr_at c2 k =
  let (r2, m2) = c2 in
  let mk = (fun x n -> Z.shift_right x (Z.to_int n)) m2 k in
  if Z.equal ((fun x n -> Z.shift_left x (Z.to_int n)) mk k) m2
  then (((fun x n -> Z.shift_right x (Z.to_int n)) r2 k), mk)
  else top_cong

(** val modulus_quot : Z.t -> Z.t -> Z.t **)

let modulus_quot m d =
  Z.abs (Z.div m d)

(** val cong_div :
    zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

let cong_div a1 a2 =
  let (r1, m1) = a1 in
  let (r2, m2) = a2 in
  if Z.equal m2 Z.zero
  then if Z.equal r2 Z.zero
       then WithBottom.Bot
       else if Z.divisible m1 r2
            then WithBottom.NotBot ((Z.fdiv r1 r2), (modulus_quot m1 r2))
            else WithBottom.NotBot top_cong
  else if (&&) (Z.equal m1 Z.zero) (Z.equal r1 Z.zero)
       then WithBottom.NotBot (singleton Z.zero)
       else WithBottom.NotBot top_cong

(** val quot_gcd_progression : Z.t -> Z.t -> Z.t -> Z.t **)

let quot_gcd_progression ar d step =
  if Z.lt ar d
  then Z.zero
  else if Z.lt ar (Z.add d step) then Z.fdiv ar d else Z.one

(** val quot_gcd_compute : Z.t -> Z.t -> Z.t -> Z.t **)

let quot_gcd_compute r1 r2 m2 =
  let ar = Z.abs r1 in
  let rm = Z.erem r2 m2 in
  if Z.equal rm Z.zero
  then quot_gcd_progression ar m2 m2
  else Z.gcd (quot_gcd_progression ar rm m2)
         (quot_gcd_progression ar (Z.sub m2 rm) m2)

(** val cong_quot :
    zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

let cong_quot a1 a2 =
  let (r1, m1) = a1 in
  let (r2, m2) = a2 in
  if Z.equal m2 Z.zero
  then if Z.equal r2 Z.zero
       then WithBottom.Bot
       else if (||) (Z.equal m1 Z.zero)
                 ((&&) (Z.divisible m1 r2) (Z.divisible r1 r2))
            then WithBottom.NotBot ((Z.div r1 r2), (modulus_quot m1 r2))
            else WithBottom.NotBot top_cong
  else if Z.equal m1 Z.zero
       then WithBottom.NotBot (Z.zero, (quot_gcd_compute r1 r2 m2))
       else WithBottom.NotBot top_cong

(** val cong_le : zcongruence -> zcongruence -> quadrivalent **)

let cong_le a1 a2 =
  let (r1, m1) = a1 in
  let (r2, m2) = a2 in
  if (&&) (Z.equal m1 Z.zero) (Z.equal m2 Z.zero)
  then if Z.leq r1 r2 then QTrue else QFalse
  else QTop

(** val may_be_true_eqb : Z.t -> Z.t -> Z.t -> Z.t -> bool **)

let may_be_true_eqb r1 m1 r2 m2 =
  let g = Z.gcd m1 m2 in
  if Z.equal g Z.zero then Z.equal r1 r2 else Z.divisible (Z.sub r2 r1) g

(** val may_be_false_eqb : Z.t -> Z.t -> Z.t -> Z.t -> bool **)

let may_be_false_eqb r1 m1 r2 m2 =
  not ((&&) ((&&) (Z.equal m1 Z.zero) (Z.equal m2 Z.zero)) (Z.equal r1 r2))

(** val cong_eqb : zcongruence -> zcongruence -> quadrivalent **)

let cong_eqb a1 a2 =
  let (r1, m1) = a1 in
  let (r2, m2) = a2 in
  to_quadrivalent (may_be_true_eqb r1 m1 r2 m2) (may_be_false_eqb r1 m1 r2 m2)
