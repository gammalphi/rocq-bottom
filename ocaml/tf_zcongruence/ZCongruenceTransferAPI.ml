open AbstractionCombination
open Quadrivalent
open ZCongruence
open ZCongruenceOps

module Forward =
 struct
  (** val const : Z.t -> zcongruence **)

  let const =
    singleton

  (** val add : zcongruence -> zcongruence -> zcongruence **)

  let add =
    cong_add

  (** val opp : zcongruence -> zcongruence **)

  let opp =
    cong_opp

  (** val sub : zcongruence -> zcongruence -> zcongruence **)

  let sub =
    cong_sub

  (** val mul : zcongruence -> zcongruence -> zcongruence **)

  let mul =
    cong_mul

  (** val times : Z.t -> zcongruence -> zcongruence **)

  let times k a =
    mul (const k) a

  (** val div :
      zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

  let div =
    cong_div

  (** val quot :
      zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

  let quot =
    cong_quot

  (** val eqb : zcongruence -> zcongruence -> nb_quadrivalent **)

  let eqb =
    cong_eqb

  (** val leb : zcongruence -> zcongruence -> nb_quadrivalent **)

  let leb =
    cong_le
 end
