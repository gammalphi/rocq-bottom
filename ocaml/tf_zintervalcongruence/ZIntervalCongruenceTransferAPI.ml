open BitopSplitOps
open Quadrivalent
open ZIntervalCongruence
open ZIntervalCongruenceAPI
open ZIntervalCongruenceOps

(** val reduce_pe : t -> possibly_empty **)

let reduce_pe =
  reduce

(** val bottom_pe : possibly_empty **)

let bottom_pe =
  bottom

module Forward =
 struct
  (** val const : Z.t -> non_empty **)

  let const =
    ZIntervalCongruence.singleton

  (** val add : non_empty -> non_empty -> non_empty **)

  let add =
    add_raw

  (** val sub : non_empty -> non_empty -> non_empty **)

  let sub =
    sub_raw

  (** val mul : non_empty -> non_empty -> non_empty **)

  let mul =
    mul_raw

  (** val times : Z.t -> non_empty -> non_empty **)

  let times k a =
    mul (const k) a

  (** val coq_lor : non_empty -> non_empty -> non_empty **)

  let coq_lor a b =
    reduce_ne (zic_lor_split_raw a b)

  (** val coq_land : non_empty -> non_empty -> non_empty **)

  let coq_land a b =
    reduce_ne (zic_land_split_raw a b)

  (** val coq_lxor : non_empty -> non_empty -> non_empty **)

  let coq_lxor a b =
    reduce_ne (zic_lxor_split_raw a b)

  (** val shiftl : non_empty -> non_empty -> non_empty **)

  let shiftl a b =
    reduce_ne (shiftl_raw a b)

  (** val shiftr : non_empty -> non_empty -> non_empty **)

  let shiftr a b =
    reduce_ne (shiftr_raw a b)

  (** val quot : non_empty -> non_empty -> possibly_empty **)

  let quot a b =
    reduce_pe (quot_raw a b)

  (** val rem : non_empty -> non_empty -> possibly_empty **)

  let rem a b =
    if divisor_trivialb_nb b then bottom_pe else reduce_pe (rem_raw a b)

  (** val eqb : non_empty -> non_empty -> nb_quadrivalent **)

  let eqb =
    eqb_raw

  (** val leb : non_empty -> non_empty -> nb_quadrivalent **)

  let leb =
    leb_raw

  (** val ltb : non_empty -> non_empty -> nb_quadrivalent **)

  let ltb =
    ltb_raw
 end
