open Backward
open BitopSplitOps
open Quadrivalent
open ZIntervalCongruence
open ZIntervalCongruenceAPI
open ZIntervalCongruenceBackwardInterface
open ZIntervalCongruenceBackwardOps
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

(** val backward_eqb_left :
    non_empty -> non_empty -> nb_quadrivalent -> zic_unary_result **)

let backward_eqb_left a2 a1 q0 =
  zic_answer a2 (eqb_refine_left a2 a1 q0)

(** val backward_eqb :
    non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result **)

let backward_eqb a2 a1 q0 =
  pair (backward_eqb_left a2 a1 q0) (backward_eqb_left a1 a2 q0)

module Backward =
 struct
  (** val add : non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let add =
    impl_backward_zic_solve solve_zic_add_left solve_zic_add_right

  (** val sub : non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let sub =
    impl_backward_zic_solve solve_zic_sub_left solve_zic_sub_right

  (** val times : Z.t -> non_empty -> non_empty -> zic_unary_result **)

  let times =
    impl_backward_zic_times

  (** val mul : non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let mul =
    impl_backward_zic_mul

  (** val rem : non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let rem =
    impl_backward_zic_rem

  (** val coq_land :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let coq_land =
    impl_backward_zic_land

  (** val coq_lor :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let coq_lor =
    impl_backward_zic_lor

  (** val coq_lxor :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let coq_lxor =
    impl_backward_zic_lxor

  (** val shiftl :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let shiftl =
    impl_backward_zic_shiftl

  (** val shiftr :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let shiftr =
    impl_backward_zic_shiftr

  (** val quot : non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let quot =
    impl_backward_zic_quot

  (** val leb :
      non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result **)

  let leb =
    impl_backward_zic_solve solve_zic_leb_left solve_zic_leb_right

  (** val ltb :
      non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result **)

  let ltb =
    impl_backward_zic_solve solve_zic_ltb_left solve_zic_ltb_right

  (** val eqb :
      non_empty -> non_empty -> nb_quadrivalent -> zic_binary_result **)

  let eqb =
    backward_eqb
 end
