open AbstractionCombination
open Backward
open BackwardInterface
open BitOpBackwardOps
open Quadrivalent
open QuadrivalentOps
open ZInterval
open ZIntervalOps

module Private =
 struct
  (** val solve_add_left :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let solve_add_left _ i1 i0 =
    interval_sub i0 i1

  (** val solve_add_right :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let solve_add_right i2 _ i0 =
    interval_sub i0 i2

  (** val solve_sub_left :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let solve_sub_left _ i1 i0 =
    interval_add i0 i1

  (** val solve_sub_right :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let solve_sub_right i2 _ i0 =
    interval_sub i2 i0

  (** val impl_backward_interval_add :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_add i2 i1 i0 =
    pair (refine_operand i2 (interval_sub i0 i1))
      (refine_operand i1 (interval_sub i0 i2))

  (** val impl_backward_interval_sub :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_sub i2 i1 i0 =
    pair (refine_operand i2 (interval_add i0 i1))
      (refine_operand i1 (interval_sub i2 i0))

  (** val quot_remainder_window_sym : interval -> interval **)

  let quot_remainder_window_sym = function
  | (w, w0) ->
    (match w with
     | WithTop.Top -> itv_top
     | WithTop.NotTop l ->
       (match w0 with
        | WithTop.Top -> itv_top
        | WithTop.NotTop h ->
          let m = Z.sub (Z.max (Z.abs l) (Z.abs h)) Z.one in
          ((WithTop.NotTop (Z.neg m)), (WithTop.NotTop m))))

  (** val quot_remainder_window :
      interval -> interval -> interval -> interval **)

  let quot_remainder_window p i1 i0 =
    let s = quot_remainder_window_sym i1 in
    if itv_gammab i0 Z.zero
    then s
    else (match classify p with
          | Pos -> ((WithTop.NotTop Z.zero), (snd s))
          | Neg -> ((fst s), (WithTop.NotTop Z.zero))
          | Across -> s)

  (** val interval_quot_solve_dividend : interval -> interval -> interval **)

  let interval_quot_solve_dividend i1 i0 =
    let p = interval_mul i0 i1 in
    interval_add p (quot_remainder_window p i1 i0)

  (** val quot_bound_nz :
      Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top **)

  let quot_bound_nz a z =
    quot_bound a (WithTop.NotTop z)

  (** val quot_divisor_pos_qlow :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval **)

  let quot_divisor_pos_qlow h2 = function
  | WithTop.Top -> itv_top
  | WithTop.NotTop z ->
    if Z.lt Z.zero z
    then (WithTop.Top, (quot_bound_nz h2 z))
    else ((match quot_bound_nz h2 (Z.sub z Z.one) with
           | WithTop.Top -> WithTop.Top
           | WithTop.NotTop z0 -> WithTop.NotTop (Z.add z0 Z.one)),
           WithTop.Top)

  (** val quot_divisor_pos_qhigh :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval **)

  let quot_divisor_pos_qhigh l2 = function
  | WithTop.Top -> itv_top
  | WithTop.NotTop z ->
    if Z.lt z Z.zero
    then (WithTop.Top, (quot_bound_nz l2 z))
    else ((match quot_bound_nz l2 (Z.add z Z.one) with
           | WithTop.Top -> WithTop.Top
           | WithTop.NotTop z0 -> WithTop.NotTop (Z.add z0 Z.one)),
           WithTop.Top)

  (** val interval_quot_solve_divisor_pos :
      interval -> interval -> interval **)

  let interval_quot_solve_divisor_pos i2 i0 =
    itv_strictly_positive_part
      (meet (quot_divisor_pos_qlow (snd i2) (fst i0))
        (quot_divisor_pos_qhigh (fst i2) (snd i0)))

  (** val quot_divisor_neg_qhigh :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval **)

  let quot_divisor_neg_qhigh h2 = function
  | WithTop.Top -> itv_top
  | WithTop.NotTop z ->
    if Z.lt z Z.zero
    then ((quot_bound_nz h2 z), WithTop.Top)
    else (WithTop.Top,
           (match quot_bound_nz h2 (Z.add z Z.one) with
            | WithTop.Top -> WithTop.Top
            | WithTop.NotTop z0 -> WithTop.NotTop (Z.sub z0 Z.one)))

  (** val quot_divisor_neg_qlow :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval **)

  let quot_divisor_neg_qlow l2 = function
  | WithTop.Top -> itv_top
  | WithTop.NotTop z ->
    if Z.lt Z.zero z
    then ((quot_bound_nz l2 z), WithTop.Top)
    else (WithTop.Top,
           (match quot_bound_nz l2 (Z.sub z Z.one) with
            | WithTop.Top -> WithTop.Top
            | WithTop.NotTop z0 -> WithTop.NotTop (Z.sub z0 Z.one)))

  (** val interval_quot_solve_divisor_neg :
      interval -> interval -> interval **)

  let interval_quot_solve_divisor_neg i2 i0 =
    itv_strictly_negative_part
      (meet (quot_divisor_neg_qhigh (snd i2) (snd i0))
        (quot_divisor_neg_qlow (fst i2) (fst i0)))

  (** val interval_quot_dividend_from_divisor_half :
      interval -> interval -> interval -> interval **)

  let interval_quot_dividend_from_divisor_half i2 f i0 =
    meet i2
      (if non_bottomb f then interval_quot_solve_dividend f i0 else bottom)

  (** val impl_backward_interval_quot :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_quot i2 i1 i0 =
    match classify i1 with
    | Pos ->
      let fp = meet i1 (interval_quot_solve_divisor_pos i2 i0) in
      hoist_itv i2 i1 (interval_quot_dividend_from_divisor_half i2 fp i0) fp
    | Neg ->
      let fn = meet i1 (interval_quot_solve_divisor_neg i2 i0) in
      hoist_itv i2 i1 (interval_quot_dividend_from_divisor_half i2 fn i0) fn
    | Across ->
      let fn = meet i1 (interval_quot_solve_divisor_neg i2 i0) in
      let fp = meet i1 (interval_quot_solve_divisor_pos i2 i0) in
      hoist_itv i2 i1
        (join_possibly_bottom
          (interval_quot_dividend_from_divisor_half i2 fn i0)
          (interval_quot_dividend_from_divisor_half i2 fp i0))
        (join_possibly_bottom fn fp)

  (** val solve_iand :
      nb_interval -> nb_interval -> nb_interval -> interval * interval **)

  let solve_iand i2 i1 i0 =
    itv_bitop_backward_pair (&&) i2 i1 i0

  (** val solve_ior :
      nb_interval -> nb_interval -> nb_interval -> interval * interval **)

  let solve_ior i2 i1 i0 =
    itv_bitop_backward_pair (||) i2 i1 i0

  (** val solve_ixor :
      nb_interval -> nb_interval -> nb_interval -> interval * interval **)

  let solve_ixor i2 i1 i0 =
    itv_bitop_backward_pair (<>) i2 i1 i0

  (** val impl_backward_interval_iand :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_iand i2 i1 i0 =
    let (s2, s1) = itv_bitop_backward_pair (&&) i2 i1 i0 in
    pair (refine_operand i2 s2) (refine_operand i1 s1)

  (** val impl_backward_interval_ior :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_ior i2 i1 i0 =
    let (s2, s1) = itv_bitop_backward_pair (||) i2 i1 i0 in
    pair (refine_operand i2 s2) (refine_operand i1 s1)

  (** val impl_backward_interval_ixor :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_ixor i2 i1 i0 =
    let (s2, s1) = itv_bitop_backward_pair (<>) i2 i1 i0 in
    pair (refine_operand i2 s2) (refine_operand i1 s1)

  (** val solve_leb_left :
      nb_interval -> nb_interval -> nb_quadrivalent -> interval **)

  let solve_leb_left _ i1 = function
  | QBottom -> bottom
  | QTrue -> (WithTop.Top, (snd i1))
  | QFalse ->
    ((match fst i1 with
      | WithTop.Top -> WithTop.Top
      | WithTop.NotTop z -> WithTop.NotTop (Z.add z Z.one)), WithTop.Top)
  | QTop -> itv_top

  (** val solve_leb_right :
      nb_interval -> nb_interval -> nb_quadrivalent -> interval **)

  let solve_leb_right i2 _ = function
  | QBottom -> bottom
  | QTrue -> ((fst i2), WithTop.Top)
  | QFalse ->
    (WithTop.Top,
      (match snd i2 with
       | WithTop.Top -> WithTop.Top
       | WithTop.NotTop z -> WithTop.NotTop (Z.sub z Z.one)))
  | QTop -> itv_top

  (** val solve_eqb_left :
      nb_interval -> nb_interval -> nb_quadrivalent -> interval **)

  let solve_eqb_left i2 i1 = function
  | QBottom -> bottom
  | QTrue -> i1
  | QFalse ->
    (match is_singleton i1 with
     | Some x -> itv_remove_point i2 x
     | None -> itv_top)
  | QTop -> itv_top

  (** val solve_eqb_right :
      nb_interval -> nb_interval -> nb_quadrivalent -> interval **)

  let solve_eqb_right i2 i1 = function
  | QBottom -> bottom
  | QTrue -> i2
  | QFalse ->
    (match is_singleton i2 with
     | Some x -> itv_remove_point i1 x
     | None -> itv_top)
  | QTop -> itv_top

  (** val impl_backward_interval_leb :
      nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

  let impl_backward_interval_leb i2 i1 i0 =
    pair
      (refine_operand i2
        (match i0 with
         | QBottom -> bottom
         | QTrue -> (WithTop.Top, (snd i1))
         | QFalse ->
           ((match fst i1 with
             | WithTop.Top -> WithTop.Top
             | WithTop.NotTop z -> WithTop.NotTop (Z.add z Z.one)),
             WithTop.Top)
         | QTop -> itv_top))
      (refine_operand i1
        (match i0 with
         | QBottom -> bottom
         | QTrue -> ((fst i2), WithTop.Top)
         | QFalse ->
           (WithTop.Top,
             (match snd i2 with
              | WithTop.Top -> WithTop.Top
              | WithTop.NotTop z -> WithTop.NotTop (Z.sub z Z.one)))
         | QTop -> itv_top))

  (** val solve_ltb_left :
      nb_interval -> nb_interval -> nb_quadrivalent -> interval **)

  let solve_ltb_left _ i1 q0 =
    match abs_negb q0 with
    | QBottom -> bottom
    | QTrue -> ((fst i1), WithTop.Top)
    | QFalse ->
      (WithTop.Top,
        (match snd i1 with
         | WithTop.Top -> WithTop.Top
         | WithTop.NotTop z -> WithTop.NotTop (Z.sub z Z.one)))
    | QTop -> itv_top

  (** val solve_ltb_right :
      nb_interval -> nb_interval -> nb_quadrivalent -> interval **)

  let solve_ltb_right i2 _ q0 =
    match abs_negb q0 with
    | QBottom -> bottom
    | QTrue -> (WithTop.Top, (snd i2))
    | QFalse ->
      ((match fst i2 with
        | WithTop.Top -> WithTop.Top
        | WithTop.NotTop z -> WithTop.NotTop (Z.add z Z.one)), WithTop.Top)
    | QTop -> itv_top

  (** val impl_backward_interval_ltb :
      nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

  let impl_backward_interval_ltb i2 i1 i0 =
    pair
      (refine_operand i2
        (match abs_negb i0 with
         | QBottom -> bottom
         | QTrue -> ((fst i1), WithTop.Top)
         | QFalse ->
           (WithTop.Top,
             (match snd i1 with
              | WithTop.Top -> WithTop.Top
              | WithTop.NotTop z -> WithTop.NotTop (Z.sub z Z.one)))
         | QTop -> itv_top))
      (refine_operand i1
        (match abs_negb i0 with
         | QBottom -> bottom
         | QTrue -> (WithTop.Top, (snd i2))
         | QFalse ->
           ((match fst i2 with
             | WithTop.Top -> WithTop.Top
             | WithTop.NotTop z -> WithTop.NotTop (Z.add z Z.one)),
             WithTop.Top)
         | QTop -> itv_top))

  (** val impl_backward_interval_eqb :
      nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

  let impl_backward_interval_eqb i2 i1 i0 =
    pair
      (refine_operand i2
        (match i0 with
         | QBottom -> bottom
         | QTrue -> i1
         | QFalse ->
           (match is_singleton i1 with
            | Some x -> itv_remove_point i2 x
            | None -> itv_top)
         | QTop -> itv_top))
      (refine_operand i1
        (match i0 with
         | QBottom -> bottom
         | QTrue -> i2
         | QFalse ->
           (match is_singleton i2 with
            | Some x -> itv_remove_point i1 x
            | None -> itv_top)
         | QTop -> itv_top))
 end

(** val impl_backward_interval_add :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_add =
  Private.impl_backward_interval_add

(** val impl_backward_interval_sub :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_sub =
  Private.impl_backward_interval_sub

(** val impl_backward_interval_quot :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_quot =
  Private.impl_backward_interval_quot

(** val impl_backward_interval_iand :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_iand =
  Private.impl_backward_interval_iand

(** val impl_backward_interval_ior :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_ior =
  Private.impl_backward_interval_ior

(** val impl_backward_interval_ixor :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_ixor =
  Private.impl_backward_interval_ixor

(** val impl_backward_interval_leb :
    nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

let impl_backward_interval_leb =
  Private.impl_backward_interval_leb

(** val impl_backward_interval_ltb :
    nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

let impl_backward_interval_ltb =
  Private.impl_backward_interval_ltb

(** val impl_backward_interval_eqb :
    nb_interval -> nb_interval -> nb_quadrivalent -> itv_binary_result **)

let impl_backward_interval_eqb =
  Private.impl_backward_interval_eqb
