open AbstractionCombination
open BackwardInterface
open ZInterval
open ZIntervalOps

(** val log2_ge : Z.t -> Z.t **)

let log2_ge b =
  if Z.lt Z.one b
  then Z.add ((fun x -> Z.of_int (Z.log2 x)) (Z.sub b Z.one)) Z.one
  else Z.zero

(** val pow_le_region :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval **)

let pow_le_region x y =
  match x with
  | WithTop.Top -> itv_top
  | WithTop.NotTop x0 ->
    (match y with
     | WithTop.Top -> itv_top
     | WithTop.NotTop y0 ->
       if Z.lt Z.zero x0
       then if Z.lt y0 x0
            then bottom
            else (WithTop.Top, (WithTop.NotTop
                   ((fun x -> Z.of_int (Z.log2 x)) (Z.fdiv y0 x0))))
       else if Z.lt x0 Z.zero
            then if Z.leq x0 y0
                 then itv_top
                 else ((WithTop.NotTop (log2_ge (Z.cdiv y0 x0))), WithTop.Top)
            else if Z.lt y0 Z.zero then bottom else itv_top)

(** val pow_ge_region :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval **)

let pow_ge_region x y =
  match x with
  | WithTop.Top -> itv_top
  | WithTop.NotTop x0 ->
    (match y with
     | WithTop.Top -> itv_top
     | WithTop.NotTop y0 ->
       if Z.lt Z.zero x0
       then if Z.leq y0 Z.zero
            then itv_top
            else ((WithTop.NotTop (log2_ge (Z.cdiv y0 x0))), WithTop.Top)
       else if Z.lt x0 Z.zero
            then let d = Z.fdiv y0 x0 in
                 if Z.lt d Z.one
                 then bottom
                 else (WithTop.Top, (WithTop.NotTop
                        ((fun x -> Z.of_int (Z.log2 x)) d)))
            else if Z.lt Z.zero y0 then bottom else itv_top)

(** val pow_dvd_region :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> interval **)

let pow_dvd_region l0 h0 =
  match l0 with
  | WithTop.Top -> itv_top
  | WithTop.NotTop l ->
    (match h0 with
     | WithTop.Top -> itv_top
     | WithTop.NotTop h ->
       if (&&) (Z.leq l Z.zero) (Z.leq Z.zero h)
       then itv_top
       else let d = Z.logxor (Z.sub l Z.one) h in
            if Z.lt Z.zero d
            then (WithTop.Top, (WithTop.NotTop
                   ((fun x -> Z.of_int (Z.log2 x)) d)))
            else (WithTop.Top, (WithTop.NotTop Z.zero)))

(** val shiftl_count_nonneg : interval -> interval -> interval **)

let shiftl_count_nonneg i2 i0 =
  meet ((WithTop.NotTop Z.zero), WithTop.Top)
    (meet (pow_le_region (fst i2) (snd i0))
      (meet (pow_ge_region (snd i2) (fst i0))
        (pow_dvd_region (fst i0) (snd i0))))

(** val shiftl_count_neg_k : interval -> interval -> interval **)

let shiftl_count_neg_k i2 i0 =
  meet ((WithTop.NotTop Z.one), WithTop.Top)
    (meet (pow_le_region (fst i0) (snd i2))
      (pow_ge_region
        (match snd i0 with
         | WithTop.Top -> WithTop.Top
         | WithTop.NotTop z -> WithTop.NotTop (Z.add z Z.one))
        (match fst i2 with
         | WithTop.Top -> WithTop.Top
         | WithTop.NotTop z -> WithTop.NotTop (Z.add z Z.one))))

(** val shiftl_count_pos_side : interval -> interval -> interval **)

let shiftl_count_pos_side =
  shiftl_count_nonneg

(** val shiftl_count_neg_side : interval -> interval -> interval **)

let shiftl_count_neg_side i2 i0 =
  interval_opp (shiftl_count_neg_k i2 i0)

(** val shiftl_pre_lo_at_limit : Z.t -> Z.t **)

let shiftl_pre_lo_at_limit l =
  Z.neg
    ((fun x n -> Z.shift_right x (Z.to_int n)) (Z.neg l) (Z.of_int max_int))

(** val shiftl_pre_hi_at_limit : Z.t -> Z.t **)

let shiftl_pre_hi_at_limit h =
  (fun x n -> Z.shift_right x (Z.to_int n)) h (Z.of_int max_int)

(** val shiftl_pre_lo_capped :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t
    WithTop.with_top **)

let shiftl_pre_lo_capped l n fallback_lshift fallback_rshift =
  if Z.leq Z.zero n
  then if Z.leq n (Z.of_int max_int)
       then WithTop.NotTop
              (Z.neg ((fun x n -> Z.shift_right x (Z.to_int n)) (Z.neg l) n))
       else fallback_rshift
  else if Z.leq (Z.neg n) (Z.of_int 65536)
       then WithTop.NotTop
              (Z.neg
                ((fun x n -> Z.shift_left x (Z.to_int n)) (Z.neg l) (Z.neg n)))
       else fallback_lshift

(** val shiftl_pre_hi_capped :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t
    WithTop.with_top **)

let shiftl_pre_hi_capped h n fallback_lshift fallback_rshift =
  if Z.leq Z.zero n
  then if Z.leq n (Z.of_int max_int)
       then WithTop.NotTop ((fun x n -> Z.shift_right x (Z.to_int n)) h n)
       else fallback_rshift
  else if Z.leq (Z.neg n) (Z.of_int 65536)
       then WithTop.NotTop
              (Z.sub
                ((fun x n -> Z.shift_left x (Z.to_int n)) (Z.add h Z.one)
                  (Z.neg n))
                Z.one)
       else fallback_lshift

(** val shiftl_value_lo_capped :
    Z.t WithTop.with_top -> interval -> Z.t WithTop.with_top **)

let shiftl_value_lo_capped l0 c =
  match l0 with
  | WithTop.Top -> WithTop.Top
  | WithTop.NotTop l ->
    if Z.equal l Z.zero
    then WithTop.NotTop Z.zero
    else if Z.lt Z.zero l
         then (match snd c with
               | WithTop.Top -> WithTop.NotTop Z.one
               | WithTop.NotTop n ->
                 shiftl_pre_lo_capped l n (WithTop.NotTop Z.one)
                   (WithTop.NotTop Z.one))
         else (match fst c with
               | WithTop.Top -> WithTop.Top
               | WithTop.NotTop n ->
                 shiftl_pre_lo_capped l n WithTop.Top (WithTop.NotTop
                   (shiftl_pre_lo_at_limit l)))

(** val shiftl_value_hi_capped :
    Z.t WithTop.with_top -> interval -> Z.t WithTop.with_top **)

let shiftl_value_hi_capped h0 c =
  match h0 with
  | WithTop.Top -> WithTop.Top
  | WithTop.NotTop h ->
    if Z.leq Z.zero h
    then (match fst c with
          | WithTop.Top -> WithTop.Top
          | WithTop.NotTop n ->
            shiftl_pre_hi_capped h n WithTop.Top (WithTop.NotTop
              (shiftl_pre_hi_at_limit h)))
    else (match snd c with
          | WithTop.Top -> WithTop.NotTop (Z.neg Z.one)
          | WithTop.NotTop n ->
            shiftl_pre_hi_capped h n (WithTop.NotTop (Z.neg Z.one))
              (WithTop.NotTop (Z.neg Z.one)))

(** val shiftl_value_half_capped :
    interval -> interval -> interval -> interval **)

let shiftl_value_half_capped i2 i0 c =
  meet i2
    (if non_bottomb c
     then ((shiftl_value_lo_capped (fst i0) c),
            (shiftl_value_hi_capped (snd i0) c))
     else bottom)

(** val impl_backward_interval_shiftl_capped :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_shiftl_capped i2 i1 i0 =
  let cp = meet i1 (shiftl_count_pos_side i2 i0) in
  let cn = meet i1 (shiftl_count_neg_side i2 i0) in
  hoist_itv i2 i1
    (join_possibly_bottom (shiftl_value_half_capped i2 i0 cp)
      (shiftl_value_half_capped i2 i0 cn))
    (join_possibly_bottom cp cn)

(** val impl_backward_interval_shiftr_capped :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_shiftr_capped i2 i1 i0 =
  let k = interval_opp i1 in
  let cp = meet k (shiftl_count_pos_side i2 i0) in
  let cn = meet k (shiftl_count_neg_side i2 i0) in
  hoist_itv i2 i1
    (join_possibly_bottom (shiftl_value_half_capped i2 i0 cp)
      (shiftl_value_half_capped i2 i0 cn))
    (interval_opp (join_possibly_bottom cp cn))
