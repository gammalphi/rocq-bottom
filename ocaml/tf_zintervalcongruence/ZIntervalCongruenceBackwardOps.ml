open AbstractionCombination
open Backward
open BackwardMulOps
open BackwardRemOps
open BackwardShiftOps
open BitopSplitOps
open KnownBits
open KnownBitsOps
open Quadrivalent
open QuadrivalentOps
open ZCongruence
open ZCongruenceKnownBits
open ZCongruenceOps
open ZInterval
open ZIntervalBackwardOps
open ZIntervalCongruence
open ZIntervalCongruenceAPI
open ZIntervalCongruenceBackwardInterface
open ZIntervalCongruenceOps

module Private =
 struct
  (** val solve_zic_add_left : non_empty -> non_empty -> non_empty -> t **)

  let solve_zic_add_left _ a1 a0 =
    sub_raw a0 a1

  (** val solve_zic_add_right : non_empty -> non_empty -> non_empty -> t **)

  let solve_zic_add_right a2 _ a0 =
    sub_raw a0 a2

  (** val solve_zic_sub_left : non_empty -> non_empty -> non_empty -> t **)

  let solve_zic_sub_left _ a1 a0 =
    add_raw a0 a1

  (** val solve_zic_sub_right : non_empty -> non_empty -> non_empty -> t **)

  let solve_zic_sub_right a2 _ a0 =
    sub_raw a2 a0

  (** val solve_zic_times : Z.t -> t -> t **)

  let solve_zic_times k a0 =
    if Z.equal k Z.zero
    then if (&&) (itv_gammab (fst a0) Z.zero) (gammab (snd a0) Z.zero)
         then zic_top
         else bottom
    else (match cong_times_preimage (snd a0) k with
          | WithBottom.Bot -> bottom
          | WithBottom.NotBot c -> ((mul_block (fst a0) k), c))

  (** val impl_backward_zic_times :
      Z.t -> non_empty -> non_empty -> zic_unary_result **)

  let impl_backward_zic_times k a a0 =
    zic_operand_result a (solve_zic_times k a0)

  (** val impl_backward_zic_mul :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_mul a2 a1 a0 =
    match is_singleton (fst a1) with
    | Some k ->
      pair (impl_backward_zic_times k a2 a0) (WithBottom.NotBot None)
    | None ->
      (match is_singleton (fst a2) with
       | Some k ->
         pair (WithBottom.NotBot None) (impl_backward_zic_times k a1 a0)
       | None -> impl_backward_zic_of_itv impl_backward_interval_mul a2 a1 a0)

  (** val rem_window : Z.t -> t **)

  let rem_window k =
    (((WithTop.NotTop (Z.neg (Z.pred (Z.abs k)))), (WithTop.NotTop
      (Z.pred (Z.abs k)))), top_cong)

  (** val rem_sign_below : Z.t WithTop.with_top -> interval **)

  let rem_sign_below = function
  | WithTop.Top -> itv_top
  | WithTop.NotTop h0 ->
    if Z.lt h0 Z.zero then (WithTop.Top, (WithTop.NotTop Z.zero)) else itv_top

  (** val rem_sign_itv : interval -> interval **)

  let rem_sign_itv = function
  | (l, h) ->
    (match l with
     | WithTop.Top -> rem_sign_below h
     | WithTop.NotTop l0 ->
       if Z.lt Z.zero l0
       then ((WithTop.NotTop Z.zero), WithTop.Top)
       else rem_sign_below h)

  (** val solve_zic_rem_left : Z.t -> interval -> non_empty -> t **)

  let solve_zic_rem_left k d a0 =
    if Z.equal k Z.zero
    then bottom
    else let w = ZIntervalCongruence.meet a0 (rem_window k) in
         if is_bottomb w
         then bottom
         else ((ZInterval.meet d (rem_sign_itv (fst w))),
                (cong_add (snd w) (Z.zero, (Z.abs k))))

  (** val impl_backward_zic_rem :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_rem a2 a1 a0 =
    match is_singleton (fst a1) with
    | Some k ->
      let p =
        rem_bwd_pair (to_nb_interval a2) (to_nb_interval a1)
          (to_nb_interval a0)
      in
      if non_bottomb (snd p)
      then pair (zic_operand_result a2 (solve_zic_rem_left k (fst p) a0))
             (WithBottom.NotBot None)
      else WithBottom.Bot
    | None -> impl_backward_zic_of_itv impl_backward_interval_rem a2 a1 a0

  (** val kb_classes :
      (must0_must1 -> must0_must1 -> must0_must1 -> must0_must1) -> non_empty
      -> non_empty -> non_empty -> (zcongruence * zcongruence)
      WithBottom.with_bottom **)

  let kb_classes bl a2 a1 a0 =
    let k2 = zic_kb a2 in
    let k1 = zic_kb a1 in
    let k0 = zic_kb a0 in
    let x2 = bl k2 k1 k0 in
    if kb_non_bottomb x2
    then WithBottom.NotBot ((cong_of_kb x2), (cong_of_kb (bl k1 k2 k0)))
    else WithBottom.Bot

  (** val low_mask_window : Z.t -> t **)

  let low_mask_window m =
    (((WithTop.NotTop Z.zero), (WithTop.NotTop m)), top_cong)

  (** val is_low_maskb : Z.t -> bool **)

  let is_low_maskb m =
    (&&) (Z.leq Z.zero m)
      (Z.equal (let m0 = Z.succ m in Z.logand m0 (Z.neg m0)) (Z.succ m))

  (** val land_low_mask_class :
      Z.t -> non_empty -> zcongruence -> zcongruence WithBottom.with_bottom **)

  let land_low_mask_class m a0 c =
    if is_low_maskb m
    then let w = ZIntervalCongruence.meet a0 (low_mask_window m) in
         if is_bottomb w
         then WithBottom.Bot
         else cong_meet c
                (cong_add (snd w) (Z.zero,
                  (let m0 = Z.succ m in Z.logand m0 (Z.neg m0))))
    else WithBottom.NotBot c

  (** val land_class :
      non_empty -> non_empty -> zcongruence -> zcongruence
      WithBottom.with_bottom **)

  let land_class a1 a0 c =
    match is_singleton (fst a1) with
    | Some m -> land_low_mask_class m a0 c
    | None -> WithBottom.NotBot c

  (** val land_classes :
      non_empty -> non_empty -> non_empty -> (zcongruence * zcongruence)
      WithBottom.with_bottom **)

  let land_classes a2 a1 a0 =
    match kb_classes kb_backward_land_left a2 a1 a0 with
    | WithBottom.Bot -> WithBottom.Bot
    | WithBottom.NotBot p ->
      let (c2, c1) = p in
      (match land_class a1 a0 c2 with
       | WithBottom.Bot -> WithBottom.Bot
       | WithBottom.NotBot c2' ->
         (match land_class a2 a0 c1 with
          | WithBottom.Bot -> WithBottom.Bot
          | WithBottom.NotBot c1' -> WithBottom.NotBot (c2', c1')))

  (** val land_forward : non_empty -> non_empty -> t **)

  let land_forward =
    zic_land_split_raw

  (** val land_round :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let land_round =
    product_round land_forward impl_backward_interval_iand land_classes

  (** val land_rounds : int **)

  let land_rounds =
     ( 3)

  (** val impl_backward_zic_land :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_land =
    iterate land_rounds land_round

  (** val lor_forward : non_empty -> non_empty -> t **)

  let lor_forward =
    zic_lor_split_raw

  (** val impl_backward_zic_lor :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_lor =
    iterate land_rounds
      (product_round lor_forward impl_backward_interval_ior
        (kb_classes kb_backward_lor_left))

  (** val lxor_forward : non_empty -> non_empty -> t **)

  let lxor_forward =
    zic_lxor_split_raw

  (** val impl_backward_zic_lxor :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_lxor =
    iterate land_rounds
      (product_round lxor_forward impl_backward_interval_ixor
        (kb_classes kb_backward_lxor_left))

  (** val shift_count_fuel : int **)

  let shift_count_fuel =
     ((fun a b -> a * 10 + b) 6 4)

  (** val scan_fits : Z.t -> Z.t -> Z.t -> bool **)

  let scan_fits e k m =
    (&&) (Z.leq (Z.add e k) (Z.of_int 65536)) (Z.lt k (Z.mul m (Z.of_int 65)))

  (** val shiftl_nonneg_class :
      zcongruence -> zcongruence -> (Z.t * Z.t) -> Z.t -> zcongruence
      WithBottom.with_bottom **)

  let shiftl_nonneg_class c2 c0 r m1 =
    let (e, k) = r in
    if (&&) (Z.leq Z.zero e) (Z.leq e (Z.of_int 65536))
    then if scan_fits e k (Z.max Z.one m1)
         then cong_times_progression_preimage shift_count_fuel c2 c0
                ((fun k -> Z.shift_left Z.one k) (Z.to_int e))
                ((fun k -> Z.shift_left Z.one k) (Z.to_int m1)) k
                (Z.max Z.one m1)
         else WithBottom.NotBot c2
    else WithBottom.NotBot c2

  (** val shiftr_nonneg_class :
      zcongruence -> zcongruence -> (Z.t * Z.t) -> Z.t -> zcongruence
      WithBottom.with_bottom **)

  let shiftr_nonneg_class c2 c0 r m1 =
    let (e, k) = r in
    if (&&) (Z.leq Z.zero e) (Z.leq e (Z.of_int 65536))
    then if scan_fits e k (Z.max Z.one m1)
         then cong_div_progression_preimage shift_count_fuel c2 c0
                ((fun k -> Z.shift_left Z.one k) (Z.to_int e))
                ((fun k -> Z.shift_left Z.one k) (Z.to_int m1)) k
                (Z.max Z.one m1)
         else WithBottom.NotBot c2
    else WithBottom.NotBot c2

  (** val top_count_below : Z.t -> Z.t -> Z.t -> Z.t **)

  let top_count_below l1 m1 c =
    if Z.equal m1 Z.zero then l1 else Z.sub c (Z.erem (Z.sub c l1) m1)

  (** val count_split :
      Z.t -> Z.t -> Z.t -> (Z.t * Z.t) option * (Z.t * Z.t) option **)

  let count_split l1 h1 m1 =
    if Z.leq Z.zero l1
    then (None, (Some (l1, (Z.sub h1 l1))))
    else let hn = top_count_below l1 m1 (Z.min h1 (Z.neg Z.one)) in
         let lp = Z.add hn m1 in
         ((Some ((Z.neg hn), (Z.sub hn l1))),
         (if (&&) (Z.leq Z.zero lp) (Z.leq lp h1)
          then Some (lp, (Z.sub h1 lp))
          else None))

  (** val shiftl_class :
      zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> zcongruence
      WithBottom.with_bottom **)

  let shiftl_class c2 c0 l1 h1 m1 =
    let (o, o0) = count_split l1 h1 m1 in
    (match o with
     | Some rn ->
       (match o0 with
        | Some rp ->
          WithBottom.join cong_join (shiftr_nonneg_class c2 c0 rn m1)
            (shiftl_nonneg_class c2 c0 rp m1)
        | None -> shiftr_nonneg_class c2 c0 rn m1)
     | None ->
       (match o0 with
        | Some rp -> shiftl_nonneg_class c2 c0 rp m1
        | None -> WithBottom.Bot))

  (** val shiftr_class :
      zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> zcongruence
      WithBottom.with_bottom **)

  let shiftr_class c2 c0 l1 h1 m1 =
    let (o, o0) = count_split l1 h1 m1 in
    (match o with
     | Some rn ->
       (match o0 with
        | Some rp ->
          WithBottom.join cong_join (shiftl_nonneg_class c2 c0 rn m1)
            (shiftr_nonneg_class c2 c0 rp m1)
        | None -> shiftl_nonneg_class c2 c0 rn m1)
     | None ->
       (match o0 with
        | Some rp -> shiftr_nonneg_class c2 c0 rp m1
        | None -> WithBottom.Bot))

  (** val shiftl_class_step :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let shiftl_class_step a2 a1 a0 =
    let (w, w0) = fst a1 in
    (match w with
     | WithTop.Top -> WithBottom.NotBot (None, None)
     | WithTop.NotTop l1 ->
       (match w0 with
        | WithTop.Top -> WithBottom.NotBot (None, None)
        | WithTop.NotTop h1 ->
          if (&&) (Z.leq Z.zero (snd (snd a1)))
               (Z.leq (snd (snd a1)) (Z.of_int 65536))
          then left_class_answer a2
                 (shiftl_class (snd a2) (snd a0) l1 h1 (snd (snd a1)))
          else WithBottom.NotBot (None, None)))

  (** val shiftl_counts :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let shiftl_counts =
    seq (impl_backward_zic_of_itv impl_backward_interval_shiftl_capped)
      shiftl_class_step

  (** val impl_backward_zic_shiftl :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_shiftl a2 a1 a0 =
    match is_singleton (fst a1) with
    | Some n ->
      if (&&) (Z.leq Z.zero n) (Z.leq n (Z.of_int 65536))
      then pair
             (impl_backward_zic_times
               ((fun k -> Z.shift_left Z.one k) (Z.to_int n)) a2 a0)
             (WithBottom.NotBot None)
      else shiftl_counts a2 a1 a0
    | None -> shiftl_counts a2 a1 a0

  (** val shiftr_class_step :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let shiftr_class_step a2 a1 a0 =
    let (w, w0) = fst a1 in
    (match w with
     | WithTop.Top -> WithBottom.NotBot (None, None)
     | WithTop.NotTop l1 ->
       (match w0 with
        | WithTop.Top -> WithBottom.NotBot (None, None)
        | WithTop.NotTop h1 ->
          if (&&) (Z.leq Z.zero (snd (snd a1)))
               (Z.leq (snd (snd a1)) (Z.of_int 65536))
          then left_class_answer a2
                 (shiftr_class (snd a2) (snd a0) l1 h1 (snd (snd a1)))
          else WithBottom.NotBot (None, None)))

  (** val impl_backward_zic_shiftr :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_shiftr =
    seq (impl_backward_zic_of_itv impl_backward_interval_shiftr_capped)
      shiftr_class_step

  (** val quot_class_by :
      interval -> zcongruence -> zcongruence -> Z.t -> zcongruence
      WithBottom.with_bottom **)

  let quot_class_by i2 c2 c0 k =
    if itv_positive_or_zerob i2
    then cong_div_preimage_in c2 c0 k
    else if itv_negative_or_zerob i2
         then cong_quot_preimage_nonpos c2 c0 k
         else WithBottom.join cong_join (cong_div_preimage_in c2 c0 k)
                (cong_quot_preimage_nonpos c2 c0 k)

  (** val quot_class_step :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let quot_class_step a2 a1 a0 =
    match is_singleton (fst a1) with
    | Some k ->
      if Z.lt Z.zero k
      then left_class_answer a2 (quot_class_by (fst a2) (snd a2) (snd a0) k)
      else if Z.lt k Z.zero
           then left_class_answer a2
                  (quot_class_by (fst a2) (snd a2) (cong_opp (snd a0))
                    (Z.neg k))
           else WithBottom.Bot
    | None -> WithBottom.NotBot (None, None)

  (** val impl_backward_zic_quot :
      non_empty -> non_empty -> non_empty -> zic_binary_result **)

  let impl_backward_zic_quot =
    seq (impl_backward_zic_of_itv impl_backward_interval_quot) quot_class_step

  (** val solve_zic_leb_left :
      non_empty -> non_empty -> nb_quadrivalent -> t **)

  let solve_zic_leb_left _ a1 q0 =
    ((match q0 with
      | QBottom -> ZInterval.bottom
      | QTrue -> (WithTop.Top, (snd (to_nb_interval a1)))
      | QFalse ->
        ((match fst (to_nb_interval a1) with
          | WithTop.Top -> WithTop.Top
          | WithTop.NotTop z -> WithTop.NotTop (Z.add z Z.one)), WithTop.Top)
      | QTop -> itv_top), top_cong)

  (** val solve_zic_leb_right :
      non_empty -> non_empty -> nb_quadrivalent -> t **)

  let solve_zic_leb_right a2 _ q0 =
    ((match q0 with
      | QBottom -> ZInterval.bottom
      | QTrue -> ((fst (to_nb_interval a2)), WithTop.Top)
      | QFalse ->
        (WithTop.Top,
          (match snd (to_nb_interval a2) with
           | WithTop.Top -> WithTop.Top
           | WithTop.NotTop z -> WithTop.NotTop (Z.sub z Z.one)))
      | QTop -> itv_top), top_cong)

  (** val solve_zic_ltb_left :
      non_empty -> non_empty -> nb_quadrivalent -> t **)

  let solve_zic_ltb_left a2 a1 q0 =
    solve_zic_leb_right a1 a2 (abs_negb q0)

  (** val solve_zic_ltb_right :
      non_empty -> non_empty -> nb_quadrivalent -> t **)

  let solve_zic_ltb_right a2 a1 q0 =
    solve_zic_leb_left a1 a2 (abs_negb q0)

  (** val cong_double : zcongruence -> Z.t -> zcongruence **)

  let cong_double c r =
    (r, (Z.add (snd c) (snd c)))

  (** val three_pointb : Z.t -> Z.t -> Z.t -> Z.t -> bool **)

  let three_pointb m l x h =
    (&&) ((&&) (Z.lt Z.zero m) (Z.equal (Z.add l m) x))
      (Z.equal (Z.add x m) h)

  (** val eqb_refine_qfalse : t -> Z.t -> zic_refinement **)

  let eqb_refine_qfalse a2 x =
    let hull = Meet ((itv_remove_point (fst a2) x), top_cong) in
    (match fst (fst a2) with
     | WithTop.Top -> hull
     | WithTop.NotTop l ->
       (match snd (fst a2) with
        | WithTop.Top -> hull
        | WithTop.NotTop h ->
          if three_pointb (snd (snd a2)) l x h
          then Refined (((WithTop.NotTop l), (WithTop.NotTop h)),
                 (cong_double (snd a2) l))
          else hull))

  (** val eqb_refine_left : t -> t -> quadrivalent -> zic_refinement **)

  let eqb_refine_left a2 a1 = function
  | QBottom -> Meet bottom
  | QTrue -> Meet a1
  | QFalse ->
    (match is_singleton (fst a1) with
     | Some x -> eqb_refine_qfalse a2 x
     | None -> Keep)
  | QTop -> Keep
 end

(** val solve_zic_add_left : non_empty -> non_empty -> non_empty -> t **)

let solve_zic_add_left =
  Private.solve_zic_add_left

(** val solve_zic_add_right : non_empty -> non_empty -> non_empty -> t **)

let solve_zic_add_right =
  Private.solve_zic_add_right

(** val solve_zic_sub_left : non_empty -> non_empty -> non_empty -> t **)

let solve_zic_sub_left =
  Private.solve_zic_sub_left

(** val solve_zic_sub_right : non_empty -> non_empty -> non_empty -> t **)

let solve_zic_sub_right =
  Private.solve_zic_sub_right

(** val impl_backward_zic_times :
    Z.t -> non_empty -> non_empty -> zic_unary_result **)

let impl_backward_zic_times =
  Private.impl_backward_zic_times

(** val impl_backward_zic_mul :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_mul =
  Private.impl_backward_zic_mul

(** val impl_backward_zic_rem :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_rem =
  Private.impl_backward_zic_rem

(** val impl_backward_zic_land :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_land =
  Private.impl_backward_zic_land

(** val impl_backward_zic_lor :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_lor =
  Private.impl_backward_zic_lor

(** val impl_backward_zic_lxor :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_lxor =
  Private.impl_backward_zic_lxor

(** val impl_backward_zic_shiftl :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_shiftl =
  Private.impl_backward_zic_shiftl

(** val impl_backward_zic_shiftr :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_shiftr =
  Private.impl_backward_zic_shiftr

(** val impl_backward_zic_quot :
    non_empty -> non_empty -> non_empty -> zic_binary_result **)

let impl_backward_zic_quot =
  Private.impl_backward_zic_quot

(** val solve_zic_leb_left :
    non_empty -> non_empty -> nb_quadrivalent -> t **)

let solve_zic_leb_left =
  Private.solve_zic_leb_left

(** val solve_zic_leb_right :
    non_empty -> non_empty -> nb_quadrivalent -> t **)

let solve_zic_leb_right =
  Private.solve_zic_leb_right

(** val solve_zic_ltb_left :
    non_empty -> non_empty -> nb_quadrivalent -> t **)

let solve_zic_ltb_left =
  Private.solve_zic_ltb_left

(** val solve_zic_ltb_right :
    non_empty -> non_empty -> nb_quadrivalent -> t **)

let solve_zic_ltb_right =
  Private.solve_zic_ltb_right

(** val eqb_refine_left : t -> t -> quadrivalent -> zic_refinement **)

let eqb_refine_left =
  Private.eqb_refine_left
