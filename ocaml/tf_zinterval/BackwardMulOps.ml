open AbstractionCombination
open BackwardInterface
open ZInterval
open ZIntervalOps

module Private =
 struct
  (** val mul_solve_is_top : interval -> interval -> bool **)

  let mul_solve_is_top i2 i0 =
    (&&) (itv_gammab i2 Z.zero) (itv_gammab i0 Z.zero)

  (** val fdiv_bound : Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top **)

  let fdiv_bound b z =
    match b with
    | WithTop.Top -> WithTop.Top
    | WithTop.NotTop b0 -> WithTop.NotTop (Z.fdiv b0 z)

  (** val cdiv_bound : Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top **)

  let cdiv_bound b z =
    match b with
    | WithTop.Top -> WithTop.Top
    | WithTop.NotTop b0 -> WithTop.NotTop (Z.cdiv b0 z)

  (** val mul_block : interval -> Z.t -> interval **)

  let mul_block i0 c2 =
    if Z.lt Z.zero c2
    then ((cdiv_bound (fst i0) c2), (fdiv_bound (snd i0) c2))
    else ((cdiv_bound (snd i0) c2), (fdiv_bound (fst i0) c2))

  (** val mul_clamp_mag : interval -> Z.t option **)

  let mul_clamp_mag = function
  | (w, w0) ->
    (match w with
     | WithTop.Top ->
       (match w0 with
        | WithTop.Top -> None
        | WithTop.NotTop b -> Some (Z.abs b))
     | WithTop.NotTop a ->
       (match w0 with
        | WithTop.Top -> Some (Z.abs a)
        | WithTop.NotTop b -> Some (Z.max (Z.abs a) (Z.abs b))))

  (** val mul_pos_hi : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t **)

  let mul_pos_hi m pl = function
  | WithTop.Top -> Z.max pl m
  | WithTop.NotTop hz -> Z.max pl (Z.min hz m)

  (** val mul_neg_lo : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t **)

  let mul_neg_lo m nh = function
  | WithTop.Top -> Z.min nh (Z.neg m)
  | WithTop.NotTop lz -> Z.min nh (Z.max lz (Z.neg m))

  (** val mul_hull2 : interval -> Z.t -> Z.t -> interval **)

  let mul_hull2 i0 x y =
    join (mul_block i0 x) (mul_block i0 y)

  (** val mul_div_hull_pos : interval -> interval -> interval **)

  let mul_div_hull_pos i0 h2 =
    match mul_clamp_mag i0 with
    | Some m ->
      let near = strictly_positive_part_low (fst h2) in
      mul_hull2 i0 near (mul_pos_hi m near (snd h2))
    | None -> itv_top

  (** val mul_div_hull_neg : interval -> interval -> interval **)

  let mul_div_hull_neg i0 h2 =
    match mul_clamp_mag i0 with
    | Some m ->
      let near = strictly_negative_part_high (snd h2) in
      mul_hull2 i0 near (mul_neg_lo m near (fst h2))
    | None -> itv_top

  (** val mul_fdiv_end_q : Z.t -> Z.t -> Z.t -> Z.t **)

  let mul_fdiv_end_q v q lim =
    if Z.lt Z.zero q
    then Z.fdiv v (Z.max q Z.one)
    else if Z.lt q (Z.neg Z.one)
         then Z.fdiv (Z.add v Z.one) (Z.min (Z.add q Z.one) (Z.neg Z.one))
         else lim

  (** val mul_fdiv_start_q : Z.t -> Z.t -> Z.t **)

  let mul_fdiv_start_q v q =
    if Z.leq Z.zero q
    then Z.add (Z.fdiv v (Z.max (Z.add q Z.one) Z.one)) Z.one
    else Z.add (Z.fdiv (Z.add v Z.one) (Z.min q (Z.neg Z.one))) Z.one

  (** val mul_blk_end_blk : interval -> interval -> Z.t -> Z.t **)

  let mul_blk_end_blk i0 b lim =
    Z.min
      (match fst i0 with
       | WithTop.Top -> lim
       | WithTop.NotTop a ->
         (match fst b with
          | WithTop.Top -> lim
          | WithTop.NotTop qa -> mul_fdiv_end_q (Z.neg a) (Z.neg qa) lim))
      (match snd i0 with
       | WithTop.Top -> lim
       | WithTop.NotTop b0 ->
         (match snd b with
          | WithTop.Top -> lim
          | WithTop.NotTop qb -> mul_fdiv_end_q b0 qb lim))

  (** val mul_blk_start_blk : interval -> interval -> Z.t **)

  let mul_blk_start_blk i0 b =
    Z.max
      (match fst i0 with
       | WithTop.Top -> Z.one
       | WithTop.NotTop a ->
         (match fst b with
          | WithTop.Top -> Z.one
          | WithTop.NotTop qa -> mul_fdiv_start_q (Z.neg a) (Z.neg qa)))
      (match snd i0 with
       | WithTop.Top -> Z.one
       | WithTop.NotTop b0 ->
         (match snd b with
          | WithTop.Top -> Z.one
          | WithTop.NotTop qb -> mul_fdiv_start_q b0 qb))

  (** val mul_snap_threshold : interval -> Z.t **)

  let mul_snap_threshold i0 =
    let filtered_var = mul_clamp_mag i0 in
    (match filtered_var with
     | Some m -> Z.add (Z.sqrt ((fun x -> Z.shift_left x 1) m)) Z.one
     | None -> Z.zero)

  (** val mul_snap_next_blk :
      interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t **)

  let mul_snap_next_blk i0 b threshold n lim =
    if (&&) (Z.lt n threshold) (Z.lt (Z.add n Z.one) lim)
    then Z.add
           (Z.max n
             (Z.min (Z.sub lim Z.one)
               (mul_blk_end_blk i0 b (Z.sub lim Z.one))))
           Z.one
    else Z.add n Z.one

  (** val mul_snap_prev_blk :
      interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t **)

  let mul_snap_prev_blk i0 b threshold n lim =
    if (&&) (Z.lt threshold n) (Z.lt (Z.add lim Z.one) n)
    then Z.sub (Z.min n (Z.max (Z.add lim Z.one) (mul_blk_start_blk i0 b)))
           Z.one
    else Z.sub n Z.one

  (** val mul_snap_out :
      int -> interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t **)

  let rec mul_snap_out fuel i0 p threshold n lim =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> n)
      (fun k ->
      let b = mul_block i0 n in
      if intersects p b
      then n
      else if Z.lt n lim
           then mul_snap_out k i0 p threshold
                  (mul_snap_next_blk i0 b threshold n lim) lim
           else n)
      fuel

  (** val mul_snap_in :
      int -> interval -> interval -> Z.t -> Z.t -> Z.t -> Z.t **)

  let rec mul_snap_in fuel i0 p threshold n lim =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> n)
      (fun k ->
      let b = mul_block i0 n in
      if intersects p b
      then n
      else if Z.lt lim n
           then mul_snap_in k i0 p threshold
                  (mul_snap_prev_blk i0 b threshold n lim) lim
           else n)
      fuel

  (** val mul_snap_fuel : int **)

  let mul_snap_fuel =
     ((fun a b c d -> ((a * 10 + b) * 10 + c) * 10 + d) 8 1 9 2)

  (** val mul_hull2_or_bot : interval -> Z.t -> Z.t -> interval **)

  let mul_hull2_or_bot i0 x y =
    if Z.leq x y then mul_hull2 i0 x y else bottom

  (** val mul_hull2_or_bot_neg : interval -> Z.t -> Z.t -> interval **)

  let mul_hull2_or_bot_neg i0 x y =
    if Z.leq x y then mul_hull2 i0 (Z.neg x) (Z.neg y) else bottom

  (** val mul_scan_hull_pos :
      int -> interval -> interval -> interval -> interval **)

  let mul_scan_hull_pos fuel i0 p h2 =
    match mul_clamp_mag i0 with
    | Some m ->
      let threshold = mul_snap_threshold i0 in
      let near = strictly_positive_part_low (fst h2) in
      let far = mul_pos_hi m near (snd h2) in
      mul_hull2_or_bot i0 (mul_snap_out fuel i0 p threshold near far)
        (mul_snap_in fuel i0 p threshold far near)
    | None -> itv_top

  (** val mul_scan_hull_neg :
      int -> interval -> interval -> interval -> interval **)

  let mul_scan_hull_neg fuel i0 p h2 =
    match mul_clamp_mag i0 with
    | Some m ->
      let threshold = mul_snap_threshold i0 in
      let near = strictly_negative_part_high (snd h2) in
      let far = mul_neg_lo m near (fst h2) in
      mul_hull2_or_bot_neg i0
        (mul_snap_out fuel i0 (interval_opp p) threshold (Z.neg near)
          (Z.neg far))
        (mul_snap_in fuel i0 (interval_opp p) threshold (Z.neg far)
          (Z.neg near))
    | None -> itv_top

  (** val mul_refine_quadrant :
      interval -> (interval -> interval -> interval -> interval) -> (interval
      -> interval -> interval -> interval) -> interval -> interval ->
      interval -> interval **)

  let mul_refine_quadrant u sH sF h2 h1 i0 =
    meet h1
      (if (&&) (non_bottomb h2) (non_bottomb h1)
       then let h1' = meet h1 u in
            if non_bottomb h1'
            then let f = meet h2 (sH i0 h2 h1') in
                 if non_bottomb f then sF i0 h1 f else bottom
            else bottom
       else bottom)

  (** val mul_quadrant_join :
      int -> interval -> interval -> interval -> interval **)

  let mul_quadrant_join fuel i2 i1 i0 =
    let n2 = itv_strictly_negative_part i2 in
    let p2 = itv_strictly_positive_part i2 in
    let n1 = itv_strictly_negative_part i1 in
    let p1 = itv_strictly_positive_part i1 in
    let sn = mul_scan_hull_neg fuel in
    let sp = mul_scan_hull_pos fuel in
    let un = mul_div_hull_neg i0 n2 in
    let up = mul_div_hull_pos i0 p2 in
    join_possibly_bottom
      (if (&&) (itv_gammab i1 Z.zero) (itv_gammab i0 Z.zero)
       then singleton Z.zero
       else bottom)
      (join_possibly_bottom
        (join_possibly_bottom (mul_refine_quadrant un sn sn n2 n1 i0)
          (mul_refine_quadrant un sp sn n2 p1 i0))
        (join_possibly_bottom (mul_refine_quadrant up sn sp p2 n1 i0)
          (mul_refine_quadrant up sp sp p2 p1 i0)))

  (** val backward_interval_mul_right :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let backward_interval_mul_right i2 i1 i0 =
    if mul_solve_is_top i2 i0
    then i1
    else mul_quadrant_join mul_snap_fuel i2 i1 i0

  (** val backward_interval_mul_left :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let backward_interval_mul_left i2 i1 i0 =
    backward_interval_mul_right i1 i2 i0

  (** val impl_backward_interval_mul :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_mul =
    impl_backward_itv backward_interval_mul_left backward_interval_mul_right
 end

(** val mul_block : interval -> Z.t -> interval **)

let mul_block =
  Private.mul_block

(** val impl_backward_interval_mul :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_mul =
  Private.impl_backward_interval_mul
