open AbstractionCombination
open KnownBits
open KnownBitsOps
open Split
open ZCongruence
open ZCongruenceKnownBits
open ZInterval
open ZIntervalCongruence
open ZIntervalCongruenceOps
open ZIntervalKnownBits

module Private =
 struct
  (** val zic_valuations_differ : zcongruence -> zcongruence -> bool **)

  let zic_valuations_differ c2 c1 =
    let m2 = snd c2 in
    let m1 = snd c1 in
    (&&) ((&&) (not (Z.equal m2 Z.zero)) (not (Z.equal m1 Z.zero)))
      (not (Z.equal (Z.logand m2 (Z.neg m2)) (Z.logand m1 (Z.neg m1))))

  (** val zic_piece_cong : zcongruence -> (Z.t * Z.t) -> zcongruence **)

  let zic_piece_cong c p =
    if Z.equal (fst p) (snd p) then ZCongruence.singleton (fst p) else c

  (** val zic_val : zcongruence -> int **)

  let zic_val c =
    if Z.equal (snd c) Z.zero then 0 else Z.trailing_zeros (snd c)

  type zic_box = interval * ZIntervalCongruence.t

  (** val zic_cut : int -> zcongruence -> (Z.t * Z.t) -> zic_box list **)

  let zic_cut k c p =
    let lh = Z.shift_right (fst p) k in
    let hh = Z.shift_right (snd p) k in
    let mK = (fun k -> Z.pred (Z.shift_left Z.one k)) k in
    let ll = Z.logand (fst p) mK in
    let hl = Z.logand (snd p) mK in
    if (||) (Z.equal (snd c) Z.zero)
         ((fun (a:int) (b:int) -> a <= b) k (zic_val c))
    then (((WithTop.NotTop lh), (WithTop.NotTop hh)), (((WithTop.NotTop ll),
           (WithTop.NotTop ll)), (ZCongruence.singleton ll))) :: []
    else let k0 = zic_val c in
         let bot =
           Z.logand (fst p) ((fun k -> Z.pred (Z.shift_left Z.one k)) k0)
         in
         let top =
           Z.add bot
             (Z.sub ((fun k -> Z.shift_left Z.one k) k)
               ((fun k -> Z.shift_left Z.one k) k0))
         in
         let cls = (bot, ((fun k -> Z.shift_left Z.one k) k0)) in
         let box = fun hlo hhi llo lhi -> (((WithTop.NotTop hlo),
           (WithTop.NotTop hhi)), (((WithTop.NotTop llo), (WithTop.NotTop
           lhi)), cls))
         in
         if Z.equal lh hh
         then (box lh hh ll hl) :: []
         else (box lh lh ll top) :: ((box hh hh bot hl) :: (if Z.lt
                                                                 (Z.succ lh)
                                                                 hh
                                                            then (box
                                                                   (Z.succ lh)
                                                                   (Z.pred hh)
                                                                   bot top) :: []
                                                            else []))

  (** val zic_box_pair :
      (ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t) -> int -> zic_box -> zic_box -> interval **)

  let zic_box_pair raw k b2 b1 =
    let ih = fst (raw ((fst b2), top_cong) ((fst b1), top_cong)) in
    let il = fst (raw (snd b2) (snd b1)) in
    let f = fun h l -> Z.add (Z.mul ((fun k -> Z.shift_left Z.one k) k) h) l
    in
    ((WithTop.lift2 f (fst ih) (fst il)), (WithTop.lift2 f (snd ih) (snd il)))

  (** val zic_join_opt : interval -> interval option -> interval **)

  let zic_join_opt x = function
  | Some y -> ZInterval.join x y
  | None -> x

  (** val zic_box_row :
      (ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t) -> int -> zic_box -> zic_box list -> interval
      option -> interval option **)

  let rec zic_box_row raw k b2 bs1 rest =
    match bs1 with
    | [] -> rest
    | b1 :: bs1' ->
      Some
        (zic_join_opt (zic_box_pair raw k b2 b1)
          (zic_box_row raw k b2 bs1' rest))

  (** val zic_box_grid :
      (ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t) -> int -> zic_box list -> zic_box list ->
      interval option **)

  let rec zic_box_grid raw k bs2 bs1 =
    match bs2 with
    | [] -> None
    | b2 :: bs2' -> zic_box_row raw k b2 bs1 (zic_box_grid raw k bs2' bs1)

  (** val zic_box_cell :
      (ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t) -> int -> zic_box list -> zic_box list ->
      interval **)

  let zic_box_cell raw k bs2 bs1 =
    match zic_box_grid raw k bs2 bs1 with
    | Some i -> i
    | None -> ZInterval.bottom

  (** val zic_cell :
      (ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t) -> zcongruence -> zcongruence -> (Z.t * Z.t) ->
      (Z.t * Z.t) -> interval **)

  let zic_cell raw c2 c1 p2 p1 =
    let c2' = zic_piece_cong c2 p2 in
    let c1' = zic_piece_cong c1 p1 in
    if zic_valuations_differ c2' c1'
    then let k = Int.max (zic_val c2') (zic_val c1') in
         zic_box_cell raw k (zic_cut k c2' p2) (zic_cut k c1' p1)
    else fst
           (raw (((WithTop.NotTop (fst p2)), (WithTop.NotTop (snd p2))), c2')
             (((WithTop.NotTop (fst p1)), (WithTop.NotTop (snd p1))), c1'))

  (** val zic_bitop_split :
      (ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t) -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t -> interval option **)

  let zic_bitop_split raw a2 a1 =
    let (i2, c2) = a2 in
    let (i1, c1) = a1 in
    (match fst i2 with
     | WithTop.Top -> None
     | WithTop.NotTop l2 ->
       (match snd i2 with
        | WithTop.Top -> None
        | WithTop.NotTop h2 ->
          (match fst i1 with
           | WithTop.Top -> None
           | WithTop.NotTop l1 ->
             (match snd i1 with
              | WithTop.Top -> None
              | WithTop.NotTop h1 ->
                let cell = fun p2 -> zic_cell raw c2 c1 p2 in
                let d2 = zic_split l2 h2 (fst c2) (snd c2) in
                let d1 = zic_split l1 h1 (fst c1) (snd c1) in
                let quadrants = fun p2 ->
                  split_join ZInterval.join (cell p2) (cell p2)
                    ZInterval.bottom d1
                in
                Some
                (split_join ZInterval.join quadrants quadrants
                  ZInterval.bottom d2)))))

  (** val zic_lor_split :
      ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option **)

  let zic_lor_split a2 a1 =
    zic_bitop_split lor_raw a2 a1

  (** val zic_land_split :
      ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option **)

  let zic_land_split a2 a1 =
    zic_bitop_split land_raw a2 a1

  (** val zic_lxor_split :
      ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option **)

  let zic_lxor_split a2 a1 =
    zic_bitop_split lxor_raw a2 a1

  (** val zic_crosses_off_pow2 : interval -> zcongruence -> bool **)

  let zic_crosses_off_pow2 i c =
    let (w, w0) = i in
    (match w with
     | WithTop.Top -> false
     | WithTop.NotTop l ->
       (match w0 with
        | WithTop.Top -> false
        | WithTop.NotTop h ->
          (&&) ((&&) (Z.lt l Z.zero) (Z.leq Z.zero h))
            (not (Z.equal (snd c) (let m = snd c in Z.logand m (Z.neg m))))))

  (** val zic_boxes_needed :
      ZIntervalCongruence.t -> ZIntervalCongruence.t -> bool **)

  let zic_boxes_needed a2 a1 =
    (||)
      ((||) (zic_valuations_differ (snd a2) (snd a1))
        (zic_crosses_off_pow2 (fst a2) (snd a2)))
      (zic_crosses_off_pow2 (fst a1) (snd a1))

  (** val zic_kb : ZIntervalCongruence.t -> must0_must1 **)

  let zic_kb a =
    kb_reduce_from_itv (kb_from_cong (snd a)) (fst a)

  (** val zic_bitop_cong :
      (must0_must1 -> must0_must1 -> must0_must1) -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t -> zcongruence **)

  let zic_bitop_cong kb_op a2 a1 =
    cong_of_kb (kb_op (zic_kb a2) (zic_kb a1))

  (** val zic_bitop_split_raw :
      (ZIntervalCongruence.t -> ZIntervalCongruence.t -> interval option) ->
      (ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t) -> (must0_must1 -> must0_must1 -> must0_must1)
      -> ZIntervalCongruence.t -> ZIntervalCongruence.t ->
      ZIntervalCongruence.t **)

  let zic_bitop_split_raw split raw kb_op a2 a1 =
    let i =
      if zic_boxes_needed a2 a1
      then (match split a2 a1 with
            | Some j -> j
            | None -> fst (raw a2 a1))
      else fst (raw a2 a1)
    in
    (i, (cong_of_kb (kb_op (zic_kb a2) (zic_kb a1))))

  (** val zic_lor_split_raw :
      ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t **)

  let zic_lor_split_raw a2 a1 =
    let i =
      if zic_boxes_needed a2 a1
      then (match zic_lor_split a2 a1 with
            | Some j -> j
            | None -> fst (lor_raw a2 a1))
      else fst (lor_raw a2 a1)
    in
    (i, (cong_of_kb (kb_lor (zic_kb a2) (zic_kb a1))))

  (** val zic_land_split_raw :
      ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t **)

  let zic_land_split_raw a2 a1 =
    let i =
      if zic_boxes_needed a2 a1
      then (match zic_land_split a2 a1 with
            | Some j -> j
            | None -> fst (land_raw a2 a1))
      else fst (land_raw a2 a1)
    in
    (i, (cong_of_kb (kb_land (zic_kb a2) (zic_kb a1))))

  (** val zic_lxor_split_raw :
      ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t **)

  let zic_lxor_split_raw a2 a1 =
    let i =
      if zic_boxes_needed a2 a1
      then (match zic_lxor_split a2 a1 with
            | Some j -> j
            | None -> fst (lxor_raw a2 a1))
      else fst (lxor_raw a2 a1)
    in
    (i, (cong_of_kb (kb_lxor (zic_kb a2) (zic_kb a1))))
 end

(** val zic_kb : ZIntervalCongruence.t -> must0_must1 **)

let zic_kb =
  Private.zic_kb

(** val zic_lor_split_raw :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t **)

let zic_lor_split_raw =
  Private.zic_lor_split_raw

(** val zic_land_split_raw :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t **)

let zic_land_split_raw =
  Private.zic_land_split_raw

(** val zic_lxor_split_raw :
    ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t **)

let zic_lxor_split_raw =
  Private.zic_lxor_split_raw
