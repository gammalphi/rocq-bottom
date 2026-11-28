open AbstractionCombination
open BitwiseOps
open KnownBits
open Split
open UnsignedBitwiseForwardOps
open ZCongruence
open ZCongruenceKnownBits
open ZInterval
open ZIntervalCongruence
open ZIntervalCongruenceOps

(** val fwin_of_zic :
    Z.t -> Z.t -> zcongruence -> Z.t -> Z.t -> zcongruence -> coq_FWin **)

let fwin_of_zic l2 h2 c2 l1 h1 c1 =
  let kb2 = kb_from_cong c2 in
  let kb1 = kb_from_cong c1 in
  { fw_lo2 = l2; fw_hi2 = h2; fw_may2 = kb2.must0; fw_mst2 = kb2.must1;
  fw_lo1 = l1; fw_hi1 = h1; fw_may1 = kb1.must0; fw_mst1 = kb1.must1 }

(** val zic_dp_width : interval -> interval -> int **)

let zic_dp_width i2 i1 =
  (+) (bitw_exp i2 i1) (succ (succ 0))

(** val zic_dp_valuations_differ : zcongruence -> zcongruence -> bool **)

let zic_dp_valuations_differ c2 c1 =
  let m2 = snd c2 in
  let m1 = snd c1 in
  (&&) ((&&) (not (Z.equal m2 Z.zero)) (not (Z.equal m1 Z.zero)))
    (not (Z.equal (Z.logand m2 (Z.neg m2)) (Z.logand m1 (Z.neg m1))))

(** val zic_piece_cong : zcongruence -> (Z.t * Z.t) -> zcongruence **)

let zic_piece_cong c p =
  if Z.equal (fst p) (snd p) then ZCongruence.singleton (fst p) else c

(** val zic_cell :
    (t -> t -> t) -> (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int ->
    zcongruence -> zcongruence -> (Z.t * Z.t) -> (Z.t * Z.t) -> interval **)

let zic_cell raw opZ op w c2 c1 p2 p1 =
  let c2' = zic_piece_cong c2 p2 in
  let c1' = zic_piece_cong c1 p1 in
  if zic_dp_valuations_differ c2' c1'
  then (match bitop_forward_fin_early opZ op w
                (fwin_of_zic (fst p2) (snd p2) c2 (fst p1) (snd p1) c1) with
        | Some p ->
          let (lo, hi) = p in ((WithTop.NotTop lo), (WithTop.NotTop hi))
        | None -> ZInterval.bottom)
  else fst
         (raw (((WithTop.NotTop (fst p2)), (WithTop.NotTop (snd p2))), c2')
           (((WithTop.NotTop (fst p1)), (WithTop.NotTop (snd p1))), c1'))

(** val zic_bitop_dp :
    (t -> t -> t) -> (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> t -> t
    -> interval option **)

let zic_bitop_dp raw opZ op a2 a1 =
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
              let cell = fun p2 ->
                zic_cell raw opZ op (zic_dp_width i2 i1) c2 c1 p2
              in
              let d2 = zic_split l2 h2 (fst c2) (snd c2) in
              let d1 = zic_split l1 h1 (fst c1) (snd c1) in
              let quadrants = fun p2 ->
                split_join ZInterval.join (cell p2) (cell p2)
                  ZInterval.bottom d1
              in
              Some
              (split_join ZInterval.join quadrants quadrants ZInterval.bottom
                d2)))))

(** val zic_lor_dp : t -> t -> interval option **)

let zic_lor_dp a2 a1 =
  zic_bitop_dp lor_raw Z.logor (||) a2 a1

(** val zic_land_dp : t -> t -> interval option **)

let zic_land_dp a2 a1 =
  zic_bitop_dp land_raw Z.logand (&&) a2 a1

(** val zic_lxor_dp : t -> t -> interval option **)

let zic_lxor_dp a2 a1 =
  zic_bitop_dp lxor_raw Z.logxor (<>) a2 a1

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

(** val zic_dp_needed : t -> t -> bool **)

let zic_dp_needed a2 a1 =
  (||)
    ((||) (zic_dp_valuations_differ (snd a2) (snd a1))
      (zic_crosses_off_pow2 (fst a2) (snd a2)))
    (zic_crosses_off_pow2 (fst a1) (snd a1))

(** val zic_lor_dp_raw : t -> t -> t **)

let zic_lor_dp_raw a2 a1 =
  let r = lor_raw a2 a1 in
  if zic_dp_needed a2 a1
  then (match zic_lor_dp a2 a1 with
        | Some j -> (j, (snd r))
        | None -> r)
  else r

(** val zic_land_dp_raw : t -> t -> t **)

let zic_land_dp_raw a2 a1 =
  let r = land_raw a2 a1 in
  if zic_dp_needed a2 a1
  then (match zic_land_dp a2 a1 with
        | Some j -> (j, (snd r))
        | None -> r)
  else r

(** val zic_lxor_dp_raw : t -> t -> t **)

let zic_lxor_dp_raw a2 a1 =
  let r = lxor_raw a2 a1 in
  if zic_dp_needed a2 a1
  then (match zic_lxor_dp a2 a1 with
        | Some j -> (j, (snd r))
        | None -> r)
  else r
