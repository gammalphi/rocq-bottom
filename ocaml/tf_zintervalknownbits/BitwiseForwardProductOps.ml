open AbstractionCombination
open BitwiseOps
open KnownBits
open KnownBitsOps
open Split
open UnsignedBitwiseForwardOps
open ZInterval
open ZIntervalKnownBits

module Private =
 struct
  (** val fwin_of_zikb :
      Z.t -> Z.t -> must0_must1 -> Z.t -> Z.t -> must0_must1 -> coq_FWin **)

  let fwin_of_zikb l2 h2 kb2 l1 h1 kb1 =
    { fw_lo2 = l2; fw_hi2 = h2; fw_may2 = kb2.must0; fw_mst2 = kb2.must1;
      fw_lo1 = l1; fw_hi1 = h1; fw_may1 = kb1.must0; fw_mst1 = kb1.must1 }

  (** val zikb_dp_width : interval -> interval -> int **)

  let zikb_dp_width i2 i1 =
    (fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
      (bitw_exp i2 i1) 2

  (** val zikb_cell :
      (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> must0_must1 ->
      must0_must1 -> (Z.t * Z.t) -> (Z.t * Z.t) -> interval **)

  let zikb_cell opZ op w kb2 kb1 p2 p1 =
    match bitop_forward_fin_early opZ op w
            (fwin_of_zikb (fst p2) (snd p2) kb2 (fst p1) (snd p1) kb1) with
    | Some p -> let (lo, hi) = p in ((WithTop.NotTop lo), (WithTop.NotTop hi))
    | None -> itv_top

  (** val zikb_bitop_dp :
      (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> (interval -> interval
      -> interval) -> (must0_must1 -> must0_must1 -> must0_must1) -> t -> t
      -> t **)

  let zikb_bitop_dp opZ op itvop kbop a2 a1 =
    let (i2, kb2) = a2 in
    let (i1, kb1) = a1 in
    (match fst i2 with
     | WithTop.Top -> reduce_ne ((itvop i2 i1), (kbop kb2 kb1))
     | WithTop.NotTop l2 ->
       (match snd i2 with
        | WithTop.Top -> reduce_ne ((itvop i2 i1), (kbop kb2 kb1))
        | WithTop.NotTop h2 ->
          (match fst i1 with
           | WithTop.Top -> reduce_ne ((itvop i2 i1), (kbop kb2 kb1))
           | WithTop.NotTop l1 ->
             (match snd i1 with
              | WithTop.Top -> reduce_ne ((itvop i2 i1), (kbop kb2 kb1))
              | WithTop.NotTop h1 ->
                ((let cell = fun p2 ->
                    zikb_cell opZ op (zikb_dp_width i2 i1) kb2 kb1 p2
                  in
                  let quadrants = fun p2 ->
                    split_join ZInterval.join (cell p2) (cell p2) bottom
                      (zikb_split l1 h1 kb1)
                  in
                  split_join ZInterval.join quadrants quadrants bottom
                    (zikb_split l2 h2 kb2)),
                  (kbop kb2 kb1))))))

  (** val zikb_lor : t -> t -> t **)

  let zikb_lor =
    zikb_bitop_dp Z.logor (||) interval_lor kb_lor

  (** val zikb_land : t -> t -> t **)

  let zikb_land =
    zikb_bitop_dp Z.logand (&&) interval_land kb_land

  (** val zikb_lxor : t -> t -> t **)

  let zikb_lxor =
    zikb_bitop_dp Z.logxor (<>) interval_lxor kb_lxor
 end

(** val zikb_lor : t -> t -> t **)

let zikb_lor =
  Private.zikb_lor

(** val zikb_land : t -> t -> t **)

let zikb_land =
  Private.zikb_land

(** val zikb_lxor : t -> t -> t **)

let zikb_lxor =
  Private.zikb_lxor
