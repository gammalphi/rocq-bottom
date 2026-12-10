open AbstractionCombination
open BackwardInterface
open RemOps
open ZInterval
open ZIntervalOps

module Private =
 struct
  (** val rem_img_pieces :
      Z.t -> Z.t WithTop.with_top -> Z.t -> (Z.t * Z.t) * (Z.t * Z.t) option **)

  let rem_img_pieces l2 h2 c1 =
    match h2 with
    | WithTop.Top -> ((Z.zero, (Z.sub c1 Z.one)), None)
    | WithTop.NotTop h3 ->
      if Z.leq (Z.sub c1 Z.one) (Z.sub h3 l2)
      then ((Z.zero, (Z.sub c1 Z.one)), None)
      else let a = Z.rem l2 c1 in
           let b = Z.rem h3 c1 in
           if Z.leq a b
           then ((a, b), None)
           else ((Z.zero, b), (Some (a, (Z.sub c1 Z.one))))

  (** val rem_piece_meetsb :
      Z.t -> Z.t WithTop.with_top -> (Z.t * Z.t) -> bool **)

  let rem_piece_meetsb l0 h0 = function
  | (lo, hi) ->
    (&&) (Z.leq l0 hi)
      (match h0 with
       | WithTop.Top -> true
       | WithTop.NotTop h1 -> Z.leq lo h1)

  (** val rem_img_meetsb :
      Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top ->
      bool **)

  let rem_img_meetsb l2 h2 c1 l0 h0 =
    let (p, q) = rem_img_pieces l2 h2 c1 in
    (||) (rem_piece_meetsb l0 h0 p)
      (match q with
       | Some r -> rem_piece_meetsb l0 h0 r
       | None -> false)

  (** val rem_window_hi : Z.t -> Z.t WithTop.with_top -> Z.t **)

  let rem_window_hi c1 = function
  | WithTop.Top -> Z.sub c1 Z.one
  | WithTop.NotTop h1 -> Z.min h1 (Z.sub c1 Z.one)

  (** val rem_block_first :
      Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top ->
      Z.t option **)

  let rem_block_first l2 h2 c1 l0 h0 =
    let h = rem_window_hi c1 h0 in
    if Z.lt h l0
    then None
    else let q = Z.div l2 c1 in
         let r = Z.rem l2 c1 in
         let c2 =
           if Z.lt r l0
           then Z.add (Z.mul q c1) l0
           else if Z.lt h r then Z.add (Z.mul (Z.add q Z.one) c1) l0 else l2
         in
         (match h2 with
          | WithTop.Top -> Some c2
          | WithTop.NotTop h3 -> if Z.leq c2 h3 then Some c2 else None)

  (** val rem_block_last :
      Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top ->
      Z.t option **)

  let rem_block_last l2 h2 c1 l0 h0 =
    let h = rem_window_hi c1 h0 in
    if Z.lt h l0
    then None
    else (match h2 with
          | WithTop.Top -> None
          | WithTop.NotTop h3 ->
            let q = Z.div h3 c1 in
            let r = Z.rem h3 c1 in
            let c2 =
              if Z.lt h r
              then Z.add (Z.mul q c1) h
              else if Z.lt r l0
                   then Z.add (Z.mul (Z.sub q Z.one) c1) h
                   else h3
            in
            if Z.leq l2 c2 then Some c2 else None)

  (** val rem_div_scan_lo :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top ->
      Z.t -> Z.t -> Z.t **)

  let rec rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> c1)
      (fun k ->
      if Z.lt hi c1
      then c1
      else if rem_img_meetsb l2 h2 c1 l0 h0
           then c1
           else rem_div_scan_lo k l2 h2 l0 h0 (Z.add c1 Z.one) hi)
      fuel

  (** val rem_div_scan_hi :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top ->
      Z.t -> Z.t -> Z.t **)

  let rec rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> c1)
      (fun k ->
      if Z.lt c1 lo
      then c1
      else if rem_img_meetsb l2 h2 c1 l0 h0
           then c1
           else rem_div_scan_hi k l2 h2 l0 h0 (Z.sub c1 Z.one) lo)
      fuel

  (** val rem_acc_min : Z.t option -> Z.t option -> Z.t option **)

  let rem_acc_min acc = function
  | Some x -> Some (match acc with
                    | Some a -> Z.min a x
                    | None -> x)
  | None -> acc

  (** val rem_acc_max : Z.t option -> Z.t option -> Z.t option **)

  let rem_acc_max acc = function
  | Some x -> Some (match acc with
                    | Some a -> Z.max a x
                    | None -> x)
  | None -> acc

  (** val rem_dvd_scan_lo :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top ->
      Z.t -> Z.t -> Z.t -> Z.t option -> Z.t option **)

  let rec rem_dvd_scan_lo fuel l2 h2 l0 h0 c1 hi floor acc =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> Some floor)
      (fun k ->
      if Z.lt hi c1
      then acc
      else let acc' = rem_acc_min acc (rem_block_first l2 h2 c1 l0 h0) in
           if match acc' with
              | Some a -> Z.equal a floor
              | None -> false
           then acc'
           else rem_dvd_scan_lo k l2 h2 l0 h0 (Z.add c1 Z.one) hi floor acc')
      fuel

  (** val rem_dvd_scan_hi :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top ->
      Z.t -> Z.t -> Z.t -> Z.t option -> Z.t option **)

  let rec rem_dvd_scan_hi fuel l2 h2 l0 h0 c1 lo ceil acc =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> Some ceil)
      (fun k ->
      if Z.lt c1 lo
      then acc
      else let acc' = rem_acc_max acc (rem_block_last l2 h2 c1 l0 h0) in
           if match acc' with
              | Some a -> Z.equal a ceil
              | None -> false
           then acc'
           else rem_dvd_scan_hi k l2 h2 l0 h0 (Z.sub c1 Z.one) lo ceil acc')
      fuel

  (** val rem_backward_fuel : int **)

  let rem_backward_fuel =
    rem_min_fuel

  (** val rem_bwd_hi_ltb : Z.t WithTop.with_top -> Z.t -> bool **)

  let rem_bwd_hi_ltb h v =
    match h with
    | WithTop.Top -> false
    | WithTop.NotTop x -> Z.lt x v

  (** val rem_bwd_bot : interval * interval **)

  let rem_bwd_bot =
    (bottom, bottom)

  (** val rem_bwd_meets :
      Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> bool **)

  let rem_bwd_meets l2 h2 l0 h0 =
    match match h2 with
          | WithTop.Top -> h0
          | WithTop.NotTop x ->
            (match h0 with
             | WithTop.Top -> h2
             | WithTop.NotTop y -> WithTop.NotTop (Z.min x y)) with
    | WithTop.Top -> true
    | WithTop.NotTop v -> Z.leq (Z.max l2 l0) v

  (** val rem_bwd_d1lo :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top ->
      Z.t -> Z.t WithTop.with_top -> Z.t **)

  let rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 =
    let lo = Z.max Z.one (Z.max l1 (Z.add l0 Z.one)) in
    let band_hi =
      match h2 with
      | WithTop.Top -> h1
      | WithTop.NotTop h3 ->
        (match h1 with
         | WithTop.Top -> WithTop.NotTop (Z.add (Z.sub h3 l2) Z.one)
         | WithTop.NotTop x ->
           let y = Z.add (Z.sub h3 l2) Z.one in WithTop.NotTop (Z.min x y))
    in
    if match band_hi with
       | WithTop.Top -> true
       | WithTop.NotTop v -> Z.leq lo v
    then lo
    else (match h2 with
          | WithTop.Top -> lo
          | WithTop.NotTop h3 ->
            let cap =
              match h1 with
              | WithTop.Top -> Z.add h3 Z.one
              | WithTop.NotTop h4 -> Z.min h4 (Z.add h3 Z.one)
            in
            rem_div_scan_lo fuel l2 h2 l0 h0 lo cap)

  (** val rem_bwd_d1hi_at :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t ->
      Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top **)

  let rem_bwd_d1hi_at fuel l2 h2 h1 l0 h0 d1lo =
    let meets = rem_bwd_meets l2 h2 l0 h0 in
    (match h2 with
     | WithTop.Top -> h1
     | WithTop.NotTop h3 ->
       (match h1 with
        | WithTop.Top ->
          if meets
          then WithTop.Top
          else WithTop.NotTop (rem_div_scan_hi fuel l2 h2 l0 h0 h3 d1lo)
        | WithTop.NotTop h4 ->
          if Z.leq h4 (Z.add (Z.sub h3 l2) Z.one)
          then WithTop.NotTop h4
          else if (&&) meets (Z.lt h3 h4)
               then WithTop.NotTop h4
               else WithTop.NotTop
                      (rem_div_scan_hi fuel l2 h2 l0 h0
                        (if meets then h4 else Z.min h4 h3) d1lo)))

  (** val rem_bwd_div_at : Z.t -> Z.t WithTop.with_top -> interval **)

  let rem_bwd_div_at d1lo d1hi =
    ((WithTop.NotTop d1lo), d1hi)

  (** val rem_bwd_dvd_at :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top ->
      Z.t -> Z.t WithTop.with_top -> interval **)

  let rem_bwd_dvd_at fuel l2 h2 l0 h0 d1lo d1hi =
    if (&&) (Z.equal l0 Z.zero)
         (match h0 with
          | WithTop.Top -> true
          | WithTop.NotTop v -> Z.leq d1lo (Z.add v Z.one))
    then ((WithTop.NotTop l2), h2)
    else let floor = Z.max l2 l0 in
         (match h2 with
          | WithTop.Top ->
            let hcap =
              match h0 with
              | WithTop.Top -> Z.max l2 l0
              | WithTop.NotTop h1 -> Z.max l2 h1
            in
            let scap =
              Z.max d1lo
                (match d1hi with
                 | WithTop.Top -> Z.add hcap Z.one
                 | WithTop.NotTop v -> Z.min v (Z.add hcap Z.one))
            in
            (match rem_dvd_scan_lo fuel l2 WithTop.Top l0 h0 d1lo scap floor
                     None with
             | Some lov -> ((WithTop.NotTop lov), WithTop.Top)
             | None -> bottom)
          | WithTop.NotTop h3 ->
            let dcap = Z.add h3 Z.one in
            let scap =
              match d1hi with
              | WithTop.Top -> dcap
              | WithTop.NotTop v -> Z.min v dcap
            in
            let lov = rem_dvd_scan_lo fuel l2 h2 l0 h0 d1lo scap floor None in
            let hiv = rem_dvd_scan_hi fuel l2 h2 l0 h0 scap d1lo h3 None in
            (match lov with
             | Some lov0 ->
               (match hiv with
                | Some hiv0 -> ((WithTop.NotTop lov0), (WithTop.NotTop hiv0))
                | None ->
                  let above =
                    match d1hi with
                    | WithTop.Top -> true
                    | WithTop.NotTop v -> Z.lt h3 v
                  in
                  if (&&) above (rem_bwd_meets l2 h2 l0 h0)
                  then ((WithTop.NotTop floor),
                         (let a = WithTop.NotTop h3 in
                          match a with
                          | WithTop.Top -> h0
                          | WithTop.NotTop x ->
                            (match h0 with
                             | WithTop.Top -> a
                             | WithTop.NotTop y -> WithTop.NotTop (Z.min x y))))
                  else bottom)
             | None ->
               let above =
                 match d1hi with
                 | WithTop.Top -> true
                 | WithTop.NotTop v -> Z.lt h3 v
               in
               if (&&) above (rem_bwd_meets l2 h2 l0 h0)
               then ((WithTop.NotTop floor),
                      (let a = WithTop.NotTop h3 in
                       match a with
                       | WithTop.Top -> h0
                       | WithTop.NotTop x ->
                         (match h0 with
                          | WithTop.Top -> a
                          | WithTop.NotTop y -> WithTop.NotTop (Z.min x y))))
               else bottom))

  (** val rem_bwd_leaf :
      int -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top ->
      Z.t -> Z.t WithTop.with_top -> interval * interval **)

  let rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0 =
    if rem_bwd_hi_ltb h1 (Z.add l0 Z.one)
    then rem_bwd_bot
    else if rem_bwd_hi_ltb h2 l0
         then rem_bwd_bot
         else if rem_bwd_hi_ltb h2 l1
              then if rem_bwd_meets l2 h2 l0 h0
                   then (((WithTop.NotTop (Z.max l2 l0)),
                          (match h2 with
                           | WithTop.Top -> h0
                           | WithTop.NotTop x ->
                             (match h0 with
                              | WithTop.Top -> h2
                              | WithTop.NotTop y -> WithTop.NotTop (Z.min x y)))),
                          ((WithTop.NotTop l1), h1))
                   else rem_bwd_bot
              else let d1lo = rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 in
                   let d1hi = rem_bwd_d1hi_at fuel l2 h2 h1 l0 h0 d1lo in
                   let div = rem_bwd_div_at d1lo d1hi in
                   if non_bottomb div
                   then let dvd = rem_bwd_dvd_at fuel l2 h2 l0 h0 d1lo d1hi in
                        if non_bottomb dvd then (dvd, div) else rem_bwd_bot
                   else rem_bwd_bot

  (** val rem_bwd_leaf_itv :
      int -> interval -> interval -> interval -> interval * interval **)

  let rem_bwd_leaf_itv fuel i2 m i0 =
    let (w, h2) = i2 in
    (match w with
     | WithTop.Top -> (i2, m)
     | WithTop.NotTop l2 ->
       let (w0, h1) = m in
       (match w0 with
        | WithTop.Top -> (i2, m)
        | WithTop.NotTop l1 ->
          let (w1, h0) = i0 in
          (match w1 with
           | WithTop.Top -> (i2, m)
           | WithTop.NotTop l0 -> rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0)))

  (** val rem_bwd_dividend_split :
      int -> interval -> interval -> interval -> interval * interval **)

  let rem_bwd_dividend_split fuel i2 m i0 =
    let n = itv_negative_or_zero_part i2 in
    let p = itv_positive_or_zero_part i2 in
    let jn = interval_opp (itv_negative_or_zero_part i0) in
    let jp = itv_positive_or_zero_part i0 in
    let rn =
      if (&&) (non_bottomb n) (non_bottomb jn)
      then let r = rem_bwd_leaf_itv fuel (interval_opp n) m jn in
           ((interval_opp (fst r)), (snd r))
      else rem_bwd_bot
    in
    let rp =
      if (&&) (non_bottomb p) (non_bottomb jp)
      then rem_bwd_leaf_itv fuel p m jp
      else rem_bwd_bot
    in
    ((join_possibly_bottom (fst rn) (fst rp)),
    (join_possibly_bottom (snd rn) (snd rp)))

  (** val rem_bwd_divisor_split :
      int -> interval -> interval -> interval -> interval * interval **)

  let rem_bwd_divisor_split fuel i2 i1 i0 =
    let n = itv_strictly_negative_part i1 in
    let p = itv_strictly_positive_part i1 in
    let rn =
      if non_bottomb n
      then let r = rem_bwd_dividend_split fuel i2 (interval_opp n) i0 in
           ((fst r), (interval_opp (snd r)))
      else rem_bwd_bot
    in
    let rp =
      if non_bottomb p
      then rem_bwd_dividend_split fuel i2 p i0
      else rem_bwd_bot
    in
    ((join_possibly_bottom (fst rn) (fst rp)),
    (join_possibly_bottom (snd rn) (snd rp)))

  (** val rem_bwd_pair_at :
      int -> nb_interval -> nb_interval -> nb_interval -> interval * interval **)

  let rem_bwd_pair_at fuel i2 i1 i0 =
    let r = rem_bwd_divisor_split fuel i2 i1 i0 in
    ((meet i2 (fst r)), (meet i1 (snd r)))

  (** val rem_bwd_pair :
      nb_interval -> nb_interval -> nb_interval -> interval * interval **)

  let rem_bwd_pair =
    rem_bwd_pair_at rem_backward_fuel

  (** val backward_interval_rem_dividend :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let backward_interval_rem_dividend i2 i1 i0 =
    fst (rem_bwd_pair i2 i1 i0)

  (** val backward_interval_rem_divisor :
      nb_interval -> nb_interval -> nb_interval -> interval **)

  let backward_interval_rem_divisor i2 i1 i0 =
    snd (rem_bwd_pair i2 i1 i0)

  (** val impl_backward_interval_rem :
      nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

  let impl_backward_interval_rem =
    impl_backward_itv backward_interval_rem_dividend
      backward_interval_rem_divisor
 end

(** val rem_bwd_pair :
    nb_interval -> nb_interval -> nb_interval -> interval * interval **)

let rem_bwd_pair =
  Private.rem_bwd_pair

(** val impl_backward_interval_rem :
    nb_interval -> nb_interval -> nb_interval -> itv_binary_result **)

let impl_backward_interval_rem =
  Private.impl_backward_interval_rem
