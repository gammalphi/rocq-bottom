open AbstractionCombination
open ZInterval
open ZIntervalOps

module Private =
 struct
  (** val rem_max_c1 : Z.t -> Z.t -> Z.t -> Z.t **)

  let rem_max_c1 h2 d c1 =
    let r = Z.rem h2 c1 in if Z.lt r d then Z.sub c1 Z.one else r

  (** val rem_min_c1 : Z.t -> Z.t -> Z.t -> Z.t **)

  let rem_min_c1 l2 h2 c1 =
    let m = Z.mul (Z.div (Z.sub (Z.add l2 c1) Z.one) c1) c1 in
    if Z.leq m h2 then Z.zero else Z.rem l2 c1

  (** val rem_max_scan :
      int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t option **)

  let rec rem_max_scan fuel h2 d l1 c1 acc =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> None)
      (fun k ->
      let a = Z.max acc (rem_max_c1 h2 d c1) in
      if Z.geq a (Z.sub c1 Z.one)
      then Some a
      else if Z.equal c1 l1
           then Some a
           else rem_max_scan k h2 d l1 (Z.sub c1 Z.one) a)
      fuel

  (** val rem_min_scan :
      int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t option **)

  let rec rem_min_scan fuel l2 h2 h1 c1 acc =
    (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
      (fun _ -> None)
      (fun k ->
      let a = Z.min acc (rem_min_c1 l2 h2 c1) in
      if Z.equal a Z.zero
      then Some a
      else if Z.equal c1 h1
           then Some a
           else rem_min_scan k l2 h2 h1 (Z.add c1 Z.one) a)
      fuel

  (** val rem_min_fuel : int **)

  let rem_min_fuel =
    
      ((fun a b c d e -> (((a * 10 + b) * 10 + c) * 10 + d) * 10 + e) 6 5 5 3
        6)

  (** val rem_max_fuel : int **)

  let rem_max_fuel =
    rem_min_fuel

  (** val rem_max_top : Z.t -> Z.t -> Z.t **)

  let rem_max_top h2 l1 =
    Z.sub h2 (Z.max l1 (Z.add (Z.div h2 (Z.of_int 2)) Z.one))

  (** val rem_max_result : Z.t -> Z.t -> Z.t -> Z.t -> Z.t option **)

  let rem_max_result h2 d l1 h1 =
    if Z.lt h2 (Z.mul (Z.of_int 2) h1)
    then Some (rem_max_top h2 l1)
    else rem_max_scan rem_max_fuel h2 d l1 h1 Z.zero

  (** val interval_rem_residual : Z.t -> Z.t -> Z.t -> Z.t -> interval **)

  let interval_rem_residual l2 h2 l1 h1 =
    let d = Z.sub h2 l2 in
    (match rem_min_scan rem_min_fuel l2 h2 h1 l1 (Z.sub h1 Z.one) with
     | Some mn ->
       (match rem_max_result h2 d l1 h1 with
        | Some mx -> ((WithTop.NotTop mn), (WithTop.NotTop mx))
        | None -> ((WithTop.NotTop Z.zero), (WithTop.NotTop (Z.sub h1 Z.one))))
     | None -> ((WithTop.NotTop Z.zero), (WithTop.NotTop (Z.sub h1 Z.one))))

  (** val interval_rem_quadrant : Z.t -> Z.t -> Z.t -> Z.t -> interval **)

  let interval_rem_quadrant l2 h2 l1 h1 =
    if Z.lt h2 h1
    then if Z.lt h2 l1
         then ((WithTop.NotTop l2), (WithTop.NotTop h2))
         else ((WithTop.NotTop Z.zero), (WithTop.NotTop h2))
    else if Z.lt l2 h1
         then ((WithTop.NotTop Z.zero), (WithTop.NotTop (Z.sub h1 Z.one)))
         else if Z.leq h1 (Z.sub h2 l2)
              then ((WithTop.NotTop Z.zero), (WithTop.NotTop
                     (Z.sub h1 Z.one)))
              else if Z.lt h2 (Z.mul (Z.of_int 2) l1)
                   then ((WithTop.NotTop (Z.sub l2 h1)), (WithTop.NotTop
                          (Z.sub h2 l1)))
                   else interval_rem_residual l2 h2 l1 h1

  (** val interval_rem_pos_pos :
      Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t WithTop.with_top -> interval **)

  let interval_rem_pos_pos l2 h2 l1 = function
  | WithTop.Top ->
    (match h2 with
     | WithTop.Top -> ((WithTop.NotTop Z.zero), WithTop.Top)
     | WithTop.NotTop h3 ->
       if Z.lt h3 l1
       then ((WithTop.NotTop l2), (WithTop.NotTop h3))
       else ((WithTop.NotTop Z.zero), (WithTop.NotTop h3)))
  | WithTop.NotTop h3 ->
    (match h2 with
     | WithTop.Top ->
       ((WithTop.NotTop Z.zero), (WithTop.NotTop (Z.sub h3 Z.one)))
     | WithTop.NotTop h4 -> interval_rem_quadrant l2 h4 l1 h3)

  (** val rem_split_dividend :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t -> Z.t
      WithTop.with_top -> interval **)

  let rem_split_dividend l2 h2 l1 h1 =
    let ln = Z.neg (negative_or_zero_part_high h2) in
    let hn = bound_opp l2 in
    let lp = positive_or_zero_part_low l2 in
    if half_non_bottom_dec ln hn
    then if half_non_bottom_dec lp h2
         then join (interval_opp (interval_rem_pos_pos ln hn l1 h1))
                (interval_rem_pos_pos lp h2 l1 h1)
         else interval_opp (interval_rem_pos_pos ln hn l1 h1)
    else if half_non_bottom_dec lp h2
         then interval_rem_pos_pos lp h2 l1 h1
         else bottom

  (** val rem_split_divisor : interval -> interval -> interval **)

  let rem_split_divisor i2 i1 =
    let (l2, h2) = i2 in
    let (l1, h1) = i1 in
    let ln = Z.neg (strictly_negative_part_high h1) in
    let hn = bound_opp l1 in
    let lp = strictly_positive_part_low l1 in
    if half_non_bottom_dec ln hn
    then if half_non_bottom_dec lp h1
         then join (rem_split_dividend l2 h2 ln hn)
                (rem_split_dividend l2 h2 lp h1)
         else rem_split_dividend l2 h2 ln hn
    else if half_non_bottom_dec lp h1
         then rem_split_dividend l2 h2 lp h1
         else bottom

  (** val interval_rem : interval -> nb_interval -> interval **)

  let interval_rem =
    rem_split_divisor
 end

(** val rem_min_fuel : int **)

let rem_min_fuel =
  Private.rem_min_fuel

(** val interval_rem : interval -> nb_interval -> interval **)

let interval_rem =
  Private.interval_rem
