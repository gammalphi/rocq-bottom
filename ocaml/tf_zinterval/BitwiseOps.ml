open AbstractionCombination
open ZInterval

module Private =
 struct
  (** val bound_lnot : Z.t WithTop.with_top -> Z.t WithTop.with_top **)

  let bound_lnot = function
  | WithTop.Top -> WithTop.Top
  | WithTop.NotTop z -> WithTop.NotTop (Z.lognot z)

  (** val interval_lnot : interval -> interval **)

  let interval_lnot = function
  | (l, h) -> ((bound_lnot h), (bound_lnot l))

  (** val lower_at : Z.t -> Z.t -> Z.t **)

  let lower_at v pv =
    Z.logor ((fun a b -> Z.logand a (Z.lognot b)) v pv) (Z.pred pv)

  (** val shared_feasible :
      Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> int -> Z.t -> bool **)

  let shared_feasible a b c d bd k pv =
    (&&) (Z.testbit bd k)
      ((||) (Z.leq a (lower_at b pv)) (Z.leq c (lower_at d pv)))

  (** val lor_step : Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> int -> int option **)

  let lor_step a b c d bd k =
    if shared_feasible a b c d bd k ((fun k -> Z.shift_left Z.one k) k)
    then Some k
    else None

  (** val max_lor_aux : int -> Z.t -> Z.t -> Z.t -> Z.t -> int **)

  let max_lor_aux fuel a b c d =
    (fun n f dflt -> let i = ref (n - 1) and r = ref dflt in while !i >= 0 do (match f !i with Some b -> r := b; i := -1 | None -> i := !i - 1) done; !r)
      fuel (lor_step a b c d (Z.logand b d)) 0

  (** val scan_fuel_of : Z.t -> int **)

  let scan_fuel_of s =
    if Z.lt Z.zero s then Z.numbits s else 1

  (** val scan_fuel : Z.t -> Z.t -> int **)

  let scan_fuel b d =
    scan_fuel_of (Z.logor b d)

  (** val max_lor_free : Z.t -> Z.t -> Z.t **)

  let max_lor_free b d =
    let s = Z.logand b d in
    if Z.lt Z.zero s
    then Z.logor (Z.logor b d)
           ((fun k -> Z.pred (Z.shift_left Z.one k)) (Z.log2 s))
    else Z.logor b d

  (** val max_lor : Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lor a b c d =
    if (&&) (Z.equal a Z.zero) (Z.equal c Z.zero)
    then max_lor_free b d
    else let s = Z.logor b d in
         Z.logor s
           ((fun k -> Z.pred (Z.shift_left Z.one k))
             (max_lor_aux (scan_fuel_of s) a b c d))

  (** val lower_b_feasible : Z.t -> Z.t -> Z.t -> int -> Z.t -> bool **)

  let lower_b_feasible a b d k pv =
    (&&) ((&&) (Z.testbit b k) (not (Z.testbit d k)))
      (Z.leq a (lower_at b pv))

  (** val lower_d_feasible : Z.t -> Z.t -> Z.t -> int -> Z.t -> bool **)

  let lower_d_feasible b c d k pv =
    (&&) ((&&) (not (Z.testbit b k)) (Z.testbit d k))
      (Z.leq c (lower_at d pv))

  (** val land_step : Z.t -> Z.t -> Z.t -> Z.t -> int -> Z.t option **)

  let land_step a b c d k =
    let pv = (fun k -> Z.shift_left Z.one k) k in
    if lower_b_feasible a b d k pv
    then Some (Z.logand (lower_at b pv) d)
    else if lower_d_feasible b c d k pv
         then Some (Z.logand b (lower_at d pv))
         else None

  (** val max_land_aux : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_land_aux fuel a b c d =
    (fun n f dflt -> let i = ref (n - 1) and r = ref dflt in while !i >= 0 do (match f !i with Some b -> r := b; i := -1 | None -> i := !i - 1) done; !r)
      fuel (land_step a b c d) (Z.logand b d)

  (** val max_land_free : Z.t -> Z.t -> Z.t **)

  let max_land_free b d =
    let s = Z.logxor b d in
    if Z.lt Z.zero s
    then let p = (fun k -> Z.shift_left Z.one k) (Z.log2 s) in
         if Z.lt d b
         then Z.logand (lower_at b p) d
         else Z.logand b (lower_at d p)
    else Z.logand b d

  (** val max_land : Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_land a b c d =
    if (&&) (Z.equal a Z.zero) (Z.equal c Z.zero)
    then max_land_free b d
    else max_land_aux (scan_fuel b d) a b c d

  (** val wcompl : int -> Z.t -> Z.t **)

  let wcompl k x =
    Z.logxor x ((fun k -> Z.pred (Z.shift_left Z.one k)) k)

  (** val min_lor : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lor k a b c d =
    wcompl k (max_land (wcompl k b) (wcompl k a) (wcompl k d) (wcompl k c))

  (** val lxor_step : Z.t -> Z.t -> int -> (Z.t * Z.t) -> Z.t * Z.t **)

  let lxor_step a c k bd = match bd with
  | (b, d) ->
    if (&&) (Z.testbit b k) (Z.testbit d k)
    then let pv = (fun k -> Z.shift_left Z.one k) k in
         let b' = lower_at b pv in
         if Z.leq a b'
         then (b', d)
         else let d' = lower_at d pv in if Z.leq c d' then (b, d') else bd
    else bd

  (** val max_lxor_aux : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t * Z.t **)

  let max_lxor_aux fuel a b c d =
    (fun n f a -> let r = ref a in for i = n - 1 downto 0 do r := f i !r done; !r)
      fuel (lxor_step a c) (b, d)

  (** val max_lxor : Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lxor a b c d =
    let (b', d') = max_lxor_aux (scan_fuel b d) a b c d in Z.logxor b' d'

  (** val min_lxor : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lxor k a b c d =
    wcompl k (max_lxor (wcompl k b) (wcompl k a) c d)

  (** val qoff : int -> Z.t -> Z.t **)

  let qoff w a =
    if Z.leq Z.zero a then Z.zero else (fun k -> Z.shift_left Z.one k) w

  (** val max_lor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lor_q w a b c d =
    Z.sub
      (max_lor (Z.add a (qoff w a)) (Z.add b (qoff w a)) (Z.add c (qoff w c))
        (Z.add d (qoff w c)))
      (Z.max (qoff w a) (qoff w c))

  (** val min_lor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lor_q w a b c d =
    Z.sub
      (min_lor w (Z.add a (qoff w a)) (Z.add b (qoff w a))
        (Z.add c (qoff w c)) (Z.add d (qoff w c)))
      (Z.max (qoff w a) (qoff w c))

  (** val xoff : int -> Z.t -> Z.t -> Z.t **)

  let xoff w a c =
    Z.logxor (qoff w a) (qoff w c)

  (** val max_lxor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lxor_q w a b c d =
    Z.sub
      (max_lxor (Z.add a (qoff w a)) (Z.add b (qoff w a))
        (Z.add c (qoff w c)) (Z.add d (qoff w c)))
      (xoff w a c)

  (** val min_lxor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lxor_q w a b c d =
    Z.sub
      (min_lxor w (Z.add a (qoff w a)) (Z.add b (qoff w a))
        (Z.add c (qoff w c)) (Z.add d (qoff w c)))
      (xoff w a c)

  (** val split_quadrant :
      ('a1 -> 'a1 -> 'a1) -> (int -> Z.t -> Z.t -> Z.t -> Z.t -> 'a1) -> int
      -> Z.t -> Z.t -> Z.t -> Z.t -> 'a1 **)

  let split_quadrant join q w a b c d =
    if Z.lt d Z.zero
    then q w a b c d
    else if Z.leq Z.zero c
         then q w a b c d
         else join (q w a b c (Z.neg Z.one)) (q w a b Z.zero d)

  (** val split_fin :
      ('a1 -> 'a1 -> 'a1) -> (int -> Z.t -> Z.t -> Z.t -> Z.t -> 'a1) -> int
      -> Z.t -> Z.t -> Z.t -> Z.t -> 'a1 **)

  let split_fin join r w a b c d =
    if Z.lt b Z.zero
    then r w a b c d
    else if Z.leq Z.zero a
         then r w a b c d
         else join (r w a (Z.neg Z.one) c d) (r w Z.zero b c d)

  (** val min_lor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lor_r w a b c d =
    split_quadrant Z.min min_lor_q w a b c d

  (** val max_lor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lor_r w a b c d =
    split_quadrant Z.max max_lor_q w a b c d

  (** val min_lor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lor_fin w a b c d =
    split_fin Z.min min_lor_r w a b c d

  (** val max_lor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lor_fin w a b c d =
    split_fin Z.max max_lor_r w a b c d

  (** val min_lxor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lxor_r w a b c d =
    split_quadrant Z.min min_lxor_q w a b c d

  (** val max_lxor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lxor_r w a b c d =
    split_quadrant Z.max max_lxor_q w a b c d

  (** val min_lxor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let min_lxor_fin w a b c d =
    split_fin Z.min min_lxor_r w a b c d

  (** val max_lxor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let max_lxor_fin w a b c d =
    split_fin Z.max max_lxor_r w a b c d

  (** val bound_absmax : Z.t WithTop.with_top -> Z.t **)

  let bound_absmax = function
  | WithTop.Top -> Z.zero
  | WithTop.NotTop z -> Z.abs z

  (** val bitw_exp : interval -> interval -> int **)

  let bitw_exp i2 i1 =
    Z.numbits
      (Z.add
        (Z.add
          (Z.add (Z.add (bound_absmax (fst i2)) (bound_absmax (snd i2)))
            (bound_absmax (fst i1)))
          (bound_absmax (snd i1)))
        Z.one)

  (** val trunc_lo : int -> Z.t WithTop.with_top -> Z.t **)

  let trunc_lo p = function
  | WithTop.Top -> Z.neg ((fun k -> Z.shift_left (Z.of_int 2) k) p)
  | WithTop.NotTop z -> z

  (** val trunc_hi : int -> Z.t WithTop.with_top -> Z.t **)

  let trunc_hi p = function
  | WithTop.Top -> Z.sub ((fun k -> Z.shift_left (Z.of_int 2) k) p) Z.one
  | WithTop.NotTop z -> z

  (** val bitw_interval :
      (int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t) -> (int -> Z.t -> Z.t -> Z.t
      -> Z.t -> Z.t) -> (interval -> interval -> bool) -> (interval ->
      interval -> bool) -> interval -> interval -> interval **)

  let bitw_interval min_fin max_fin low_top high_top i2 i1 =
    let lo = low_top i2 i1 in
    let hi = high_top i2 i1 in
    if (&&) lo hi
    then itv_top
    else let p = bitw_exp i2 i1 in
         let w =
           (fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
             p 2
         in
         let a = trunc_lo p (fst i2) in
         let b = trunc_hi p (snd i2) in
         let c = trunc_lo p (fst i1) in
         let d = trunc_hi p (snd i1) in
         ((if lo then WithTop.Top else WithTop.NotTop (min_fin w a b c d)),
         (if hi then WithTop.Top else WithTop.NotTop (max_fin w a b c d)))

  (** val bound_topb : Z.t WithTop.with_top -> bool **)

  let bound_topb = function
  | WithTop.Top -> true
  | WithTop.NotTop _ -> false

  (** val itv_nnb : interval -> bool **)

  let itv_nnb i =
    match snd i with
    | WithTop.Top -> true
    | WithTop.NotTop h -> Z.leq Z.zero h

  (** val lor_low_top : interval -> interval -> bool **)

  let lor_low_top i2 i1 =
    (||)
      ((||) ((&&) (bound_topb (fst i2)) (itv_nnb i1))
        ((&&) (bound_topb (fst i1)) (itv_nnb i2)))
      ((&&) (bound_topb (fst i2)) (bound_topb (fst i1)))

  (** val lor_high_top : interval -> interval -> bool **)

  let lor_high_top i2 i1 =
    (&&) ((&&) (itv_nnb i2) (itv_nnb i1))
      ((||) (bound_topb (snd i2)) (bound_topb (snd i1)))

  (** val interval_lor : interval -> interval -> interval **)

  let interval_lor i2 i1 =
    bitw_interval min_lor_fin max_lor_fin lor_low_top lor_high_top i2 i1

  (** val interval_land : interval -> interval -> interval **)

  let interval_land i2 i1 =
    interval_lnot (interval_lor (interval_lnot i2) (interval_lnot i1))

  (** val itv_negb : interval -> bool **)

  let itv_negb i =
    match fst i with
    | WithTop.Top -> true
    | WithTop.NotTop l -> Z.lt l Z.zero

  (** val lxor_high_top : interval -> interval -> bool **)

  let lxor_high_top i2 i1 =
    (||)
      ((||)
        ((||) ((&&) (bound_topb (snd i2)) (itv_nnb i1))
          ((&&) (bound_topb (snd i1)) (itv_nnb i2)))
        ((&&) (bound_topb (fst i2)) (itv_negb i1)))
      ((&&) (bound_topb (fst i1)) (itv_negb i2))

  (** val lxor_low_top : interval -> interval -> bool **)

  let lxor_low_top i2 i1 =
    (||)
      ((||)
        ((||) ((&&) (bound_topb (snd i2)) (itv_negb i1))
          ((&&) (bound_topb (snd i1)) (itv_negb i2)))
        ((&&) (bound_topb (fst i2)) (itv_nnb i1)))
      ((&&) (bound_topb (fst i1)) (itv_nnb i2))

  (** val interval_lxor : interval -> interval -> interval **)

  let interval_lxor i2 i1 =
    bitw_interval min_lxor_fin max_lxor_fin lxor_low_top lxor_high_top i2 i1
 end

(** val interval_lnot : interval -> interval **)

let interval_lnot =
  Private.interval_lnot

(** val qoff : int -> Z.t -> Z.t **)

let qoff =
  Private.qoff

(** val bound_absmax : Z.t WithTop.with_top -> Z.t **)

let bound_absmax =
  Private.bound_absmax

(** val bitw_exp : interval -> interval -> int **)

let bitw_exp =
  Private.bitw_exp

(** val interval_lor : interval -> interval -> interval **)

let interval_lor =
  Private.interval_lor

(** val interval_land : interval -> interval -> interval **)

let interval_land =
  Private.interval_land

(** val interval_lxor : interval -> interval -> interval **)

let interval_lxor =
  Private.interval_lxor
