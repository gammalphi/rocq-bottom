open KnownBits
open Quadrivalent

module Private =
 struct
  (** val kb_unknown_w : int -> must0_must1 -> Z.t **)

  let kb_unknown_w w kb =
    Z.logand (unknown_bits kb) ((fun k -> Z.pred (Z.shift_left Z.one k)) w)

  (** val kb_value_w : int -> must0_must1 -> Z.t **)

  let kb_value_w w kb =
    Z.logand kb.must1 ((fun k -> Z.pred (Z.shift_left Z.one k)) w)

  (** val mul_depth : int -> int **)

  let mul_depth w =
    Z.log2 (Z.max Z.one (Z.pred ((fun x -> Z.shift_left x 1) (Z.of_int w))))

  (** val reverse_bits : int -> Z.t -> Z.t **)

  let reverse_bits w x =
    (fun n f a -> let r = ref a in for i = 0 to n - 1 do r := f i !r done; !r)
      w (fun i acc ->
      if Z.testbit x i
      then Z.succ ((fun x -> Z.shift_left x 1) acc)
      else (fun x -> Z.shift_left x 1) acc) Z.zero

  type mul_width = { width : int; ones : Z.t; depth : int }

  (** val ones : mul_width -> Z.t **)

  let ones m =
    m.ones

  (** val depth : mul_width -> int **)

  let depth m =
    m.depth

  (** val mul_width_of : int -> mul_width **)

  let mul_width_of w =
    { width = w; ones = ((fun k -> Z.pred (Z.shift_left Z.one k)) w); depth =
      (mul_depth w) }

  (** val packed_col : mul_width -> Z.t -> Z.t -> int -> int **)

  let packed_col kw rx y shift =
    let bits = Z.logand (Z.logand (Z.shift_right rx shift) y) kw.ones in
    Z.popcount bits

  (** val recent_columns : mul_width -> Z.t -> Z.t -> int -> int -> Z.t **)

  let recent_columns kw rx y shift d =
    let lo =
      (fun (a:int) -> if a < max_int then a + 1 else failwith "InBits.succ: overflow")
        shift
    in
    (fun lo hi f a -> let r = ref a in for i = lo to hi - 1 do r := f i !r done; !r)
      lo
      ((fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
        lo d)
      (fun j acc ->
      Z.add ((fun x -> Z.shift_left x 1) acc)
        (Z.of_int (packed_col kw rx y j)))
      Z.zero

  (** val fast_block : mul_width -> Z.t -> Z.t -> Z.t -> int -> int -> Z.t **)

  let fast_block kw x rx y k shift =
    let d = Int.min k kw.depth in
    let recent = recent_columns kw rx y shift d in
    let mask = (fun k -> Z.pred (Z.shift_left Z.one k)) d in
    let residue = Z.logand (Z.shift_right (Z.mul x y) ((-) k d)) mask in
    let wrapped = Z.lt residue (Z.logand recent mask) in
    Z.sub
      (Z.add (Z.shift_right recent d) (if wrapped then Z.one else Z.zero))
      (Z.of_int (packed_col kw rx y shift))

  type mul_operand = { unknown : Z.t; known1 : Z.t; unknown_rev : Z.t;
                       known1_rev : Z.t; unknown_hi : Z.t; known1_hi : 
                       Z.t }

  (** val unknown : mul_operand -> Z.t **)

  let unknown m =
    m.unknown

  (** val known1 : mul_operand -> Z.t **)

  let known1 m =
    m.known1

  (** val unknown_rev : mul_operand -> Z.t **)

  let unknown_rev m =
    m.unknown_rev

  (** val known1_rev : mul_operand -> Z.t **)

  let known1_rev m =
    m.known1_rev

  (** val unknown_hi : mul_operand -> Z.t **)

  let unknown_hi m =
    m.unknown_hi

  (** val known1_hi : mul_operand -> Z.t **)

  let known1_hi m =
    m.known1_hi

  (** val mul_operand_of : int -> must0_must1 -> mul_operand **)

  let mul_operand_of w kb =
    let m = kb_unknown_w w kb in
    let v = kb_value_w w kb in
    { unknown = m; known1 = v; unknown_rev = (reverse_bits w m); known1_rev =
    (reverse_bits w v); unknown_hi =
    ((fun x -> Z.shift_right x 1)
      (Z.mul m ((fun k -> Z.shift_left Z.one k) w)));
    known1_hi =
    ((fun x -> Z.shift_right x 1)
      (Z.mul v ((fun k -> Z.shift_left Z.one k) w))) }

  type mul_extremes = { min2 : Z.t; min1 : Z.t; max2 : Z.t; max1 : Z.t;
                        min2_rev : Z.t; max2_rev : Z.t }

  (** val min2 : mul_extremes -> Z.t **)

  let min2 m =
    m.min2

  (** val min1 : mul_extremes -> Z.t **)

  let min1 m =
    m.min1

  (** val max2 : mul_extremes -> Z.t **)

  let max2 m =
    m.max2

  (** val max1 : mul_extremes -> Z.t **)

  let max1 m =
    m.max1

  (** val min2_rev : mul_extremes -> Z.t **)

  let min2_rev m =
    m.min2_rev

  (** val max2_rev : mul_extremes -> Z.t **)

  let max2_rev m =
    m.max2_rev

  (** val fill : mul_operand -> Z.t -> Z.t -> Z.t **)

  let fill a pm target =
    Z.logor a.known1 (Z.logand (Z.logand a.unknown (Z.lognot pm)) target)

  (** val fill_rev : mul_operand -> Z.t -> Z.t -> Z.t **)

  let fill_rev a pm target =
    Z.logor a.known1_rev
      (Z.logand (Z.logand a.unknown_rev (Z.lognot pm)) target)

  (** val kb_mul_config :
      mul_operand -> mul_operand -> int -> int -> mul_extremes option **)

  let kb_mul_config a2 a1 k shift =
    let bms = Z.shift_right a1.unknown_rev shift in
    let da = Z.logand a2.unknown bms in
    if Z.equal da Z.zero
    then let avs = Z.shift_right a2.known1_rev shift in
         let ams = Z.shift_right a2.unknown_rev shift in
         let bvs = Z.shift_right a1.known1_rev shift in
         let rbms = Z.shift_right a1.unknown_hi k in
         let rbvs = Z.shift_right a1.known1_hi k in
         Some { min2 = (fill a2 bms bvs); min1 = (fill a1 ams avs); max2 =
         (fill a2 bms (Z.lognot bvs)); max1 = (fill a1 ams (Z.lognot avs));
         min2_rev = (fill_rev a2 rbms rbvs); max2_rev =
         (fill_rev a2 rbms (Z.lognot rbvs)) }
    else if Z.equal (Z.logand da (Z.pred da)) Z.zero
         then let avs = Z.shift_right a2.known1_rev shift in
              let ams = Z.shift_right a2.unknown_rev shift in
              let bvs = Z.shift_right a1.known1_rev shift in
              let rbms = Z.shift_right a1.unknown_hi k in
              let rbvs = Z.shift_right a1.known1_hi k in
              let amin0 = fill a2 bms bvs in
              let amax0 = fill a2 bms (Z.lognot bvs) in
              let bmin0 = fill a1 ams avs in
              let bmax0 = fill a1 ams (Z.lognot avs) in
              let db = Z.logand a1.unknown ams in
              let alpha_min =
                Z.logand (Z.mul bmin0 da)
                  ((fun k -> Z.pred (Z.shift_left Z.one k)) k)
              in
              let beta_min =
                Z.logand (Z.mul amin0 db)
                  ((fun k -> Z.pred (Z.shift_left Z.one k)) k)
              in
              let le_min =
                Z.leq (Z.add alpha_min beta_min)
                  ((fun k -> Z.shift_left Z.one k) k)
              in
              let alpha_max =
                Z.logand (Z.mul bmax0 da)
                  ((fun k -> Z.pred (Z.shift_left Z.one k)) k)
              in
              let beta_max =
                Z.logand (Z.mul amax0 db)
                  ((fun k -> Z.pred (Z.shift_left Z.one k)) k)
              in
              let le_max = Z.leq beta_max alpha_max in
              let ramin0 = fill_rev a2 rbms rbvs in
              let ramax0 = fill_rev a2 rbms (Z.lognot rbvs) in
              let rda = Z.logand a2.unknown_rev rbms in
              Some { min2 = (if le_min then Z.logor amin0 da else amin0);
              min1 = (if le_min then Z.logor bmin0 db else bmin0); max2 =
              (if le_max then Z.logor amax0 da else amax0); max1 =
              (if le_max then bmax0 else Z.logor bmax0 db); min2_rev =
              (if le_min then Z.logor ramin0 rda else ramin0); max2_rev =
              (if le_max then Z.logor ramax0 rda else ramax0) }
         else None

  (** val kb_mul_bit :
      mul_width -> mul_operand -> mul_operand -> int -> int -> quadrivalent **)

  let kb_mul_bit kw a2 a1 k shift =
    match kb_mul_config a2 a1 k shift with
    | Some e ->
      let zmin = fast_block kw e.min2 e.min2_rev e.min1 k shift in
      let zmax = fast_block kw e.max2 e.max2_rev e.max1 k shift in
      if Z.equal zmin zmax then singleton (Z.testbit zmin 0) else QTop
    | None -> QTop

  (** val kb_or_mask : must0_must1 -> Z.t -> quadrivalent -> must0_must1 **)

  let kb_or_mask kb m = function
  | QBottom -> { must0 = kb.must0; must1 = (Z.logor kb.must1 m) }
  | QTrue -> { must0 = (Z.logor kb.must0 m); must1 = (Z.logor kb.must1 m) }
  | QFalse -> kb
  | QTop -> { must0 = (Z.logor kb.must0 m); must1 = kb.must1 }

  (** val kb_mul_w : int -> must0_must1 -> must0_must1 -> must0_must1 **)

  let kb_mul_w w a2 a1 =
    let o2 = mul_operand_of w a2 in
    let o1 = mul_operand_of w a1 in
    let kw = mul_width_of w in
    (fun n f a -> let r = ref a in for i = 0 to n - 1 do r := f i (n - 1 - i) !r done; !r)
      w (fun k shift acc ->
      kb_or_mask acc ((fun k -> Z.shift_left Z.one k) k)
        (kb_mul_bit kw o2 o1 k shift))
      { must0 = Z.zero; must1 = Z.zero }

  (** val tail : must0_must1 -> quadrivalent **)

  let tail kb =
    to_quadrivalent (Z.lt kb.must0 Z.zero) (Z.leq Z.zero kb.must1)

  (** val mask_start : Z.t -> int **)

  let mask_start m =
    Z.numbits (Z.add (Z.max (Z.abs m) (Z.abs (Z.lognot m))) Z.one)

  (** val tail_start : must0_must1 -> int **)

  let tail_start kb =
    Int.max (mask_start kb.must0) (mask_start kb.must1)

  (** val mixed_tail : must0_must1 -> quadrivalent **)

  let mixed_tail nonneg =
    if Z.equal nonneg.must1 Z.zero then QTop else QTrue

  (** val mul_tail : must0_must1 -> must0_must1 -> quadrivalent **)

  let mul_tail a2 a1 =
    match tail a2 with
    | QTrue ->
      (match tail a1 with
       | QTrue -> QFalse
       | QFalse -> mixed_tail a1
       | _ -> QTop)
    | QFalse ->
      (match tail a1 with
       | QBottom -> QTop
       | QTrue -> mixed_tail a2
       | x -> x)
    | _ -> QTop

  (** val is_zero : must0_must1 -> bool **)

  let is_zero kb =
    Z.equal kb.must0 Z.zero

  (** val kb_mul : must0_must1 -> must0_must1 -> must0_must1 **)

  let kb_mul a2 a1 =
    if (||) (is_zero a2) (is_zero a1)
    then KnownBits.singleton Z.zero
    else let w =
           (fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
             ((fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
               (tail_start a2) (tail_start a1))
             2
         in
         kb_or_mask (kb_mul_w w a2 a1)
           (Z.lognot ((fun k -> Z.pred (Z.shift_left Z.one k)) w))
           (mul_tail a2 a1)
 end

(** val kb_mul : must0_must1 -> must0_must1 -> must0_must1 **)

let kb_mul =
  Private.kb_mul
