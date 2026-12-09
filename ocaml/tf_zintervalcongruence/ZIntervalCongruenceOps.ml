open AbstractionCombination
open BitwiseOps
open Quadrivalent
open QuadrivalentOps
open ZCongruence
open ZCongruenceOps
open ZInterval
open ZIntervalCongruence
open ZIntervalOps

(** val add_raw : t -> t -> t **)

let add_raw a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in ((interval_add i2 i1), (cong_add c2 c1))

(** val sub_raw : t -> t -> t **)

let sub_raw a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in ((interval_sub i2 i1), (cong_sub c2 c1))

(** val mul_raw : t -> t -> t **)

let mul_raw a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in ((interval_mul i2 i1), (cong_mul c2 c1))

(** val eqb_raw : t -> t -> quadrivalent **)

let eqb_raw a2 a1 =
  if disjointb a2 a1
  then QFalse
  else (match is_singleton (fst a2) with
        | Some _ ->
          (match is_singleton (fst a1) with
           | Some _ -> QTrue
           | None -> QTop)
        | None -> QTop)

(** val leb_raw : t -> t -> quadrivalent **)

let leb_raw a2 a1 =
  interval_leb (fst a2) (fst a1)

(** val ltb_raw : t -> t -> quadrivalent **)

let ltb_raw a2 a1 =
  abs_negb (leb_raw a1 a2)

(** val lor_shift : Z.t -> Z.t -> int **)

let lor_shift m2 m1 =
  let g = Z.gcd m2 m1 in if Z.lt Z.zero g then Z.trailing_zeros g else 1

(** val bound_shiftr : int -> Z.t WithTop.with_top -> Z.t WithTop.with_top **)

let bound_shiftr k = function
| WithTop.Top -> WithTop.Top
| WithTop.NotTop z -> WithTop.NotTop (Z.shift_right z k)

(** val bound_scale :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top **)

let bound_scale t0 c = function
| WithTop.Top -> WithTop.Top
| WithTop.NotTop z -> WithTop.NotTop (Z.add (Z.mul t0 z) c)

(** val itv_shiftr : int -> interval -> interval **)

let itv_shiftr k i =
  ((bound_shiftr k (fst i)), (bound_shiftr k (snd i)))

(** val itv_scale : Z.t -> Z.t -> interval -> interval **)

let itv_scale t0 c i =
  ((bound_scale t0 c (fst i)), (bound_scale t0 c (snd i)))

(** val lor_raw : t -> t -> t **)

let lor_raw a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in
  let (r2, m2) = c2 in
  let (r1, m1) = c1 in
  let t0 = (fun k -> Z.shift_left Z.one k) (lor_shift m2 m1) in
  let c = Z.logor (Z.erem r2 t0) (Z.erem r1 t0) in
  ((itv_scale t0 c
     (interval_lor (itv_shiftr (lor_shift m2 m1) i2)
       (itv_shiftr (lor_shift m2 m1) i1))),
  (c, t0))

(** val cong_lnot : zcongruence -> zcongruence **)

let cong_lnot = function
| (r, m) -> ((Z.lognot r), m)

(** val zic_lnot : t -> t **)

let zic_lnot = function
| (i, c) -> ((interval_lnot i), (cong_lnot c))

(** val land_raw : t -> t -> t **)

let land_raw a2 a1 =
  zic_lnot (lor_raw (zic_lnot a2) (zic_lnot a1))

(** val lxor_raw : t -> t -> t **)

let lxor_raw a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in
  let (r2, m2) = c2 in
  let (r1, m1) = c1 in
  let t0 = (fun k -> Z.shift_left Z.one k) (lor_shift m2 m1) in
  let c = Z.logxor (Z.erem r2 t0) (Z.erem r1 t0) in
  ((itv_scale t0 c
     (interval_lxor (itv_shiftr (lor_shift m2 m1) i2)
       (itv_shiftr (lor_shift m2 m1) i1))),
  (c, t0))

(** val const_block : t -> t -> (Z.t * Z.t) option **)

let const_block a2 a1 =
  match is_singleton (fst a1) with
  | Some n ->
    if Z.equal n Z.zero
    then None
    else let (w, w0) = fst a2 in
         (match w with
          | WithTop.Top -> None
          | WithTop.NotTop l2 ->
            (match w0 with
             | WithTop.Top -> None
             | WithTop.NotTop h2 ->
               if Z.equal (Z.div l2 n) (Z.div h2 n)
               then Some (n, (Z.div l2 n))
               else None))
  | None -> None

(** val narrow_divb : t -> t -> bool **)

let narrow_divb a2 a1 =
  let (w, w0) = fst a2 in
  (match w with
   | WithTop.Top -> false
   | WithTop.NotTop l2 ->
     (match w0 with
      | WithTop.Top -> false
      | WithTop.NotTop h2 ->
        (match itv_abs_min (fst a1) with
         | Some b -> (&&) (Z.lt (Z.abs l2) b) (Z.lt (Z.abs h2) b)
         | None -> false)))

(** val itv_positive_or_zerob : interval -> bool **)

let itv_positive_or_zerob i =
  match fst i with
  | WithTop.Top -> false
  | WithTop.NotTop l -> Z.leq Z.zero l

(** val itv_negative_or_zerob : interval -> bool **)

let itv_negative_or_zerob i =
  match snd i with
  | WithTop.Top -> false
  | WithTop.NotTop h -> Z.leq h Z.zero

(** val const_residue : t -> t -> Z.t option **)

let const_residue a2 a1 =
  match is_singleton (fst a1) with
  | Some n ->
    if Z.equal n Z.zero
    then None
    else if not (Z.divisible (snd (snd a2)) (Z.abs n))
         then None
         else if itv_positive_or_zerob (fst a2)
              then Some (Z.erem (fst (snd a2)) (Z.abs n))
              else if itv_negative_or_zerob (fst a2)
                   then Some (Z.neg (Z.erem (Z.neg (fst (snd a2))) (Z.abs n)))
                   else None
  | None -> None

(** val rem_itv_envelope : t -> t -> interval **)

let rem_itv_envelope a2 a1 =
  match const_block a2 a1 with
  | Some p -> let (n, q) = p in itv_add_const (Z.neg (Z.mul n q)) (fst a2)
  | None ->
    if narrow_divb a2 a1
    then fst a2
    else (match const_residue a2 a1 with
          | Some rho -> ZInterval.singleton rho
          | None -> (WithTop.Top, WithTop.Top))

(** val divisor_trivialb_nb : t -> bool **)

let divisor_trivialb_nb a1 =
  let (w, w0) = fst a1 in
  (match w with
   | WithTop.Top -> false
   | WithTop.NotTop l ->
     (match w0 with
      | WithTop.Top -> false
      | WithTop.NotTop h -> (&&) (Z.equal l Z.zero) (Z.equal h Z.zero)))

(** val rem_cong : zcongruence -> zcongruence -> zcongruence **)

let rem_cong g2 g1 =
  let (r2, m2) = g2 in let (r1, m1) = g1 in (r2, (Z.gcd m2 (Z.gcd r1 m1)))

(** val rem_raw : t -> t -> t **)

let rem_raw a2 a1 =
  ((rem_itv_envelope a2 a1), (rem_cong (snd a2) (snd a1)))

(** val interval_quot_tot : interval -> interval -> interval **)

let interval_quot_tot i2 i1 =
  if non_bottomb i1 then interval_quot i2 i1 else ZInterval.bottom

(** val divisor_strictly_negative_half : t -> t **)

let divisor_strictly_negative_half a1 =
  reduce
    ((ZInterval.meet (fst a1) (WithTop.Top, (WithTop.NotTop (Z.neg Z.one)))),
    (snd a1))

(** val divisor_strictly_positive_half : t -> t **)

let divisor_strictly_positive_half a1 =
  reduce ((ZInterval.meet (fst a1) ((WithTop.NotTop Z.one), WithTop.Top)),
    (snd a1))

(** val quot_itv_envelope : t -> t -> interval **)

let quot_itv_envelope a2 a1 =
  join_possibly_bottom
    (interval_quot_tot (fst a2) (fst (divisor_strictly_negative_half a1)))
    (interval_quot_tot (fst a2) (fst (divisor_strictly_positive_half a1)))

(** val quot_cong : zcongruence -> zcongruence -> zcongruence **)

let quot_cong g2 g1 =
  match cong_quot g2 g1 with
  | WithBottom.Bot -> ZCongruence.singleton Z.zero
  | WithBottom.NotBot g -> g

type dividend_part = { part_base : Z.t; part_modulus : Z.t;
                       part_steps : Z.t option; part_neg : bool }

(** val single_part : Z.t -> dividend_part **)

let single_part z =
  if Z.lt z Z.zero
  then { part_base = (Z.neg z); part_modulus = Z.zero; part_steps = (Some
         Z.zero); part_neg = true }
  else { part_base = z; part_modulus = Z.zero; part_steps = (Some Z.zero);
         part_neg = false }

(** val dividend_parts : t -> dividend_part option * dividend_part option **)

let dividend_parts = function
| (i, z) ->
  let (lo, hi) = i in
  let (r, m) = z in
  if Z.lt Z.zero m
  then let hn =
         high_bound_reduce_z
           (match hi with
            | WithTop.Top -> Z.neg Z.one
            | WithTop.NotTop h -> Z.min (Z.neg Z.one) h)
           r m
       in
       let lp =
         low_bound_reduce_z
           (match lo with
            | WithTop.Top -> Z.zero
            | WithTop.NotTop l -> Z.max Z.zero l)
           r m
       in
       ((match lo with
         | WithTop.Top ->
           Some { part_base = (Z.neg hn); part_modulus = m; part_steps =
             None; part_neg = true }
         | WithTop.NotTop l ->
           if Z.leq l hn
           then Some { part_base = (Z.neg hn); part_modulus = m; part_steps =
                  (Some (Z.fdiv (Z.sub hn l) m)); part_neg = true }
           else None),
       (match hi with
        | WithTop.Top ->
          Some { part_base = lp; part_modulus = m; part_steps = None;
            part_neg = false }
        | WithTop.NotTop h ->
          if Z.leq lp h
          then Some { part_base = lp; part_modulus = m; part_steps = (Some
                 (Z.fdiv (Z.sub h lp) m)); part_neg = false }
          else None))
  else if Z.lt r Z.zero
       then ((Some (single_part r)), None)
       else (None, (Some (single_part r)))

(** val magnitude_quot_modulus : Z.t -> Z.t -> Z.t -> Z.t option -> Z.t **)

let magnitude_quot_modulus ab m ad j =
  let k = Z.fdiv m ad in
  let rho = Z.erem m ad in
  (match j with
   | Some j0 ->
     if Z.equal j0 Z.zero
     then Z.zero
     else let c = Z.fdiv (Z.add (Z.erem ab ad) (Z.mul j0 rho)) ad in
          if Z.equal c Z.zero
          then k
          else if Z.equal c j0 then Z.add k Z.one else Z.one
   | None -> if Z.equal rho Z.zero then k else Z.one)

(** val part_piece : dividend_part -> Z.t -> zcongruence **)

let part_piece p d =
  let ad = Z.abs d in
  let q0 = Z.fdiv p.part_base ad in
  ((if (<>) p.part_neg (Z.lt d Z.zero) then Z.neg q0 else q0),
  (magnitude_quot_modulus p.part_base p.part_modulus ad p.part_steps))

(** val dividend_piece :
    (dividend_part option * dividend_part option) -> Z.t -> zcongruence **)

let dividend_piece parts d =
  let (o, o0) = parts in
  (match o with
   | Some n ->
     (match o0 with
      | Some p -> cong_join (part_piece n d) (part_piece p d)
      | None -> part_piece n d)
   | None -> (match o0 with
              | Some p -> part_piece p d
              | None -> top_cong))

type divisor_walk =
| WalkAt of Z.t * zcongruence option
| Walked of zcongruence option

(** val walkingb : divisor_walk -> bool **)

let walkingb = function
| WalkAt (_, _) -> false
| Walked _ -> true

(** val join_piece : zcongruence option -> zcongruence -> zcongruence **)

let join_piece acc c =
  match acc with
  | Some a -> cong_join a c
  | None -> c

(** val walk_next :
    Z.t -> Z.t -> Z.t -> zcongruence option -> divisor_walk **)

let walk_next s h d acc =
  if Z.equal d h then Walked acc else WalkAt ((Z.add d s), acc)

(** val walk_step :
    (dividend_part option * dividend_part option) -> Z.t -> Z.t ->
    divisor_walk -> divisor_walk **)

let walk_step parts s h w = match w with
| WalkAt (d, acc) ->
  if Z.equal d Z.zero
  then walk_next s h d acc
  else let c = join_piece acc (dividend_piece parts d) in
       if Z.equal (snd c) Z.one
       then Walked (Some c)
       else walk_next s h d (Some c)
| Walked _ -> w

(** val walk_budget : int **)

let walk_budget =
   ((fun a b -> a * 10 + b) 6 4)

(** val walk_fuel : Z.t -> int **)

let walk_fuel m =
  let n = Z.numbits m in
  let n2 =
    (fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
      n n
  in
  (fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
    ((fun (a:int) -> if a < max_int then a + 1 else failwith "InBits.succ: overflow")
      ((fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
        n2 n2))
    walk_budget

(** val divisor_walk_cong :
    (dividend_part option * dividend_part option) -> Z.t -> t -> zcongruence
    option **)

let divisor_walk_cong parts m = function
| (i, c1) ->
  let (w, w0) = i in
  (match w with
   | WithTop.Top -> None
   | WithTop.NotTop l ->
     (match w0 with
      | WithTop.Top -> None
      | WithTop.NotTop h ->
        (match (fun n stop f a -> let r = ref a and i = ref (n - 1) in while !i >= 0 && not (stop !r) do r := f !i !r; i := !i - 1 done; !r)
                 (walk_fuel m) walkingb (fun _ -> walk_step parts (snd c1) h)
                 (WalkAt (l, None)) with
         | WalkAt (_, _) -> None
         | Walked acc -> acc)))

(** val quot_cong_unopt : t -> t -> zcongruence **)

let quot_cong_unopt a2 a1 =
  match divisor_walk_cong (dividend_parts a2) (snd (snd a2)) a1 with
  | Some c -> c
  | None -> quot_cong (snd a2) (snd a1)

(** val quot_raw : t -> t -> t **)

let quot_raw a2 a1 =
  ((quot_itv_envelope a2 a1), (quot_cong_unopt a2 a1))

(** val count_min_witness : t -> Z.t option **)

let count_min_witness a1 =
  match fst (fst a1) with
  | WithTop.Top -> None
  | WithTop.NotTop lz -> Some lz

(** val count_max_witness : t -> Z.t option **)

let count_max_witness a1 =
  match snd (fst a1) with
  | WithTop.Top -> None
  | WithTop.NotTop hz -> Some hz

(** val shiftl_cong : t -> t -> zcongruence **)

let shiftl_cong a2 a1 =
  match count_min_witness a1 with
  | Some k ->
    if (&&) (Z.leq Z.zero k) (Z.leq k (Z.of_int 65536))
    then if Z.leq (snd (snd a1)) (Z.of_int 65536)
         then cong_shiftl_at (snd a2) k (snd (snd a1))
         else cong_shiftl_at_coarse (snd a2) k
    else if Z.leq Z.zero k
         then let (r2, m2) = snd a2 in (Z.zero, (Z.gcd r2 m2))
         else top_cong
  | None -> top_cong

(** val shiftr_cong : t -> t -> zcongruence **)

let shiftr_cong a2 a1 =
  match count_min_witness a1 with
  | Some k ->
    (match count_max_witness a1 with
     | Some h ->
       if (&&) (Z.leq Z.zero h) (Z.leq h (Z.of_int 65536))
       then if (&&) (Z.leq Z.zero k)
                 ((||) (Z.equal k h) (gammab (snd a2) Z.zero))
            then cong_shiftr_at (snd a2) h
            else top_cong
       else top_cong
     | None -> top_cong)
  | None -> top_cong

(** val shiftl_raw : t -> t -> t **)

let shiftl_raw a2 a1 =
  ((interval_shiftl_capped (fst a2) (fst a1)), (shiftl_cong a2 a1))

(** val shiftr_raw : t -> t -> t **)

let shiftr_raw a2 a1 =
  ((interval_shiftr_capped (fst a2) (fst a1)), (shiftr_cong a2 a1))
