open AbstractionCombination
open BitAutomatonOps
open BitwiseOps
open ZInterval

module Private =
 struct
  (** val dual_op : (bool -> bool -> bool) -> bool -> bool -> bool **)

  let dual_op op b2 b1 =
    not (op (not b2) (not b1))

  (** val signed_table :
      (bool -> bool -> bool) -> int -> int -> bool -> bool -> bool **)

  let signed_table op m k =
    if (fun (a:int) (b:int) -> a = b) k m then dual_op op else op

  type coq_BitWin = { w_lo2 : Z.t; w_hi2 : Z.t; w_may2 : Z.t; w_mst2 : 
                      Z.t; w_lo1 : Z.t; w_hi1 : Z.t; w_may1 : Z.t;
                      w_mst1 : Z.t; w_lo0 : Z.t; w_hi0 : Z.t; w_may0 : 
                      Z.t; w_mst0 : Z.t }

  (** val w_lo2 : coq_BitWin -> Z.t **)

  let w_lo2 b =
    b.w_lo2

  (** val w_hi2 : coq_BitWin -> Z.t **)

  let w_hi2 b =
    b.w_hi2

  (** val w_may2 : coq_BitWin -> Z.t **)

  let w_may2 b =
    b.w_may2

  (** val w_mst2 : coq_BitWin -> Z.t **)

  let w_mst2 b =
    b.w_mst2

  (** val w_lo1 : coq_BitWin -> Z.t **)

  let w_lo1 b =
    b.w_lo1

  (** val w_hi1 : coq_BitWin -> Z.t **)

  let w_hi1 b =
    b.w_hi1

  (** val w_may1 : coq_BitWin -> Z.t **)

  let w_may1 b =
    b.w_may1

  (** val w_mst1 : coq_BitWin -> Z.t **)

  let w_mst1 b =
    b.w_mst1

  (** val w_lo0 : coq_BitWin -> Z.t **)

  let w_lo0 b =
    b.w_lo0

  (** val w_hi0 : coq_BitWin -> Z.t **)

  let w_hi0 b =
    b.w_hi0

  (** val w_may0 : coq_BitWin -> Z.t **)

  let w_may0 b =
    b.w_may0

  (** val w_mst0 : coq_BitWin -> Z.t **)

  let w_mst0 b =
    b.w_mst0

  type coq_BitDigits = { d_lo2 : bool; d_hi2 : bool; d_may2 : bool;
                         d_mst2 : bool; d_lo1 : bool; d_hi1 : bool;
                         d_may1 : bool; d_mst1 : bool; d_lo0 : bool;
                         d_hi0 : bool; d_may0 : bool; d_mst0 : bool }

  (** val d_lo2 : coq_BitDigits -> bool **)

  let d_lo2 b =
    b.d_lo2

  (** val d_hi2 : coq_BitDigits -> bool **)

  let d_hi2 b =
    b.d_hi2

  (** val d_may2 : coq_BitDigits -> bool **)

  let d_may2 b =
    b.d_may2

  (** val d_mst2 : coq_BitDigits -> bool **)

  let d_mst2 b =
    b.d_mst2

  (** val d_lo1 : coq_BitDigits -> bool **)

  let d_lo1 b =
    b.d_lo1

  (** val d_hi1 : coq_BitDigits -> bool **)

  let d_hi1 b =
    b.d_hi1

  (** val d_may1 : coq_BitDigits -> bool **)

  let d_may1 b =
    b.d_may1

  (** val d_mst1 : coq_BitDigits -> bool **)

  let d_mst1 b =
    b.d_mst1

  (** val d_lo0 : coq_BitDigits -> bool **)

  let d_lo0 b =
    b.d_lo0

  (** val d_hi0 : coq_BitDigits -> bool **)

  let d_hi0 b =
    b.d_hi0

  (** val d_may0 : coq_BitDigits -> bool **)

  let d_may0 b =
    b.d_may0

  (** val d_mst0 : coq_BitDigits -> bool **)

  let d_mst0 b =
    b.d_mst0

  (** val wdigits : coq_BitWin -> int -> coq_BitDigits **)

  let wdigits w k =
    { d_lo2 = (Z.testbit w.w_lo2 k); d_hi2 = (Z.testbit w.w_hi2 k); d_may2 =
      (Z.testbit w.w_may2 k); d_mst2 = (Z.testbit w.w_mst2 k); d_lo1 =
      (Z.testbit w.w_lo1 k); d_hi1 = (Z.testbit w.w_hi1 k); d_may1 =
      (Z.testbit w.w_may1 k); d_mst1 = (Z.testbit w.w_mst1 k); d_lo0 =
      (Z.testbit w.w_lo0 k); d_hi0 = (Z.testbit w.w_hi0 k); d_may0 =
      (Z.testbit w.w_may0 k); d_mst0 = (Z.testbit w.w_mst0 k) }

  type coq_BitFlags = { f2_lo : bool; f2_hi : bool; f1_lo : bool;
                        f1_hi : bool; f0_lo : bool; f0_hi : bool }

  (** val f2_lo : coq_BitFlags -> bool **)

  let f2_lo b =
    b.f2_lo

  (** val f2_hi : coq_BitFlags -> bool **)

  let f2_hi b =
    b.f2_hi

  (** val f1_lo : coq_BitFlags -> bool **)

  let f1_lo b =
    b.f1_lo

  (** val f1_hi : coq_BitFlags -> bool **)

  let f1_hi b =
    b.f1_hi

  (** val f0_lo : coq_BitFlags -> bool **)

  let f0_lo b =
    b.f0_lo

  (** val f0_hi : coq_BitFlags -> bool **)

  let f0_hi b =
    b.f0_hi

  (** val bitflags_init : coq_BitFlags **)

  let bitflags_init =
    { f2_lo = true; f2_hi = true; f1_lo = true; f1_hi = true; f0_lo = true;
      f0_hi = true }

  (** val flags_eqb : coq_BitFlags -> coq_BitFlags -> bool **)

  let flags_eqb s1 s2 =
    (&&)
      ((&&)
        ((&&)
          ((&&) ((&&) ((=) s1.f2_lo s2.f2_lo) ((=) s1.f2_hi s2.f2_hi))
            ((=) s1.f1_lo s2.f1_lo))
          ((=) s1.f1_hi s2.f1_hi))
        ((=) s1.f0_lo s2.f0_lo))
      ((=) s1.f0_hi s2.f0_hi)

  (** val three_step :
      (bool -> bool -> bool) -> coq_BitFlags -> coq_BitDigits -> bool -> bool
      -> coq_BitFlags option **)

  let three_step op s d b2 b1 =
    let b0 = op b2 b1 in
    if not
         ((&&)
           ((&&) (digit_ok d.d_may2 d.d_mst2 b2)
             (digit_ok d.d_may1 d.d_mst1 b1))
           (digit_ok d.d_may0 d.d_mst0 b0))
    then None
    else (match one_step s.f2_lo s.f2_hi d.d_lo2 d.d_hi2 b2 with
          | Some p ->
            let (e2, h2) = p in
            (match one_step s.f1_lo s.f1_hi d.d_lo1 d.d_hi1 b1 with
             | Some p0 ->
               let (e1, h1) = p0 in
               (match one_step s.f0_lo s.f0_hi d.d_lo0 d.d_hi0 b0 with
                | Some p1 ->
                  let (e0, h0) = p1 in
                  Some { f2_lo = e2; f2_hi = h2; f1_lo = e1; f1_hi = h1;
                  f0_lo = e0; f0_hi = h0 }
                | None -> None)
             | None -> None)
          | None -> None)

  type coq_Reach = { r2_lo : Z.t; r2_hi : Z.t; r2_or : Z.t; r2_and : 
                     Z.t; r1_lo : Z.t; r1_hi : Z.t; r1_or : Z.t; r1_and : 
                     Z.t }

  (** val r2_lo : coq_Reach -> Z.t **)

  let r2_lo r =
    r.r2_lo

  (** val r2_hi : coq_Reach -> Z.t **)

  let r2_hi r =
    r.r2_hi

  (** val r2_or : coq_Reach -> Z.t **)

  let r2_or r =
    r.r2_or

  (** val r2_and : coq_Reach -> Z.t **)

  let r2_and r =
    r.r2_and

  (** val r1_lo : coq_Reach -> Z.t **)

  let r1_lo r =
    r.r1_lo

  (** val r1_hi : coq_Reach -> Z.t **)

  let r1_hi r =
    r.r1_hi

  (** val r1_or : coq_Reach -> Z.t **)

  let r1_or r =
    r.r1_or

  (** val r1_and : coq_Reach -> Z.t **)

  let r1_and r =
    r.r1_and

  type coq_Table = (coq_BitFlags * coq_Reach) list

  (** val reach_join : coq_Reach -> coq_Reach -> coq_Reach **)

  let reach_join r0 r =
    { r2_lo = (Z.min r0.r2_lo r.r2_lo); r2_hi = (Z.max r0.r2_hi r.r2_hi);
      r2_or = (Z.logor r0.r2_or r.r2_or); r2_and =
      (Z.logand r0.r2_and r.r2_and); r1_lo = (Z.min r0.r1_lo r.r1_lo);
      r1_hi = (Z.max r0.r1_hi r.r1_hi); r1_or = (Z.logor r0.r1_or r.r1_or);
      r1_and = (Z.logand r0.r1_and r.r1_and) }

  (** val table_add : coq_BitFlags -> coq_Reach -> coq_Table -> coq_Table **)

  let rec table_add s r = function
  | [] -> (s, r) :: []
  | p :: tl ->
    let (s', r0) = p in
    if flags_eqb s' s
    then (s', (reach_join r0 r)) :: tl
    else (s', r0) :: (table_add s r tl)

  (** val ext_of : Z.t -> bool -> bool -> coq_Reach -> coq_Reach **)

  let ext_of pv b2 b1 r =
    { r2_lo = (Z.add r.r2_lo (if b2 then pv else Z.zero)); r2_hi =
      (Z.add r.r2_hi (if b2 then pv else Z.zero)); r2_or =
      (Z.logor r.r2_or (if b2 then pv else Z.zero)); r2_and =
      (Z.logor r.r2_and (if b2 then pv else Z.zero)); r1_lo =
      (Z.add r.r1_lo (if b1 then pv else Z.zero)); r1_hi =
      (Z.add r.r1_hi (if b1 then pv else Z.zero)); r1_or =
      (Z.logor r.r1_or (if b1 then pv else Z.zero)); r1_and =
      (Z.logor r.r1_and (if b1 then pv else Z.zero)) }

  (** val trans_pair :
      (bool -> bool -> bool) -> coq_BitDigits -> coq_BitFlags -> coq_Reach ->
      Z.t -> bool -> bool -> coq_Table -> coq_Table **)

  let trans_pair op d s r pv b2 b1 acc =
    match three_step op s d b2 b1 with
    | Some s' -> table_add s' (ext_of pv b2 b1 r) acc
    | None -> acc

  (** val trans_digits :
      (bool -> bool -> bool) -> coq_BitDigits -> coq_BitFlags -> coq_Reach ->
      Z.t -> coq_Table -> coq_Table **)

  let trans_digits op d s r pv acc =
    trans_pair op d s r pv true true
      (trans_pair op d s r pv true false
        (trans_pair op d s r pv false true
          (trans_pair op d s r pv false false acc)))

  (** val step_dp :
      (bool -> bool -> bool) -> coq_BitDigits -> Z.t -> coq_Table -> coq_Table **)

  let rec step_dp op d pv = function
  | [] -> []
  | p :: tl -> let (s, r) = p in trans_digits op d s r pv (step_dp op d pv tl)

  (** val table_nil : coq_Table -> bool **)

  let table_nil = function
  | [] -> true
  | _ :: _ -> false

  (** val dp_fold :
      (int -> bool -> bool -> bool) -> int -> coq_BitWin -> coq_Table ->
      coq_Table **)

  let dp_fold op nbits win t =
    (fun n stop f a -> let r = ref a and i = ref (n - 1) in while !i >= 0 && not (stop !r) do r := f !i !r; i := !i - 1 done; !r)
      nbits table_nil (fun k t0 ->
      step_dp (op k) (wdigits win k) ((fun k -> Z.shift_left Z.one k) k) t0) t

  type coq_Result = { res2_lo : Z.t; res2_hi : Z.t; res2_or : Z.t;
                      res2_and : Z.t; res1_lo : Z.t; res1_hi : Z.t;
                      res1_or : Z.t; res1_and : Z.t }

  (** val res2_lo : coq_Result -> Z.t **)

  let res2_lo r =
    r.res2_lo

  (** val res2_hi : coq_Result -> Z.t **)

  let res2_hi r =
    r.res2_hi

  (** val res2_or : coq_Result -> Z.t **)

  let res2_or r =
    r.res2_or

  (** val res2_and : coq_Result -> Z.t **)

  let res2_and r =
    r.res2_and

  (** val res1_lo : coq_Result -> Z.t **)

  let res1_lo r =
    r.res1_lo

  (** val res1_hi : coq_Result -> Z.t **)

  let res1_hi r =
    r.res1_hi

  (** val res1_or : coq_Result -> Z.t **)

  let res1_or r =
    r.res1_or

  (** val res1_and : coq_Result -> Z.t **)

  let res1_and r =
    r.res1_and

  (** val result_join : coq_Result -> coq_Result -> coq_Result **)

  let result_join p q =
    { res2_lo = (Z.min p.res2_lo q.res2_lo); res2_hi =
      (Z.max p.res2_hi q.res2_hi); res2_or = (Z.logor p.res2_or q.res2_or);
      res2_and = (Z.logand p.res2_and q.res2_and); res1_lo =
      (Z.min p.res1_lo q.res1_lo); res1_hi = (Z.max p.res1_hi q.res1_hi);
      res1_or = (Z.logor p.res1_or q.res1_or); res1_and =
      (Z.logand p.res1_and q.res1_and) }

  (** val coq_Result_of : coq_Reach -> coq_Result **)

  let coq_Result_of r =
    { res2_lo = r.r2_lo; res2_hi = r.r2_hi; res2_or = r.r2_or; res2_and =
      r.r2_and; res1_lo = r.r1_lo; res1_hi = r.r1_hi; res1_or = r.r1_or;
      res1_and = r.r1_and }

  (** val reach_extremes : coq_Table -> coq_Result option **)

  let rec reach_extremes = function
  | [] -> None
  | p :: tl ->
    let (_, r) = p in
    (match reach_extremes tl with
     | Some q -> Some (result_join (coq_Result_of r) q)
     | None -> Some (coq_Result_of r))

  (** val mkwin :
      Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t ->
      Z.t -> Z.t -> coq_BitWin **)

  let mkwin lo2 hi2 may2 mst2 lo1 hi1 may1 mst1 lo0 hi0 may0 mst0 =
    { w_lo2 = lo2; w_hi2 = hi2; w_may2 = may2; w_mst2 = mst2; w_lo1 = lo1;
      w_hi1 = hi1; w_may1 = may1; w_mst1 = mst1; w_lo0 = lo0; w_hi0 = hi0;
      w_may0 = may0; w_mst0 = mst0 }

  (** val bias : int -> Z.t -> Z.t **)

  let bias m x =
    Z.add x ((fun k -> Z.shift_left Z.one k) m)

  (** val signed_win :
      int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> coq_BitWin **)

  let signed_win m a2 b2 a1 b1 a0 b0 =
    mkwin (bias m a2) (bias m b2) (Z.neg Z.one) Z.zero (bias m a1)
      (bias m b1) (Z.neg Z.one) Z.zero (bias m a0) (bias m b0) (Z.neg Z.one)
      Z.zero

  (** val reach_zero : coq_Reach **)

  let reach_zero =
    { r2_lo = Z.zero; r2_hi = Z.zero; r2_or = Z.zero; r2_and = Z.zero;
      r1_lo = Z.zero; r1_hi = Z.zero; r1_or = Z.zero; r1_and = Z.zero }

  (** val dp_init : coq_Table **)

  let dp_init =
    (bitflags_init, reach_zero) :: []

  (** val bitop_backward_full :
      (int -> bool -> bool -> bool) -> int -> coq_BitWin -> coq_Result option **)

  let bitop_backward_full op nbits win =
    reach_extremes (dp_fold op nbits win dp_init)

  (** val bitop_backward_pair :
      (int -> bool -> bool -> bool) -> int -> coq_BitWin ->
      ((Z.t * Z.t) * (Z.t * Z.t)) option **)

  let bitop_backward_pair op nbits win =
    match bitop_backward_full op nbits win with
    | Some q -> Some ((q.res2_lo, q.res2_hi), (q.res1_lo, q.res1_hi))
    | None -> None

  (** val itv_absmax : interval -> Z.t **)

  let itv_absmax i =
    Z.max (bound_absmax (fst i)) (bound_absmax (snd i))

  (** val bitop_width : interval -> interval -> interval -> int **)

  let bitop_width i2 i1 i0 =
    Z.numbits
      (Z.add (Z.max (itv_absmax i2) (Z.max (itv_absmax i1) (itv_absmax i0)))
        Z.one)

  (** val trunc_lo_pow : int -> Z.t WithTop.with_top -> Z.t **)

  let trunc_lo_pow p = function
  | WithTop.Top -> Z.neg ((fun k -> Z.shift_left Z.one k) p)
  | WithTop.NotTop z -> z

  (** val trunc_hi_pow : int -> Z.t WithTop.with_top -> Z.t **)

  let trunc_hi_pow p = function
  | WithTop.Top -> Z.sub ((fun k -> Z.shift_left Z.one k) p) Z.one
  | WithTop.NotTop z -> z

  (** val bitop_pack :
      (bool -> bool -> bool) -> int -> interval -> interval -> interval ->
      ((Z.t * Z.t) * (Z.t * Z.t)) option **)

  let bitop_pack op n i2 i1 i0 =
    let m =
      (fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
        n 6
    in
    bitop_backward_pair (signed_table op m)
      ((fun (a:int) -> if a < max_int then a + 1 else failwith "InBits.succ: overflow")
        m)
      (signed_win m (trunc_lo_pow m (fst i2)) (trunc_hi_pow m (snd i2))
        (trunc_lo_pow m (fst i1)) (trunc_hi_pow m (snd i1))
        (trunc_lo_pow m (fst i0)) (trunc_hi_pow m (snd i0)))

  (** val bitop_unpack : int -> (Z.t * Z.t) -> interval **)

  let bitop_unpack n = function
  | (lo, hi) ->
    let e = (fun k -> Z.shift_left Z.one k) n in
    let off =
      (fun k -> Z.shift_left Z.one k)
        ((fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith "InBits.add: overflow")
          n 6)
    in
    let lo0 = Z.sub lo off in
    let hi0 = Z.sub hi off in
    ((if Z.lt lo0 (Z.neg e) then WithTop.Top else WithTop.NotTop lo0),
    (if Z.leq e hi0 then WithTop.Top else WithTop.NotTop hi0))

  (** val itv_bitop_backward_pair :
      (bool -> bool -> bool) -> interval -> interval -> interval ->
      interval * interval **)

  let itv_bitop_backward_pair op i2 i1 i0 =
    let n = bitop_width i2 i1 i0 in
    (match bitop_pack op n i2 i1 i0 with
     | Some p ->
       let (p2, p1) = p in ((bitop_unpack n p2), (bitop_unpack n p1))
     | None -> (bottom, bottom))
 end

(** val itv_bitop_backward_pair :
    (bool -> bool -> bool) -> interval -> interval -> interval ->
    interval * interval **)

let itv_bitop_backward_pair =
  Private.itv_bitop_backward_pair
