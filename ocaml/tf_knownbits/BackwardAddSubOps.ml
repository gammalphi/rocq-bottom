open KnownBits
open MulOps

type bw_transitions = { t00 : Z.t; t01 : Z.t; t10 : Z.t; t11 : Z.t }

(** val bw_transitions_of :
    must0_must1 -> must0_must1 -> must0_must1 -> bw_transitions **)

let bw_transitions_of kb2 kb1 kb0 =
  let x1 = kb2.must0 in
  let x0 = Z.lognot kb2.must1 in
  let y1 = kb1.must0 in
  let y0 = Z.lognot kb1.must1 in
  let r1 = kb0.must0 in
  let r0 = Z.lognot kb0.must1 in
  let e0 = Z.logand x0 y0 in
  let e1 = Z.logand x1 y1 in
  let od = Z.logor (Z.logand x0 y1) (Z.logand x1 y0) in
  { t00 = (Z.logor (Z.logand r0 e0) (Z.logand r1 od)); t01 =
  (Z.logand r0 e1); t10 = (Z.logand r1 e0); t11 =
  (Z.logor (Z.logand r1 e1) (Z.logand r0 od)) }

(** val carry_word : Z.t -> Z.t -> Z.t **)

let carry_word a b =
  Z.logxor (Z.add a b) (Z.logxor a b)

(** val bw_empty0 : bw_transitions -> Z.t **)

let bw_empty0 t =
  Z.lognot (Z.logor t.t00 t.t01)

(** val bw_empty1 : bw_transitions -> Z.t **)

let bw_empty1 t =
  Z.lognot (Z.logor t.t10 t.t11)

(** val bw_g0 : bw_transitions -> Z.t **)

let bw_g0 t =
  Z.logor (Z.logand (bw_empty0 t) (Z.lognot t.t10))
    (Z.logand (Z.lognot (bw_empty0 t)) (Z.lognot t.t00))

(** val bw_g1 : bw_transitions -> Z.t **)

let bw_g1 t =
  Z.logor (Z.logand (bw_empty1 t) (Z.lognot t.t00))
    (Z.logand (Z.lognot (bw_empty1 t)) (Z.lognot t.t10))

(** val bw_h0 : bw_transitions -> Z.t **)

let bw_h0 t =
  Z.logor (Z.logand (bw_empty0 t) t.t11)
    (Z.logand (Z.lognot (bw_empty0 t)) t.t01)

(** val bw_h1 : bw_transitions -> Z.t **)

let bw_h1 t =
  Z.logor (Z.logand (bw_empty1 t) t.t01)
    (Z.logand (Z.lognot (bw_empty1 t)) t.t11)

(** val bw_lo : bw_transitions -> Z.t **)

let bw_lo t =
  carry_word (bw_g1 t) (bw_g0 t)

(** val bw_hi : bw_transitions -> Z.t **)

let bw_hi t =
  carry_word (bw_h1 t) (bw_h0 t)

(** val bw_viol_w : bw_transitions -> Z.t -> Z.t -> Z.t **)

let bw_viol_w t lo hi =
  Z.logor (Z.logand lo (bw_empty1 t)) (Z.logand (Z.lognot hi) (bw_empty0 t))

type bw_coreach = { nc0 : Z.t; nc1 : Z.t }

(** val bw_bound : bw_transitions -> int **)

let bw_bound t =
  Int.max (Int.max (mask_start t.t00) (mask_start t.t01))
    (Int.max (mask_start t.t10) (mask_start t.t11))

(** val bw_ct0 : bw_transitions -> bool **)

let bw_ct0 t =
  (||) (Z.lt t.t00 Z.zero) ((&&) (Z.lt t.t01 Z.zero) (Z.lt t.t11 Z.zero))

(** val bw_ct1 : bw_transitions -> bool **)

let bw_ct1 t =
  (||) (Z.lt t.t11 Z.zero) ((&&) (Z.lt t.t10 Z.zero) (Z.lt t.t00 Z.zero))

(** val bw_costep :
    bw_transitions -> int -> (((Z.t * Z.t) * bool) * bool) ->
    ((Z.t * Z.t) * bool) * bool **)

let bw_costep t i = function
| (p, c1) ->
  let (p0, c0) = p in
  let (acc0, acc1) = p0 in
  ((((if c0 then Z.logor acc0 (Z.shift_left Z.one i) else acc0),
  (if c1 then Z.logor acc1 (Z.shift_left Z.one i) else acc1)),
  ((||) ((&&) (Z.testbit t.t00 i) c0) ((&&) (Z.testbit t.t01 i) c1))),
  ((||) ((&&) (Z.testbit t.t10 i) c0) ((&&) (Z.testbit t.t11 i) c1)))

(** val bw_tail : bool -> int -> Z.t **)

let bw_tail ct bound =
  if ct then Z.shift_left (Z.neg Z.one) bound else Z.zero

(** val bw_coreach_of : bw_transitions -> bw_coreach **)

let bw_coreach_of t =
  let bound = bw_bound t in
  let (p, _) =
    (fun n f a -> let r = ref a in for i = n - 1 downto 0 do r := f i !r done; !r)
      bound (bw_costep t) ((((bw_tail (bw_ct0 t) bound),
      (bw_tail (bw_ct1 t) bound)), (bw_ct0 t)), (bw_ct1 t))
  in
  let (p0, _) = p in let (acc0, acc1) = p0 in { nc0 = acc0; nc1 = acc1 }

(** val addend_can0 :
    Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

let addend_can0 lo hi co p0 p1 q0 q1 =
  let in0 = Z.lognot lo in
  Z.logor
    (Z.logor (Z.logand (Z.logand in0 p0) (Z.logand q0 co.nc0))
      (Z.logand (Z.logand in0 p1) (Z.logand q1 co.nc0)))
    (Z.logor (Z.logand (Z.logand hi p0) (Z.logand q1 co.nc0))
      (Z.logand (Z.logand hi p1) (Z.logand q0 co.nc1)))

(** val addend_can1 :
    Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

let addend_can1 lo hi co p0 p1 q0 q1 =
  let in0 = Z.lognot lo in
  Z.logor
    (Z.logor (Z.logand (Z.logand in0 p0) (Z.logand q1 co.nc0))
      (Z.logand (Z.logand in0 p1) (Z.logand q0 co.nc1)))
    (Z.logor (Z.logand (Z.logand hi p0) (Z.logand q0 co.nc1))
      (Z.logand (Z.logand hi p1) (Z.logand q1 co.nc1)))

(** val sum_can0 :
    Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

let sum_can0 lo hi co a0 a1 b0 b1 =
  let in0 = Z.lognot lo in
  Z.logor
    (Z.logor (Z.logand (Z.logand in0 a0) (Z.logand b0 co.nc0))
      (Z.logand (Z.logand in0 a1) (Z.logand b1 co.nc1)))
    (Z.logor (Z.logand (Z.logand hi a0) (Z.logand b1 co.nc1))
      (Z.logand (Z.logand hi a1) (Z.logand b0 co.nc1)))

(** val sum_can1 :
    Z.t -> Z.t -> bw_coreach -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

let sum_can1 lo hi co a0 a1 b0 b1 =
  let in0 = Z.lognot lo in
  Z.logor
    (Z.logor (Z.logand (Z.logand in0 a0) (Z.logand b1 co.nc0))
      (Z.logand (Z.logand in0 a1) (Z.logand b0 co.nc0)))
    (Z.logor (Z.logand (Z.logand hi a0) (Z.logand b0 co.nc0))
      (Z.logand (Z.logand hi a1) (Z.logand b1 co.nc1)))

(** val kb_backward_add3 :
    must0_must1 -> must0_must1 -> must0_must1 ->
    (must0_must1 * must0_must1) * must0_must1 **)

let kb_backward_add3 kb2 kb1 kb0 =
  let t = bw_transitions_of kb2 kb1 kb0 in
  let lo = bw_lo t in
  let hi = bw_hi t in
  if not (Z.equal (bw_viol_w t lo hi) Z.zero)
  then ((kb_bottom, kb_bottom), kb_bottom)
  else let co = bw_coreach_of t in
       let x1 = kb2.must0 in
       let x0 = Z.lognot kb2.must1 in
       let y1 = kb1.must0 in
       let y0 = Z.lognot kb1.must1 in
       let r1 = kb0.must0 in
       let r0 = Z.lognot kb0.must1 in
       let canx0 = Z.logand x0 (addend_can0 lo hi co y0 y1 r0 r1) in
       let canx1 = Z.logand x1 (addend_can1 lo hi co y0 y1 r0 r1) in
       let cany0 = Z.logand y0 (addend_can0 lo hi co x0 x1 r0 r1) in
       let cany1 = Z.logand y1 (addend_can1 lo hi co x0 x1 r0 r1) in
       let canr0 = Z.logand r0 (sum_can0 lo hi co x0 x1 y0 y1) in
       let canr1 = Z.logand r1 (sum_can1 lo hi co x0 x1 y0 y1) in
       let kbx = { must0 = canx1; must1 = (Z.lognot canx0) } in
       let kby = { must0 = cany1; must1 = (Z.lognot cany0) } in
       let kbr = { must0 = canr1; must1 = (Z.lognot canr0) } in
       if (&&) (kb_non_bottomb kbx)
            ((&&) (kb_non_bottomb kby) (kb_non_bottomb kbr))
       then ((kbx, kby), kbr)
       else ((kb_bottom, kb_bottom), kb_bottom)

(** val kb_backward_add_left :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_backward_add_left kb2 kb1 kb0 =
  let (p, _) = kb_backward_add3 kb2 kb1 kb0 in let (l, _) = p in l

(** val kb_backward_add_right :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_backward_add_right kb2 kb1 kb0 =
  let (p, _) = kb_backward_add3 kb2 kb1 kb0 in let (_, r) = p in r

(** val kb_add_narrow :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_add_narrow kb2 kb1 kb0 =
  let (_, n) = kb_backward_add3 kb2 kb1 kb0 in n

(** val kb_backward_sub_left :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_backward_sub_left kb2 kb1 kb0 =
  let (_, l) = kb_backward_add3 kb1 kb0 kb2 in l

(** val kb_backward_sub_right :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_backward_sub_right kb2 kb1 kb0 =
  let (p, _) = kb_backward_add3 kb1 kb0 kb2 in let (r, _) = p in r

(** val kb_sub_narrow :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_sub_narrow kb2 kb1 kb0 =
  let (p, _) = kb_backward_add3 kb1 kb0 kb2 in let (_, n) = p in n
