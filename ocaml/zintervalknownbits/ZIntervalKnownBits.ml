open AbstractionCombination
open KnownBits
open Split
open ZInterval

type t = interval * must0_must1

(** val singleton : Z.t -> t **)

let singleton k =
  ((singleton k), (KnownBits.singleton k))

(** val join : t -> t -> t **)

let join a2 a1 =
  let (i2, kb2) = a2 in
  let (i1, kb1) = a1 in ((join i2 i1), (KnownBits.join kb2 kb1))

(** val top : t **)

let top =
  (itv_top, kb_top)

(** val zikb_snap_strictly_negative :
    Z.t -> Z.t -> must0_must1 -> Z.t WithBottom.with_bottom **)

let zikb_snap_strictly_negative l h kb =
  if Z.lt kb.must0 Z.zero
  then snap_strictly_negative l h kb.must0
  else WithBottom.Bot

(** val zikb_snap_positive_or_zero :
    Z.t -> Z.t -> must0_must1 -> Z.t WithBottom.with_bottom **)

let zikb_snap_positive_or_zero l h kb =
  if Z.leq Z.zero kb.must1
  then snap_positive_or_zero l h kb.must1
  else WithBottom.Bot

(** val zikb_split :
    Z.t -> Z.t -> must0_must1 -> (Z.t * Z.t, Z.t * Z.t) sign_split **)

let zikb_split l h kb =
  split_at l h (zikb_snap_strictly_negative l h kb)
    (zikb_snap_positive_or_zero l h kb)

(** val span_width : Z.t -> Z.t -> int **)

let span_width l h =
  if Z.lt Z.zero (Z.logxor l h) then succ (Z.log2 (Z.logxor l h)) else 0

(** val kb_of_itv : interval -> must0_must1 **)

let kb_of_itv = function
| (w, w0) ->
  (match w with
   | WithTop.Top -> kb_top
   | WithTop.NotTop l ->
     (match w0 with
      | WithTop.Top -> kb_top
      | WithTop.NotTop h ->
        if Z.leq Z.zero (Z.logxor l h)
        then let m = Z.pred ((fun k -> Z.shift_left Z.one k) (span_width l h))
             in
             { must0 = (Z.logor l m); must1 =
             ((fun a b -> Z.logand a (Z.lognot b)) l m) }
        else kb_top))

(** val kb_violations : must0_must1 -> Z.t -> Z.t **)

let kb_violations kb z =
  Z.logor ((fun a b -> Z.logand a (Z.lognot b)) z kb.must0)
    ((fun a b -> Z.logand a (Z.lognot b)) kb.must1 z)

(** val kb_raise_at : must0_must1 -> Z.t -> int -> Z.t **)

let kb_raise_at kb l p =
  Z.logor
    ((fun a b -> Z.logand a (Z.lognot b)) l
      (Z.pred ((fun k -> Z.shift_left Z.one k) p)))
    (Z.logor ((fun k -> Z.shift_left Z.one k) p)
      (Z.logand kb.must1 (Z.pred ((fun k -> Z.shift_left Z.one k) p))))

(** val kb_snap_escape : must0_must1 -> Z.t -> Z.t WithBottom.with_bottom **)

let kb_snap_escape kb l =
  if (&&) (Z.lt l Z.zero) (Z.leq Z.zero kb.must1)
  then WithBottom.NotBot kb.must1
  else WithBottom.Bot

(** val kb_snap_up_ne : must0_must1 -> Z.t -> Z.t WithBottom.with_bottom **)

let kb_snap_up_ne kb l =
  let viol = kb_violations kb l in
  if Z.lt Z.zero viol
  then let cand =
         (fun a b -> Z.logand a (Z.lognot b))
           ((fun a b -> Z.logand a (Z.lognot b)) kb.must0 l)
           (Z.pred ((fun k -> Z.shift_left Z.one k) (Z.log2 viol)))
       in
       if Z.equal cand Z.zero
       then kb_snap_escape kb l
       else WithBottom.NotBot (kb_raise_at kb l (Z.trailing_zeros cand))
  else if Z.equal viol Z.zero
       then WithBottom.NotBot l
       else kb_snap_escape kb l

(** val kb_lnot : must0_must1 -> must0_must1 **)

let kb_lnot kb =
  { must0 = (Z.lognot kb.must1); must1 = (Z.lognot kb.must0) }

(** val kb_snap_down_ne : must0_must1 -> Z.t -> Z.t WithBottom.with_bottom **)

let kb_snap_down_ne kb h =
  match kb_snap_up_ne (kb_lnot kb) (Z.lognot h) with
  | WithBottom.Bot -> WithBottom.Bot
  | WithBottom.NotBot v -> WithBottom.NotBot (Z.lognot v)

(** val kb_both_signsb : must0_must1 -> bool **)

let kb_both_signsb kb =
  (&&) (Z.lt kb.must0 Z.zero) (Z.leq Z.zero kb.must1)

(** val kb_reduce_low_ne :
    must0_must1 -> Z.t WithTop.with_top -> Z.t WithTop.with_top
    WithBottom.with_bottom **)

let kb_reduce_low_ne kb = function
| WithTop.Top ->
  if kb_both_signsb kb
  then WithBottom.NotBot WithTop.Top
  else WithBottom.NotBot (WithTop.NotTop kb.must1)
| WithTop.NotTop l0 ->
  (match kb_snap_up_ne kb l0 with
   | WithBottom.Bot -> WithBottom.Bot
   | WithBottom.NotBot v -> WithBottom.NotBot (WithTop.NotTop v))

(** val kb_reduce_high_ne :
    must0_must1 -> Z.t WithTop.with_top -> Z.t WithTop.with_top
    WithBottom.with_bottom **)

let kb_reduce_high_ne kb = function
| WithTop.Top ->
  if kb_both_signsb kb
  then WithBottom.NotBot WithTop.Top
  else WithBottom.NotBot (WithTop.NotTop kb.must0)
| WithTop.NotTop h0 ->
  (match kb_snap_down_ne kb h0 with
   | WithBottom.Bot -> WithBottom.Bot
   | WithBottom.NotBot v -> WithBottom.NotBot (WithTop.NotTop v))

(** val itv_reduce_from_kb_ne : interval -> must0_must1 -> interval **)

let itv_reduce_from_kb_ne i kb =
  let (l, h) = i in
  (match kb_reduce_low_ne kb l with
   | WithBottom.Bot -> bottom
   | WithBottom.NotBot l' ->
     (match kb_reduce_high_ne kb h with
      | WithBottom.Bot -> bottom
      | WithBottom.NotBot h' -> (l', h')))

(** val kb_reduce_from_itv : must0_must1 -> interval -> must0_must1 **)

let kb_reduce_from_itv kb i =
  kb_meet kb (kb_of_itv i)

(** val reduce_ne : t -> t **)

let reduce_ne = function
| (i, kb) ->
  let i' = itv_reduce_from_kb_ne i kb in (i', (kb_reduce_from_itv kb i'))
