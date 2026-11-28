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

(** val kb_reduce_from_itv : must0_must1 -> interval -> must0_must1 **)

let kb_reduce_from_itv kb i =
  kb_meet kb (kb_of_itv i)
