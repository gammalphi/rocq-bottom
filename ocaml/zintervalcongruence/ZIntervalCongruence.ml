open AbstractionCombination
open Split
open ZCongruence
open ZInterval

type t = interval * zcongruence

(** val bottom : t **)

let bottom =
  (bottom, (ZCongruence.singleton Z.zero))

(** val is_bottomb : t -> bool **)

let is_bottomb = function
| (i, _) -> not (non_bottomb i)

(** val singleton : Z.t -> t **)

let singleton k =
  ((singleton k), (ZCongruence.singleton k))

(** val is_included : t -> t -> bool **)

let is_included a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in
  (&&) (is_included i2 i1) (ZCongruence.is_included c2 c1)

(** val equiv : t -> t -> bool **)

let equiv a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in (&&) (equiv i2 i1) (ZCongruence.equiv c2 c1)

(** val join : t -> t -> t **)

let join a2 a1 =
  let (i2, c2) = a2 in let (i1, c1) = a1 in ((join i2 i1), (cong_join c2 c1))

(** val low_bound_reduce_z : Z.t -> Z.t -> Z.t -> Z.t **)

let low_bound_reduce_z lz r m' =
  Z.add lz (Z.erem (Z.sub r lz) m')

(** val high_bound_reduce_z : Z.t -> Z.t -> Z.t -> Z.t **)

let high_bound_reduce_z hz r m' =
  Z.sub hz (Z.erem (Z.sub hz r) m')

(** val low_bound_reduce :
    Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top **)

let low_bound_reduce l r m' =
  match l with
  | WithTop.Top -> WithTop.Top
  | WithTop.NotTop lz -> WithTop.NotTop (low_bound_reduce_z lz r m')

(** val high_bound_reduce :
    Z.t WithTop.with_top -> Z.t -> Z.t -> Z.t WithTop.with_top **)

let high_bound_reduce h r m' =
  match h with
  | WithTop.Top -> WithTop.Top
  | WithTop.NotTop hz -> WithTop.NotTop (high_bound_reduce_z hz r m')

(** val itv_reduce_from_cong_ne : interval -> zcongruence -> interval **)

let itv_reduce_from_cong_ne i c =
  let (l, h) = i in
  let (r, m) = c in
  if Z.equal m Z.zero
  then ZInterval.singleton r
  else ((low_bound_reduce l r m), (high_bound_reduce h r m))

(** val itv_reduce_from_cong : interval -> zcongruence -> interval **)

let itv_reduce_from_cong i c =
  let (l, h) = i in
  let (r, m) = c in
  if Z.equal m Z.zero
  then if itv_gammab (l, h) r then ZInterval.singleton r else ZInterval.bottom
  else ((low_bound_reduce l r m), (high_bound_reduce h r m))

(** val cong_reduce_from_itv : zcongruence -> interval -> zcongruence **)

let cong_reduce_from_itv c = function
| (w, w0) ->
  (match w with
   | WithTop.Top -> c
   | WithTop.NotTop lz ->
     (match w0 with
      | WithTop.Top -> c
      | WithTop.NotTop hz ->
        if Z.equal lz hz then ZCongruence.singleton lz else c))

(** val reduce_ne : t -> t **)

let reduce_ne = function
| (i, c) ->
  let i' = itv_reduce_from_cong_ne i c in (i', (cong_reduce_from_itv c i'))

(** val reduce : t -> t **)

let reduce = function
| (i, c) ->
  let i' = itv_reduce_from_cong i c in (i', (cong_reduce_from_itv c i'))

(** val meet : t -> t -> t **)

let meet a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in
  let i = meet i2 i1 in
  if non_bottomb i
  then (match cong_meet c2 c1 with
        | WithBottom.Bot -> bottom
        | WithBottom.NotBot c -> reduce (i, c))
  else bottom

(** val disjointb : t -> t -> bool **)

let disjointb a2 a1 =
  let (i2, c2) = a2 in
  let (i1, c1) = a1 in
  let i = ZInterval.meet i2 i1 in
  if non_bottomb i
  then (match cong_meet c2 c1 with
        | WithBottom.Bot -> true
        | WithBottom.NotBot c -> not (non_bottomb (itv_reduce_from_cong i c)))
  else true

(** val zic_snap_strictly_negative :
    Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom **)

let zic_snap_strictly_negative l h r m =
  if Z.equal m Z.zero
  then if Z.lt r Z.zero then snap_strictly_negative l h r else WithBottom.Bot
  else snap_strictly_negative l h (high_bound_reduce_z (Z.neg Z.one) r m)

(** val zic_snap_positive_or_zero :
    Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom **)

let zic_snap_positive_or_zero l h r m =
  if Z.equal m Z.zero
  then if Z.leq Z.zero r then snap_positive_or_zero l h r else WithBottom.Bot
  else snap_positive_or_zero l h (low_bound_reduce_z Z.zero r m)

(** val zic_split :
    Z.t -> Z.t -> Z.t -> Z.t -> (Z.t * Z.t, Z.t * Z.t) sign_split **)

let zic_split l h r m =
  split_at l h (zic_snap_strictly_negative l h r m)
    (zic_snap_positive_or_zero l h r m)
