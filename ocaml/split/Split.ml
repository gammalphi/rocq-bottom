open AbstractionCombination

type ('n, 'p) sign_split =
| SplitPos of 'p
| SplitNeg of 'n
| SplitNone
| SplitBoth of 'n * 'p

(** val split_join :
    ('a3 -> 'a3 -> 'a3) -> ('a1 -> 'a3) -> ('a2 -> 'a3) -> 'a3 -> ('a1, 'a2)
    sign_split -> 'a3 **)

let split_join join fN fP empty = function
| SplitPos p -> fP p
| SplitNeg n -> fN n
| SplitNone -> empty
| SplitBoth (n, p) -> join (fN n) (fP p)

(** val snap_low_in_bounds :
    Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom **)

let snap_low_in_bounds l h cut_low snap_low =
  if Z.leq h cut_low
  then WithBottom.NotBot h
  else if Z.leq l snap_low then WithBottom.NotBot snap_low else WithBottom.Bot

(** val snap_high_in_bounds :
    Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom **)

let snap_high_in_bounds l h cut_high snap_high =
  if Z.leq cut_high l
  then WithBottom.NotBot l
  else if Z.leq snap_high h
       then WithBottom.NotBot snap_high
       else WithBottom.Bot

(** val snap_strictly_negative :
    Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom **)

let snap_strictly_negative l h snap_low =
  snap_low_in_bounds l h (Z.neg Z.one) snap_low

(** val snap_positive_or_zero :
    Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom **)

let snap_positive_or_zero l h snap_high =
  snap_high_in_bounds l h Z.zero snap_high

(** val split_at :
    Z.t -> Z.t -> Z.t WithBottom.with_bottom -> Z.t WithBottom.with_bottom ->
    (Z.t * Z.t, Z.t * Z.t) sign_split **)

let split_at l h snap_low snap_high =
  match snap_low with
  | WithBottom.Bot ->
    (match snap_high with
     | WithBottom.Bot -> SplitNone
     | WithBottom.NotBot y -> SplitPos (y, h))
  | WithBottom.NotBot x ->
    (match snap_high with
     | WithBottom.Bot -> SplitNeg (l, x)
     | WithBottom.NotBot y -> SplitBoth ((l, x), (y, h)))
