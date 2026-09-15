open AbstractionCombination

type ('n, 'p) sign_split =
| SplitPos of 'p
| SplitNeg of 'n
| SplitNone
| SplitBoth of 'n * 'p

val split_join :
  ('a3 -> 'a3 -> 'a3) -> ('a1 -> 'a3) -> ('a2 -> 'a3) -> 'a3 -> ('a1, 'a2)
  sign_split -> 'a3

val snap_low_in_bounds :
  Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom

val snap_high_in_bounds :
  Z.t -> Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom

val snap_strictly_negative : Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom

val snap_positive_or_zero : Z.t -> Z.t -> Z.t -> Z.t WithBottom.with_bottom

val split_at :
  Z.t -> Z.t -> Z.t WithBottom.with_bottom -> Z.t WithBottom.with_bottom ->
  (Z.t * Z.t, Z.t * Z.t) sign_split
