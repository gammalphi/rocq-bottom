open AbstractionCombination
open ZCongruence

type concr = Z.t

type non_empty = zcongruence

type possibly_empty = zcongruence WithBottom.with_bottom

(** val singleton : concr -> non_empty **)

let singleton =
  singleton

(** val is_included : non_empty -> non_empty -> bool **)

let is_included =
  is_included

(** val is_non_empty : possibly_empty -> bool **)

let is_non_empty = function
| WithBottom.Bot -> false
| WithBottom.NotBot _ -> true

(** val to_non_empty : possibly_empty -> non_empty option **)

let to_non_empty = function
| WithBottom.Bot -> None
| WithBottom.NotBot c -> Some c

(** val equiv : non_empty -> non_empty -> bool **)

let equiv =
  equiv

(** val join : non_empty -> non_empty -> non_empty **)

let join =
  cong_join

(** val meet : non_empty -> non_empty -> possibly_empty **)

let meet =
  cong_meet
