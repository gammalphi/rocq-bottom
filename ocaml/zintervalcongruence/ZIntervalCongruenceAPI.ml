open ZInterval
open ZIntervalCongruence

type concr = Z.t

type non_empty = t

type possibly_empty = t

(** val singleton : concr -> non_empty **)

let singleton =
  singleton

(** val is_included : non_empty -> non_empty -> bool **)

let is_included =
  is_included

(** val is_non_empty : possibly_empty -> bool **)

let is_non_empty x =
  not (is_bottomb x)

(** val to_non_empty : possibly_empty -> non_empty option **)

let to_non_empty x =
  if is_bottomb x then None else Some x

(** val equiv : non_empty -> non_empty -> bool **)

let equiv =
  equiv

(** val join : non_empty -> non_empty -> non_empty **)

let join =
  join

(** val to_nb_interval : non_empty -> nb_interval **)

let to_nb_interval =
  fst

(** val meet : non_empty -> non_empty -> possibly_empty **)

let meet =
  meet
