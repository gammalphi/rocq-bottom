open ZCongruence

type concr = Z.t

type non_empty = zcongruence

type possibly_empty = zcongruence

val singleton : concr -> non_empty

val is_included : non_empty -> non_empty -> bool

val is_non_empty : possibly_empty -> bool

val to_non_empty : possibly_empty -> non_empty option

val equiv : non_empty -> non_empty -> bool

val join : non_empty -> non_empty -> non_empty
