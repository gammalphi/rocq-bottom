open AbstractionCombination

type 'a1 unary_result = 'a1 option WithBottom.with_bottom

type ('a2, 'a1) binary_result =
  ('a2 option * 'a1 option) WithBottom.with_bottom

val pair : 'a1 unary_result -> 'a2 unary_result -> ('a1, 'a2) binary_result

val refined : 'a1 -> 'a1 option -> 'a1

val chain :
  'a1 option -> 'a2 option -> ('a1, 'a2) binary_result -> ('a1, 'a2)
  binary_result

val seq :
  ('a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result) -> ('a1 -> 'a2 -> 'a3 ->
  ('a1, 'a2) binary_result) -> 'a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result

val narrow_result :
  ('a1 -> 'a2 -> 'a3 -> 'a3 option) -> ('a1 -> 'a2 -> 'a3 -> ('a1, 'a2)
  binary_result) -> 'a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result

val iterate :
  int -> ('a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result) -> 'a1 -> 'a2 -> 'a3
  -> ('a1, 'a2) binary_result
