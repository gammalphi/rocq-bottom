open AbstractionCombination

type 'a1 unary_result = 'a1 option WithBottom.with_bottom

type ('a2, 'a1) binary_result =
  ('a2 option * 'a1 option) WithBottom.with_bottom

val refinement :
  ('a2 -> 'a1) -> ('a1 -> 'a1 -> bool) -> 'a2 -> 'a1 -> 'a2 -> 'a2 option

val hoist_unary :
  ('a1 -> 'a2 option) -> ('a2 -> 'a1) -> ('a1 -> 'a1 -> bool) -> 'a2 -> 'a1
  -> 'a2 unary_result

val hoist_binary :
  ('a1 -> 'a2 option) -> ('a2 -> 'a1) -> ('a1 -> 'a1 -> bool) -> ('a3 -> 'a4
  option) -> ('a4 -> 'a3) -> ('a3 -> 'a3 -> bool) -> 'a2 -> 'a4 -> 'a1 -> 'a3
  -> ('a2, 'a4) binary_result
