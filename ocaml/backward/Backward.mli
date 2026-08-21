open AbstractionCombination

type 'a1 unary_result = 'a1 option WithBottom.with_bottom

type ('a2, 'a1) binary_result =
  ('a2 option * 'a1 option) WithBottom.with_bottom

val pair : 'a1 unary_result -> 'a2 unary_result -> ('a1, 'a2) binary_result
