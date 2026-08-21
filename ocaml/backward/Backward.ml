open AbstractionCombination

type 'a1 unary_result = 'a1 option WithBottom.with_bottom

type ('a2, 'a1) binary_result =
  ('a2 option * 'a1 option) WithBottom.with_bottom

(** val pair :
    'a1 unary_result -> 'a2 unary_result -> ('a1, 'a2) binary_result **)

let pair r2 r1 =
  match r2 with
  | WithBottom.Bot -> WithBottom.Bot
  | WithBottom.NotBot o2 ->
    (match r1 with
     | WithBottom.Bot -> WithBottom.Bot
     | WithBottom.NotBot o1 -> WithBottom.NotBot (o2, o1))
