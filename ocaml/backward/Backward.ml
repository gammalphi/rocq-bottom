open AbstractionCombination

type 'a1 unary_result = 'a1 option WithBottom.with_bottom

type ('a2, 'a1) binary_result =
  ('a2 option * 'a1 option) WithBottom.with_bottom

(** val refinement :
    ('a2 -> 'a1) -> ('a1 -> 'a1 -> bool) -> 'a2 -> 'a1 -> 'a2 -> 'a2 option **)

let refinement proj eqb a r b =
  if eqb r (proj a) then None else Some b

(** val hoist_unary :
    ('a1 -> 'a2 option) -> ('a2 -> 'a1) -> ('a1 -> 'a1 -> bool) -> 'a2 -> 'a1
    -> 'a2 unary_result **)

let hoist_unary to_non_empty proj eqb a r =
  match to_non_empty r with
  | Some b -> WithBottom.NotBot (refinement proj eqb a r b)
  | None -> WithBottom.Bot

(** val hoist_binary :
    ('a1 -> 'a2 option) -> ('a2 -> 'a1) -> ('a1 -> 'a1 -> bool) -> ('a3 ->
    'a4 option) -> ('a4 -> 'a3) -> ('a3 -> 'a3 -> bool) -> 'a2 -> 'a4 -> 'a1
    -> 'a3 -> ('a2, 'a4) binary_result **)

let hoist_binary to_non_empty2 proj2 eqb2 to_non_empty1 proj1 eqb1 a2 a1 r2 r1 =
  match to_non_empty2 r2 with
  | Some b2 ->
    (match to_non_empty1 r1 with
     | Some b1 ->
       WithBottom.NotBot ((refinement proj2 eqb2 a2 r2 b2),
         (refinement proj1 eqb1 a1 r1 b1))
     | None -> WithBottom.Bot)
  | None -> WithBottom.Bot
