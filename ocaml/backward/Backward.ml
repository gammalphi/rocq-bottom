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

(** val refined : 'a1 -> 'a1 option -> 'a1 **)

let refined a = function
| Some a' -> a'
| None -> a

(** val chain :
    'a1 option -> 'a2 option -> ('a1, 'a2) binary_result -> ('a1, 'a2)
    binary_result **)

let chain o2 o1 = function
| WithBottom.Bot -> WithBottom.Bot
| WithBottom.NotBot p ->
  let (o2', o1') = p in
  WithBottom.NotBot ((match o2' with
                      | Some _ -> o2'
                      | None -> o2),
  (match o1' with
   | Some _ -> o1'
   | None -> o1))

(** val seq :
    ('a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result) -> ('a1 -> 'a2 -> 'a3 ->
    ('a1, 'a2) binary_result) -> 'a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result **)

let seq b b' a2 a1 a0 =
  match b a2 a1 a0 with
  | WithBottom.Bot -> WithBottom.Bot
  | WithBottom.NotBot p ->
    let (o2, o1) = p in chain o2 o1 (b' (refined a2 o2) (refined a1 o1) a0)

(** val narrow_result :
    ('a1 -> 'a2 -> 'a3 -> 'a3 option) -> ('a1 -> 'a2 -> 'a3 -> ('a1, 'a2)
    binary_result) -> 'a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result **)

let narrow_result n b a2 a1 a0 =
  match n a2 a1 a0 with
  | Some a0' -> b a2 a1 a0'
  | None -> WithBottom.Bot

(** val iterate :
    int -> ('a1 -> 'a2 -> 'a3 -> ('a1, 'a2) binary_result) -> 'a1 -> 'a2 ->
    'a3 -> ('a1, 'a2) binary_result **)

let rec iterate k b a2 a1 a0 =
  (fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
    (fun _ -> b a2 a1 a0)
    (fun k' ->
    match b a2 a1 a0 with
    | WithBottom.Bot -> WithBottom.Bot
    | WithBottom.NotBot p ->
      let (o2, o1) = p in
      (match o2 with
       | Some _ ->
         chain o2 o1 (iterate k' b (refined a2 o2) (refined a1 o1) a0)
       | None ->
         (match o1 with
          | Some _ ->
            chain o2 o1 (iterate k' b (refined a2 o2) (refined a1 o1) a0)
          | None -> WithBottom.NotBot (None, None))))
    k
