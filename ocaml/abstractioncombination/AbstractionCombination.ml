
module WithTop =
 struct
  type 'a with_top =
  | Top
  | NotTop of 'a

  (** val lift2 :
      ('a1 -> 'a2 -> 'a3) -> 'a1 with_top -> 'a2 with_top -> 'a3 with_top **)

  let lift2 f a b =
    match a with
    | Top -> Top
    | NotTop a0 -> (match b with
                    | Top -> Top
                    | NotTop b0 -> NotTop (f a0 b0))
 end

module WithBottom =
 struct
  type 'a with_bottom =
  | Bot
  | NotBot of 'a

  (** val join :
      ('a1 -> 'a1 -> 'a1) -> 'a1 with_bottom -> 'a1 with_bottom -> 'a1
      with_bottom **)

  let join f a b =
    match a with
    | Bot -> b
    | NotBot a0 -> (match b with
                    | Bot -> a
                    | NotBot b0 -> NotBot (f a0 b0))

  (** val meet :
      ('a1 -> 'a1 -> 'a1 with_bottom) -> 'a1 with_bottom -> 'a1 with_bottom
      -> 'a1 with_bottom **)

  let meet f a b =
    match a with
    | Bot -> Bot
    | NotBot a0 -> (match b with
                    | Bot -> Bot
                    | NotBot b0 -> f a0 b0)
 end
