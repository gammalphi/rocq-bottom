
module WithTop :
 sig
  type 'a with_top =
  | Top
  | NotTop of 'a

  val lift2 :
    ('a1 -> 'a2 -> 'a3) -> 'a1 with_top -> 'a2 with_top -> 'a3 with_top
 end

module WithBottom :
 sig
  type 'a with_bottom =
  | Bot
  | NotBot of 'a

  val join :
    ('a1 -> 'a1 -> 'a1) -> 'a1 with_bottom -> 'a1 with_bottom -> 'a1
    with_bottom

  val meet :
    ('a1 -> 'a1 -> 'a1 with_bottom) -> 'a1 with_bottom -> 'a1 with_bottom ->
    'a1 with_bottom
 end
