open Quadrivalent

type must0_must1 = { must0 : Z.t; must1 : Z.t }

(** val kb_top : must0_must1 **)

let kb_top =
  { must0 = (Z.neg Z.one); must1 = Z.zero }

(** val kb_bottom : must0_must1 **)

let kb_bottom =
  { must0 = Z.zero; must1 = (Z.neg Z.one) }

(** val kb_non_bottomb : must0_must1 -> bool **)

let kb_non_bottomb kb =
  Z.equal ((fun a b -> Z.logand a (Z.lognot b)) kb.must1 kb.must0) Z.zero

(** val singleton : Z.t -> must0_must1 **)

let singleton k =
  { must0 = k; must1 = k }

(** val join : must0_must1 -> must0_must1 -> must0_must1 **)

let join kb1 kb2 =
  { must0 = (Z.logor kb1.must0 kb2.must0); must1 =
    (Z.logand kb1.must1 kb2.must1) }

(** val kb_meet : must0_must1 -> must0_must1 -> must0_must1 **)

let kb_meet kb1 kb2 =
  { must0 = (Z.logand kb1.must0 kb2.must0); must1 =
    (Z.logor kb1.must1 kb2.must1) }

(** val unknown_bits : must0_must1 -> Z.t **)

let unknown_bits kb =
  Z.logxor kb.must0 kb.must1

(** val tail_start : must0_must1 -> int **)

let tail_start kb =
  Int.max
    (let x = kb.must0 in Z.numbits (if Z.lt x Z.zero then Z.lognot x else x))
    (let x = kb.must1 in Z.numbits (if Z.lt x Z.zero then Z.lognot x else x))

(** val tail : must0_must1 -> quadrivalent **)

let tail kb =
  to_quadrivalent (Z.lt kb.must0 Z.zero) (Z.leq Z.zero kb.must1)
