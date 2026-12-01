open KnownBits

(** val kb_lor : must0_must1 -> must0_must1 -> must0_must1 **)

let kb_lor kb1 kb2 =
  { must0 = (Z.logor kb1.must0 kb2.must0); must1 =
    (Z.logor kb1.must1 kb2.must1) }

(** val kb_land : must0_must1 -> must0_must1 -> must0_must1 **)

let kb_land kb1 kb2 =
  { must0 = (Z.logand kb1.must0 kb2.must0); must1 =
    (Z.logand kb1.must1 kb2.must1) }

(** val kb_lxor : must0_must1 -> must0_must1 -> must0_must1 **)

let kb_lxor kb1 kb2 =
  let xor00 = Z.logxor kb1.must0 kb2.must0 in
  let xor11 = Z.logxor kb1.must1 kb2.must1 in
  let unknown = Z.logxor kb1.must0 kb1.must1 in
  { must0 = (Z.logor (Z.logor xor00 xor11) unknown); must1 =
  (Z.logand xor00 xor11) }

(** val kb_backward_land_left :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_backward_land_left kb2 kb1 kb0 =
  { must0 =
    ((fun a b -> Z.logand a (Z.lognot b)) kb2.must0
      (Z.logor ((fun a b -> Z.logand a (Z.lognot b)) kb1.must1 kb0.must0)
        ((fun a b -> Z.logand a (Z.lognot b)) kb0.must1 kb1.must0)));
    must1 = (Z.logor kb2.must1 kb0.must1) }

(** val kb_backward_lor_left :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_backward_lor_left kb2 kb1 kb0 =
  { must0 = (Z.logand kb2.must0 kb0.must0); must1 =
    (Z.logor kb2.must1
      (Z.logor ((fun a b -> Z.logand a (Z.lognot b)) kb0.must1 kb1.must0)
        ((fun a b -> Z.logand a (Z.lognot b)) kb1.must1 kb0.must0))) }

(** val kb_backward_lxor_left :
    must0_must1 -> must0_must1 -> must0_must1 -> must0_must1 **)

let kb_backward_lxor_left kb2 kb1 kb0 =
  let u =
    Z.logor (Z.logxor kb1.must0 kb1.must1) (Z.logxor kb0.must0 kb0.must1)
  in
  let v = Z.logxor kb1.must1 kb0.must1 in
  { must0 = (Z.logand kb2.must0 (Z.logor u v)); must1 =
  (Z.logor kb2.must1 ((fun a b -> Z.logand a (Z.lognot b)) v u)) }
