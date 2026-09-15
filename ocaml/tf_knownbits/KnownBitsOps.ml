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
