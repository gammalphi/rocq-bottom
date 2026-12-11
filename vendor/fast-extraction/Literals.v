(** Literals.v - Literals for the counts that extract to [int] ([InBits.t],
    [Fuel.t]). A literal is a named constant: one of the ten digits, [catN] of
    [N] [digit]s up to [dec_limit], and above it [hcatN] of [N] [byte]s, at most
    eight, up to [2^64]. A carrier gets the constants by
    including [Make], and maps [lit] onto them with a [Number Notation … via
    lit], which reads decimal or hex
    and prints back in the representation the value selects. A [digit] or a
    [byte] is realized as an [int] literal and [catN] / [hcatN] as plain
    arithmetic, so the extracted code reads the number ([1000042] is
    [hcat3 0x0f 0x42 0x6a]) and [ocamlopt] folds it to the constant. The
    argument types are the bound, so no check is needed, except on the first
    of eight bytes, checked against [max_int] by the realization.

    [lia] reads a literal: its [zify] pre-hook unfolds the [literals] hint
    database, which [Make] fills. *)
From Stdlib Require Import NArith List Zify.
Import ListNotations.

Inductive digit := D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8 | D9.

Definition digit_to_N (d : digit) : N :=
  match d with
  | D0 => 0 | D1 => 1 | D2 => 2 | D3 => 3 | D4 => 4
  | D5 => 5 | D6 => 6 | D7 => 7 | D8 => 8 | D9 => 9
  end%N.

Inductive byte :=
| x00 | x01 | x02 | x03 | x04 | x05 | x06 | x07 | x08 | x09 | x0a | x0b | x0c | x0d | x0e | x0f
| x10 | x11 | x12 | x13 | x14 | x15 | x16 | x17 | x18 | x19 | x1a | x1b | x1c | x1d | x1e | x1f
| x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x2a | x2b | x2c | x2d | x2e | x2f
| x30 | x31 | x32 | x33 | x34 | x35 | x36 | x37 | x38 | x39 | x3a | x3b | x3c | x3d | x3e | x3f
| x40 | x41 | x42 | x43 | x44 | x45 | x46 | x47 | x48 | x49 | x4a | x4b | x4c | x4d | x4e | x4f
| x50 | x51 | x52 | x53 | x54 | x55 | x56 | x57 | x58 | x59 | x5a | x5b | x5c | x5d | x5e | x5f
| x60 | x61 | x62 | x63 | x64 | x65 | x66 | x67 | x68 | x69 | x6a | x6b | x6c | x6d | x6e | x6f
| x70 | x71 | x72 | x73 | x74 | x75 | x76 | x77 | x78 | x79 | x7a | x7b | x7c | x7d | x7e | x7f
| x80 | x81 | x82 | x83 | x84 | x85 | x86 | x87 | x88 | x89 | x8a | x8b | x8c | x8d | x8e | x8f
| x90 | x91 | x92 | x93 | x94 | x95 | x96 | x97 | x98 | x99 | x9a | x9b | x9c | x9d | x9e | x9f
| xa0 | xa1 | xa2 | xa3 | xa4 | xa5 | xa6 | xa7 | xa8 | xa9 | xaa | xab | xac | xad | xae | xaf
| xb0 | xb1 | xb2 | xb3 | xb4 | xb5 | xb6 | xb7 | xb8 | xb9 | xba | xbb | xbc | xbd | xbe | xbf
| xc0 | xc1 | xc2 | xc3 | xc4 | xc5 | xc6 | xc7 | xc8 | xc9 | xca | xcb | xcc | xcd | xce | xcf
| xd0 | xd1 | xd2 | xd3 | xd4 | xd5 | xd6 | xd7 | xd8 | xd9 | xda | xdb | xdc | xdd | xde | xdf
| xe0 | xe1 | xe2 | xe3 | xe4 | xe5 | xe6 | xe7 | xe8 | xe9 | xea | xeb | xec | xed | xee | xef
| xf0 | xf1 | xf2 | xf3 | xf4 | xf5 | xf6 | xf7 | xf8 | xf9 | xfa | xfb | xfc | xfd | xfe | xff.

Definition byte_to_N (b : byte) : N :=
  match b with
  | x00 => 0 | x01 => 1 | x02 => 2 | x03 => 3 | x04 => 4 | x05 => 5 | x06 => 6 | x07 => 7
  | x08 => 8 | x09 => 9 | x0a => 10 | x0b => 11 | x0c => 12 | x0d => 13 | x0e => 14 | x0f => 15
  | x10 => 16 | x11 => 17 | x12 => 18 | x13 => 19 | x14 => 20 | x15 => 21 | x16 => 22 | x17 => 23
  | x18 => 24 | x19 => 25 | x1a => 26 | x1b => 27 | x1c => 28 | x1d => 29 | x1e => 30 | x1f => 31
  | x20 => 32 | x21 => 33 | x22 => 34 | x23 => 35 | x24 => 36 | x25 => 37 | x26 => 38 | x27 => 39
  | x28 => 40 | x29 => 41 | x2a => 42 | x2b => 43 | x2c => 44 | x2d => 45 | x2e => 46 | x2f => 47
  | x30 => 48 | x31 => 49 | x32 => 50 | x33 => 51 | x34 => 52 | x35 => 53 | x36 => 54 | x37 => 55
  | x38 => 56 | x39 => 57 | x3a => 58 | x3b => 59 | x3c => 60 | x3d => 61 | x3e => 62 | x3f => 63
  | x40 => 64 | x41 => 65 | x42 => 66 | x43 => 67 | x44 => 68 | x45 => 69 | x46 => 70 | x47 => 71
  | x48 => 72 | x49 => 73 | x4a => 74 | x4b => 75 | x4c => 76 | x4d => 77 | x4e => 78 | x4f => 79
  | x50 => 80 | x51 => 81 | x52 => 82 | x53 => 83 | x54 => 84 | x55 => 85 | x56 => 86 | x57 => 87
  | x58 => 88 | x59 => 89 | x5a => 90 | x5b => 91 | x5c => 92 | x5d => 93 | x5e => 94 | x5f => 95
  | x60 => 96 | x61 => 97 | x62 => 98 | x63 => 99 | x64 => 100 | x65 => 101 | x66 => 102 | x67 => 103
  | x68 => 104 | x69 => 105 | x6a => 106 | x6b => 107 | x6c => 108 | x6d => 109 | x6e => 110 | x6f => 111
  | x70 => 112 | x71 => 113 | x72 => 114 | x73 => 115 | x74 => 116 | x75 => 117 | x76 => 118 | x77 => 119
  | x78 => 120 | x79 => 121 | x7a => 122 | x7b => 123 | x7c => 124 | x7d => 125 | x7e => 126 | x7f => 127
  | x80 => 128 | x81 => 129 | x82 => 130 | x83 => 131 | x84 => 132 | x85 => 133 | x86 => 134 | x87 => 135
  | x88 => 136 | x89 => 137 | x8a => 138 | x8b => 139 | x8c => 140 | x8d => 141 | x8e => 142 | x8f => 143
  | x90 => 144 | x91 => 145 | x92 => 146 | x93 => 147 | x94 => 148 | x95 => 149 | x96 => 150 | x97 => 151
  | x98 => 152 | x99 => 153 | x9a => 154 | x9b => 155 | x9c => 156 | x9d => 157 | x9e => 158 | x9f => 159
  | xa0 => 160 | xa1 => 161 | xa2 => 162 | xa3 => 163 | xa4 => 164 | xa5 => 165 | xa6 => 166 | xa7 => 167
  | xa8 => 168 | xa9 => 169 | xaa => 170 | xab => 171 | xac => 172 | xad => 173 | xae => 174 | xaf => 175
  | xb0 => 176 | xb1 => 177 | xb2 => 178 | xb3 => 179 | xb4 => 180 | xb5 => 181 | xb6 => 182 | xb7 => 183
  | xb8 => 184 | xb9 => 185 | xba => 186 | xbb => 187 | xbc => 188 | xbd => 189 | xbe => 190 | xbf => 191
  | xc0 => 192 | xc1 => 193 | xc2 => 194 | xc3 => 195 | xc4 => 196 | xc5 => 197 | xc6 => 198 | xc7 => 199
  | xc8 => 200 | xc9 => 201 | xca => 202 | xcb => 203 | xcc => 204 | xcd => 205 | xce => 206 | xcf => 207
  | xd0 => 208 | xd1 => 209 | xd2 => 210 | xd3 => 211 | xd4 => 212 | xd5 => 213 | xd6 => 214 | xd7 => 215
  | xd8 => 216 | xd9 => 217 | xda => 218 | xdb => 219 | xdc => 220 | xdd => 221 | xde => 222 | xdf => 223
  | xe0 => 224 | xe1 => 225 | xe2 => 226 | xe3 => 227 | xe4 => 228 | xe5 => 229 | xe6 => 230 | xe7 => 231
  | xe8 => 232 | xe9 => 233 | xea => 234 | xeb => 235 | xec => 236 | xed => 237 | xee => 238 | xef => 239
  | xf0 => 240 | xf1 => 241 | xf2 => 242 | xf3 => 243 | xf4 => 244 | xf5 => 245 | xf6 => 246 | xf7 => 247
  | xf8 => 248 | xf9 => 249 | xfa => 250 | xfb => 251 | xfc => 252 | xfd => 253 | xfe => 254 | xff => 255
  end%N.

Definition bytes : list byte :=
  [x00; x01; x02; x03; x04; x05; x06; x07; x08; x09; x0a; x0b; x0c; x0d; x0e; x0f;
   x10; x11; x12; x13; x14; x15; x16; x17; x18; x19; x1a; x1b; x1c; x1d; x1e; x1f;
   x20; x21; x22; x23; x24; x25; x26; x27; x28; x29; x2a; x2b; x2c; x2d; x2e; x2f;
   x30; x31; x32; x33; x34; x35; x36; x37; x38; x39; x3a; x3b; x3c; x3d; x3e; x3f;
   x40; x41; x42; x43; x44; x45; x46; x47; x48; x49; x4a; x4b; x4c; x4d; x4e; x4f;
   x50; x51; x52; x53; x54; x55; x56; x57; x58; x59; x5a; x5b; x5c; x5d; x5e; x5f;
   x60; x61; x62; x63; x64; x65; x66; x67; x68; x69; x6a; x6b; x6c; x6d; x6e; x6f;
   x70; x71; x72; x73; x74; x75; x76; x77; x78; x79; x7a; x7b; x7c; x7d; x7e; x7f;
   x80; x81; x82; x83; x84; x85; x86; x87; x88; x89; x8a; x8b; x8c; x8d; x8e; x8f;
   x90; x91; x92; x93; x94; x95; x96; x97; x98; x99; x9a; x9b; x9c; x9d; x9e; x9f;
   xa0; xa1; xa2; xa3; xa4; xa5; xa6; xa7; xa8; xa9; xaa; xab; xac; xad; xae; xaf;
   xb0; xb1; xb2; xb3; xb4; xb5; xb6; xb7; xb8; xb9; xba; xbb; xbc; xbd; xbe; xbf;
   xc0; xc1; xc2; xc3; xc4; xc5; xc6; xc7; xc8; xc9; xca; xcb; xcc; xcd; xce; xcf;
   xd0; xd1; xd2; xd3; xd4; xd5; xd6; xd7; xd8; xd9; xda; xdb; xdc; xdd; xde; xdf;
   xe0; xe1; xe2; xe3; xe4; xe5; xe6; xe7; xe8; xe9; xea; xeb; xec; xed; xee; xef;
   xf0; xf1; xf2; xf3; xf4; xf5; xf6; xf7; xf8; xf9; xfa; xfb; xfc; xfd; xfe; xff].

Definition byte_of_N (n : N) : byte := nth (N.to_nat n) bytes x00.

(** Decimal up to here, hex above. *)
Definition dec_limit : N := 65536.

Definition dec2 (a b : digit) : N := (digit_to_N a * 10 + digit_to_N b)%N.
Definition dec3 (a b c : digit) : N := ((digit_to_N a * 10 + digit_to_N b) * 10 + digit_to_N c)%N.
Definition dec4 (a b c d : digit) : N := (((digit_to_N a * 10 + digit_to_N b) * 10 + digit_to_N c) * 10 + digit_to_N d)%N.
Definition dec5 (a b c d e : digit) : N := ((((digit_to_N a * 10 + digit_to_N b) * 10 + digit_to_N c) * 10 + digit_to_N d) * 10 + digit_to_N e)%N.

Definition hex3 (a b c : byte) : N := ((byte_to_N a * 256 + byte_to_N b) * 256 + byte_to_N c)%N.
Definition hex4 (a b c d : byte) : N := (((byte_to_N a * 256 + byte_to_N b) * 256 + byte_to_N c) * 256 + byte_to_N d)%N.
Definition hex5 (a b c d e : byte) : N := ((((byte_to_N a * 256 + byte_to_N b) * 256 + byte_to_N c) * 256 + byte_to_N d) * 256 + byte_to_N e)%N.
Definition hex6 (a b c d e f : byte) : N := (((((byte_to_N a * 256 + byte_to_N b) * 256 + byte_to_N c) * 256 + byte_to_N d) * 256 + byte_to_N e) * 256 + byte_to_N f)%N.
Definition hex7 (a b c d e f g : byte) : N := ((((((byte_to_N a * 256 + byte_to_N b) * 256 + byte_to_N c) * 256 + byte_to_N d) * 256 + byte_to_N e) * 256 + byte_to_N f) * 256 + byte_to_N g)%N.
Definition hex8 (a b c d e f g h : byte) : N := (((((((byte_to_N a * 256 + byte_to_N b) * 256 + byte_to_N c) * 256 + byte_to_N d) * 256 + byte_to_N e) * 256 + byte_to_N f) * 256 + byte_to_N g) * 256 + byte_to_N h)%N.

Inductive lit :=
| L0 | L1 | L2 | L3 | L4 | L5 | L6 | L7 | L8 | L9
| C2 (a b : digit)
| C3 (a b c : digit)
| C4 (a b c d : digit)
| C5 (a b c d e : digit)
| H3 (a b c : byte)
| H4 (a b c d : byte)
| H5 (a b c d e : byte)
| H6 (a b c d e f : byte)
| H7 (a b c d e f g : byte)
| H8 (a b c d e f g h : byte).

Definition leaf (d : digit) : lit :=
  match d with
  | D0 => L0 | D1 => L1 | D2 => L2 | D3 => L3 | D4 => L4
  | D5 => L5 | D6 => L6 | D7 => L7 | D8 => L8 | D9 => L9
  end.

Fixpoint digits (u : Decimal.uint) : list digit :=
  match u with
  | Decimal.Nil => []
  | Decimal.D0 u => D0 :: digits u | Decimal.D1 u => D1 :: digits u
  | Decimal.D2 u => D2 :: digits u | Decimal.D3 u => D3 :: digits u
  | Decimal.D4 u => D4 :: digits u | Decimal.D5 u => D5 :: digits u
  | Decimal.D6 u => D6 :: digits u | Decimal.D7 u => D7 :: digits u
  | Decimal.D8 u => D8 :: digits u | Decimal.D9 u => D9 :: digits u
  end.

Definition of_digits (l : list digit) : option lit :=
  match l with
  | [a] => Some (leaf a)
  | [a; b] => Some (C2 a b)
  | [a; b; c] => Some (C3 a b c)
  | [a; b; c; d] => Some (C4 a b c d)
  | [a; b; c; d; e] => Some (C5 a b c d e)
  | _ => None
  end.

(** The [k] low bytes of [n], most significant first. *)
Fixpoint to_bytes (k : nat) (n : N) : list byte :=
  match k with
  | O => []
  | S k => to_bytes k (n / 256) ++ [byte_of_N (n mod 256)]
  end%N.

Definition of_bytes (l : list byte) : option lit :=
  match l with
  | [a; b; c] => Some (H3 a b c)
  | [a; b; c; d] => Some (H4 a b c d)
  | [a; b; c; d; e] => Some (H5 a b c d e)
  | [a; b; c; d; e; f] => Some (H6 a b c d e f)
  | [a; b; c; d; e; f; g] => Some (H7 a b c d e f g)
  | [a; b; c; d; e; f; g; h] => Some (H8 a b c d e f g h)
  | _ => None
  end.

(** One tree per value: no leading zero, decimal exactly up to [dec_limit]. *)
Definition of_N (n : N) : option lit :=
  if (n <=? dec_limit)%N then of_digits (digits (N.to_uint n))
  else of_bytes (to_bytes (N.to_nat ((N.size n + 7) / 8)) n).

Definition of_uint (u : Number.uint) : option lit := of_N (N.of_num_uint u).

Definition to_N (l : lit) : N :=
  match l with
  | L0 => 0 | L1 => 1 | L2 => 2 | L3 => 3 | L4 => 4
  | L5 => 5 | L6 => 6 | L7 => 7 | L8 => 8 | L9 => 9
  | C2 a b => dec2 a b
  | C3 a b c => dec3 a b c
  | C4 a b c d => dec4 a b c d
  | C5 a b c d e => dec5 a b c d e
  | H3 a b c => hex3 a b c
  | H4 a b c d => hex4 a b c d
  | H5 a b c d e => hex5 a b c d e
  | H6 a b c d e f => hex6 a b c d e f
  | H7 a b c d e f g => hex7 a b c d e f g
  | H8 a b c d e f g h => hex8 a b c d e f g h
  end%N.

(** [None] off the tree [of_N] builds: such a constant prints as itself. *)
Definition to_uint (l : lit) : option Number.uint :=
  let n := to_N l in
  match l with
  | L0 | L1 | L2 | L3 | L4 | L5 | L6 | L7 | L8 | L9 =>
      Some (Number.UIntDecimal (N.to_uint n))
  | C2 a _ | C3 a _ _ | C4 a _ _ _ | C5 a _ _ _ _ =>
      if ((0 <? digit_to_N a) && (n <=? dec_limit))%N%bool
      then Some (Number.UIntDecimal (N.to_uint n)) else None
  | H3 a _ _ | H4 a _ _ _ | H5 a _ _ _ _ | H6 a _ _ _ _ _ | H7 a _ _ _ _ _ _
  | H8 a _ _ _ _ _ _ _ =>
      if ((0 <? byte_to_N a) && (dec_limit <? n))%N%bool
      then Some (Number.UIntHexadecimal (N.to_hex_uint n)) else None
  end.

Create HintDb literals discriminated.
#[global] Hint Unfold digit_to_N byte_to_N dec2 dec3 dec4 dec5 hex3 hex4 hex5 hex6 hex7 hex8 : literals.

(** A carrier: [of_N] is realized as the identity on [int], and is applied
    to literals only. *)
Module Type CARRIER.
  Parameter t : Type.
  Parameter of_N : N -> t.
End CARRIER.

(** The constants a carrier's [Number Notation] maps [lit] onto. *)
Module Make (C : CARRIER).
  Definition zero : C.t := C.of_N (digit_to_N D0).
  Definition one : C.t := C.of_N (digit_to_N D1).
  Definition two : C.t := C.of_N (digit_to_N D2).
  Definition three : C.t := C.of_N (digit_to_N D3).
  Definition four : C.t := C.of_N (digit_to_N D4).
  Definition five : C.t := C.of_N (digit_to_N D5).
  Definition six : C.t := C.of_N (digit_to_N D6).
  Definition seven : C.t := C.of_N (digit_to_N D7).
  Definition eight : C.t := C.of_N (digit_to_N D8).
  Definition nine : C.t := C.of_N (digit_to_N D9).
  Definition cat2 (a b : digit) : C.t := C.of_N (dec2 a b).
  Definition cat3 (a b c : digit) : C.t := C.of_N (dec3 a b c).
  Definition cat4 (a b c d : digit) : C.t := C.of_N (dec4 a b c d).
  Definition cat5 (a b c d e : digit) : C.t := C.of_N (dec5 a b c d e).
  Definition hcat3 (a b c : byte) : C.t := C.of_N (hex3 a b c).
  Definition hcat4 (a b c d : byte) : C.t := C.of_N (hex4 a b c d).
  Definition hcat5 (a b c d e : byte) : C.t := C.of_N (hex5 a b c d e).
  Definition hcat6 (a b c d e f : byte) : C.t := C.of_N (hex6 a b c d e f).
  Definition hcat7 (a b c d e f g : byte) : C.t := C.of_N (hex7 a b c d e f g).
  Definition hcat8 (a b c d e f g h : byte) : C.t := C.of_N (hex8 a b c d e f g h).
  #[global] Hint Unfold C.of_N zero one two three four five six seven eight nine cat2 cat3 cat4 cat5 hcat3 hcat4 hcat5 hcat6 hcat7 hcat8 : literals.
End Make.

(** [zify_pre_hook] is there to be redefined; the [progress] keeps the
    reduction off goals without a literal. *)
Ltac Zify.zify_pre_hook ::=
  try (progress autounfold with literals in *; cbv beta iota in * ).
