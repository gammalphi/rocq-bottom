(** PrimitiveExtraction.v - Rocq's number types, mapped onto zarith.

    The reusable half of extraction: [Z], [positive], [N], [nat], [bool] and
    their operations. *What* to extract is the driver's job
    (driver/extract.v), which Requires this file and brings its own
    [Extraction Language], [Separate Extraction] and [Extraction Inline]. A
    module of its own because a [coq.extraction] prelude can only [Require]
    from a theory in an *ancestor* directory (../dune, driver/dune).

    Not [ExtrOcamlZBigInt]: it targets [Big_int_Z.big_int], zarith's legacy
    shim, and realizes only floor division, leaving [Z.quot] as the Rocq
    binary algorithm. On [ZIntervalTransferAPI.Forward.quot], 200k divisions over 39-digit bounds:
    29.5s, against 0.019s once [Z.quot] is realized.

    Four rules.

    1. Realizing a constant hides its body, but extraction still walks it for
       dependencies, so follow a realization down: [Z.quot] is not done until
       [N.pos_div_eucl] is.

    2. No *copied* module may end up with [open BinInt]: that means an
       unrealized [Z] operation, and [BinInt]'s inner [module Z] would shadow
       zarith's. The OCaml build fails first, which is the alarm. Uncopied
       files ([PosDef.ml], ...) may keep their dead code.

    3. Realize only what the current roots reach, representations included;
       the rest stays commented for the domains not yet extracted (KnownBits
       the bits, ZIntervalCongruence the floor division, ZCongruence [Z.gcd]
       and [Z.quot]). To re-derive the live set: comment one out, rebuild,
       see whether the generated OCaml moves.

    4. Spell [Pos]/[N] realizations [PosDef.Pos.add], never [Pos.add]: the
       short names are [BinPos]/[BinNat] aliases and a realization on an
       alias is silently ignored. Each operation also exists twice, in
       [Corelib]'s [PosDef]/[NatDef]/[IntDef] and [Stdlib]'s
       [BinPos]/[BinNat]/[BinInt]. *)

From Stdlib Require Import ZArith NArith Extraction.
(* Primitives.v holds the operations that exist only to be realized here:
   they carry the precondition that lets a zarith primitive be named
   directly, instead of a guard standing in for Rocq's totality. *)
From RocqBottom Require Import Primitives.

(** Keep any Rocq module from being written to [Z.ml]/[N.ml]/[Q.ml], where
    it would shadow zarith's. *)
Extraction Blacklist Z N Q.

(** * Basic types

    Upstream's [ExtrOcamlBasic], spelled out so the whole inherited mapping
    is in one file and a Stdlib update cannot add to it silently. [sumbool]
    to [bool] is what makes a [decide equality] free, given [ssrbool.is_left]
    inlined in the driver. These nine are the exception to rule 3: [unit],
    [list] and [sumor] are unreached, but a mapping inherited in pieces is
    worse than one inherited whole. *)

Extract Inductive bool => bool [ true false ].
Extract Inductive option => option [ Some None ].
Extract Inductive sumbool => bool [ true false ].
(** The "" is upstream's hack: nicer output than "(,)". *)
Extract Inductive prod => "( * )" [ "" ].
Extract Inductive unit => unit [ "()" ].
Extract Inductive list => list [ "[]" "( :: )" ].
Extract Inductive sumor => option [ Some None ].

(** * Representation

    We want to extract Rocq's [Z] to zarith's [Z.t]. We also need [positive],
    because every nonzero literal is built from it ([1] is [Zpos xH], [5] is
    [Zpos (xI (xO xH))]). We want [Zpos] to cost nothing, which means it must
    be the identity ("" here) — and that is what forces [positive] to [Z.t]. *)

Extract Inductive positive => "Z.t"
 [ "(fun p -> Z.succ (Z.shift_left p 1))"
   "(fun p -> Z.shift_left p 1)"
   "Z.one" ]
 "(fun f2p1 f2p f1 p ->
  if Z.leq p Z.one then f1 ()
  else if Z.is_even p then f2p (Z.shift_right p 1)
  else f2p1 (Z.shift_right p 1))".


Extract Inductive Z => "Z.t"
 [ "Z.zero" "" "Z.neg" ]
 "(fun f0 fp fn z -> let s = Z.sign z in
  if s = 0 then f0 () else if s > 0 then fp z else fn (Z.neg z))".

(* [nat] is extracted as [int]. Fuel is not a [nat]: it has its own type,
   [Fuel.t], below. *)
Extract Inductive nat => "int" [ "0" "succ" ]
 "(fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))".

(** [Fuel.t] only counts down: [More] is left unbound, so code that builds fuel
    at run time fails to compile, and a count down from a constant cannot
    overflow. *)
Extract Inductive Fuel.t => "int" [ "0" "fuel_more_is_not_extractable" ]
 "(fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))".
(** Unbound names that say why. A constant is pinned in the driver. *)
Extract Inlined Constant Fuel.of_N => "fuel_constant_must_be_pinned".
(** [of_N_unchecked] is proof-only. Should run-time fuel be needed, check it
    against [max_int] instead, as [InBits.add] does. *)
Extract Inlined Constant Fuel.of_N_unchecked => "fuel_of_N_unchecked_is_proof_only".

(** Avoid polymorphic comparison *)
Extract Inlined Constant Nat.eqb => "(fun (x:int) (y:int) -> x = y)".
Extract Inlined Constant Nat.leb => "(fun (x:int) (y:int) -> x <= y)".

(** Spelled [Init.Nat.add] and not [Nat.add]: with [ZArith] imported (as the
    transfer-function sources do), the [+] notation elaborates to [Init.Nat.add].
    Note: to avoid introducing overflow on it, reserve it to the form x + constant. *)
Extract Inlined Constant Init.Nat.add => "(+)".

Extract Inlined Constant Nat.max => "Int.max".
Extract Inlined Constant Nat.min => "Int.min".

(** * [Z] operations

    Zarith raises where Rocq's [Z] is total ([_ / 0 = 0], [_ mod 0] is the
    dividend, [log2 _ = 0] below 1), so those realizations guard. To avoid this,
    we don't translate these operators, and use and redefine partial ones
    instead, proving in Rocq that their uses is safe (and we need no guard). *)
Extract Inlined Constant Z.add => "Z.add".
Extract Inlined Constant Z.sub => "Z.sub".
Extract Inlined Constant Z.mul => "Z.mul".
Extract Inlined Constant Z.opp => "Z.neg".
Extract Inlined Constant Z.succ => "Z.succ".
Extract Inlined Constant Z.pred => "Z.pred".
Extract Inlined Constant Z.abs => "Z.abs".
(* Extract Inlined Constant Z.sgn => "(fun x -> Z.of_int (Z.sign x))". *)
Extract Inlined Constant Z.min => "Z.min".
Extract Inlined Constant Z.max => "Z.max".
(** [Z.sqrt] is total on [Z] and returns [0] on a negative, but zarith's
    [Z.sqrt] raises on a negative, so it is realized through
    [Primitives.sqrt_positive_or_zero], which carries the non-negativity of
    the argument as a hypothesis. Used once per scan, in
    [mul_snap_threshold]. *)
Extract Inlined Constant sqrt_positive_or_zero => "Z.sqrt".
Extract Inlined Constant Z.double => "(fun x -> Z.shift_left x 1)".
(* Extract Inlined Constant Z.succ_double => "(fun x -> Z.succ (Z.shift_left x 1))". *)
(* Extract Inlined Constant Z.pred_double => "(fun x -> Z.pred (Z.shift_left x 1))". *)
(** [pos_sub p q] is [Zpos p - Zpos q]. *)
(* Extract Inlined Constant Z.pos_sub => "Z.sub". *)

(** Non-negative, and [gcd 0 0 = 0] on both sides. For ZCongruence. *)
Extract Inlined Constant Z.gcd => "Z.gcd".

Extract Inlined Constant Z.eqb => "Z.equal".
Extract Inlined Constant Z.eq_dec => "Z.equal".
(** [sumbool] is [bool], so a decision realizes like the matching test.
    [Z_lt_dec] is reached by [classify_divisor], which decides rather than
    tests so each branch carries its constructor's order fact. *)
Extract Inlined Constant Z_lt_dec => "Z.lt".
Extract Inlined Constant Z_lt_le_dec => "Z.lt".
Extract Inlined Constant Z_le_dec => "Z.leq".
Extract Inlined Constant Z.leb => "Z.leq".
Extract Inlined Constant Z.ltb => "Z.lt".
Extract Inlined Constant Z.geb => "Z.geq".
Extract Inlined Constant Z.gtb => "Z.gt".
Extract Inlined Constant Z.even => "(fun x -> Z.is_even x)".
(* Extract Inlined Constant Z.odd => "(fun x -> Z.is_odd x)". *)
(** ** Division

    Truncated (C99): zarith's [Z.div]/[Z.rem] round toward zero and give the
    remainder the dividend's sign, like Rocq's [Z.quot]/[Z.rem].
    [Primitives.quot_non_zero] is [Z.quot] with the divisor known non-zero; the
    proof erases, so it needs no guard, with nothing left to get wrong in the
    string. We explicitly do not provide a translation for Z.quot/rem/quotrem *)
Extract Inlined Constant quot_non_zero => "Z.div".
Extract Inlined Constant rem_non_zero => "Z.rem".
(** The floor and ceiling of the same division, with the divisor's
    non-zeroness a hypothesis rather than a guard, exactly as above. *)
Extract Inlined Constant fdiv_non_zero => "Z.fdiv".
Extract Inlined Constant cdiv_non_zero => "Z.cdiv".
(** Floor modulo at a positive divisor. Rocq's [Z.modulo] is floor; zarith's
    [Z.erem] is Euclidean, and the two agree when the divisor is positive,
    which is the only case the sites use (a [Z.abs] of a nonzero, or a power
    of two). *)
Extract Inlined Constant mod_positive => "Z.erem".
(** Divisibility test, total on both sides: [Z.divisible a b] is [b | a] with
    [b = 0] accepted, exactly [Z.modulo a b = 0]. *)
Extract Inlined Constant divisible => "Z.divisible".
(** CRT solution: the one extraction here that is an expression rather than a
    name. zarith exposes the Bezout pair only through [Z.gcdext], whose triple
    is ordered differently, and the coefficient must be reduced before it
    denotes one value for determinacy (which works despites the Bezout pair
    being unspecified). *)
Extract Inlined Constant crt_solution =>
  "(fun m2 m1 r2 d mm -> let (_, u, _) = Z.gcdext m2 m1 in Z.erem (Z.add r2 (Z.mul (Z.mul m2 u) d)) mm)".

(** ** Bits

    Rocq's [Z] and zarith agree on two's complement with infinite sign
    extension, so these map directly; KnownBits is written entirely in them.
    A bit index is a [Z] in Rocq and an [int] in zarith, and Rocq answers a
    negative index as if the bit were absent, so each guards the sign before
    [Z.to_int]. *)
Extract Inlined Constant Z.land => "Z.logand".
Extract Inlined Constant Z.lor => "Z.logor".
Extract Inlined Constant Z.lxor => "Z.logxor".
Extract Inlined Constant Z.lnot => "Z.lognot".
Extract Inlined Constant Z.ldiff => "(fun a b -> Z.logand a (Z.lognot b))".
(** [Z.testbit] is realized only at a [nat] index, through
    [Primitives.testbit_nat]: this makes it efficient, and guarantees that the
    right argument is positive, which ZArith requires. *)
Extract Inlined Constant testbit_nat => "Z.testbit".
(** This assertions generate literate values but keeps OCaml and Rocq in sync.  *)
Remark two_pinned : two = 2.
Proof. reflexivity. Qed.
Extract Inlined Constant two => "(Z.of_int 2)".
Remark shiftl_alloc_limit_pinned : shiftl_alloc_limit = 65536.
Proof. reflexivity. Qed.
Remark z_to_int_limit_pinned : z_to_int_limit = 2 ^ 62 - 1.
Proof. reflexivity. Qed.
Extract Inlined Constant shiftl_alloc_limit => "(Z.of_int 65536)".
Extract Inlined Constant z_to_int_limit => "(Z.of_int max_int)".
Extract Inlined Constant shiftl_positive_or_zero => "(fun x n -> Z.shift_left x (Z.to_int n))".
Extract Inlined Constant shiftr_positive_or_zero => "(fun x n -> Z.shift_right x (Z.to_int n))".
(** [shiftr_nat] is the [nat]-count right shift: the count is an [int] by
    construction and non-negative, so it maps straight to zarith's
    [Z.shift_right]. *)
Extract Inlined Constant shiftr_nat => "(fun x k -> Z.shift_right x k)".
(** [Z.div2] is the arithmetic shift, i.e. floor: [div2 (-1) = -1]. *)
Extract Inlined Constant Z.div2 => "(fun x -> Z.shift_right x 1)".
Extract Inlined Constant log2_positive => "(fun x -> Z.of_int (Z.log2 x))".
Extract Inlined Constant log2_nat_positive => "Z.log2".
(** [Z.trailing_zeros] is [max_int] at [0], which is why the argument carries
    [0 < m]; the count is an [int] on both sides. *)
Extract Inlined Constant trailing_zeros_positive => "Z.trailing_zeros".
Extract Inlined Constant trailing_zeros_nonzero => "Z.trailing_zeros".
(** [sub_le x y] carries [y <= x], where native [-] agrees with [Nat.sub]. *)
Extract Inlined Constant sub_le => "(fun (x:int) (y:int) -> x - y)".
(** [InBits.t] is an [int]. Its constructor is proof-only, as
    [Fuel.of_N_unchecked] is. [InBits.add] raises where the sum leaves the
    [int]s, the finite resource behind them, instead of returning a sum
    [Nat.add] would not; the test is rearranged as [a <= max_int - b], so
    that it cannot overflow itself. *)
Extract Inductive InBits.t => "int" [ "inbits_of_nat_is_proof_only" ]
 "(fun f w -> f w)".
Extract Inlined Constant InBits.to_nat => "(fun (w:int) -> w)".
Extract Inlined Constant InBits.add =>
  "(fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith ""InBits.add: overflow"")".
(** [InBits.add_checked]'s sum is at most its third argument, an [int]:
    native [+] is exact. *)
Extract Inlined Constant InBits.add_checked => "(fun (a:int) (b:int) _ -> a + b)".
(** [InBits.sub a b] carries [b <= a], where native [-] agrees with [Nat.sub]. *)
Extract Inlined Constant InBits.sub => "(fun (a:int) (b:int) -> a - b)".
Extract Inlined Constant InBits.max => "Int.max".
Extract Inlined Constant InBits.min => "Int.min".
Extract Inlined Constant InBits.to_Z => "Z.of_int".
Extract Inlined Constant InBits.eqb => "(fun (a:int) (b:int) -> a = b)".
Extract Inlined Constant InBits.leb => "(fun (a:int) (b:int) -> a <= b)".
Extract Inlined Constant InBits.ltb => "(fun (a:int) (b:int) -> a < b)".
(** [Z.to_int] raises above [max_int], where [Z.to_nat] would not; within
    it, it is exact on the non-negative [z] [const] requires. *)
Extract Inlined Constant InBits.const => "Z.to_int".
Extract Inlined Constant InBits.zero => "0".
Extract Inlined Constant InBits.one => "1".
Extract Inlined Constant InBits.two => "2".
Extract Inlined Constant InBits.six => "6".
Extract Inlined Constant InBits.succ =>
  "(fun (a:int) -> if a < max_int then a + 1 else failwith ""InBits.succ: overflow"")".
(** The [InBits] loops are the [nat] loops below, the index being an [int]
    either way. *)
Extract Inlined Constant InBits.for_up =>
  "(fun n f a -> let r = ref a in for i = 0 to n - 1 do r := f i !r done; !r)".
Extract Inlined Constant InBits.for_down =>
  "(fun n f a -> let r = ref a in for i = n - 1 downto 0 do r := f i !r done; !r)".
Extract Inlined Constant InBits.for_up_down =>
  "(fun n f a -> let r = ref a in for i = 0 to n - 1 do r := f i (n - 1 - i) !r done; !r)".
Extract Inlined Constant InBits.for_range =>
  "(fun lo hi f a -> let r = ref a in for i = lo to hi - 1 do r := f i !r done; !r)".
Extract Inlined Constant InBits.for_down_until =>
  "(fun n stop f a -> let r = ref a and i = ref (n - 1) in while !i >= 0 && not (stop !r) do r := f !i !r; i := !i - 1 done; !r)".
Extract Inlined Constant InBits.find_down =>
  "(fun n f dflt -> let i = ref (n - 1) and r = ref dflt in while !i >= 0 do (match f !i with Some b -> r := b; i := -1 | None -> i := !i - 1) done; !r)".
(** [ZInBits] is realized as the [_nat] primitives it stands for. zarith's
    [Z.numbits] is [ZInBits.size], and its [Z.log2] is [log2_nat_positive]
    on a positive argument: both exact, on any [Z] in memory. *)
Extract Inlined Constant ZInBits.testbit => "Z.testbit".
Extract Inlined Constant ZInBits.popcount => "Z.popcount".
Extract Inlined Constant ZInBits.shiftr => "(fun x k -> Z.shift_right x k)".
Extract Inlined Constant ZInBits.pow2 => "(fun k -> Z.shift_left Z.one k)".
Remark zinbits_ones_pow2 (k : InBits.t) : ZInBits.ones k = Z.pred (ZInBits.pow2 k).
Proof. reflexivity. Qed.
Remark zinbits_pow2_succ_two (k : InBits.t) :
  ZInBits.pow2_succ k = Z.shiftl 2 (Z.of_nat k).
Proof.
  unfold ZInBits.pow2_succ, pow2_nat.
  rewrite Z.shiftl_mul_pow2, Nat2Z.inj_add, Z.pow_add_r by apply Nat2Z.is_nonneg.
  rewrite Z.mul_comm. reflexivity.
Qed.
Extract Inlined Constant ZInBits.pow2_succ => "(fun k -> Z.shift_left (Z.of_int 2) k)".
Extract Inlined Constant ZInBits.ones => "(fun k -> Z.pred (Z.shift_left Z.one k))".
Extract Inlined Constant ZInBits.size => "zinbits_size_is_proof_only".
Extract Inlined Constant ZInBits.numbits => "Z.numbits".
Extract Inlined Constant ZInBits.log2_positive => "Z.log2".
Extract Inlined Constant ZInBits.trailing_zeros_positive => "Z.trailing_zeros".
Extract Inlined Constant ZInBits.trailing_zeros_nonzero => "Z.trailing_zeros".
(** [popcount_nonneg] carries zarith's own precondition [0 <= x]. *)
Extract Inlined Constant popcount_nonneg => "Z.popcount".
(** The loops, as native [for] loops. The [ref] does not escape, so
    [ocamlopt] keeps it in a register: no heap cell, no write barrier. *)
Extract Inlined Constant for_up =>
  "(fun n f a -> let r = ref a in for i = 0 to n - 1 do r := f i !r done; !r)".
Extract Inlined Constant for_down =>
  "(fun n f a -> let r = ref a in for i = n - 1 downto 0 do r := f i !r done; !r)".
Extract Inlined Constant for_up_down =>
  "(fun n f a -> let r = ref a in for i = 0 to n - 1 do r := f i (n - 1 - i) !r done; !r)".
(** A [while], not a local [let rec]: that one allocates its closure on
    every call. Stopping sets [i] to [-1]; nothing is allocated per step. *)
Extract Inlined Constant find_down =>
  "(fun n f dflt -> let i = ref (n - 1) and r = ref dflt in while !i >= 0 do (match f !i with Some b -> r := b; i := -1 | None -> i := !i - 1) done; !r)".

Remark pow2_nat_shiftl (k : nat) : pow2_nat k = Z.shiftl 1 (Z.of_nat k).
Proof.
  unfold pow2_nat.
  rewrite Z.shiftl_mul_pow2 by apply Nat2Z.is_nonneg.
  symmetry. apply Z.mul_1_l.
Qed.
Extract Inlined Constant pow2_nat => "(fun k -> Z.shift_left Z.one k)".

(** On the closure of [Z.compare]; same caveat about unqualified
    [Eq]/[Lt]/[Gt] as there. *)
(* Extract Inlined Constant CompOpp =>
 "(function Eq -> Eq | Lt -> Gt | Gt -> Lt)". *)


(** ** Conversions

    We don't implement [Z.to_nat], to avoid any overflow.  Only the [nat]-to-[Z]
    direction, which is total, is realized. *)
Extract Inlined Constant Z.of_nat => "Z.of_int".

(** * Booleans. Without these, [negb]/[andb]/[orb] stay Rocq definitions
    rather than OCaml's native ones. The laziness of [&&]/[||] is
    unobservable here: extracted code is pure and total. *)
Extract Inlined Constant negb => "not".
Extract Inlined Constant andb => "(&&)".
Extract Inlined Constant orb => "(||)".
Extract Inlined Constant xorb => "(<>)".
Extract Inlined Constant Bool.eqb => "(=)".


(** * Pairs and other data types *)
Extract Inlined Constant fst => "fst".
Extract Inlined Constant snd => "snd".
