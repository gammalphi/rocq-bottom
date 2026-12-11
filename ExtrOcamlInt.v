(** ExtrOcamlInt.v - [Fuel] and [InBits], mapped onto native [int]. An
    [InBits.t] meets [Z] only through [InBits.to_Z] and [ZInBits.of_Z], which
    assume [ExtrOcamlZarith.v]'s [Z.t]. *)

From Stdlib Require Import ZArith NArith Extraction.
From FastExtraction Require Fuel InBits.
From FastExtraction Require Import ExtrOcamlZarith ExtrOcamlLiterals.

(** [Fuel.t] only counts down: [More] is left unbound, so code that builds fuel
    at run time fails to compile, and a count down from a constant cannot
    overflow. *)
Extract Inductive Fuel.t => "int" [ "0" "fuel_more_is_not_extractable" ]
 "(fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))".
(** Unbound names that say why. A constant is a literal, [64%fuel]. *)
Extract Inlined Constant Fuel.of_N => "fuel_constant_must_be_a_literal".
(** [of_N_unchecked] is proof-only. Should run-time fuel be needed, check it
    against [max_int] instead, as [InBits.add] does. *)
Extract Inlined Constant Fuel.of_N_unchecked => "fuel_of_N_unchecked_is_proof_only".
(** [InBits.t] is an [int]. Its constructor is proof-only, as
    [Fuel.of_N_unchecked] is. [InBits.add] raises where the sum leaves the
    [int]s, the finite resource behind them, instead of returning a sum
    [N.add] would not; the test is rearranged as [a <= max_int - b], so
    that it cannot overflow itself. *)
Extract Inductive InBits.t => "int" [ "inbits_of_N_is_proof_only" ]
 "(fun f w -> f w)".
Extract Inlined Constant InBits.add =>
  "(fun (a:int) (b:int) -> if a <= max_int - b then a + b else failwith ""InBits.add: overflow"")".
(** [InBits.add_checked]'s sum is at most its third argument, an [int]:
    native [+] is exact. *)
Extract Inlined Constant InBits.add_checked => "(fun a b _ -> a + b)".
(** [InBits.sub a b] carries [b <= a], where native [-] agrees with [N.sub]. *)
Extract Inlined Constant InBits.sub => "(-)".
Extract Inlined Constant InBits.max => "Int.max".
Extract Inlined Constant InBits.min => "Int.min".
Extract Inlined Constant InBits.to_Z => "Z.of_int".
Extract Inlined Constant InBits.eqb => "(fun (a:int) (b:int) -> a = b)".
Extract Inlined Constant InBits.leb => "(fun (a:int) (b:int) -> a <= b)".
Extract Inlined Constant InBits.ltb => "(fun (a:int) (b:int) -> a < b)".
(** [of_Z_unchecked] is proof-only: a [Z] becomes an [int] through [ZInBits.of_Z],
    which carries the bound [Z.to_int] needs. *)
Extract Inlined Constant InBits.of_Z_unchecked => "inbits_of_Z_unchecked_is_proof_only".
Extract Inlined Constant InBits.zero => "0".
Extract Inlined Constant InBits.one => "1".
Extract Inlined Constant InBits.two => "2".
Extract Inlined Constant InBits.three => "3".
Extract Inlined Constant InBits.four => "4".
Extract Inlined Constant InBits.five => "5".
Extract Inlined Constant InBits.six => "6".
Extract Inlined Constant InBits.seven => "7".
Extract Inlined Constant InBits.eight => "8".
Extract Inlined Constant InBits.nine => "9".
Extract Inlined Constant InBits.pred_case =>
  "(fun n z s -> if n = 0 then z () else s (n - 1))".
Extract Inlined Constant InBits.succ =>
  "(fun (a:int) -> if a < max_int then a + 1 else failwith ""InBits.succ: overflow"")".
(** The loops, as native [for] loops. The [ref] does not escape, so
    [ocamlopt] keeps it in a register: no heap cell, no write barrier.
    [find_down] and [for_down_until] are a [while], not a local [let rec]:
    that one allocates its closure on every call. Stopping sets [i] to [-1];
    nothing is allocated per step. *)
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

(** Literals ([Literals.v]): [Lit.of_N] only ever wraps one, so it is
    the identity, and the constants inline to the realization's arithmetic. *)
Extract Inlined Constant InBits.Lit.of_N => "".
Extract Inlined Constant Fuel.Lit.of_N => "".
Extraction Inline InBits.zero InBits.one InBits.two InBits.three InBits.four InBits.five InBits.six InBits.seven InBits.eight InBits.nine
  InBits.cat2 InBits.cat3 InBits.cat4 InBits.cat5 InBits.hcat3 InBits.hcat4 InBits.hcat5 InBits.hcat6 InBits.hcat7 InBits.hcat8.
Extraction Inline Fuel.zero Fuel.one Fuel.two Fuel.three Fuel.four Fuel.five Fuel.six Fuel.seven Fuel.eight Fuel.nine
  Fuel.cat2 Fuel.cat3 Fuel.cat4 Fuel.cat5 Fuel.hcat3 Fuel.hcat4 Fuel.hcat5 Fuel.hcat6 Fuel.hcat7 Fuel.hcat8.
