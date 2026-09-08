(** Primitives.v - Additional Rocq operations, directly mapping to native OCaml
    primitives.

    For partial functions, the goal is to have 1:1 extraction from Rocq to
    Ocaml, which implies that the function takes a precondition that the
    arguments are in the domain.

    We use [Z] for arguments that extract to [Z.t], and [nat] to those that
    extract to positive [int] (like bit indexes).

    TODO: bitvector types corresponding to [int], [Int64.t] etc.; and make sure
    we check all overflows. *)

From Stdlib Require Import ZArith Lia ssreflect.

Open Scope Z_scope.

(** [Z.testbit] at a bit index counted in [nat]. *)
Definition testbit_nat (x : Z) (k : nat) : bool := Z.testbit x (Z.of_nat k).

(** [2^k] at an exponent counted in [nat]. *)
Definition pow2_nat (k : nat) : Z := Z.pow 2 (Z.of_nat k).

(** * Numeric literals

    Under the [positive] realization ([PrimitiveExtraction.v]) a literal is not
    a constant in the extracted code: [2] comes out as [Z.shift_left Z.one 1].
    To avoid this, we explicitly extract some constants. *)
Definition two : Z := 2.

Definition ones_nat (k : nat) : Z := Z.pred (pow2_nat k).

Lemma ones_nat_ones (k : nat) : ones_nat k = Z.ones (Z.of_nat k).
Proof. unfold ones_nat, pow2_nat. rewrite Z.ones_equiv. reflexivity. Qed.

(** * [Z.log2] *)

Definition log2_positive (x : Z) (Hx : 0 < x) : Z := Z.log2 x.
Definition log2_nat_positive (x : Z) (Hx : 0 < x) : nat := Z.to_nat (Z.log2 x).

(* Do not automatically simplify. *)
Arguments log2_positive : simpl never.
Arguments log2_nat_positive : simpl never.

(** The two ways a sign becomes the [<> 0] the divisions below ask for.
    [Z.lt_neq] covers the negative case on the nose but yields [0 <> c] in the
    positive one, which is the wrong orientation, so both are named here.

    The negative form takes the *magnitude*: its callers work on magnitudes and
    negate at the end, so [0 < c] is what they hold and [- c <> 0] is what they
    owe. *)
Lemma strictly_positive_non_zero (c : Z) : 0 < c -> c <> 0.
Proof. lia. Qed.

Lemma strictly_negative_non_zero (c : Z) : 0 < c -> - c <> 0.
Proof. lia. Qed.

(** Truncated (C99) division and remainder as the partial function it is in OCaml. *)
Definition quot_non_zero (x y : Z) (Hy : y <> 0) : Z := Z.quot x y.
Definition rem_non_zero (x y : Z) (Hy : y <> 0) : Z := Z.rem x y.

Arguments quot_non_zero : simpl never.
Arguments rem_non_zero : simpl never.

(** Floor and ceiling division, on the same bargain: the divisor's
    non-zeroness is a hypothesis rather than a guard, so each maps to a single
    zarith call ([Z.fdiv], [Z.cdiv]).

    Rocq's [Z.div] rounds toward minus infinity, so it i* the floor; the
    ceiling is [- ((- x) / y)], which is [⌈x/y⌉] at either sign of [y]. *)
Definition fdiv_non_zero (x y : Z) (Hy : y <> 0) : Z := Z.div x y.
Definition cdiv_non_zero (x y : Z) (Hy : y <> 0) : Z := - Z.div (- x) y.

Arguments fdiv_non_zero : simpl never.
Arguments cdiv_non_zero : simpl never.

(** Floor modulo as the partial function it is in OCaml. Rocq's [Z.modulo]
    is floor (rounds toward −∞); zarith's [Z.erem] is Euclidean, but the two
    agree when the divisor is positive, which is the only case used here. *)
Definition mod_positive (x y : Z) (Hy : 0 < y) : Z := Z.modulo x y.

Arguments mod_positive : simpl never.

(** Divisibility test, for the congruence tests ([cong_div], [cong_quot],
    [may_be_true_eqb]). Every division convention (truncated, euclidian) puts
    the same multiples of [b] in the remainder, so *whether* it is zero does not
    depend on the convention. *)
Definition divisible (a b : Z) (Hb : b <> 0) : bool := Z.eqb (Z.modulo a b) 0.

Arguments divisible : simpl never.

(** * CRT (Chinese Remainder Theorem) solution

    [crt_solution m2 m1 r2 d M] is the representative in [[0,M)] of the class
    solving [z ≡ r2 (mod m2)] and [z ≡ r1 (mod m1)], where [d = (r1-r2)/g] and
    [M = lcm(m2,m1)]: [r2 + m2·u·d] reduced modulo [M], for [u] a Bézout
    coefficient of [m2].

    The modulo step is what makes the result *determinate*, and determinacy is
    what the extraction requires. zarith exposes the Bézout pair only through
    [Z.gcdext], which leaves [u] unspecified (GMP's [mpn_gcdext] changed its
    choice between 4.3.0 and 4.3.1), so a primitive returning [u] itself would
    not denote one value. But [u] is determined modulo [m1/g], hence [m2·u·d]
    modulo [M]; the reduced value is the same for every pair
    ([crt_solution_unique]), so the extracted expression is an equality the
    proof can rely on. One extended Euclid replaces a gcd and a modular
    inverse. *)
Definition crt_solution (m2 m1 r2 d M : Z) (HM : 0 < M) : Z :=
  let '(u, _, _) := Z.extgcd m2 m1 in mod_positive (r2 + m2 * u * d) M HM.

Arguments crt_solution : simpl never.

(** Integer square root as the partial function it is in OCaml: the proof
    erases, so this extracts to zarith's [Z.sqrt] itself.  Rocq's [Z.sqrt] is
    total on [Z] and returns [0] on a negative; zarith's [Z.sqrt] raises on a
    negative, so we put non-negativity of the argument as an hypothesis. *)
Definition sqrt_positive_or_zero (x : Z) (Hx : 0 <= x) : Z := Z.sqrt x.

Arguments sqrt_positive_or_zero : simpl never.

(** * Shifts

    Rocq's [Z.shiftl] is one total function — [x * 2^n] for [0 <= n],
    [x / 2^(-n)] for [n < 0] — and zarith has no operation with that graph.
    It has two, each partial, and between them they fail three ways.
    Measured against the zarith in this switch:

    - [Z.shift_left x (-1)] raises [Invalid_argument "Z.shift_left: count
      argument must be positive"], and [Z.shift_right] the same at a negative
      count;
    - [Z.to_int] raises [Z.Overflow] on a count outside the [int] range,
      whichever way the count points;
    - a large positive count does not raise at all — it *succeeds*.
      [Z.shift_left Z.one (1 lsl 30)] returns, after allocating 134 MB;
      [1 lsl 40] gets as far as [Out_of_memory].

    To cleanly extract to OCaml without issue, we add as a precondition that the
    shift is positive and not too large. The two directions fail differently, so
    there are two limits:

    - a left shift allocates, so its count is capped at [shiftl_alloc_limit],
      which should suffice for the widest integers anyone models, like a
      16384-bit RSA modulus, or an 8192-bit Diffie-Hellman group, and costs at
      worst a few kb of allocation;
    - a right shift never allocates, so its count only has to fit in an OCaml
      [int] for [Z.to_int], i.e. [z_to_int_limit]. *)
Definition shiftl_alloc_limit : Z := 65536.

(** [2 ^ 62 - 1] is OCaml's [max_int] on a 64-bit host, which is what
    [Z.to_int] accepts. *)
Definition z_to_int_limit : Z := 2 ^ 62 - 1.

Lemma shiftl_alloc_limit_pos : 0 < shiftl_alloc_limit.
Proof. reflexivity. Qed.

Lemma z_to_int_limit_pos : 0 < z_to_int_limit.
Proof. reflexivity. Qed.

Lemma shiftl_alloc_limit_le_z_to_int : shiftl_alloc_limit <= z_to_int_limit.
Proof. unfold shiftl_alloc_limit, z_to_int_limit. lia. Qed.

Definition shiftl_positive_or_zero (x n : Z) (_ : 0 <= n <= shiftl_alloc_limit) : Z :=
  Z.shiftl x n.

Definition shiftr_positive_or_zero (x n : Z) (_ : 0 <= n <= z_to_int_limit) : Z :=
  Z.shiftr x n.

(** The obligation a caller discharges to shift the *other* way: a count that
    fails [0 <= n] is a right shift by [- n]. *)
Lemma not_nonneg_opp_nonneg (n : Z) : ~ (0 <= n) -> 0 <= - n.
Proof. lia. Qed.

Arguments shiftl_positive_or_zero : simpl never.
Arguments shiftr_positive_or_zero : simpl never.
