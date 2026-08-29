(* Primitives.v - Additional Rocq operations, directly mapping to native OCaml
primitives. *)

From Stdlib Require Import ZArith Lia.

Open Scope Z_scope.

(** [Z.testbit] at a bit index counted in [nat]. This is the form bit recursion
    actually has. It is fast: [nat] extracts to [int], and zarith's [Z.of_int] is
    [external "%identity"], so the [Z.of_nat] here is a no-op at run time. The
    index is non-negative by construction, so no sign guard is needed either.

    [Z.testbit] itself is deliberately *not* realized: an index that is a [Z]
    would have to pay [Z.of_int], a sign test and [Z.to_int] per call. *)
Definition testbit_nat (x : Z) (k : nat) : bool := Z.testbit x (Z.of_nat k).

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

(** Truncated (C99) division as the partial function it is in OCaml: the
    proof erases, so this extracts to zarith's [Z.div] itself, rather than
    to a guard standing in for Rocq's [Z.quot x 0 = 0]. *)
Definition quot_non_zero (x y : Z) (Hy : y <> 0) : Z := Z.quot x y.

Lemma quot_non_zero_quot (x y : Z) (Hy : y <> 0) :
  quot_non_zero x y Hy = Z.quot x y.
Proof. reflexivity. Qed.

(** [simpl] must not step past the non-zero obligation.  Rocq's [Z.quot x 0] is
    [0], OCaml's [Z.div x 0] raises, and [Hy] is the whole of what makes the
    extraction sound — so a proof that silently rewrites [quot_non_zero x y Hy]
    to [Z.quot x y] has dropped the only record of why the division is legal.
    Going through [quot_non_zero_quot] keeps that step explicit and greppable. *)
Arguments quot_non_zero : simpl never.

(** Floor and ceiling division, on the same bargain: the divisor's
    non-zeroness is a hypothesis rather than a guard, so each maps to a single
    zarith call ([Z.fdiv], [Z.cdiv]).

    Rocq's [Z.div] rounds toward minus infinity, so it i* the floor; the
    ceiling is [- ((- x) / y)], which is [⌈x/y⌉] at either sign of [y]. *)
Definition fdiv_non_zero (x y : Z) (Hy : y <> 0) : Z := Z.div x y.
Definition cdiv_non_zero (x y : Z) (Hy : y <> 0) : Z := - Z.div (- x) y.

Lemma fdiv_non_zero_div (x y : Z) (Hy : y <> 0) :
  fdiv_non_zero x y Hy = Z.div x y.
Proof. reflexivity. Qed.

Lemma cdiv_non_zero_div (x y : Z) (Hy : y <> 0) :
  cdiv_non_zero x y Hy = - Z.div (- x) y.
Proof. reflexivity. Qed.

Arguments fdiv_non_zero : simpl never.
Arguments cdiv_non_zero : simpl never.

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

Definition shiftl_nonneg (x n : Z) (_ : 0 <= n <= shiftl_alloc_limit) : Z :=
  Z.shiftl x n.

Definition shiftr_nonneg (x n : Z) (_ : 0 <= n <= z_to_int_limit) : Z :=
  Z.shiftr x n.

Lemma shiftl_nonneg_shiftl (x n : Z) (Hn : 0 <= n <= shiftl_alloc_limit) :
  shiftl_nonneg x n Hn = Z.shiftl x n.
Proof. reflexivity. Qed.

Lemma shiftr_nonneg_shiftr (x n : Z) (Hn : 0 <= n <= z_to_int_limit) :
  shiftr_nonneg x n Hn = Z.shiftr x n.
Proof. reflexivity. Qed.

(** The obligation a caller discharges to shift the *other* way: a count that
    fails [0 <= n] is a right shift by [- n]. *)
Lemma not_nonneg_opp_nonneg (n : Z) : ~ (0 <= n) -> 0 <= - n.
Proof. lia. Qed.

(** As for [quot_non_zero]: [simpl] must not step past the obligation, which
    is the whole of what makes the extraction sound. Going through
    [shift{l,r}_nonneg_shift{l,r}] keeps that step explicit and greppable. *)
Arguments shiftl_nonneg : simpl never.
Arguments shiftr_nonneg : simpl never.
