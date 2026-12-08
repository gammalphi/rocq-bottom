(** Primitives.v - Additional Rocq operations, directly mapping to native OCaml
    primitives.

    For partial functions, the goal is to have 1:1 extraction from Rocq to
    Ocaml, which implies that the function takes a precondition that the
    arguments are in the domain.

    We use [Z] for arguments that extract to [Z.t], and [InBits.t] for those
    that extract to a non-negative [int] (bit indexes, widths, counts).

    TODO: bitvector types corresponding to [int], [Int64.t] etc.; and make sure
    we check all overflows. *)

From Stdlib Require Import ZArith NArith Lia Znumtheory ssreflect ssrbool.

Open Scope Z_scope.


(** * Loops

    A structural recursion on [nat] extracts to a match function applied to
    two branch closures, which allocate at every step. These iterations are
    realized as native loops instead ([PrimitiveExtraction.v]); proofs
    see the plain recursion. *)

(** [f 0] first, [f (n-1)] last. *)
Fixpoint for_up {A} (n : nat) (f : nat -> A -> A) (a : A) : A :=
  match n with O => a | S n' => f n' (for_up n' f a) end.

(** [f (n-1)] first, [f 0] last. *)
Fixpoint for_down {A} (n : nat) (f : nat -> A -> A) (a : A) : A :=
  match n with O => a | S n' => for_down n' f (f n' a) end.

(** [f i (n - 1 - i)] for [i] from [0] up to [n - 1]: an index counted up
    and its mirror counted down, with no subtraction in the extracted loop
    body beyond the one [i < n] makes exact. *)
Definition for_up_down {A} (n : nat) (f : nat -> nat -> A -> A) (a : A) : A :=
  for_up n (fun i => f i (n - 1 - i)%nat) a.

(** The first [Some] of [f (n-1)], …, [f 0], else [dflt]. *)
Fixpoint find_down {B} (n : nat) (f : nat -> option B) (dflt : B) : B :=
  match n with
  | O => dflt
  | S n' => match f n' with Some b => b | None => find_down n' f dflt end
  end.

(** [f (n-1)], ..., [f 0] in turn, stopping before the first step at which
    [stop] holds of the accumulator. *)
Fixpoint for_down_until {A} (n : nat) (stop : A -> bool) (f : nat -> A -> A)
  (a : A) : A :=
  match n with
  | O => a
  | S n' => if stop a then a else for_down_until n' stop f (f n' a)
  end.

Lemma for_up_S {A} (n : nat) (f : nat -> A -> A) (a : A) :
  for_up (S n) f a = f n (for_up n f a).
Proof. reflexivity. Qed.

Lemma for_down_S {A} (n : nat) (f : nat -> A -> A) (a : A) :
  for_down (S n) f a = for_down n f (f n a).
Proof. reflexivity. Qed.

Lemma find_down_S {B} (n : nat) (f : nat -> option B) (dflt : B) :
  find_down (S n) f dflt
  = match f n with Some b => b | None => find_down n f dflt end.
Proof. reflexivity. Qed.

(** * Numeric literals

    Under the [positive] realization ([PrimitiveExtraction.v]) a literal is not
    a constant in the extracted code: [2] comes out as [Z.shift_left Z.one 1].
    To avoid this, we explicitly extract some constants. *)
Definition two : Z := 2.

(** [m]'s lowest set bit, with every other bit cleared: [m & -m]. For [0 < m]
    that is the largest power of two dividing [m]; for [m = 0] it is [0].
    Total, and both [Z.land] and [Z.opp] are extracted, so it needs no
    extraction of its own, only an [Extraction Inline] ([extract.v]). *)
Definition low_mask (m : Z) : Z := Z.land m (Z.opp m).

(** One of [m], [-m] is non-negative, so their [Z.land] is: a modulus. *)
Lemma low_mask_nonneg (m : Z) : 0 <= low_mask m.
Proof. apply Z.land_nonneg. lia. Qed.

(** * [Z.log2] *)

Definition log2_positive (x : Z) (Hx : 0 < x) : Z := Z.log2 x.

(* Do not automatically simplify. *)
Arguments log2_positive : simpl never.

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

(** The class [crt_solution] denotes is exactly the intersection of the two
    classes it solves: [z] is in it (modulo the lcm [M]) iff [z ≡ r2 (mod m2)]
    and [z ≡ r1 (mod m1)]. The forward direction is the two congruences, which
    hold because the modulo step moves the value by a common multiple; the
    backward direction is [Z.lcm_least], the CRT content itself. *)
Lemma crt_solution_iff (m2 m1 r1 r2 d M : Z) (HM : 0 < M) :
  M = Z.lcm m2 m1 ->
  r1 - r2 = d * Z.gcd m2 m1 ->
  forall z, (M | z - crt_solution m2 m1 r2 d M HM) <->
           (m2 | z - r2) /\ (m1 | z - r1).
Proof.
  move=> Hlcm Hd z. split.
  - move=> [c Hc].
    have H2R : (m2 | crt_solution m2 m1 r2 d M HM - r2).
    { rewrite /crt_solution /mod_positive. case: (Z.extgcd m2 m1) => [[u v] g].
      have [k Hk] : (m2 | M) by rewrite Hlcm; exact: Z.divide_lcm_l.
      exists (u * d - k * ((r2 + m2 * u * d) / M)).
      rewrite (Z.mod_eq _ _ (ltac:(lia) : M <> 0)) Hk. ring. }
    have H1R : (m1 | crt_solution m2 m1 r2 d M HM - r1).
    { rewrite /crt_solution /mod_positive.
      case Hext: (Z.extgcd m2 m1) => [[u v] g].
      have [Hbez Hg] := Z.extgcd_correct m2 m1 Hext. rewrite Hg in Hbez.
      have [k Hk] : (m1 | M) by rewrite Hlcm; exact: Z.divide_lcm_r.
      rewrite (Z.mod_eq _ _ (ltac:(lia) : M <> 0)).
      move: ((r2 + m2 * u * d) / M) => q. exists (- v * d - k * q).
      have Hx : m2 * u * d = (r1 - r2) - m1 * v * d by nia.
      rewrite Hx Hk. ring. }
    have [k2 Hk2] : (m2 | M) by rewrite Hlcm; exact: Z.divide_lcm_l.
    have [k1 Hk1] : (m1 | M) by rewrite Hlcm; exact: Z.divide_lcm_r.
    have Ha2 : (m2 | z - crt_solution m2 m1 r2 d M HM).
    { exists (c * k2). rewrite Hc Hk2. ring. }
    have Ha1 : (m1 | z - crt_solution m2 m1 r2 d M HM).
    { exists (c * k1). rewrite Hc Hk1. ring. }
    have Hs2 := Z.divide_add_r _ _ _ Ha2 H2R.
    have Hs1 := Z.divide_add_r _ _ _ Ha1 H1R.
    replace (z - crt_solution m2 m1 r2 d M HM + (crt_solution m2 m1 r2 d M HM - r2))
       with (z - r2) in Hs2 by lia.
    replace (z - crt_solution m2 m1 r2 d M HM + (crt_solution m2 m1 r2 d M HM - r1))
       with (z - r1) in Hs1 by lia.
    by split; [exact: Hs2 | exact: Hs1].
  - move=> [Hz2 Hz1].
    have H2R : (m2 | crt_solution m2 m1 r2 d M HM - r2).
    { rewrite /crt_solution /mod_positive. case: (Z.extgcd m2 m1) => [[u v] g].
      have [k Hk] : (m2 | M) by rewrite Hlcm; exact: Z.divide_lcm_l.
      exists (u * d - k * ((r2 + m2 * u * d) / M)).
      rewrite (Z.mod_eq _ _ (ltac:(lia) : M <> 0)) Hk. ring. }
    have H1R : (m1 | crt_solution m2 m1 r2 d M HM - r1).
    { rewrite /crt_solution /mod_positive.
      case Hext: (Z.extgcd m2 m1) => [[u v] g].
      have [Hbez Hg] := Z.extgcd_correct m2 m1 Hext. rewrite Hg in Hbez.
      have [k Hk] : (m1 | M) by rewrite Hlcm; exact: Z.divide_lcm_r.
      rewrite (Z.mod_eq _ _ (ltac:(lia) : M <> 0)).
      move: ((r2 + m2 * u * d) / M) => q. exists (- v * d - k * q).
      have Hx : m2 * u * d = (r1 - r2) - m1 * v * d by nia.
      rewrite Hx Hk. ring. }
    have Ha2 : (m2 | z - crt_solution m2 m1 r2 d M HM).
    { have H := Z.divide_sub_r _ _ _ Hz2 H2R.
      replace (z - r2 - (crt_solution m2 m1 r2 d M HM - r2)) with (z - crt_solution m2 m1 r2 d M HM) in H by lia.
      exact: H. }
    have Ha1 : (m1 | z - crt_solution m2 m1 r2 d M HM).
    { have H := Z.divide_sub_r _ _ _ Hz1 H1R.
      replace (z - r1 - (crt_solution m2 m1 r2 d M HM - r1)) with (z - crt_solution m2 m1 r2 d M HM) in H by lia.
      exact: H. }
    have H : (Z.lcm m2 m1 | z - crt_solution m2 m1 r2 d M HM) by apply: Z.lcm_least.
    rewrite -Hlcm in H. exact: H.
Qed.

(** Why the extraction is determinate. Two Bézout coefficients differ by a
    multiple of [m1/g], so [m2·u·d] moves by a multiple of both [m2] and [m1] —
    hence of their lcm, which is exactly what the modulo step quotients out. *)
Lemma crt_solution_unique (m2 m1 r2 d M u u' v v' : Z) :
  M = Z.lcm m2 m1 ->
  m2 * u + m1 * v = Z.gcd m2 m1 -> m2 * u' + m1 * v' = Z.gcd m2 m1 ->
  (r2 + m2 * u * d) mod M = (r2 + m2 * u' * d) mod M.
Proof.
  move=> HM Hb Hb'.
  have Heq : m2 * u - m2 * u' = m1 * (v' - v) by nia.
  have [s Hs] : (M | m2 * u * d - m2 * u' * d).
  { rewrite HM. apply: Z.lcm_least.
    - by exists (u * d - u' * d); ring.
    - exists ((v' - v) * d).
      have -> : m2 * u * d - m2 * u' * d = (m2 * u - m2 * u') * d by ring.
      rewrite Heq. ring. }
  have -> : r2 + m2 * u * d = r2 + m2 * u' * d + s * M by lia.
  by rewrite Z_mod_plus_full.
Qed.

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

(** [Z.ones] with its precondition in the type: [Z.ones] is [-1] below [0],
    and is not extracted. The number-of-bits sibling is [ZInBits.ones]. *)
Definition ones_capped (m : Z) (Hm : 0 <= m <= shiftl_alloc_limit) : Z :=
  Z.pred (shiftl_positive_or_zero 1 m Hm).

Lemma ones_capped_ones (m : Z) (Hm : 0 <= m <= shiftl_alloc_limit) :
  ones_capped m Hm = Z.ones m.
Proof.
  rewrite /ones_capped /shiftl_positive_or_zero Z.ones_equiv.
  have H : Z.shiftl 1 m = 2 ^ m by rewrite Z.shiftl_mul_pow2; lia.
  by rewrite H.
Qed.

Lemma ones_capped_E (m : Z) (Hm : 0 <= m <= shiftl_alloc_limit) :
  ones_capped m Hm = 2 ^ m - 1.
Proof. rewrite ones_capped_ones Z.ones_equiv. lia. Qed.

(** * Fuel

    A bound on an iteration, for code that extracts to a machine integer: a
    constant, only ever decremented, so it fits a native [int] and cannot
    overflow. Peano-shaped, so a [Fixpoint] recurses on it structurally and a
    proof goes by induction, as on [nat]; its own type, so it extracts on its
    own ([PrimitiveExtraction.v]). Converting out is always safe; converting
    in is checked against [max_int] ([of_N]), or not yet ([of_N_unchecked]).
    [More] has no realization, so code that builds fuel at run time does not
    compile. *)
Module Fuel.

Inductive t := Stop | More (f : t).

(** Conservative: [2^32] is far inside a 63-bit [int]. *)
Definition max_int : N := 2 ^ 32.

(** [n] units, built in binary. Unchecked, so not extracted: for proofs,
    where a fuel derived from the operands has no bound, and as the body of
    [of_N]. *)
Definition of_N_unchecked (n : N) : t := N.iter n More Stop.

(** A fuel constant. The bound is in [bool] so that it is proved by
    computation: on a literal, [eq_refl]. *)
Definition of_N (n : N) (H : (n <=? max_int)%N = true) : t := of_N_unchecked n.

(** How much is left; a coercion, for the proofs that a fuel suffices. *)
Fixpoint to_nat (f : t) : nat :=
  match f with Stop => O | More f => S (to_nat f) end.

(** [lia] reads a fuel as its count: [Stop] is [0], [More] is [+ 1],
    [to_nat] the identity, [of_N_unchecked n] is [n]. A constant is a name,
    so a proof unfolds it down to [of_N] first. *)
#[global] Instance Inj_fuel : ZifyClasses.InjTyp t Z :=
  ZifyClasses.mkinj _ _ (fun f => Z.of_nat (to_nat f)) (fun z => 0 <= z)
    (fun f => Nat2Z.is_nonneg _).
Add Zify InjTyp Inj_fuel.

#[global] Instance Op_Stop : ZifyClasses.CstOp Stop := { TCst := 0; TCstInj := eq_refl }.
Add Zify CstOp Op_Stop.

#[global] Instance Op_More : ZifyClasses.UnOp More :=
  { TUOp := fun z => z + 1; TUOpInj := fun f => Nat2Z.inj_succ (to_nat f) }.
Add Zify UnOp Op_More.

#[global] Instance Op_to_nat : ZifyClasses.UnOp to_nat :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_to_nat.

#[local] Lemma of_N_unchecked_Z (n : N) : Z.of_nat (to_nat (of_N_unchecked n)) = Z.of_N n.
Proof.
  rewrite -N_nat_Z. congr Z.of_nat.
  elim/N.peano_ind: n => [//|n IH].
  by rewrite /of_N_unchecked in IH *; rewrite N.iter_succ N2Nat.inj_succ /= IH.
Qed.

#[global] Instance Op_of_N_unchecked : ZifyClasses.UnOp of_N_unchecked :=
  { TUOp := fun z => z; TUOpInj := of_N_unchecked_Z }.
Add Zify UnOp Op_of_N_unchecked.

(** For performance only. A constant is thousands of [More]s, and a
    unification that unfolds one (a [by], a [rewrite] that misses) builds them
    all: minutes per proof. [Opaque] binds tactics, not the kernel, so
    [vm_compute] and [Qed] still see through it. *)
#[global] Opaque of_N_unchecked.

End Fuel.

(** Outside [Fuel], so that importing [Primitives] activates it. *)
Coercion Fuel.to_nat : Fuel.t >-> nat.

(** * Numbers of bits

    A quantity in bits, as Codex's [In_bits.t]: a bitvector's size
    ([~size]), a bit index, a shift count, a loop counter. Its own type, an
    [N] in a record, so that it is never confused with another count; it
    extracts to [int]. The constructor is proof-only, as [Fuel]'s
    [of_N_unchecked] is: a number of bits is built by [const], an addition,
    or read off a [Z] ([ZInBits]).

    The math is total and unbounded; an [int] is finite, a resource limit
    rather than a partiality of the operation. So the check is in the
    extraction, not in the math: a count read off a [Z] in memory fits an
    [int], exactly, and [add] raises where the sum would not. *)
Module InBits.

Record t := of_N { to_N : N }.

(** Proof-only readings in [nat]: [nat] does not extract. *)
Definition to_nat (a : t) : nat := N.to_nat (to_N a).
Definition of_nat (n : nat) : t := of_N (N.of_nat n).

Definition add (a b : t) : t := of_N (to_N a + to_N b).

(** [add] checked statically: the sum is bounded by a number of bits [c].
    [c] is an argument, not an existential: it is computed at run time, so
    it is an [int], and so is any sum below it ([of_N] does not compile).
    Realized without a test, which in a tight loop also spares the stack
    frame the test's [failwith] costs. *)
Definition add_checked (a b c : t) (H : (to_N a + to_N b <= to_N c)%N) : t :=
  add a b.

(** Subtraction where it does not truncate: the result is a number of bits again. *)
Definition sub (a b : t) (H : (to_N b <= to_N a)%N) : t :=
  of_N (to_N a - to_N b).

Definition max (a b : t) : t := of_N (N.max (to_N a) (to_N b)).
Definition min (a b : t) : t := of_N (N.min (to_N a) (to_N b)).

(** A number of bits as an integer. *)
Definition to_Z (a : t) : Z := Z.of_N (to_N a).

Definition eqb (a b : t) : bool := N.eqb (to_N a) (to_N b).
Definition leb (a b : t) : bool := N.leb (to_N a) (to_N b).
Definition ltb (a b : t) : bool := N.ltb (to_N a) (to_N b).

(** The orders, for statements; [lia] reads them. *)
Definition le (a b : t) : Prop := (to_N a <= to_N b)%N.
Definition lt (a b : t) : Prop := (to_N a < to_N b)%N.

(** A number of bits from an integer. *)
Definition const (z : Z) (H : 0 <= z) : t := of_N (Z.to_N z).

Definition zero : t := of_N 0.
Definition one : t := of_N 1.
Definition two : t := of_N 2.
Definition six : t := of_N 6.

Definition succ (a : t) : t := of_N (N.succ (to_N a)).

(** [z ()] at [0], [s p] at [p + 1]: a case on a number of bits, which a
    [match] on [to_N] would compute in [N]. *)
Definition pred_case {A} (n : t) (z : unit -> A) (s : t -> A) : A :=
  match to_N n with N0 => z tt | Npos p => s (of_N (Pos.pred_N p)) end.

(** Kept folded by [simpl]: numbers of bits appear in types, where an
    unfolded sum is noise. Proofs go through [lia], by the [Zify] instances
    below, and the [_E] lemmas. *)
Arguments add : simpl never.
Arguments add_checked : simpl never.
Arguments const : simpl never.
Arguments sub : simpl never.
Arguments max : simpl never.
Arguments succ : simpl never.
Arguments min : simpl never.
Arguments to_Z : simpl never.
Arguments eqb : simpl never.
Arguments leb : simpl never.
Arguments ltb : simpl never.
Arguments to_nat : simpl never.
Arguments of_nat : simpl never.
Arguments pred_case : simpl never.

(** The comparisons are read by [case:] on these, not by [lia]: a [Zify]
    instance would need [ZifyBool], which, once loaded, makes every [lia]
    downstream case-split on boolean hypotheses: a full build went from 15 s
    to over 200 s. They reflect the orders, which [lia] reads. *)
Lemma eqP (a b : t) : reflect (a = b) (eqb a b).
Proof.
  apply: Bool.iff_reflect. rewrite N.eqb_eq.
  by split=> [->|]; [|case: a; case: b => ? ? /= ->].
Qed.

Lemma leP (a b : t) : reflect (le a b) (leb a b).
Proof. apply: Bool.iff_reflect. by rewrite N.leb_le. Qed.

Lemma ltP (a b : t) : reflect (lt a b) (ltb a b).
Proof. apply: Bool.iff_reflect. by rewrite N.ltb_lt. Qed.

Lemma eqb_refl (a : t) : eqb a a = true.
Proof. case: (eqP a a) => // H; lia. Qed.

Definition eq_dec (a b : t) : {a = b} + {a <> b} :=
  match eqP a b with ReflectT _ h => left h | ReflectF _ h => right h end.

Lemma of_nat_to_nat (a : t) : of_nat (to_nat a) = a.
Proof. by case: a => n; rewrite /of_nat /to_nat /= N2Nat.id. Qed.

Lemma to_nat_of_nat (n : nat) : to_nat (of_nat n) = n.
Proof. exact: Nat2N.id. Qed.

Lemma to_N_inj (a b : t) : to_N a = to_N b -> a = b.
Proof. by case: a; case: b => ? ? /= ->. Qed.

Lemma to_nat_inj (a b : t) : to_nat a = to_nat b -> a = b.
Proof. by move=> /N2Nat.inj; apply: to_N_inj. Qed.

Lemma add_checkedE (a b c : t) H : add_checked a b c H = add a b.
Proof. reflexivity. Qed.

Lemma subE (a b : t) H : to_nat (sub a b H) = (to_nat a - to_nat b)%nat.
Proof. exact: N2Nat.inj_sub. Qed.

Lemma constE (z : Z) H : to_Z (const z H) = z.
Proof. exact: Z2N.id. Qed.

Lemma to_Z_of_nat (n : nat) : to_Z (of_nat n) = Z.of_nat n.
Proof. exact: nat_N_Z. Qed.

Lemma to_ZE (a : t) : to_Z a = Z.of_nat (to_nat a).
Proof. by rewrite /to_Z /to_nat N_nat_Z. Qed.

Lemma to_Z_nonneg (a : t) : 0 <= to_Z a.
Proof. exact: N2Z.is_nonneg. Qed.

Lemma to_Z_zero : to_Z zero = 0.
Proof. reflexivity. Qed.

Lemma to_Z_succ (a : t) : to_Z (succ a) = to_Z a + 1.
Proof. exact: N2Z.inj_succ. Qed.

Lemma add_two (a : t) : add a two = succ (succ a).
Proof. apply: to_N_inj => /=. lia. Qed.

Lemma pred_case_zero {A} (z : unit -> A) (s : t -> A) : pred_case zero z s = z tt.
Proof. reflexivity. Qed.

Lemma pred_case_succ {A} (k : t) (z : unit -> A) (s : t -> A) :
  pred_case (succ k) z s = s k.
Proof. by case: k => [[|p]] //=; rewrite /pred_case /= Pos.pred_N_succ. Qed.

(** Induction on a number of bits, as on a [nat]: [elim/InBits.ind]. *)
Lemma ind (P : t -> Prop) :
  P zero -> (forall k, P k -> P (succ k)) -> forall k, P k.
Proof. move=> H0 HS [n]. by elim/N.peano_ind: n => // n /HS. Qed.

(** [lia] reads a number of bits as its [N]: [to_N] and [of_N] are the
    identity, [add] is [+]. *)
#[global] Instance Inj_inbits : ZifyClasses.InjTyp t Z :=
  ZifyClasses.mkinj _ _ (fun w => Z.of_N (to_N w)) (fun z => 0 <= z)
    (fun w => N2Z.is_nonneg _).
Add Zify InjTyp Inj_inbits.

#[global] Instance Op_to_N : ZifyClasses.UnOp to_N :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_to_N.

#[global] Instance Op_of_N : ZifyClasses.UnOp of_N :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_of_N.

#[global] Instance Op_to_nat : ZifyClasses.UnOp to_nat :=
  { TUOp := fun z => z; TUOpInj := fun a => N_nat_Z (to_N a) }.
Add Zify UnOp Op_to_nat.

#[global] Instance Op_of_nat : ZifyClasses.UnOp of_nat :=
  { TUOp := fun z => z; TUOpInj := nat_N_Z }.
Add Zify UnOp Op_of_nat.

#[global] Instance Op_add : ZifyClasses.BinOp add :=
  { TBOp := Z.add; TBOpInj := fun a b => N2Z.inj_add (to_N a) (to_N b) }.
Add Zify BinOp Op_add.

#[global] Instance Op_max : ZifyClasses.BinOp max :=
  { TBOp := Z.max; TBOpInj := fun a b => N2Z.inj_max (to_N a) (to_N b) }.
Add Zify BinOp Op_max.

#[global] Instance Op_min : ZifyClasses.BinOp min :=
  { TBOp := Z.min; TBOpInj := fun a b => N2Z.inj_min (to_N a) (to_N b) }.
Add Zify BinOp Op_min.

#[global] Instance Op_to_Z : ZifyClasses.UnOp to_Z :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_to_Z.

#[global] Instance Op_zero : ZifyClasses.CstOp zero := { TCst := 0%Z; TCstInj := eq_refl }.
Add Zify CstOp Op_zero.
#[global] Instance Op_one : ZifyClasses.CstOp one := { TCst := 1%Z; TCstInj := eq_refl }.
Add Zify CstOp Op_one.
#[global] Instance Op_two : ZifyClasses.CstOp two := { TCst := 2%Z; TCstInj := eq_refl }.
Add Zify CstOp Op_two.
#[global] Instance Op_six : ZifyClasses.CstOp six := { TCst := 6%Z; TCstInj := eq_refl }.
Add Zify CstOp Op_six.

#[global] Instance Op_succ : ZifyClasses.UnOp succ :=
  { TUOp := fun z => z + 1; TUOpInj := fun a => N2Z.inj_succ (to_N a) }.
Add Zify UnOp Op_succ.

#[global] Instance Op_eq : ZifyClasses.BinRel (@eq t) :=
  { TR := @eq Z;
    TRInj := fun a b => iff_trans (conj (@f_equal _ _ to_N a b) (to_N_inj a b))
                                  (iff_sym (N2Z.inj_iff _ _)) }.
Add Zify BinRel Op_eq.

#[global] Instance Op_le : ZifyClasses.BinRel le :=
  { TR := Z.le; TRInj := fun a b => N2Z.inj_le (to_N a) (to_N b) }.
Add Zify BinRel Op_le.

#[global] Instance Op_lt : ZifyClasses.BinRel lt :=
  { TR := Z.lt; TRInj := fun a b => N2Z.inj_lt (to_N a) (to_N b) }.
Add Zify BinRel Op_lt.

Lemma lt_exists_succ (n j : t) : lt j n -> exists p, n = succ p.
Proof.
  move=> Hj. have H : 0 <= to_Z n - 1 by have := to_Z_nonneg j; lia.
  exists (const _ H). have := constE _ H. lia.
Qed.

Lemma of_nat_S (p : nat) : of_nat (S p) = succ (of_nat p).
Proof. apply: to_N_inj. exact: Nat2N.inj_succ. Qed.

Lemma pred_case_of_nat_S {A} (p : nat) (z : unit -> A) (s : t -> A) :
  pred_case (of_nat (S p)) z s = s (of_nat p).
Proof. by rewrite of_nat_S pred_case_succ. Qed.

(** * Loops over numbers of bits

    The [nat] loops, with an index that is a number of bits. Realized as the
    [nat] loops are. *)

(** [f lo] first, [f (hi-1)] last: a loop over an index range, which
    computes no index. *)
Definition for_range {A} (lo hi : t) (f : t -> A -> A) (a : A) : A :=
  for_up (to_nat hi - to_nat lo)%nat (fun i => f (of_nat (to_nat lo + i)%nat)) a.

Definition for_up {A} (n : t) (f : t -> A -> A) (a : A) : A :=
  for_up (to_nat n) (fun i => f (of_nat i)) a.

Definition for_down {A} (n : t) (f : t -> A -> A) (a : A) : A :=
  for_down (to_nat n) (fun i => f (of_nat i)) a.

Definition for_up_down {A} (n : t) (f : t -> t -> A -> A) (a : A) : A :=
  for_up_down (to_nat n) (fun i j => f (of_nat i) (of_nat j)) a.

Definition find_down {B} (n : t) (f : t -> option B) (dflt : B) : B :=
  find_down (to_nat n) (fun i => f (of_nat i)) dflt.

Definition for_down_until {A} (n : t) (stop : A -> bool) (f : t -> A -> A)
  (a : A) : A :=
  for_down_until (to_nat n) stop (fun i => f (of_nat i)) a.

(** The loops unfold as the [nat] ones do, on [zero] and [succ]. *)
Lemma to_nat_succ (k : t) : to_nat (succ k) = S (to_nat k).
Proof. exact: N2Nat.inj_succ. Qed.

Lemma for_up_zero {A} (f : t -> A -> A) (a : A) : for_up zero f a = a.
Proof. reflexivity. Qed.

Lemma for_up_succ {A} (n : t) (f : t -> A -> A) (a : A) :
  for_up (succ n) f a = f n (for_up n f a).
Proof. by rewrite /for_up to_nat_succ /= of_nat_to_nat. Qed.

Lemma for_down_zero {A} (f : t -> A -> A) (a : A) : for_down zero f a = a.
Proof. reflexivity. Qed.

Lemma for_down_succ {A} (n : t) (f : t -> A -> A) (a : A) :
  for_down (succ n) f a = for_down n f (f n a).
Proof. by rewrite /for_down to_nat_succ /= of_nat_to_nat. Qed.

Lemma find_down_zero {B} (f : t -> option B) (dflt : B) : find_down zero f dflt = dflt.
Proof. reflexivity. Qed.

Lemma find_down_succ {B} (n : t) (f : t -> option B) (dflt : B) :
  find_down (succ n) f dflt
  = match f n with Some b => b | None => find_down n f dflt end.
Proof. by rewrite /find_down to_nat_succ /= of_nat_to_nat. Qed.

Lemma for_down_until_zero {A} (stop : A -> bool) (f : t -> A -> A) (a : A) :
  for_down_until zero stop f a = a.
Proof. reflexivity. Qed.

Lemma for_down_until_succ {A} (n : t) (stop : A -> bool) (f : t -> A -> A) (a : A) :
  for_down_until (succ n) stop f a
  = if stop a then a else for_down_until n stop f (f n a).
Proof. by rewrite /for_down_until to_nat_succ /= of_nat_to_nat. Qed.

Lemma for_range_add {A} (lo d : t) (f : t -> A -> A) (a : A) :
  for_range lo (add lo d) f a = for_up d (fun i => f (add lo i)) a.
Proof.
  rewrite /for_range /for_up.
  have -> : (to_nat (add lo d) - to_nat lo)%nat = to_nat d by lia.
  elim: (to_nat d) => [| n IH] //=.
  rewrite IH. congr (f _ _). lia.
Qed.


Lemma ltb_succ (a b : t) : ltb (succ a) (succ b) = ltb a b.
Proof. by case: (ltP a b); case: (ltP (succ a) (succ b)) => //; lia. Qed.

(** Decide every [InBits] comparison in the goal by [lia]. *)
Ltac decide_lia :=
  repeat match goal with
  | |- context [ltb ?a ?b] =>
      first [rewrite (introT (ltP a b) ltac:(lia)) | rewrite (introF (ltP a b) ltac:(lia))]
  | |- context [leb ?a ?b] =>
      first [rewrite (introT (leP a b) ltac:(lia)) | rewrite (introF (leP a b) ltac:(lia))]
  | |- context [eqb ?a ?b] =>
      first [rewrite (introT (eqP a b) ltac:(lia)) | rewrite (introF (eqP a b) ltac:(lia))]
  end.

End InBits.

(** * [Z] operations at a number of bits

    [Z]'s operations at an [InBits.t] count, read through [InBits.to_Z].
    They are realized on their own. [numbits], [log2_positive], [popcount]
    and the trailing-zero counts read a count off a [Z]. *)
Module ZInBits.

Definition testbit (x : Z) (k : InBits.t) : bool := Z.testbit x (InBits.to_Z k).

(** Right shift by a number of bits. The count is an [InBits.t] so it
    extracts to an [int] and is non-negative by construction — zarith's
    [Z.shift_right] raises on a negative count, and a right shift never
    allocates, so no cap is needed. This is the fast floor division by a
    power of two: [shiftr x k = x / pow2 k] ([shiftr_div]). *)
Definition shiftr (x : Z) (k : InBits.t) : Z := Z.shiftr x (InBits.to_Z k).

(** [2^k]. *)
Definition pow2 (k : InBits.t) : Z := 2 ^ InBits.to_Z k.
Definition ones (k : InBits.t) : Z := Z.pred (pow2 k).

(** [2 ^ (k + 1)] in one shift: spares the [k + 1] the overflow check of
    [InBits.add]. *)
Definition pow2_succ (k : InBits.t) : Z := pow2 (InBits.add k InBits.one).

#[local] Lemma numbits_nonneg (x : Z) :
  0 <= if x =? 0 then 0 else Z.log2 (Z.abs x) + 1.
Proof. case: (x =? 0); have := Z.log2_nonneg (Z.abs x); lia. Qed.

(** The number of significant bits of [|x|], [0] at [0], as zarith's
    [Z.numbits]. *)
Definition numbits (x : Z) : InBits.t :=
  InBits.const (if x =? 0 then 0 else Z.log2 (Z.abs x) + 1) (numbits_nonneg x).

Definition log2_positive (x : Z) (Hx : 0 < x) : InBits.t :=
  InBits.const (Z.log2 x) (Z.log2_nonneg x).

(** * Popcount

    [popcount x] is the number of set bits of [x], realized by zarith's
    [Z.popcount] in [PrimitiveExtraction.v] under the same precondition: a
    negative number has infinitely many. *)
Fixpoint pos_popcount (p : positive) : Z :=
  match p with
  | xH => 1
  | xO q => pos_popcount q
  | xI q => Z.succ (pos_popcount q)
  end.

Definition popcount_Z (x : Z) : Z :=
  match x with Zpos p => pos_popcount p | _ => 0 end.

#[local] Lemma popcount_Z_nonneg (x : Z) : 0 <= popcount_Z x.
Proof.
  case: x => [|p|p] //=. elim: p => [q IH|q IH|] /=; lia.
Qed.

Definition popcount (x : Z) (Hx : 0 <= x) : InBits.t :=
  InBits.const (popcount_Z x) (popcount_Z_nonneg x).

(** [m]'s 2-adic valuation: the number of trailing zero bits, i.e. the
    exponent of [low_mask m]. zarith answers [max_int] at [0], so 
    we add the [> 0] precondition. *)
Definition trailing_zeros_positive (m : Z) (Hm : 0 < m) : InBits.t :=
  InBits.const (Z.log2 (low_mask m)) (Z.log2_nonneg _).

(** The same count on a possibly negative argument. [low_mask] is sign-blind —
    [Z.land] is commutative, so [low_mask (- m) = low_mask m] — which is why
    weakening the precondition to [m <> 0] costs nothing and why zarith's
    answer is the same on both signs. [0] is still excluded: that is the
    [max_int] case.

    Both forms exist because the positive callers have [0 < m] available and
    routing them through a sign test would be noise. *)
Definition trailing_zeros_nonzero (m : Z) (Hm : m <> 0) : InBits.t :=
  InBits.const (Z.log2 (low_mask m)) (Z.log2_nonneg _).

(** The plain [Z] reading of each operation: proofs go through these, not
    by unfolding. *)
Lemma testbitE (x : Z) (k : InBits.t) : testbit x k = Z.testbit x (InBits.to_Z k).
Proof. reflexivity. Qed.

Lemma shiftrE (x : Z) (k : InBits.t) : shiftr x k = Z.shiftr x (InBits.to_Z k).
Proof. reflexivity. Qed.

Lemma pow2E (k : InBits.t) : pow2 k = 2 ^ InBits.to_Z k.
Proof. reflexivity. Qed.

Lemma onesE (k : InBits.t) : ones k = Z.ones (InBits.to_Z k).
Proof. by rewrite /ones /pow2 Z.ones_equiv. Qed.

Lemma ones_pred (k : InBits.t) : ones k = Z.pred (pow2 k).
Proof. reflexivity. Qed.

Lemma pow2_pos (k : InBits.t) : 0 < pow2 k.
Proof. rewrite pow2E. apply: Z.pow_pos_nonneg; lia. Qed.

Lemma ones_nonneg (k : InBits.t) : 0 <= ones k.
Proof. rewrite onesE Z.ones_equiv -pow2E. have := pow2_pos k. lia. Qed.

Lemma pow2_nonneg (k : InBits.t) : 0 <= pow2 k.
Proof. have := pow2_pos k. lia. Qed.

Lemma pow2_succE (k : InBits.t) : pow2_succ k = 2 * pow2 k.
Proof.
  rewrite /pow2_succ !pow2E.
  have -> : InBits.to_Z (InBits.add k InBits.one) = Z.succ (InBits.to_Z k) by lia.
  apply: Z.pow_succ_r. lia.
Qed.

Lemma shiftr_div (x : Z) (k : InBits.t) : shiftr x k = x / pow2 k.
Proof. rewrite shiftrE pow2E. apply: Z.shiftr_div_pow2. lia. Qed.

Lemma numbitsE (x : Z) :
  InBits.to_Z (numbits x) = if x =? 0 then 0 else Z.log2 (Z.abs x) + 1.
Proof. exact: InBits.constE. Qed.

(** On a positive [x], one more than its [log2]. *)
Lemma numbits_pos (x : Z) : 0 < x -> InBits.to_Z (numbits x) = Z.log2 x + 1.
Proof.
  move=> Hx. rewrite numbitsE.
  have -> : (x =? 0) = false by apply/Z.eqb_neq; lia.
  by have -> : Z.abs x = x by lia.
Qed.

Lemma numbits_0 : InBits.to_Z (numbits 0) = 0.
Proof. exact: numbitsE. Qed.

Lemma log2_positiveE (x : Z) (Hx : 0 < x) :
  InBits.to_Z (log2_positive x Hx) = Z.log2 x.
Proof. exact: InBits.constE. Qed.

Lemma popcountE (x : Z) (Hx : 0 <= x) :
  InBits.to_Z (popcount x Hx) = popcount_Z x.
Proof. exact: InBits.constE. Qed.

Lemma trailing_zeros_positiveE (m : Z) (Hm : 0 < m) :
  InBits.to_Z (trailing_zeros_positive m Hm) = Z.log2 (low_mask m).
Proof. exact: InBits.constE. Qed.

Lemma trailing_zeros_nonzeroE (m : Z) (Hm : m <> 0) :
  InBits.to_Z (trailing_zeros_nonzero m Hm) = Z.log2 (low_mask m).
Proof. exact: InBits.constE. Qed.

Arguments testbit : simpl never.
Arguments shiftr : simpl never.
Arguments pow2 : simpl never.
Arguments ones : simpl never.
Arguments pow2_succ : simpl never.
Arguments numbits : simpl never.
Arguments log2_positive : simpl never.
Arguments popcount : simpl never.
Arguments trailing_zeros_positive : simpl never.
Arguments trailing_zeros_nonzero : simpl never.

End ZInBits.
