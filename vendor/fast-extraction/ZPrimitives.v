(** ZPrimitives.v - Additional Rocq operations, directly mapping to native OCaml
    primitives.

    For partial functions, the goal is to have 1:1 extraction from Rocq to
    Ocaml, which implies that the function takes a precondition that the
    arguments are in the domain.

    We use [Z] for arguments that extract to [Z.t], and [InBits.t] for those
    that extract to a non-negative [int] (bit indexes, widths, counts).

    TODO: bitvector types corresponding to [int], [Int64.t] etc.; and make sure
    we check all overflows. *)

From Stdlib Require Import ZArith NArith Lia Znumtheory ssreflect ssrbool.
From FastExtraction Require InBits.

Open Scope Z_scope.

(** * Numeric literals

    Under the [positive] realization ([ExtrOcamlZarith.v]) a literal is not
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

    The extracted shifts are [ZInBits.shiftl] / [ZInBits.shiftr], at an
    [InBits.t] count: non-negative by construction, and an [int] already. A
    count computed as a [Z] reaches them through [ZInBits.of_Z], which
    carries the theoretical limit, [z_to_int_limit]. [Z.shiftl] / [Z.shiftr]
    themselves stay unrealized, on the [Z.log2] rule.

    The practical limit is a convention, not a precondition: a left shift
    allocates, and [shiftl_alloc_limit] names the count past which a caller
    should not ask for it. It should suffice for the widest integers anyone
    models, like a 16384-bit RSA modulus, or an 8192-bit Diffie-Hellman group,
    and costs at worst a few kb of allocation. *)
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

(** The right shift's limit is the larger of the two, so one hypothesis
    serves both directions. *)
Lemma shift_count_to_int (k : Z) (Hk : 0 <= k <= shiftl_alloc_limit) :
  0 <= k <= z_to_int_limit.
Proof. pose proof shiftl_alloc_limit_le_z_to_int. lia. Qed.

(** The obligation a caller discharges to shift the *other* way: a count that
    fails [0 <= n] is a right shift by [- n]. *)
Lemma not_nonneg_opp_nonneg (n : Z) : ~ (0 <= n) -> 0 <= - n.
Proof. lia. Qed.

(** * [Z] operations at a number of bits

    [Z]'s operations at an [InBits.t] count, read through [InBits.to_Z].
    They are realized on their own. [numbits], [log2_positive], [popcount]
    and the trailing-zero counts read a count off a [Z]. *)
Module ZInBits.

Definition testbit (x : Z) (k : InBits.t) : bool := Z.testbit x (InBits.to_Z k).

(** A count computed as a [Z], as a number of bits: [Z.to_int], exact within
    [z_to_int_limit]. The one place a [Z] becomes an [int]. *)
Definition of_Z (z : Z) (H : 0 <= z <= z_to_int_limit) : InBits.t :=
  InBits.of_Z_unchecked z (proj1 H).

(** A count computed as a [Z] and bounded by a count already an [int]: an
    [int] too. The bound is in the proof, so it erases. *)
Definition of_Z_le (z : Z) (H : exists k : InBits.t, 0 <= z <= InBits.to_Z k) : InBits.t :=
  InBits.of_Z_unchecked z (let 'ex_intro _ _ Hk := H in proj1 Hk).

(** Left shift by a number of bits. No cap: [shiftl_alloc_limit] is the
    caller's convention. *)
Definition shiftl (x : Z) (k : InBits.t) : Z := Z.shiftl x (InBits.to_Z k).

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
  InBits.of_Z_unchecked (if x =? 0 then 0 else Z.log2 (Z.abs x) + 1) (numbits_nonneg x).

(** Right shift at a [Z] count, exact at every count: past [numbits x] only
    the sign is left ([shiftr_ZE]), so the count is capped there. *)
Definition shiftr_Z (x n : Z) (Hn : 0 <= n) : Z :=
  let k := numbits x in
  match Z_le_dec n (InBits.to_Z k) with
  | left H => shiftr x (of_Z_le n (ex_intro _ k (conj Hn H)))
  | right _ => shiftr x k
  end.

(** Bits [off] to [off + len - 1] of [x], as a non-negative number: zarith's
    [Z.extract], which raises at [len = 0]. *)
Definition extract_positive (x : Z) (off len : InBits.t)
    (Hlen : InBits.lt InBits.zero len) : Z :=
  Z.land (shiftr x off) (ones len).

Definition log2_positive (x : Z) (Hx : 0 < x) : InBits.t :=
  InBits.of_Z_unchecked (Z.log2 x) (Z.log2_nonneg x).

(** * Popcount

    [popcount x] is the number of set bits of [x], realized by zarith's
    [Z.popcount] in [ExtrOcamlZarith.v] under the same precondition: a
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
  InBits.of_Z_unchecked (popcount_Z x) (popcount_Z_nonneg x).

(** [m]'s 2-adic valuation: the number of trailing zero bits, i.e. the
    exponent of [low_mask m]. zarith answers [max_int] at [0], so 
    we add the [> 0] precondition. *)
Definition trailing_zeros_positive (m : Z) (Hm : 0 < m) : InBits.t :=
  InBits.of_Z_unchecked (Z.log2 (low_mask m)) (Z.log2_nonneg _).

(** The same count on a possibly negative argument. [low_mask] is sign-blind —
    [Z.land] is commutative, so [low_mask (- m) = low_mask m] — which is why
    weakening the precondition to [m <> 0] costs nothing and why zarith's
    answer is the same on both signs. [0] is still excluded: that is the
    [max_int] case.

    Both forms exist because the positive callers have [0 < m] available and
    routing them through a sign test would be noise. *)
Definition trailing_zeros_nonzero (m : Z) (Hm : m <> 0) : InBits.t :=
  InBits.of_Z_unchecked (Z.log2 (low_mask m)) (Z.log2_nonneg _).

(** The plain [Z] reading of each operation: proofs go through these, not
    by unfolding. *)
Lemma testbitE (x : Z) (k : InBits.t) : testbit x k = Z.testbit x (InBits.to_Z k).
Proof. reflexivity. Qed.

Lemma shiftrE (x : Z) (k : InBits.t) : shiftr x k = Z.shiftr x (InBits.to_Z k).
Proof. reflexivity. Qed.

Lemma of_ZE (z : Z) H : InBits.to_Z (of_Z z H) = z.
Proof. exact: InBits.of_Z_uncheckedE. Qed.

Lemma shiftlE (x : Z) (k : InBits.t) : shiftl x k = Z.shiftl x (InBits.to_Z k).
Proof. reflexivity. Qed.

Lemma shiftl_of_Z (x z : Z) H : shiftl x (of_Z z H) = Z.shiftl x z.
Proof. by rewrite shiftlE of_ZE. Qed.

Lemma shiftr_of_Z (x z : Z) H : shiftr x (of_Z z H) = Z.shiftr x z.
Proof. by rewrite shiftrE of_ZE. Qed.

Lemma shiftl_nonneg (x : Z) (k : InBits.t) : 0 <= x -> 0 <= shiftl x k.
Proof. by rewrite shiftlE Z.shiftl_nonneg. Qed.

Lemma shiftr_nonneg (x : Z) (k : InBits.t) : 0 <= x -> 0 <= shiftr x k.
Proof. by rewrite shiftrE Z.shiftr_nonneg. Qed.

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

Lemma ones_of_Z (z : Z) H : ones (of_Z z H) = 2 ^ z - 1.
Proof. rewrite onesE of_ZE Z.ones_equiv. lia. Qed.

Lemma pow2_of_Z (z : Z) H : pow2 (of_Z z H) = 2 ^ z.
Proof. by rewrite pow2E of_ZE. Qed.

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
Proof. exact: InBits.of_Z_uncheckedE. Qed.

(** On a positive [x], one more than its [log2]. *)
Lemma numbits_pos (x : Z) : 0 < x -> InBits.to_Z (numbits x) = Z.log2 x + 1.
Proof.
  move=> Hx. rewrite numbitsE.
  have -> : (x =? 0) = false by apply/Z.eqb_neq; lia.
  by have -> : Z.abs x = x by lia.
Qed.

Lemma numbits_0 : InBits.to_Z (numbits 0) = 0.
Proof. exact: numbitsE. Qed.

Lemma of_Z_leE (z : Z) H : InBits.to_Z (of_Z_le z H) = z.
Proof. exact: InBits.of_Z_uncheckedE. Qed.

(** Past [numbits x], every bit is the sign bit. *)
Lemma shiftr_numbits (x n : Z) : InBits.to_Z (numbits x) <= n ->
  Z.shiftr x n = Z.shiftr x (InBits.to_Z (numbits x)).
Proof.
  rewrite numbitsE => Hn.
  have Hl := Z.log2_nonneg (Z.abs x).
  apply: Z.bits_inj' => i Hi.
  case: (Z.eqb_spec x 0) Hn => [->|Hx0] Hn; first by rewrite !Z.shiftr_0_l.
  rewrite !Z.shiftr_spec; try lia.
  case: (Z_le_gt_dec 0 x) => Hs.
  - have Ha : Z.abs x = x by lia.
    rewrite Ha in Hn *. rewrite !Z.bits_above_log2 //; lia.
  - have Ha : Z.log2 (Z.pred (- x)) <= Z.log2 (Z.abs x) by apply: Z.log2_le_mono; lia.
    rewrite !Z.bits_above_log2_neg //; lia.
Qed.

Lemma shiftr_ZE (x n : Z) Hn : shiftr_Z x n Hn = Z.shiftr x n.
Proof.
  rewrite /shiftr_Z. case: Z_le_dec => H.
  - by rewrite shiftrE of_Z_leE.
  - rewrite shiftrE. symmetry. apply: shiftr_numbits. lia.
Qed.

Lemma extract_positiveE (x : Z) (off len : InBits.t) H :
  extract_positive x off len H = Z.land (shiftr x off) (ones len).
Proof. reflexivity. Qed.

Lemma extract_positive_nonneg (x : Z) (off len : InBits.t) H :
  0 <= extract_positive x off len H.
Proof. rewrite extract_positiveE. apply/Z.land_nonneg. right. exact: ones_nonneg. Qed.

Lemma log2_positiveE (x : Z) (Hx : 0 < x) :
  InBits.to_Z (log2_positive x Hx) = Z.log2 x.
Proof. exact: InBits.of_Z_uncheckedE. Qed.

Lemma popcountE (x : Z) (Hx : 0 <= x) :
  InBits.to_Z (popcount x Hx) = popcount_Z x.
Proof. exact: InBits.of_Z_uncheckedE. Qed.

Lemma trailing_zeros_positiveE (m : Z) (Hm : 0 < m) :
  InBits.to_Z (trailing_zeros_positive m Hm) = Z.log2 (low_mask m).
Proof. exact: InBits.of_Z_uncheckedE. Qed.

Lemma trailing_zeros_nonzeroE (m : Z) (Hm : m <> 0) :
  InBits.to_Z (trailing_zeros_nonzero m Hm) = Z.log2 (low_mask m).
Proof. exact: InBits.of_Z_uncheckedE. Qed.

Arguments testbit : simpl never.
Arguments of_Z : simpl never.
Arguments shiftl : simpl never.
Arguments shiftr : simpl never.
Arguments pow2 : simpl never.
Arguments ones : simpl never.
Arguments pow2_succ : simpl never.
Arguments numbits : simpl never.
Arguments log2_positive : simpl never.
Arguments popcount : simpl never.
Arguments extract_positive : simpl never.
Arguments trailing_zeros_positive : simpl never.
Arguments trailing_zeros_nonzero : simpl never.

End ZInBits.
