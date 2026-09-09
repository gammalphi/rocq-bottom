(* ZTheory.v - Abstraction-independent properties of Z. *)

(** Properties of [Z] and of sets of [Z] that are not tied to any particular
    abstractions, like facts about [Z] and [℘ Z], or methods that work uniformly
    over abstractions of [Z] (like splitting at zero). *)

Require Import Abstraction.
Require Import Primitives.
Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.ZArith.Znumtheory. (* Gauss, rel_prime *)
Open Scope Z_scope.
Generalizable All Variables.

(** * Powers of two, and the bit window they bound.

    Three facts the bit-level transfer functions all need, each of which had
    grown two or three separate copies across [Transfer_function/ZInterval] and
    [Transfer_function/ZIntervalCongruence]. They are stated on a [Z] exponent,
    with the [nat]-indexed forms the bit recursions actually use derived just
    below: those recursions count their fuel in [nat], so [Z.of_nat] is what
    stands between the two. *)

Lemma pow2_succ (e : Z) : 0 <= e -> 2 ^ (e + 1) = 2 * 2 ^ e.
Proof. move=> He. by rewrite Z.pow_add_r ?Z.pow_1_r //; lia. Qed.

Lemma pow2_S (k : nat) : 2 ^ Z.of_nat (S k) = 2 * 2 ^ Z.of_nat k.
Proof.
  rewrite Nat2Z.inj_succ -Z.add_1_r.
  by apply: pow2_succ; lia.
Qed.

(** Halving the place value is stepping the bit index down: what the scans
    that thread [2^k] instead of recomputing it need at every step. *)
Lemma pow2_of_nat_div2 (k : nat) : Z.div2 (2 ^ Z.of_nat (S k)) = 2 ^ Z.of_nat k.
Proof. by rewrite pow2_S Z.div2_div Z.mul_comm Z.div_mul. Qed.

(** The [nat]-exponent forms, on [Primitives.pow2_nat]. These are what the
    bit recursions actually use once the exponent is a [nat]; they mirror the
    [Z]-exponent lemmas above.

    A caution that costs time to rediscover: [pow2_nat] is a definition, and
    [lia] does not unfold, so it reads [pow2_nat k] and [2 ^ Z.of_nat k] as two
    unrelated atoms. A proof whose context is stated in [pow2_nat] and which
    applies one of the generic [2^n] lemmas therefore fails with "Cannot find
    witness" even though the two are convertible. [unfold pow2_nat in *] at that
    leaf puts goal and context back in one vocabulary; the truncation proofs in
    [Transfer_function/ZInterval/BitwiseTheory.v] use it throughout. *)
Lemma pow2_nat_S (k : nat) : pow2_nat (S k) = 2 * pow2_nat k.
Proof. by rewrite /pow2_nat pow2_S. Qed.

Lemma pow2_nat_div2 (k : nat) : Z.div2 (pow2_nat (S k)) = pow2_nat k.
Proof. by rewrite /pow2_nat pow2_of_nat_div2. Qed.

Lemma pow2_nat_pos (k : nat) : 0 < pow2_nat k.
Proof. rewrite /pow2_nat. apply: Z.pow_pos_nonneg; lia. Qed.

Lemma pow2_nat_nonneg (k : nat) : 0 <= pow2_nat k.
Proof. have := pow2_nat_pos k. lia. Qed.

Lemma pow2_nat_to_nat (k : Z) : 0 <= k -> pow2_nat (Z.to_nat k) = 2 ^ k.
Proof.
  move=> Hk. rewrite /pow2_nat. rewrite Z2Nat.id //.
Qed.

Lemma pow2_nat_succ (p : nat) : pow2_nat (p + 1) = 2 * pow2_nat p.
Proof. rewrite /pow2_nat. rewrite Nat2Z.inj_add. rewrite pow2_succ; lia. Qed.

Lemma pow2_nat_pred (W : nat) : (0 < W)%nat -> pow2_nat W = 2 * pow2_nat (W - 1).
Proof.
  move=> HW. case: W HW => [H0|W' _].
  - by exfalso; exact: (Nat.lt_irrefl 0 H0).
  - have -> : (S W' - 1)%nat = W' by lia.
    rewrite /pow2_nat. rewrite (pow2_S W'). by rewrite /pow2_nat.
Qed.

(** Right shift by a [nat] count is floor division by the corresponding power
    of two — the fast path [bound_shiftr] uses, since its divisor is always a
    [pow2_nat]. *)
Lemma shiftr_nat_div (x : Z) (k : nat) : shiftr_nat x k = x / pow2_nat k.
Proof.
  rewrite /shiftr_nat /pow2_nat.
  exact: (Z.shiftr_div_pow2 x (Z.of_nat k) (Nat2Z.is_nonneg k)).
Qed.

(** A value that fits in a [2^n] window has no bit at or above [n]. *)
Lemma bits_above_window (n x i : Z) :
  0 <= n -> 0 <= x < 2^n -> n <= i -> Z.testbit x i = false.
Proof.
  move=> Hn Hx Hi.
  case: (Z.eq_dec x 0) => [->|Hne]; first by rewrite Z.bits_0.
  have Hlog : Z.log2 x < n by apply Z.log2_lt_pow2; lia.
  apply Z.bits_above_log2; lia.
Qed.

Lemma bits_high (W : nat) (x n : Z) :
  0 <= x < 2 ^ Z.of_nat W -> Z.of_nat W <= n -> Z.testbit x n = false.
Proof. move=> Hx Hn; apply: (bits_above_window (Z.of_nat W)) => //; lia. Qed.

(** [2^a − 1] divides [2^b − 1] whenever [a] divides [b]. The shift
    transfer functions read the modulus of a count class off this: the
    exponents' divisibility is what survives into the moduli.

    [x − 1 | x^q − 1] is the general fact, and [2^b = (2^a)^q] specialises
    it; both directions of the equality need [0 <= a]. *)
Lemma pow_sub_1_divide (x q : Z) : 0 <= q -> (x - 1 | x ^ q - 1).
Proof.
  move: q. apply: natlike_ind => [|n Hn [c IH]].
  - rewrite Z.pow_0_r Z.sub_diag. exact: Z.divide_0_r.
  - exists (x * c + 1). rewrite Z.pow_succ_r //. lia.
Qed.

Lemma pow2_ones_divide (a b : Z) :
  0 <= a -> 0 <= b -> (a | b) -> (2 ^ a - 1 | 2 ^ b - 1).
Proof.
  move=> Ha Hb [q Hq].
  case: (Z.eq_dec a 0) => [Ha0|Ha0].
  - have -> : b = 0 by rewrite Hq Ha0; lia.
    by rewrite Ha0 Z.pow_0_r Z.sub_diag; exact: Z.divide_0_r.
  - have Hq0 : 0 <= q by nia.
    have -> : 2 ^ b = (2 ^ a) ^ q by rewrite Hq Z.mul_comm Z.pow_mul_r.
    exact: pow_sub_1_divide.
Qed.

(** One period cancelled: [2^(e+r) − 1 = 2^r·(2^e − 1) + (2^r − 1)], so a
    [d] dividing the first two divides the third. *)
Lemma pow2_ones_sub (d e r : Z) : 0 <= e -> 0 <= r ->
  (d | 2 ^ e - 1) -> (d | 2 ^ (e + r) - 1) -> (d | 2 ^ r - 1).
Proof.
  move=> He Hr He1 Her.
  have Hsplit : 2 ^ r - 1 = (2 ^ (e + r) - 1) - 2 ^ r * (2 ^ e - 1).
  { have H := Z.pow_add_r 2 e r He Hr. rewrite H. ring. }
  rewrite Hsplit. apply: Z.divide_sub_r => //. exact: Z.divide_mul_r.
Qed.

Lemma pow2_ones_quot (d e : Z) : 0 <= e -> (d | 2 ^ e - 1) ->
  forall q, 0 <= q -> forall r, 0 <= r ->
  (d | 2 ^ (q * e + r) - 1) -> (d | 2 ^ r - 1).
Proof.
  move=> He Hde. apply: natlike_ind => [r Hr|q Hq IH r Hr H].
  - by rewrite Z.mul_0_l Z.add_0_l.
  - apply: (IH r Hr). apply: (pow2_ones_sub d e (q * e + r)) => //; first lia.
    by have -> : e + (q * e + r) = Z.succ q * e + r by lia.
Qed.

(** Only the remainder survives: [d] divides [2^A − 1] and [2^e − 1] only
    if it divides [2^(A mod e) − 1]. *)
Lemma pow2_ones_mod (d e A : Z) : 0 < e -> 0 <= A ->
  (d | 2 ^ e - 1) -> (d | 2 ^ A - 1) -> (d | 2 ^ (A mod e) - 1).
Proof.
  move=> He HA Hde HdA.
  have Hbound := Z.mod_pos_bound A e He.
  have Hq : 0 <= A / e by apply: Z_div_nonneg_nonneg; lia.
  apply: (pow2_ones_quot d e ltac:(lia) Hde (A / e) Hq); first lia.
  have -> : A / e * e + A mod e = A by rewrite Z.mul_comm -Z_div_mod_eq_full.
  exact: HdA.
Qed.

(** The exponents [d] divides through are the multiples of one of them.
    [E = {e | d | 2^e − 1}] is closed under subtraction ([pow2_ones_mod]),
    so a remainder below the least positive element of [E] is itself in [E]
    and hence zero. One positive element has to be supplied: [E] may be
    [{0}], and nothing bounds a search that would discover it. *)
Lemma pow2_ones_least (d a : Z) : 0 < a -> (d | 2 ^ a - 1) ->
  exists e, 0 < e /\ (d | 2 ^ e - 1)
            /\ forall f, 0 <= f -> (d | 2 ^ f - 1) -> (e | f).
Proof.
  move=> Ha Hda.
  set P := fun n : nat => (0 < n)%nat /\ (d | 2 ^ Z.of_nat n - 1).
  have Hdec : forall n : nat, P n \/ ~ P n.
  { move=> n. case: (Zdivide_dec d (2 ^ Z.of_nat n - 1)) => Hd.
    - case: (Nat.eq_dec n 0) => [->|Hn]; last by left; split => //; lia.
      right. by move=> [Hlt _]; lia.
    - right. by move=> [_ Hc]. }
  have Hinh : exists n : nat, P n.
  { exists (Z.to_nat a). split; first lia.
    rewrite Z2Nat.id; [lia | exact: Hda]. }
  have [n0 [[[Hn0 Hdn0] Hmin] _]] :=
    dec_inh_nat_subset_has_unique_least_element P Hdec Hinh.
  exists (Z.of_nat n0). split; first lia. split; first exact: Hdn0.
  move=> f Hf Hdf.
  have He : 0 < Z.of_nat n0 by lia.
  have Hr := pow2_ones_mod d (Z.of_nat n0) f He Hf Hdn0 Hdf.
  have Hbound := Z.mod_pos_bound f (Z.of_nat n0) He.
  have Hzero : f mod Z.of_nat n0 = 0.
  { case: (Z.eq_dec (f mod Z.of_nat n0) 0) => // Hne.
    have Hin : P (Z.to_nat (f mod Z.of_nat n0)).
    { split; first lia. rewrite Z2Nat.id; [lia | exact: Hr]. }
    have := Hmin _ Hin. lia. }
  by apply/Z.mod_divide; [lia | exact: Hzero].
Qed.

(** * Divisibility and gcd. *)

(** Cancelling a known factor against an unknown modulus: [m] divides
    [a·t] exactly when [m/gcd(m,t)] — the part of [m] that [t] does not
    already account for — divides [a].

    With [g = gcd(m,t)], [m = g·m'] and [t = g·t'], the cofactors [m']
    and [t'] are coprime, so [m' | a·t'] forces [m' | a]: that is
    [Gauss]. The other direction is immediate.  *)
Lemma Z_divide_mul_iff_div_gcd (m t a : Z) :
  t <> 0 -> ((m | a * t) <-> (m / Z.gcd m t | a)).
Proof.
  move=> Ht.
  have Hg : 0 < Z.gcd m t.
  { have Hnn := Z.gcd_nonneg m t.
    case: (Z.eq_dec (Z.gcd m t) 0) => [H0|Hne]; last lia.
    by move: (Z.gcd_eq_0_r _ _ H0). }
  have Hrp : rel_prime (m / Z.gcd m t) (t / Z.gcd m t)
    by apply/Zgcd_1_rel_prime; apply: Z.gcd_div_gcd; [lia | reflexivity].
  have Hm := Zdivide_Zdiv_eq _ _ Hg (Z.gcd_divide_l m t).
  have Htg := Zdivide_Zdiv_eq _ _ Hg (Z.gcd_divide_r m t).
  move: Hg Hrp Hm Htg. set g := Z.gcd m t. set m' := m / g. set t' := t / g.
  move=> Hg Hrp Hm Htg. rewrite Hm Htg. split.
  - move=> [k Hk]. apply: (Gauss _ t'); last exact: Hrp.
    exists k. by apply: (Z.mul_reg_l _ _ g); lia.
  - move=> [k Hk]. exists (k * t'). rewrite Hk. ring.
Qed.

(** Mutual divisibility pins a pair down to a sign. *)
Lemma Z_divide_antisym_pm (a b : Z) : ((a | b) /\ (b | a)) <-> (a = b \/ a = - b).
Proof.
  split.
  - by move=> [H1 H2]; have := Z.divide_antisym_abs _ _ H1 H2; lia.
  - by move=> [->|->]; split; [exists 1 | exists 1 | exists (-1) | exists (-1)]; lia.
Qed.

(** * Sign parts of a set of integers.

    The four ways a set of integers is cut at zero.  The [strictly_] pair
    partitions a set of *non-zero* integers; the [_or_zero] pair overlaps at
    [0], which is what a total operation gets.

    We prefert the explicit "strictly" and "or_zero" to ease understanding,
    instead of the standard english nonpositive which can be confusing (as
    whether this includes zero, plus double negation).

    Written as an intersection rather than as the comprehension [{[ z | z ∈ S /\
    z < 0 ]}], because [∩] is a morphism for both [⊆⊇] and [⊆]
    ([propset_intersection_proper] / [propset_intersection_mono] in [base.v]).
    So [strictly_negative_part S] can be [rewrite]n in [S].  The comprehension
    could be rewriten if we had morphisms on [PropSet] and [propset_elem_of]
    themselves, but this would put every set comprehension in the development on
    [setoid_rewrite]'s search path.

    TODO: only this file's own lemmas use these so far.  The rest of the
    development still writes the comprehension form. Converting them is worth it
    for the same reason: it is what lets a sign half be rewritten instead of
    re-proved. *)

Definition strictly_negative_part (S : ℘ Z) : ℘ Z := S ∩ {[ z : Z | z < 0 ]}.
Definition strictly_positive_part (S : ℘ Z) : ℘ Z := S ∩ {[ z : Z | 0 < z ]}.
Definition negative_or_zero_part  (S : ℘ Z) : ℘ Z := S ∩ {[ z : Z | z <= 0 ]}.
Definition positive_or_zero_part  (S : ℘ Z) : ℘ Z := S ∩ {[ z : Z | 0 <= z ]}.
Hint Unfold strictly_negative_part strictly_positive_part
  negative_or_zero_part positive_or_zero_part : to_set.

(** * Collecting semantics.

    [Z.sub] is [Z.add] against the negation, on the concrete side as on the
    abstract one. Both [ZInterval] and [ZCongruence] derive their [sub] from
    their [add] and [opp] and so need this identity; neither can see the
    other's file, which is why it lives here.

    Stated in the direction that lands on [Z.sub]: the caller has an
    [IsAlpha] for the [add]/[opp] composite and wants it transported to
    [Z.sub] by [is_alpha_set_equiv], whose first set is the source. *)
Lemma collecting_sub_eq_add_opp (S2 S1 : ℘ Z) :
  collecting_binary_forward Z.add S2 (collecting_forward Z.opp S1) ⊆⊇
  collecting_binary_forward Z.sub S2 S1.
Proof.
  apply/propset_equiv_iff => z; split.
  - move=> [c2 [co [Hc2 [[c1 [Hc1 <-]] <-]]]].
    by exists c2, c1; split; [|split]; last lia.
  - move=> [c2 [c1 [Hc2 [Hc1 <-]]]].
    exists c2, (- c1); split; [|split]; last lia.
    + exact: Hc2.
    + by exists c1.
Qed.

(** The primitives in [Primitives.v] are partial: each requires a non-zero
    divisor.  Their forward collecting semantics are all the same generic
    [collecting_binary_forward_partial] instance: the "divisor is non-zero"
    predicate, the one that makes [Primitives.quot_non_zero] extraction sound;
    differing only in the concrete operation [f].  [is_nonzero] names that
    shared predicate, and [collecting_non_zero_r] packages it with the
    collecting semantics; the three primitives are its instantiations. *)

Definition is_nonzero (_ c1 : Z) : Prop := c1 <> 0.

Definition collecting_non_zero_r (f : Z -> Z -> Z) (S2 S1 : propset Z) : propset Z :=
  collecting_binary_forward_partial is_nonzero f S2 S1.
Hint Unfold collecting_non_zero_r: to_set.

(** Truncating (C99) division [Z.quot]. *)
Definition collecting_quot (S2 S1 : propset Z) : propset Z :=
  collecting_non_zero_r Z.quot S2 S1.
Hint Unfold collecting_quot: to_set.

(** Floor division [Z.div]. *)
Definition collecting_div (S2 S1 : propset Z) : propset Z :=
  collecting_non_zero_r Z.div S2 S1.
Hint Unfold collecting_div: to_set.

(** Remainder of truncating division [Z.rem]. *)
Definition collecting_rem (S2 S1 : propset Z) : propset Z :=
  collecting_non_zero_r Z.rem S2 S1.
Hint Unfold collecting_rem: to_set.

(** The same guard, read backwards. [collecting_quot] above is what a *forward*
    transfer function over-approximates; these three are what the backward ones
    do, and they carry the identical [is_nonzero] guard — the divisor is still
    never [0], whichever way the arrow points.

    [_solve_left] is the dividends compatible with a divisor from [S1] and a
    quotient from [S0], with no incoming constraint on the dividend;
    [_backward_left] and [_backward_right] are that intersected with an incoming
    [S2], which is what a refinement step actually returns.  *)
Definition collecting_quot_solve_left (S1 S0 : propset Z) : propset Z :=
  collecting_binary_solve_left_partial is_nonzero Z.quot S1 S0.
Hint Unfold collecting_quot_solve_left: to_set.

Definition collecting_quot_backward_left (S2 S1 S0 : propset Z) : propset Z :=
  collecting_binary_backward_left_partial is_nonzero Z.quot S2 S1 S0.
Hint Unfold collecting_quot_backward_left: to_set.

Definition collecting_quot_backward_right (S2 S1 S0 : propset Z) : propset Z :=
  collecting_binary_backward_right_partial is_nonzero Z.quot S2 S1 S0.
Hint Unfold collecting_quot_backward_right: to_set.

(** The same three for [Z.rem].  Same guard, same shapes: the divisor of a
    remainder is no more allowed to be [0] than a quotient's is, and the
    backward direction inherits that from [collecting_rem] above. *)
Definition collecting_rem_solve_left (S1 S0 : propset Z) : propset Z :=
  collecting_binary_solve_left_partial is_nonzero Z.rem S1 S0.
Hint Unfold collecting_rem_solve_left: to_set.

Definition collecting_rem_backward_left (S2 S1 S0 : propset Z) : propset Z :=
  collecting_binary_backward_left_partial is_nonzero Z.rem S2 S1 S0.
Hint Unfold collecting_rem_backward_left: to_set.

Definition collecting_rem_backward_right (S2 S1 S0 : propset Z) : propset Z :=
  collecting_binary_backward_right_partial is_nonzero Z.rem S2 S1 S0.
Hint Unfold collecting_rem_backward_right: to_set.

(** Restricting the divisor to its nonzero elements leaves [collecting_quot]
    unchanged, so a ⊆⊇-equivalence between a divisor set and "divisors of [S1']
    distinct from 0" lifts to [collecting_quot].  Used by the dispatcher to
    relate the sanitized [DivPos] / [DivNeg] payload to the original divisor. *)
Lemma collecting_quot_restrict_equiv (S2 S1 S1' : propset Z) :
  S1 ⊆⊇ {[z | z ∈ S1' /\ z <> 0]} ->
  collecting_quot S2 S1 ⊆⊇ collecting_quot S2 S1'.
Proof.
  rewrite propset_equiv_iff => HE.
  unfold_set_equiv => z0.
  apply: exists_iff => c2; apply: exists_iff => c1.
  move: (HE c1); unfold_set; simpl. tauto.
Qed.

(** Splitting the right (divisor) operand at [< 0] / [0 <]: a strict cut that
    excludes [0].

    Hence [_split_sign] rather than [_split_zero]: the two halves partition,
    which is legitimate only under the [is_nonzero] guard. The [_split_zero_l]
    lemmas below cut at [<= 0] / [0 <=] instead, and their halves overlap at
    [0] — that is what a total operation needs. *)
Lemma collecting_non_zero_split_sign_r (f : Z -> Z -> Z) (S2 S1 : propset Z) :
  collecting_non_zero_r f S2 S1 ⊆⊇
  collecting_non_zero_r f S2 (strictly_negative_part S1) ∪
  collecting_non_zero_r f S2 (strictly_positive_part S1).
Proof.
  unfold collecting_non_zero_r.
  apply: (collecting_binary_forward_partial_split_r
            is_nonzero f S2 S1
            (strictly_negative_part S1) (strictly_positive_part S1)).
  - move=> c2 c1 Hc2 Hc1 Hne.
    unfold_set.
    case: (Z.le_gt_cases c1 0) => Hc1z; [left | right]; split=> //;
      rewrite /is_nonzero in Hne *; lia.
  - unfold_set; by move=> c [Hc _].
  - unfold_set; by move=> c [Hc _].
Qed.

(** The same cut on the *solve* side, where the divisor is the operand being
    split: what a backward transfer function needs to recover the dividend of a
    division by a divisor set that crosses zero. Same covering argument — the
    partiality has already dropped the zero divisors. *)
Lemma collecting_non_zero_solve_left_split_sign
    (f : Z -> Z -> Z) (S1 S0 : propset Z) :
  collecting_binary_solve_left_partial is_nonzero f S1 S0 ⊆⊇
  collecting_binary_solve_left_partial is_nonzero f
    (strictly_negative_part S1) S0 ∪
  collecting_binary_solve_left_partial is_nonzero f
    (strictly_positive_part S1) S0.
Proof.
  apply: (collecting_binary_solve_left_partial_split
            is_nonzero f S1
            (strictly_negative_part S1) (strictly_positive_part S1)).
  - move=> c2 c1 Hc1 Hne.
    unfold_set.
    case: (Z.le_gt_cases c1 0) => Hc1z; [left | right]; split=> //;
      rewrite /is_nonzero in Hne *; lia.
  - unfold_set; by move=> c [Hc _].
  - unfold_set; by move=> c [Hc _].
Qed.


(** * Splitting the collecting semantics at zero.

    Z-level set equivalences that cut a collecting set at [0] in the left
    operand, on arbitrary (total or partial) binary operations.  These are
    exactly [collecting_binary_forward_partial_split_l] ([Abstraction.v]) with
    the covering condition discharged against Z's total order. *)

(** A set of non-zero integers is the union of its two strict sign parts:
    there is nothing on the seam. *)
Lemma propset_sign_split (S : ℘ Z) :
  (forall c, c ∈ S -> c <> 0) ->
  S ⊆⊇ (S ∩ {[ c : Z | c < 0 ]}) ∪ (S ∩ {[ c : Z | 0 < c ]}).
Proof.
  move=> Hnz; split=> c Hc.
  - have Hne := Hnz c Hc; unfold_set.
    case: (Z.lt_ge_cases c 0) => Hs; [left | right]; split=> //; lia.
  - unfold_set in Hc.
    by case: Hc => [[? _]|[? _]].
Qed.

(** Split the left operand at [<= 0] / [0 <=]. *)
Lemma collecting_binary_forward_partial_split_zero_l
  (P : Z -> Z -> Prop) (f : Z -> Z -> Z) (S2 S1 : propset Z) :
  collecting_binary_forward_partial P f S2 S1 ⊆⊇
  collecting_binary_forward_partial P f (negative_or_zero_part S2) S1 ∪
  collecting_binary_forward_partial P f (positive_or_zero_part S2) S1.
Proof.
  apply: (collecting_binary_forward_partial_split_l P f S2
            (negative_or_zero_part S2) (positive_or_zero_part S2) S1).
  - move=> c2 c1 Hc2 _ _; unfold_set.
    case: (Z.le_ge_cases c2 0) => Hc2z; [left | right]; split=> //; simpl; lia.
  - unfold_set; by move=> c [Hc _].
  - unfold_set; by move=> c [Hc _].
Qed.

(** The total (non-partial) collector [collecting_binary_forward f] splits the
    same way in its left operand. *)
Lemma collecting_binary_forward_split_zero_l
  (f : Z -> Z -> Z) (S2 S1 : propset Z) :
  collecting_binary_forward f S2 S1 ⊆⊇
  collecting_binary_forward f (negative_or_zero_part S2) S1 ∪
  collecting_binary_forward f (positive_or_zero_part S2) S1.
Proof.
  unfold_set_equiv => z; unfold_set; split.
  - move=> [c2 [c1 [Hc2 [Hc1 Heq]]]].
    case: (Z.le_ge_cases c2 0) => Hc2z; [left | right];
      exists c2, c1; (repeat split=> //); unfold_set; by split=> //; lia.
  - move=> [ [c2 [c1 [Hc2 [Hc1 Heq]]]] | [c2 [c1 [Hc2 [Hc1 Heq]]]] ];
      exists c2, c1; (repeat split=> //); by move: Hc2 => [Hc2 _].
Qed.
