(* ZTheory.v - Abstraction-independent properties of Z. *)

(** Properties of [Z] and of sets of [Z] that are not tied to any particular
    abstractions, like facts about [Z] and [℘ Z], or methods that work uniformly
    over abstractions of [Z] (like splitting at zero). *)

Require Import Abstraction.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.ZArith.Znumtheory. (* Gauss, rel_prime *)
Open Scope Z_scope.
Generalizable All Variables.

(** * Bits at an index

    A bit position is a number of bits, as in the extracted code. *)
Notation "x .[ k ]" := (ZInBits.testbit x k) (at level 1, format "x .[ k ]").

(** [low_bits n x] is [x] restricted to its low [n] bits, a number in
    [[0, 2^n)]. It has three spellings: [Z.land x (ZInBits.ones n)],
    [x mod ZInBits.pow2 n] and [x mod 2 ^ InBits.to_Z n] ([ZBitSeq.low_bits_mod]);
    the mask is the definition, being the cheapest to compute. *)
Definition low_bits (n : InBits.t) (x : Z) : Z := Z.land x (ZInBits.ones n).

(** Truncated subtraction of numbers of bits: the partner [k - i] of an
    index [i <= k]. *)
Definition tsub (k i : InBits.t) : InBits.t :=
  InBits.of_N (InBits.to_N k - InBits.to_N i)%N.

#[global] Instance Op_tsub : ZifyClasses.BinOp tsub :=
  { TBOp := fun a b => Z.max 0 (a - b);
    TBOpInj := fun a b => N2Z.inj_sub_max (InBits.to_N a) (InBits.to_N b) }.
Add Zify BinOp Op_tsub.

(** Downward induction on a boundary: from [W], one step at a time. *)
Lemma down_ind (W : InBits.t) (P : InBits.t -> Prop) :
  P W -> (forall k, InBits.lt k W -> P (InBits.succ k) -> P k) ->
  forall j, InBits.le j W -> P j.
Proof.
  move=> H0 HS.
  have Hm : forall m j, InBits.add j m = W -> P j.
  { elim/InBits.ind=> [| m IH] j Hj.
    - by have -> : j = W by lia.
    - apply: HS; first lia.
      apply: IH. lia. }
  move=> j Hj. apply: (Hm (tsub W j)). lia.
Qed.

(** [for_up_down] is [for_up] with the mirrored index. *)
Lemma for_up_downE {A} (n : InBits.t) (f : InBits.t -> InBits.t -> A -> A) (a : A) :
  InBits.for_up_down n f a
  = InBits.for_up n (fun i => f i (tsub (tsub n InBits.one) i)) a.
Proof. reflexivity. Qed.

(** [Z]'s order is decidable, hence [¬¬]-stable. The leaf the witness
    continuations bottom out at: a lemma that produces a member only through
    [¬¬] can still conclude an inequality about it. *)
Global Instance z_le_stable (a b : Z) : Stable (a <= b) :=
  dec_stable (Z_le_dec a b).
Global Instance z_lt_stable (a b : Z) : Stable (a < b) :=
  dec_stable (Z_lt_dec a b).

(** * Finite sums of Z numbers. *)

(** [zsum n f] is [f 0 + … + f (n-1)]: [n] counts the terms. *)
Fixpoint zsum (n : nat) (f : nat -> Z) : Z :=
  match n with
  | O => 0
  | S n' => zsum n' f + f n'
  end.

Arguments zsum n%_nat f.

Notation "'Σ_(' i < n ) e" := (zsum n (fun i => e))
  (at level 41, i name, e at level 41,
   format "'Σ_(' i  <  n )  e") : Z_scope.

(** Lemmas are used qualified ([ZSum.le]); importing [ZSum] would hide
    [Peano.le], [List.rev] and friends. *)
Module ZSum.

  Lemma ext (n : nat) (f g : nat -> Z) :
    (forall i, (i < n)%nat -> f i = g i) -> Σ_(i < n) f i = Σ_(i < n) g i.
  Proof.
    elim: n => [| n IH] H //=.
    rewrite IH; first by move=> i Hi; apply: H; lia.
    rewrite H //.
  Qed.

  Lemma add (n : nat) (f g : nat -> Z) :
    Σ_(i < n) (f i + g i) = Σ_(i < n) f i + Σ_(i < n) g i.
  Proof. elim: n => [| n IH] //=. rewrite IH. lia. Qed.

  Lemma sub (n : nat) (f g : nat -> Z) :
    Σ_(i < n) (f i - g i) = Σ_(i < n) f i - Σ_(i < n) g i.
  Proof. elim: n => [| n IH] //=. rewrite IH. lia. Qed.

  Lemma scale (n : nat) (c : Z) (f : nat -> Z) :
    Σ_(i < n) (c * f i) = c * (Σ_(i < n) f i).
  Proof. elim: n => [| n IH] /=; first lia. rewrite IH. lia. Qed.

  Lemma split (n m : nat) (f : nat -> Z) :
    Σ_(i < n + m) f i = Σ_(i < n) f i + Σ_(i < m) f (n + i)%nat.
  Proof.
    elim: m => [| m IH] /=; first by rewrite Nat.add_0_r; lia.
    rewrite Nat.add_succ_r /= IH. lia.
  Qed.

  Lemma zero (n : nat) (f : nat -> Z) :
    (forall i, (i < n)%nat -> f i = 0) -> Σ_(i < n) f i = 0.
  Proof.
    elim: n => [| n IH] H //=.
    have -> : Σ_(i < n) f i = 0 by apply: IH => i Hi; apply: H; lia.
    rewrite H; lia.
  Qed.

  (** A sum with one possibly non-zero term. *)
  Lemma single (n t : nat) (f : nat -> Z) :
    (t < n)%nat -> (forall i, (i < n)%nat -> i <> t -> f i = 0) -> Σ_(i < n) f i = f t.
  Proof.
    move=> Ht H.
    have -> : n = (S t + (n - S t))%nat by lia.
    rewrite split /=.
    have -> : Σ_(i < t) f i = 0 by apply: zero => i Hi; apply: H; lia.
    have -> : Σ_(i < n - S t) f (S (t + i)) = 0
      by apply: zero => i Hi; apply: H; lia.
    lia.
  Qed.

  Lemma le (n : nat) (f g : nat -> Z) :
    (forall i, (i < n)%nat -> f i <= g i) -> Σ_(i < n) f i <= Σ_(i < n) g i.
  Proof.
    elim: n => [| n IH] H /=; first lia.
    have := IH (fun i Hi => H i ltac:(lia)). have := H n ltac:(lia). lia.
  Qed.

  Lemma divide (M : Z) (n : nat) (f : nat -> Z) :
    (forall i, (i < n)%nat -> (M | f i)) -> (M | Σ_(i < n) f i).
  Proof.
    elim: n => [| n IH] H /=; first exact: Z.divide_0_r.
    apply: Z.divide_add_r; [apply: IH => i Hi |]; apply: H; lia.
  Qed.

  Lemma succ (n : nat) (f : nat -> Z) : Σ_(i < S n) f i = Σ_(i < n) f i + f n.
  Proof. by []. Qed.

  Lemma shift (n : nat) (f : nat -> Z) :
    Σ_(i < S n) f i = f O + Σ_(i < n) f (S i).
  Proof. by rewrite -(Nat.add_1_l n) split /=. Qed.

  Lemma rev (n : nat) (f : nat -> Z) :
    Σ_(i < n) f i = Σ_(i < n) f (n - 1 - i)%nat.
  Proof.
    elim: n f => [| n IH] f //.
    rewrite shift (IH (fun i => f (S i))) /=.
    have -> : (S n - 1 - n = 0)%nat by lia.
    rewrite (ext n (fun i => f (S (n - 1 - i))) (fun i => f (S n - 1 - i)%nat));
      first by move=> i Hi; congr f; lia.
    rewrite (ext n (fun i => f (n - 0 - i)%nat) (fun i => f (S n - 1 - i)%nat));
      first by move=> i Hi; congr f; lia.
    lia.
  Qed.

End ZSum.

(** * Powers of two, and the bit window they bound.

    Three facts the bit-level transfer functions all need, each of which had
    grown two or three separate copies across [Transfer_function/ZInterval] and
    [Transfer_function/ZIntervalCongruence]. They are stated on a [Z] exponent,
    with the [InBits.t]-indexed forms the bit recursions actually use derived just
    below. *)

Lemma pow2_succ (e : Z) : 0 <= e -> 2 ^ (e + 1) = 2 * 2 ^ e.
Proof. move=> He. by rewrite Z.pow_add_r ?Z.pow_1_r //; lia. Qed.

Lemma pow2_0 : ZInBits.pow2 InBits.zero = 1.
Proof. reflexivity. Qed.

Lemma pow2S (k : InBits.t) : ZInBits.pow2 (InBits.succ k) = 2 * ZInBits.pow2 k.
Proof.
  rewrite !ZInBits.pow2E.
  have -> : InBits.to_Z (InBits.succ k) = InBits.to_Z k + 1 by lia.
  by apply: pow2_succ; lia.
Qed.

(** Halving the place value is stepping the bit index down: what the scans
    that thread [2^k] instead of recomputing it need at every step. *)
Lemma pow2S_div2 (k : InBits.t) :
  Z.div2 (ZInBits.pow2 (InBits.succ k)) = ZInBits.pow2 k.
Proof. by rewrite pow2S Z.div2_div Z.mul_comm Z.div_mul. Qed.

(** A value that fits in a [2^n] window has no bit at or above [n]. *)
Lemma bits_above_window (n x i : Z) :
  0 <= n -> 0 <= x < 2^n -> n <= i -> Z.testbit x i = false.
Proof.
  move=> Hn Hx Hi.
  case: (Z.eq_dec x 0) => [->|Hne]; first by rewrite Z.bits_0.
  have Hlog : Z.log2 x < n by apply Z.log2_lt_pow2; lia.
  apply Z.bits_above_log2; lia.
Qed.

Lemma bits_high (W : InBits.t) (x n : Z) :
  0 <= x < ZInBits.pow2 W -> InBits.to_Z W <= n -> Z.testbit x n = false.
Proof. rewrite ZInBits.pow2E => Hx Hn. apply: (bits_above_window (InBits.to_Z W)) => //; lia. Qed.

Lemma sign_bits_high (k v n : Z) :
  - 2 ^ k <= v < 2 ^ k -> 0 <= k -> k <= n -> Z.testbit v n = (v <? 0).
Proof.
  move=> Hv Hk Hn.
  case: (Z.ltb_spec v 0) => Hs.
  - have Hu : 0 <= Z.lnot v < 2 ^ k by rewrite Z.lnot_eq_pred_opp; lia.
    have := bits_above_window k (Z.lnot v) n Hk Hu Hn.
    rewrite (Z.lnot_spec v n (ltac:(lia))). by case: (Z.testbit v n).
  - exact: (bits_above_window k v n Hk (ltac:(lia)) Hn).
Qed.

Lemma testbit_sign_high (h : InBits.t) (v : Z) (n : InBits.t) :
  - ZInBits.pow2 h <= v < ZInBits.pow2 h -> InBits.le h n -> v.[n] = (v <? 0).
Proof.
  move=> Hv Hn. rewrite ZInBits.testbitE. apply: (sign_bits_high (InBits.to_Z h)).
  - by rewrite -ZInBits.pow2E.
  - exact: InBits.to_Z_nonneg.
  - lia.
Qed.

(** Two values that agree on every bit below [n] are congruent mod [2^n].
    Stated as an equality of remainders because that is what the [cong]
    membership proof consumes. *)
Lemma mod_pow2_eq_of_bits (n : InBits.t) (x y : Z) :
  (forall p : InBits.t, InBits.lt p n -> x.[p] = y.[p]) ->
  x mod ZInBits.pow2 n = y mod ZInBits.pow2 n.
Proof.
  move=> H. apply: Z.bits_inj' => i Hi.
  rewrite ZInBits.pow2E.
  case: (Z_lt_le_dec i (InBits.to_Z n)) => Hin.
  - rewrite !Z.mod_pow2_bits_low //.
    have := H (InBits.of_Z_unchecked i Hi) ltac:(have := InBits.of_Z_uncheckedE i Hi; lia).
    by rewrite !ZInBits.testbitE !InBits.of_Z_uncheckedE.
  - by rewrite !Z.mod_pow2_bits_high //; lia.
Qed.

Lemma land_ones (x : Z) (k : InBits.t) : Z.land x (ZInBits.ones k) = x mod ZInBits.pow2 k.
Proof. rewrite ZInBits.onesE ZInBits.pow2E Z.land_ones //; lia. Qed.

Lemma testbit_ones (n j : InBits.t) : (ZInBits.ones n).[j] = InBits.ltb j n.
Proof.
  have Hj := InBits.to_Z_nonneg j.
  rewrite ZInBits.testbitE ZInBits.onesE Z.testbit_ones; first exact: InBits.to_Z_nonneg.
  have -> : (0 <=? InBits.to_Z j) = true by apply/Z.leb_le.
  rewrite andTb. case: (InBits.ltP j n) => H; [apply/Z.ltb_lt | apply/Z.ltb_nlt]; lia.
Qed.

Lemma testbit_succ_div2 (c : Z) (i : InBits.t) :
  c.[InBits.succ i] = (c / 2).[i].
Proof.
  rewrite !ZInBits.testbitE InBits.to_Z_succ Z.add_1_r.
  by rewrite (Z.div2_bits c _ (InBits.to_Z_nonneg i)).
Qed.

(** Reading a prefix's own bits.

   [2*p + b] is [p] with the digit [b] appended at the bottom, so its bit [0]
   is [b] and its bit [S j] is [p]'s bit [j]. *)
Lemma bitw_double_0 (p : Z) (b : bool) :
  (2*p + (if b then 1 else 0)).[InBits.zero] = b.
Proof.
  rewrite ZInBits.testbitE InBits.to_Z_zero Z.bit0_odd Z.odd_add Z.odd_mul. by case: b.
Qed.

Lemma bitw_double_S (p : Z) (b : bool) (j : InBits.t) :
  (2*p + (if b then 1 else 0)).[InBits.succ j] = p.[j].
Proof.
  rewrite !ZInBits.testbitE InBits.to_Z_succ. case: b.
  - by rewrite Z.testbit_odd_succ //; exact: InBits.to_Z_nonneg.
  - by rewrite Z.add_0_r Z.testbit_even_succ //; exact: InBits.to_Z_nonneg.
Qed.

(** Usual Z.testbit is defined on Z, which requires carrying the side
condition that the index is positive. We don't need that if the index
is a count of bits. We port all useful lemmas about ZInBits.testbit here. *)
Section Testbit.
  Lemma testbit_0 (i:InBits.t): 0.[i] = false.
  Proof. rewrite ZInBits.testbitE. apply Z.bits_0. Qed.
  
  Lemma testbit_m1 (i:InBits.t): (-1).[i] = true.
  Proof. rewrite ZInBits.testbitE. apply Z.bits_m1. exact: InBits.to_Z_nonneg. Qed.

  (** Bitvector extensionality. *)
  Lemma testbit_ext (a b : Z) :
    (forall i : InBits.t, a.[i] = b.[i]) <-> a = b.
  Proof.
    split.
    - move=> H. apply Z.bits_inj' => n Hn.
      have := H (InBits.of_Z_unchecked n Hn). by rewrite !ZInBits.testbitE !InBits.of_Z_uncheckedE.
    - by move=> ->.
  Qed.

  Lemma Z_testbit_ext (a b : Z) :
    (forall i : InBits.t, a.[i] = b.[i]) -> a = b.
  Proof. by move/testbit_ext. Qed.
End Testbit.



(** * Integers as bit sequences

    [x] read through [ZInBits.testbit x] is its two's-complement bit sequence,
    eventually equal to its sign. Lemmas are used qualified
    ([ZBitSeq.sign_tail]), as for [ZSum]. *)

Lemma b2z_bounds (b : bool) : 0 <= Z.b2z b <= 1.
Proof. by case: b => /=; lia. Qed.

Module ZBitSeq.

  (** ** The sign tail *)

  (** Every integer is an eventually constant bit sequence.
      [tail_start x] is where the bits of [x] become its sign: [x] fits in
      [tail_start x] bits plus a sign bit. It is the bit length of [x], or of
      [lnot x] when [x < 0]; [-4 = …11100] has tail start 2, one less than
      the bit length of [|x|]. *)
  Definition tail_start (x : Z) : InBits.t :=
    ZInBits.numbits (if x <? 0 then Z.lnot x else x).

  Lemma tail_start_spec (x : Z) (n : InBits.t) :
    InBits.le (tail_start x) n <-> - ZInBits.pow2 n <= x < ZInBits.pow2 n.
  Proof.
    have Hp := ZInBits.pow2_pos n.
    have Hy (y : Z) : 0 <= y -> (InBits.le (ZInBits.numbits y) n <-> y < ZInBits.pow2 n).
    { move=> Hy. have := ZInBits.pow2E n. case: (Z.eq_dec y 0) => [->|Hne].
      - have := ZInBits.numbits_0. lia.
      - have Hpos : 0 < y by lia.
        have := ZInBits.numbits_pos y Hpos. have := Z.log2_lt_pow2 y (InBits.to_Z n) Hpos.
        lia. }
    rewrite /tail_start. case: (Z.ltb_spec x 0) => Hx.
    - rewrite Hy; last by rewrite Z.lnot_eq_pred_opp; lia.
      rewrite Z.lnot_eq_pred_opp. lia.
    - rewrite Hy; lia.
  Qed.

  Lemma sign_tail (x : Z) (i : InBits.t) :
    InBits.le (tail_start x) i -> x.[i] = (x <? 0).
  Proof.
    move=> /tail_start_spec Hx. apply: (testbit_sign_high i); [exact: Hx | lia].
  Qed.

  (** [tail_start x] is the least such index. *)
  Lemma tail_start_least (x : Z) (n : InBits.t) :
    (forall i : InBits.t, InBits.le n i -> x.[i] = (x <? 0)) -> InBits.le (tail_start x) n.
  Proof.
    move=> H. apply/tail_start_spec. rewrite ZInBits.pow2E.
    have Hp : 0 < 2 ^ InBits.to_Z n by apply: Z.pow_pos_nonneg; lia.
    have Hq : x / 2 ^ InBits.to_Z n = if x <? 0 then -1 else 0.
    { rewrite -Z.shiftr_div_pow2; first lia.
      apply: Z.bits_inj' => j Hj. rewrite Z.shiftr_spec //.
      have Hjn : 0 <= j + InBits.to_Z n by lia.
      have := H (InBits.of_Z_unchecked _ Hjn) ltac:(have := InBits.of_Z_uncheckedE _ Hjn; lia).
      rewrite ZInBits.testbitE InBits.of_Z_uncheckedE => ->.
      by case: (x <? 0); rewrite ?Z.bits_m1 ?Z.bits_0. }
    have Hd := Z.div_mod x (2 ^ InBits.to_Z n) ltac:(lia).
    have := Z.mod_pos_bound x (2 ^ InBits.to_Z n) Hp.
    case: (Z.ltb_spec x 0) Hq => _ Hq; rewrite Hq in Hd; lia.
  Qed.

  (** ** Windows: [low_bits n x], the bits below [n] *)

  Lemma low_bits_mod (n : InBits.t) (x : Z) : low_bits n x = x mod 2 ^ InBits.to_Z n.
  Proof. by rewrite /low_bits land_ones ZInBits.pow2E. Qed.

  Lemma low_bits_0 (x : Z) : low_bits InBits.zero x = 0.
  Proof. by rewrite /low_bits Z.land_0_r. Qed.

  (** [x] masked to the low [n] bits is a non-negative number below [2^n],
      whether or not [x] is non-negative. *)
  Lemma low_bits_bounds (n : InBits.t) {x : Z} : 0 <= low_bits n x < ZInBits.pow2 n.
  Proof.
    have := ZInBits.pow2_pos n. rewrite low_bits_mod ZInBits.pow2E => Hp.
    exact: Z.mod_pos_bound.
  Qed.

  (** Bit [k] of [v] is the parity of its block [v / 2^k]. *)
  Lemma odd_div (k : InBits.t) (v : Z) :
    v.[k] = Z.odd (v / ZInBits.pow2 k).
  Proof.
    have H0 := InBits.to_Z_nonneg k.
    rewrite ZInBits.testbitE -ZInBits.shiftr_div ZInBits.shiftrE -Z.bit0_odd.
    by rewrite (Z.shiftr_spec _ _ _ (Z.le_refl 0)) Z.add_0_l.
  Qed.

  Lemma low_bits_spec (n : InBits.t) (x : Z) (i : InBits.t) :
    (low_bits n x).[i] = InBits.ltb i n && x.[i].
  Proof.
    rewrite low_bits_mod !ZInBits.testbitE Z.testbit_mod_pow2; first exact: InBits.to_Z_nonneg.
    by case: (InBits.ltP i n); case: (Z.ltb_spec (InBits.to_Z i) (InBits.to_Z n)) => //; lia.
  Qed.

  Lemma low_bits_lt (n : InBits.t) (x : Z) (i : InBits.t) :
    InBits.lt i n -> (low_bits n x).[i] = x.[i].
  Proof.
    by move=> /InBits.ltP Hi; rewrite low_bits_spec Hi.
  Qed.

  Lemma low_bits_small (n : InBits.t) (x : Z) :
    0 <= x < ZInBits.pow2 n -> low_bits n x = x.
  Proof. move=> Hx. rewrite low_bits_mod -ZInBits.pow2E. exact: Z.mod_small. Qed.

  Lemma bits_high_false_range (x : Z) (n : InBits.t) :
    (forall i, InBits.le n i -> x.[i] = false) -> 0 <= x < ZInBits.pow2 n.
  Proof.
    move=> H. suff -> : x = low_bits n x by exact: low_bits_bounds.
    apply: Z_testbit_ext => i. rewrite low_bits_spec.
    case: (InBits.ltP i n) => Hi //=. apply: H. lia.
  Qed.

  Lemma bits_high_true_range (x : Z) (n : InBits.t) :
    (forall i, InBits.le n i -> x.[i] = true) -> - ZInBits.pow2 n <= x < 0.
  Proof.
    move=> H. have := bits_high_false_range (Z.lnot x) n.
    rewrite Z.lnot_eq_pred_opp. move=> Hb.
    suff : 0 <= Z.pred (- x) < ZInBits.pow2 n by lia.
    apply: Hb => i Hi. rewrite -Z.lnot_eq_pred_opp !ZInBits.testbitE Z.lnot_spec; first exact: InBits.to_Z_nonneg.
    by rewrite -ZInBits.testbitE (H i Hi).
  Qed.

  (** Adding a multiple of [2^n] leaves the low [n] bits alone. *)
  Lemma low_bits_add_mul (n : InBits.t) (x q : Z) :
    low_bits n (x + ZInBits.pow2 n * q) = low_bits n x.
  Proof. by rewrite !low_bits_mod ZInBits.pow2E Z.mul_comm Z_mod_plus_full. Qed.

  Lemma shiftr (x : Z) (s i : InBits.t) :
    (ZInBits.shiftr x s).[i] = x.[InBits.add i s].
  Proof.
    rewrite !ZInBits.testbitE ZInBits.shiftrE Z.shiftr_spec; first lia.
    congr Z.testbit. lia.
  Qed.

  (** ** Reconstruction: [low_bits n x] is the sum of its bits *)

  (** Peeling the top bit off a residue. *)
  Lemma low_bits_S (n : InBits.t) (x : Z) :
    low_bits (InBits.succ n) x = low_bits n x + ZInBits.pow2 n * Z.b2z x.[n].
  Proof.
    have HT := ZInBits.pow2_pos n.
    rewrite !low_bits_mod !ZInBits.pow2E ZInBits.testbitE InBits.to_Z_succ in HT *.
    rewrite pow2_succ; first exact: InBits.to_Z_nonneg.
    set T := 2 ^ InBits.to_Z n in HT *.
    have Hb : Z.b2z (Z.testbit x (InBits.to_Z n)) = (x / T) mod 2
      by rewrite Z.testbit_spec'; [lia | reflexivity].
    rewrite Hb.
    symmetry. apply: (Z.mod_unique_pos _ _ (x / T / 2)).
    - have := Z.mod_pos_bound x T HT.
      have := Z.mod_pos_bound (x / T) 2 ltac:(lia). nia.
    - have Ex := Z.div_mod x T ltac:(lia).
      have Eq := Z.div_mod (x / T) 2 ltac:(lia).
      rewrite {1}Ex {1}Eq. ring.
  Qed.

  Lemma zsum_bits (n : nat) (x : Z) :
    Σ_(i < n) Z.b2z x.[InBits.of_nat i] * ZInBits.pow2 (InBits.of_nat i)
    = low_bits (InBits.of_nat n) x.
  Proof.
    elim: n => [| n IH]; first by symmetry; exact: low_bits_0.
    rewrite /= IH InBits.of_nat_S low_bits_S. lia.
  Qed.

End ZBitSeq.

Lemma low_bits_mod_pow2 (n : InBits.t) (x : Z) : low_bits n x = x mod ZInBits.pow2 n.
Proof. exact: land_ones. Qed.

(** Residues only read the bits below the modulus. *)
Lemma low_bits_ext (x x' : Z) (n : InBits.t) :
  (forall i, InBits.lt i n -> x.[i] = x'.[i]) ->
  low_bits n x = low_bits n x'.
Proof. rewrite !ZBitSeq.low_bits_mod. exact: mod_pow2_eq_of_bits. Qed.

(** * Bit-twiddling: identities on the individual bits.

    [Z]'s logical and shift operations redistribute over each other,
    independently of any abstraction, so these live here where both the
    abstraction and the transfer-function sides can reach them. The transfer
    copies that predate this section are being folded back in.

    The boolean reading of [Z.lnot] — two's-complement negate, [−x−1] — opens
    the section. [Z.lnot] enters a copy of [BinInt]'s low-level definition if
    used bare in extracted code, so every extracted use must go through the
    named primitive; this is the lemma identities are proved against for the
    [Z.lnot] conjugation, as [Zlnot_alt]
    ([Transfer_function/ZInterval/BitwiseTheory.v]) is on that side. *)

Lemma zlnot_alt (x : Z) : Z.lnot x = - x - 1.
Proof. have := Z.add_lnot_diag x. lia. Qed.

(** The centrepiece is [low_mask m = m & -m], which keeps [m]'s lowest set bit
    and clears the rest, so for [0 < m] it is the largest power of two dividing
    [m] — obtained without scanning for it. What is proved here is the
    recursion that identity encodes: on an odd argument the answer is [1]
    ([low_mask_odd]), and a factor of two passes through [Z.land] on both
    operands at once ([low_mask_double]). The exponent is
    [trailing_zeros_positive], and [trailing_zeros_positive_E] below is the two
    put together. *)

Lemma bits_one (i : Z) : 0 <= i -> Z.testbit 1 i = (i =? 0).
Proof.
  move=> Hi. case: (Z.eq_dec i 0) => [->//|Hne].
  rewrite Z.bits_above_log2 //=; first lia.
  by symmetry; apply/Z.eqb_neq.
Qed.

(** Clearing bit [0] of an odd number leaves every other bit alone. *)
Lemma testbit_pred_odd (q n : Z) : Z.odd q = true -> 0 <= n ->
  Z.testbit (Z.pred q) (Z.succ n) = Z.testbit q (Z.succ n).
Proof.
  move=> Hq Hn.
  have Hd : q = 2 * Z.div2 q + 1 by have := Z.div2_odd q; rewrite Hq /=; lia.
  have Hp : Z.pred q = 2 * Z.div2 q by lia.
  by rewrite Hp {2}Hd Z.testbit_even_succ // Z.testbit_odd_succ.
Qed.

(** ** Bitwise containment is numeric comparison, at equal sign.

    [Z.lor x y = x] says [y]'s set bits are among [x]'s. On non-negative
    arguments that is [y <= x], because the difference is [Z.ldiff x y] and it
    carries nowhere.  *)

Lemma land_ldiff_disjoint (x y : Z) : Z.land (Z.ldiff x y) (Z.land x y) = 0.
Proof.
  apply: Z.bits_inj' => n Hn.
  rewrite Z.bits_0 Z.land_spec Z.ldiff_spec Z.land_spec.
  by case: (Z.testbit x n); case: (Z.testbit y n).
Qed.

Lemma ldiff_add_sub (x y : Z) : Z.ldiff x y + Z.land x y = x.
Proof.
  rewrite (Z.add_nocarry_lxor _ _ (land_ldiff_disjoint x y)).
  apply: Z.bits_inj' => n Hn.
  rewrite Z.lxor_spec Z.ldiff_spec Z.land_spec.
  by case: (Z.testbit x n); case: (Z.testbit y n).
Qed.

Lemma land_le_nonneg (x y : Z) : 0 <= x -> Z.land x y <= x.
Proof.
  move=> Hx. have H := ldiff_add_sub x y.
  have Hd : 0 <= Z.ldiff x y by rewrite Z.ldiff_nonneg; left.
  lia.
Qed.

(** A bitwise subset is below its superset, except a non-negative subset of a
    negative one. *)
Lemma land_subset_le (x y : Z) :
  Z.land x y = x -> x < 0 \/ 0 <= y -> x <= y.
Proof.
  move=> E [Hx|Hy]; last by have := land_le_nonneg y x Hy; rewrite Z.land_comm E.
  have E' : Z.land (Z.lnot y) (Z.lnot x) = Z.lnot y.
  { apply: Z.bits_inj' => n Hn. rewrite Z.land_spec !Z.lnot_spec // -E Z.land_spec.
    by case: (Z.testbit x n); case: (Z.testbit y n). }
  have Hn : 0 <= Z.lnot x by apply/Z.lnot_nonneg.
  have := land_le_nonneg _ (Z.lnot y) Hn. rewrite Z.land_comm E' /Z.lnot. lia.
Qed.

Lemma ldiff_neg (a b : Z) : Z.ldiff a b < 0 <-> a < 0 /\ 0 <= b.
Proof. by rewrite Z.ldiff_land Z.land_neg Z.lnot_neg. Qed.

Lemma land_opp_odd (q : Z) : Z.odd q = true -> Z.land q (- q) = 1.
Proof.
  move=> Hq. apply: Z.bits_inj' => i Hi.
  rewrite Z.land_spec (Z.bits_opp _ _ Hi) (bits_one i Hi).
  case: (Z.eq_dec i 0) => [->|Hne].
  - by rewrite !Z.bit0_odd Z.odd_pred -Z.negb_odd Hq.
  - have -> : (i =? 0) = false by apply/Z.eqb_neq.
    rewrite -(Z.succ_pred i) (testbit_pred_odd q (Z.pred i) Hq ltac:(lia)).
    by case: (Z.testbit q (Z.succ (Z.pred i))).
Qed.

Lemma land_double (a b : Z) : Z.land (2 * a) (2 * b) = 2 * Z.land a b.
Proof.
  have H : forall x : Z, 2 * x = Z.shiftl x 1
    by move=> x; rewrite Z.shiftl_mul_pow2 //; lia.
  by rewrite !H Z.shiftl_land.
Qed.

Lemma low_mask_double (m : Z) : low_mask (2 * m) = 2 * low_mask m.
Proof.
  rewrite /low_mask. have -> : - (2 * m) = 2 * (- m) by lia.
  exact: land_double.
Qed.

Lemma low_mask_odd (m : Z) : Z.odd m = true -> low_mask m = 1.
Proof. exact: land_opp_odd. Qed.

(** The recursion, run. Fuel rather than well-founded recursion because the
    descent is the odd/even one and [Z.log2] already bounds it. *)
Lemma low_mask_pow2_fuel (n : InBits.t) : forall m : Z,
  0 < m -> Z.log2 m < InBits.to_Z n ->
  exists k : InBits.t, low_mask m = ZInBits.pow2 k /\ (ZInBits.pow2 k | m)
                       /\ ~ (ZInBits.pow2 (InBits.succ k) | m).
Proof.
  elim/InBits.ind: n => [|k IH] m Hm Hlog.
  - by have := Z.log2_nonneg m; lia.
  - case E: (Z.even m); last first.
    + exists InBits.zero. rewrite pow2_0.
      split; first by apply: low_mask_odd; rewrite -Z.negb_even E.
      split; first exact: Z.divide_1_l.
      rewrite pow2S pow2_0 => -[q Hq].
      have : Z.even m = true by apply/Z.even_spec; exists q; lia.
      by rewrite E.
    + have Hd : m = 2 * Z.div2 m
        by have := Z.div2_odd m; rewrite -Z.negb_even E /=; lia.
      have Hpos : 0 < Z.div2 m by lia.
      have Hbound : Z.log2 (Z.div2 m) < InBits.to_Z k.
      { have := Z.log2_double (Z.div2 m) Hpos. rewrite -Hd.
        lia. }
      have [j [Hj [Hdvd Hmax]]] := IH (Z.div2 m) Hpos Hbound.
      exists (InBits.succ j). rewrite pow2S. split; first by rewrite {1}Hd low_mask_double Hj.
      split; first by case: Hdvd => [q Hq]; exists q; lia.
      move=> [q Hq]. apply: Hmax. exists q.
      move: Hq. rewrite pow2S {1}Hd. lia.
Qed.

(** [low_mask m] is not merely *a* power of two dividing [m], it is the
    largest; the maximality is what an introduction rule needs. *)
Lemma low_mask_pow2 (m : Z) : 0 < m ->
  exists k : InBits.t, low_mask m = ZInBits.pow2 k /\ (ZInBits.pow2 k | m)
                       /\ ~ (ZInBits.pow2 (InBits.succ k) | m).
Proof.
  move=> Hm. apply: (low_mask_pow2_fuel (ZInBits.numbits m)) => //.
  have := ZInBits.numbits_pos m Hm. lia.
Qed.

Lemma low_mask_pos (m : Z) : 0 < m -> 0 < low_mask m.
Proof. by move=> /low_mask_pow2 [k [-> _]]; exact: ZInBits.pow2_pos. Qed.

Lemma low_mask_divides (m : Z) : 0 < m -> (low_mask m | m).
Proof. by move=> /low_mask_pow2 [k [-> [Hdvd _]]]. Qed.

(** A power of two is its own lowest set bit — the fixed point the
    [ZInBits.pow2]-modulus fragment lands on. *)
Lemma low_mask_pow2_id (k : InBits.t) : low_mask (ZInBits.pow2 k) = ZInBits.pow2 k.
Proof.
  elim/InBits.ind: k => [|k IH]; first by rewrite pow2_0; apply: low_mask_odd.
  by rewrite pow2S low_mask_double IH.
Qed.

(** A mask [m] with [m + 1] its own lowest set bit is [2^k − 1], and [&]-ing
    with it is the remainder modulo [m + 1]. *)
Lemma land_low_mask_mod (x m : Z) :
  0 <= m -> low_mask (Z.succ m) = Z.succ m -> Z.land x m = x mod Z.succ m.
Proof.
  move=> Hm Hl. have [k [Hk _]] := low_mask_pow2 (Z.succ m) ltac:(lia).
  have E : Z.succ m = ZInBits.pow2 k by rewrite -Hl Hk.
  have -> : Z.land x m = Z.land x (ZInBits.ones k)
    by rewrite ZInBits.ones_pred -E Z.pred_succ.
  by rewrite land_ones E.
Qed.

(** [Z.land] against a low mask, as [Z_rem_char] for [Z.rem]: a class and a
    range. *)
Lemma land_low_mask_char (x m c0 : Z) :
  0 <= m -> low_mask (Z.succ m) = Z.succ m ->
  (Z.land x m = c0 <-> (Z.succ m | x - c0) /\ 0 <= c0 <= m).
Proof.
  move=> Hm Hl. rewrite land_low_mask_mod //. split.
  - move=> <-. have := Z_div_mod_eq_full x (Z.succ m). have := Z.mod_pos_bound x (Z.succ m).
    split; [exists (x / Z.succ m) | ]; lia.
  - move=> [[t Ht] Hc]. symmetry. apply: (Z.mod_unique_pos x (Z.succ m) t); lia.
Qed.

(** [trailing_zeros_positive] names that exponent, and this is the view its
    callers reason through: the [Z.log2] its body is written with never has to
    be unfolded again. *)
Lemma trailing_zeros_positive_E (m : Z) (Hm : 0 < m) :
  ZInBits.pow2 (ZInBits.trailing_zeros_positive m Hm) = low_mask m.
Proof.
  have [k [Hk _]] := low_mask_pow2 m Hm.
  rewrite ZInBits.pow2E ZInBits.trailing_zeros_positiveE Hk ZInBits.pow2E.
  by rewrite Z.log2_pow2; first exact: InBits.to_Z_nonneg.
Qed.

Lemma trailing_zeros_positive_pow2 (k : InBits.t) (H : 0 < ZInBits.pow2 k) :
  ZInBits.trailing_zeros_positive (ZInBits.pow2 k) H = k.
Proof.
  have E := ZInBits.trailing_zeros_positiveE (ZInBits.pow2 k) H.
  have E2 : Z.log2 (low_mask (ZInBits.pow2 k)) = InBits.to_Z k
    by rewrite low_mask_pow2_id ZInBits.pow2E Z.log2_pow2; lia.
  lia.
Qed.

(** ** The same count at either sign.

    [Z.land] is commutative, so [low_mask] cannot tell [m] from [- m]; the
    negative case is therefore the positive one conjugated, and nothing about
    the exponent has to be reproved. *)

Lemma low_mask_opp (m : Z) : low_mask (- m) = low_mask m.
Proof. by rewrite /low_mask Z.opp_involutive Z.land_comm. Qed.

Lemma low_mask_pow2_nonzero (m : Z) : m <> 0 ->
  exists k : InBits.t, low_mask m = ZInBits.pow2 k /\ (ZInBits.pow2 k | m).
Proof.
  move=> Hm. case: (Z.lt_trichotomy 0 m) => [Hpos|[Heq|Hneg]]; first last.
  - have Hpos : 0 < - m by lia.
    have [k [Hk [Hd _]]] := low_mask_pow2 (- m) Hpos.
    exists k. rewrite -low_mask_opp Hk. split=> //.
    by case: Hd => q Hq; exists (- q); lia.
  - by move: Hm; rewrite -Heq.
  - have [k [Hk [Hd _]]] := low_mask_pow2 m Hpos. by exists k.
Qed.

Lemma low_mask_divides_nonzero (m : Z) : m <> 0 -> (low_mask m | m).
Proof. by move=> /low_mask_pow2_nonzero [k [-> Hd]]; exact: Hd. Qed.

Lemma trailing_zeros_nonzero_E (m : Z) (Hm : m <> 0) :
  ZInBits.pow2 (ZInBits.trailing_zeros_nonzero m Hm) = low_mask m.
Proof.
  have [k [Hk _]] := low_mask_pow2_nonzero m Hm.
  rewrite ZInBits.pow2E ZInBits.trailing_zeros_nonzeroE Hk ZInBits.pow2E.
  by rewrite Z.log2_pow2; first exact: InBits.to_Z_nonneg.
Qed.

(** Below the lowest set bit there is nothing. This is what a find-first-set is
    used for. *)
Lemma trailing_zeros_nonzero_bits_low (m : Z) (Hm : m <> 0) (i : InBits.t) :
  InBits.lt i (ZInBits.trailing_zeros_nonzero m Hm) -> m.[i] = false.
Proof.
  move=> Hi.
  have [q Hq] : (ZInBits.pow2 (ZInBits.trailing_zeros_nonzero m Hm) | m)
    by rewrite trailing_zeros_nonzero_E; exact: low_mask_divides_nonzero.
  rewrite ZInBits.testbitE Hq ZInBits.pow2E. apply: Z.mul_pow2_bits_low. lia.
Qed.

Lemma trailing_zeros_nonzero_bit (m : Z) (Hm : m <> 0) :
  m.[ZInBits.trailing_zeros_nonzero m Hm] = true.
Proof.
  have := f_equal (fun w => Z.testbit w (InBits.to_Z (ZInBits.trailing_zeros_nonzero m Hm)))
                  (trailing_zeros_nonzero_E m Hm).
  rewrite /low_mask ZInBits.pow2E Z.land_spec Z.pow2_bits_eqb; first exact: InBits.to_Z_nonneg.
  rewrite Z.eqb_refl ZInBits.testbitE. by case: (Z.testbit m _).
Qed.

Lemma pow2_add (a b : InBits.t) :
  ZInBits.pow2 (InBits.add a b) = ZInBits.pow2 a * ZInBits.pow2 b.
Proof.
  have Ha := InBits.to_Z_nonneg a. have Hb := InBits.to_Z_nonneg b.
  rewrite !ZInBits.pow2E. have -> : InBits.to_Z (InBits.add a b) = InBits.to_Z a + InBits.to_Z b by lia.
  exact: Z.pow_add_r.
Qed.

Lemma pow2_dvd_iff_le (a b : InBits.t) :
  (ZInBits.pow2 a | ZInBits.pow2 b) <-> InBits.le a b.
Proof.
  have Ha := InBits.to_Z_nonneg a. have Hb := InBits.to_Z_nonneg b.
  split=> [Hdvd|Hle].
  - case: (Z_le_gt_dec (InBits.to_Z a) (InBits.to_Z b)) => [|Hgt]; first lia.
    exfalso.
    have Hle' : ZInBits.pow2 a <= ZInBits.pow2 b
      by apply: Z.divide_pos_le; [exact: ZInBits.pow2_pos | exact: Hdvd].
    have : ZInBits.pow2 b < ZInBits.pow2 a
      by rewrite !ZInBits.pow2E; apply: Z.pow_lt_mono_r; lia.
    lia.
  - exists (2 ^ (InBits.to_Z b - InBits.to_Z a)).
    rewrite !ZInBits.pow2E -Z.pow_add_r; try lia.
    by have -> : InBits.to_Z b - InBits.to_Z a + InBits.to_Z a = InBits.to_Z b by lia.
Qed.

Lemma pow2_split (i k : InBits.t) :
  InBits.le i k -> ZInBits.pow2 k = ZInBits.pow2 i * ZInBits.pow2 (tsub k i).
Proof. move=> H. rewrite -pow2_add. congr ZInBits.pow2. lia. Qed.

Lemma pow2_mono (n m : InBits.t) : InBits.le n m -> ZInBits.pow2 n <= ZInBits.pow2 m.
Proof.
  move=> H. rewrite !ZInBits.pow2E. apply: Z.pow_le_mono_r; lia.
Qed.

(** The reason the mask below needs no case split on the modulus: [2^p]
    divides [m] exactly when it divides [m]'s lowest set bit — at [m = 0]
    because both sides are vacuous, and above it by maximality. *)
Lemma pow2_dvd_low_mask (m : Z) (p : InBits.t) : 0 <= m ->
  (ZInBits.pow2 p | m) <-> (ZInBits.pow2 p | low_mask m).
Proof.
  move=> Hm. case: (Z.eq_dec m 0) => [->|Hne].
  - by rewrite /low_mask /=; split=> _; exact: Z.divide_0_r.
  - have Hpos : 0 < m by lia.
    have [k [Hk [Hdvd Hmax]]] := low_mask_pow2 m Hpos.
    rewrite Hk. split=> [Hp|Hp]; last exact: (Z.divide_trans _ _ _ Hp Hdvd).
    apply/pow2_dvd_iff_le. case: (Z_le_gt_dec (InBits.to_Z p) (InBits.to_Z k)) => [|Hgt]; first lia.
    exfalso. apply: Hmax.
    apply: (Z.divide_trans _ (ZInBits.pow2 p) _) => //.
    by apply/pow2_dvd_iff_le; lia.
Qed.

(** [m] factored at its lowest set bit. That the cofactor is odd *is*
    [low_mask]'s maximality, restated in the form a witness wants: [2^k·q]
    with [q] odd means [2^i·q] is a multiple of [m] for every [i >= k], and
    an odd multiple of [2^i] flips bit [i]. *)
Lemma low_mask_odd_cofactor (m : Z) : 0 < m ->
  exists (k : InBits.t) (q : Z),
    low_mask m = ZInBits.pow2 k /\ m = ZInBits.pow2 k * q /\ Z.odd q = true.
Proof.
  move=> Hm. have [k [Hk [[q Hq] Hmax]]] := low_mask_pow2 m Hm.
  exists k, q. split=> //. split; first by rewrite Hq; ring.
  case Eo: (Z.odd q) => //. exfalso. apply: Hmax.
  have [t Ht] : Z.Even q by apply/Z.even_spec; rewrite -Z.negb_odd Eo.
  by exists t; rewrite pow2S Hq Ht; ring.
Qed.

Lemma testbit_add_pow2_odd (r q : Z) (i : InBits.t) : Z.odd q = true ->
  (r + ZInBits.pow2 i * q).[i] = negb r.[i].
Proof.
  move=> Hq.
  have Hnn := InBits.to_Z_nonneg i.
  have Hne : 2 ^ InBits.to_Z i <> 0 by have := ZInBits.pow2_pos i; have := ZInBits.pow2E i; lia.
  have Hsr : forall x : Z, Z.testbit x (InBits.to_Z i) = Z.odd (x / 2 ^ InBits.to_Z i)
    by move=> x; rewrite Z.testbit_odd (Z.shiftr_div_pow2 x _ Hnn).
  rewrite !ZInBits.testbitE !Hsr.
  have -> : r + ZInBits.pow2 i * q = r + q * 2 ^ InBits.to_Z i by rewrite ZInBits.pow2E; ring.
  rewrite (Z.div_add r q _ Hne) Z.odd_add Hq.
  by case: (Z.odd (r / 2 ^ InBits.to_Z i)).
Qed.

(** The mask [Z.pred (low_mask m)] read bit by bit: bit [p] is set exactly
    when [m] is a multiple of [2^(p+1)], i.e. when a class modulo [m] pins
    bit [p] of its members. Uniform in [m >= 0]: at [m = 0] the mask is [-1]
    and every bit is pinned, which is right — the class is a singleton. *)
Lemma testbit_pred_low_mask (m : Z) (p : InBits.t) : 0 <= m ->
  (Z.pred (low_mask m)).[p] = true <-> (ZInBits.pow2 (InBits.succ p) | m).
Proof.
  move=> Hm. case: (Z.eq_dec m 0) => [->|Hne].
  - rewrite /low_mask /= ZInBits.testbitE.
    split=> _; [exact: Z.divide_0_r | by apply: Z.bits_m1; exact: InBits.to_Z_nonneg].
  - have Hpos : 0 < m by lia.
    have [k [Hk _]] := low_mask_pow2 m Hpos.
    rewrite Hk -ZInBits.ones_pred ZInBits.testbitE ZInBits.onesE.
    rewrite Z.testbit_ones_nonneg; [lia|lia|].
    rewrite (pow2_dvd_low_mask m (InBits.succ p) Hm) Hk pow2_dvd_iff_le.
    split=> [/Z.ltb_lt|H]; first lia.
    by apply/Z.ltb_lt; lia.
Qed.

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

(** The primitives in [ZPrimitives.v] are partial: each requires a non-zero
    divisor.  Their forward collecting semantics are all the same generic
    [collecting_binary_forward_partial] instance: the "divisor is non-zero"
    predicate, the one that makes [ZPrimitives.quot_non_zero] extraction sound;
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

(** The dividends of a given remainder [c0] modulo [k]: the class [c0 + kℤ],
    restricted to [c0]'s sign — [Z.rem] takes the dividend's. The product
    [c * c0] states the sign condition at once, [c0 = 0] included; and
    [c = 0] with [c0 <> 0] is ruled out by the class, since [|c0| < |k|]. *)
Lemma Z_rem_char (c k c0 : Z) : k <> 0 -> Z.abs c0 < Z.abs k ->
  (Z.rem c k = c0 <-> (k | c - c0) /\ 0 <= c * c0).
Proof.
  move=> Hk Hc0. split.
  - move=> <-. split.
    + exists (Z.quot c k). rewrite {1}(Z.quot_rem' c k). ring.
    + rewrite Z.mul_comm. exact: Z.rem_sign_mul.
  - move=> [[q Hq] Hs]. have -> : c = c0 + q * k by lia.
    rewrite Z.rem_add //; first by have -> : c0 + q * k = c by lia.
    exact: (proj2 (Z.rem_small_iff c0 k Hk) Hc0).
Qed.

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
