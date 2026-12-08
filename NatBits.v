(** NatBits.v - Bits of a [Z] at [nat] indices, for proofs only: [nat] does
    not extract. Temporary: the next pass inlines these into Stdlib terms. *)

From Stdlib Require Import ZArith Lia ssreflect.
Require Import Primitives.

Open Scope Z_scope.

(** [Z.testbit] at a bit index counted in [nat]. *)
Definition testbit_nat (x : Z) (k : nat) : bool := Z.testbit x (Z.of_nat k).

(** Bit [k] of [x], as Stdlib writes [a.[n]] for [testbit]. *)
Notation "x .[ k ]" := (testbit_nat x k) (at level 1, format "x .[ k ]").

(** [2^k] at an exponent counted in [nat]. *)
Definition pow2_nat (k : nat) : Z := Z.pow 2 (Z.of_nat k).

Definition ones_nat (k : nat) : Z := Z.pred (pow2_nat k).

Lemma ones_nat_ones (k : nat) : ones_nat k = Z.ones (Z.of_nat k).
Proof. unfold ones_nat, pow2_nat. rewrite Z.ones_equiv. reflexivity. Qed.

(** [low_bits n x] is [x] restricted to its low [n] bits, a number in
    [[0, 2^n)]. It has three spellings: [Z.land x (ones_nat n)],
    [x mod pow2_nat n] and [x mod 2 ^ Z.of_nat n] ([ZBitSeq.low_bits_mod]);
    the mask is the definition, being the cheapest to compute. *)
Definition low_bits (n : nat) (x : Z) : Z := Z.land x (ones_nat n).

(** Right shift by a [nat] count:
    [Z.shiftr x (Z.of_nat k) = x / 2^(Z.of_nat k) = x / pow2_nat k]. *)
Definition shiftr_nat (x : Z) (k : nat) : Z := Z.shiftr x (Z.of_nat k).

Arguments shiftr_nat : simpl never.

(** Outside [InBits], so that importing [NatBits] activates it. *)
Coercion InBits.to_nat : InBits.t >-> nat.

(** Where a proof meets extracted code: the [ZInBits] operations, read at
    the count's [nat]. *)
Lemma testbit_as_nat (x : Z) (k : InBits.t) : ZInBits.testbit x k = x.[k].
Proof. by rewrite ZInBits.testbitE InBits.to_ZE. Qed.

Lemma pow2_as_nat (k : InBits.t) : ZInBits.pow2 k = pow2_nat k.
Proof. by rewrite ZInBits.pow2E InBits.to_ZE. Qed.

Lemma ones_as_nat (k : InBits.t) : ZInBits.ones k = ones_nat k.
Proof. by rewrite ZInBits.onesE InBits.to_ZE ones_nat_ones. Qed.

Lemma shiftr_as_nat (x : Z) (k : InBits.t) : ZInBits.shiftr x k = shiftr_nat x k.
Proof. by rewrite ZInBits.shiftrE InBits.to_ZE. Qed.

(** The same at a count given as a [nat]. *)
Lemma testbit_of_nat (x : Z) (k : nat) : ZInBits.testbit x (InBits.of_nat k) = x.[k].
Proof. by rewrite testbit_as_nat InBits.to_nat_of_nat. Qed.

Lemma pow2_of_nat (k : nat) : ZInBits.pow2 (InBits.of_nat k) = pow2_nat k.
Proof. by rewrite pow2_as_nat InBits.to_nat_of_nat. Qed.

Lemma ones_of_nat (k : nat) : ZInBits.ones (InBits.of_nat k) = ones_nat k.
Proof. by rewrite ones_as_nat InBits.to_nat_of_nat. Qed.

Lemma shiftr_of_nat (x : Z) (k : nat) : ZInBits.shiftr x (InBits.of_nat k) = shiftr_nat x k.
Proof. by rewrite shiftr_as_nat InBits.to_nat_of_nat. Qed.

Lemma trailing_zeros_positive_as_nat (m : Z) (Hm : 0 < m) :
  InBits.to_nat (ZInBits.trailing_zeros_positive m Hm) = Z.to_nat (Z.log2 (low_mask m)).
Proof.
  apply: Nat2Z.inj. rewrite -InBits.to_ZE ZInBits.trailing_zeros_positiveE Z2Nat.id //.
  exact: Z.log2_nonneg.
Qed.

Lemma trailing_zeros_nonzero_as_nat (m : Z) (Hm : m <> 0) :
  InBits.to_nat (ZInBits.trailing_zeros_nonzero m Hm) = Z.to_nat (Z.log2 (low_mask m)).
Proof.
  apply: Nat2Z.inj. rewrite -InBits.to_ZE ZInBits.trailing_zeros_nonzeroE Z2Nat.id //.
  exact: Z.log2_nonneg.
Qed.

Definition log2_nat_positive (x : Z) (Hx : 0 < x) : nat := Z.to_nat (Z.log2 x).

Arguments log2_nat_positive : simpl never.

Lemma log2_positive_as_nat (x : Z) (Hx : 0 < x) :
  InBits.to_nat (ZInBits.log2_positive x Hx) = log2_nat_positive x Hx.
Proof.
  apply: Nat2Z.inj. rewrite -InBits.to_ZE ZInBits.log2_positiveE /log2_nat_positive Z2Nat.id //.
  exact: Z.log2_nonneg.
Qed.

(** On a positive [x], one more than its [log2]. *)
Lemma numbits_pos_nat (x : Z) (Hx : 0 < x) :
  InBits.to_nat (ZInBits.numbits x) = S (log2_nat_positive x Hx).
Proof.
  apply: Nat2Z.inj. rewrite -InBits.to_ZE (ZInBits.numbits_pos _ Hx) /log2_nat_positive.
  have := Z.log2_nonneg x. lia.
Qed.

Lemma numbits_0_nat : InBits.to_nat (ZInBits.numbits 0) = O.
Proof. apply: Nat2Z.inj. by rewrite -InBits.to_ZE ZInBits.numbits_0. Qed.
