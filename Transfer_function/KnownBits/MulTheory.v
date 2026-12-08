(* MulTheory.v - [kb_mul] is the best abstraction of integer multiplication
   on non-bottom known bits. Proof-only; the executable definitions are in
   [MulOps.v].

   The algorithm is Algorithm 2 of Jan Onderka and Stefan Ratschan, "Fast
   Three-Valued Abstract Bit-Vector Arithmetic", VMCAI 2022, with Carl
   Friedrich Bolz-Tereick's popcount block reconstruction.

   Bestness is per bit ([kb_is_alpha_of_perbit]). Below the kernel width
   [w] a bit is a column ([MulKernelTheory.v]); at or above it, with
   [w] two past the operands' tail starts, the product is either small,
   so its bit is its sign, or free, because an operand's free tail moves
   the product by an odd multiple of [2^k]. It is neither exact nor
   α-complete ([kb_mul_not_exact], [kb_mul_not_alpha_complete]). *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import ssreflect ssrbool.
Require Import base Abstraction AbstractLattice Quadrivalent QuadrivalentTheory.
Require Import Primitives ZTheory KnownBits KnownBitsTheory.
Require Import NatBits.
Require Import Transfer_function.KnownBits.MulOps.
Require Import Transfer_function.KnownBits.MulColumnTheory.
Require Import Transfer_function.KnownBits.MulKernelTheory.

(** Proofs read bits as 0/1; statements spell out [Z.b2z]. *)
#[local] Coercion Z.b2z : bool >-> Z.

Open Scope Z_scope.

#[local] Coercion InBits.of_nat : nat >-> InBits.t.

(** * The kernel's bits *)

Lemma kb_testbit_or_mask_out (kb : must0_must1) (m : Z) (q : quadrivalent) (p : nat) :
  m.[p] = false -> kb_testbit (kb_or_mask kb m q) p = kb_testbit kb p.
Proof.
  move=> Hm. rewrite /kb_or_mask /kb_testbit.
  by case: q; cbn [must0 must1]; rewrite ?testbit_lor ?Hm ?orbF.
Qed.

Lemma kb_testbit_or_mask_in (kb : must0_must1) (m : Z) (q : quadrivalent) (p : nat) :
  m.[p] = true -> kb.(must0).[p] = false -> kb.(must1).[p] = false ->
  kb_testbit (kb_or_mask kb m q) p = q.
Proof.
  move=> Hm H0 H1. rewrite /kb_or_mask /kb_testbit /qv_of_bits.
  by case: q; cbn [must0 must1]; rewrite ?testbit_lor ?Hm ?H0 ?H1.
Qed.

(** Bits at or above [k] of the accumulator are still clear. *)
Definition clear_from (kb : must0_must1) (k : nat) : Prop :=
  forall p, (k <= p)%nat -> kb.(must0).[p] = false /\ kb.(must1).[p] = false.

(** The first [m] columns of the kernel. *)
#[local] Definition kb_mul_upto (w : nat) (o2 o1 : mul_operand) (m : nat) : must0_must1 :=
  for_up m (fun k acc => kb_or_mask acc (ZInBits.pow2 k) (kb_mul_bit (mul_width_of w) o2 o1 k (w - 1 - k)%nat))
    {| must0 := 0; must1 := 0 |}.

Lemma kb_mul_upto_bits (w : nat) (o2 o1 : mul_operand) (m : nat) :
  clear_from (kb_mul_upto w o2 o1 m) m /\
  forall p, kb_testbit (kb_mul_upto w o2 o1 m) p
            = if (p <? m)%nat then kb_mul_bit (mul_width_of w) o2 o1 p (w - 1 - p)%nat else QFalse.
Proof.
  rewrite /kb_mul_upto. elim: m => [| k [Hacc Hb]].
  - split => p; first by rewrite !testbit_0.
    by rewrite /kb_testbit /qv_of_bits !testbit_0.
  - rewrite for_up_S. set acc := for_up k _ _ in Hacc Hb *.
    set acc' := kb_or_mask acc (ZInBits.pow2 k) (kb_mul_bit (mul_width_of w) o2 o1 k (w - 1 - k)%nat).
    have Hpk p : (ZInBits.pow2 k).[p] = Nat.eqb p k by rewrite pow2_of_nat pow2_nat_pow2 testbit_pow2.
    split.
    { move=> p Hp. have [H0 H1] := Hacc p ltac:(lia).
      have Hm : (ZInBits.pow2 k).[p] = false by rewrite Hpk; apply/Nat.eqb_neq; lia.
      rewrite /acc' /kb_or_mask.
      by case: (kb_mul_bit _ _ _ _ _); cbn [must0 must1]; rewrite ?testbit_lor ?Hm ?H0 ?H1. }
    move=> p. case: (Nat.ltb_spec p (S k)) => Hp.
    + case: (Nat.eq_dec p k) => [-> | Hne].
      * have [H0 H1] := Hacc k (le_n k).
        by rewrite /acc' kb_testbit_or_mask_in // ?Hpk ?Nat.eqb_refl.
      * rewrite /acc' kb_testbit_or_mask_out; first by rewrite Hpk; apply/Nat.eqb_neq.
        rewrite Hb. by have -> : (p <? k)%nat = true by apply/Nat.ltb_lt; lia.
    + have [H0 H1] := Hacc p ltac:(lia).
      have Hm : (ZInBits.pow2 k).[p] = false by rewrite Hpk; apply/Nat.eqb_neq; lia.
      rewrite /acc' kb_testbit_or_mask_out ?Hm // Hb.
      by have -> : (p <? k)%nat = false by apply/Nat.ltb_ge; lia.
Qed.

Lemma kb_mul_w_bits (w : nat) (a2 a1 : must0_must1) :
  clear_from (kb_mul_w w a2 a1) w /\
  forall p, kb_testbit (kb_mul_w w a2 a1) p
            = if (p <? w)%nat
              then kb_mul_bit (mul_width_of w) (mul_operand_of w a2) (mul_operand_of w a1) p (w - 1 - p)%nat
              else QFalse.
Proof.
  have -> : kb_mul_w w a2 a1 = kb_mul_upto w (mul_operand_of w a2) (mul_operand_of w a1) w
    by rewrite /kb_mul_w /InBits.for_up_down InBits.to_nat_of_nat.
  have [Hc Hb] := kb_mul_upto_bits w (mul_operand_of w a2) (mul_operand_of w a1) w.
  split; [exact: Hc | exact: Hb].
Qed.

(** * The tails *)

Lemma mask_start_bits (m : Z) (i : nat) :
  (mask_start m <= i)%nat -> m.[i] = (m <? 0).
Proof.
  set M := Z.max (Z.abs m) (Z.abs (Z.lnot m)).
  have HM : 0 <= M by rewrite /M; lia.
  have -> : InBits.to_nat (mask_start m) = S (Z.to_nat (Z.log2 (M + 1)))
    by rewrite /mask_start -/M (numbits_pos_nat (M + 1) ltac:(lia)).
  move=> Hi.
  have Hl : Z.log2 (M + 1) < Z.of_nat i.
  { have := Z.log2_nonneg (M + 1). lia. }
  have Hsmall z : 0 <= z <= M -> z.[i] = false.
  { move=> Hz. case: (Z.eq_dec z 0) => [-> | Hz0]; first exact: testbit_0.
    apply: Z.bits_above_log2; first lia.
    have := Z.log2_le_mono z (M + 1) ltac:(lia). lia. }
  case: (Z.ltb_spec m 0) => Hm.
  - have := Hsmall (Z.lnot m) ltac:(rewrite /M Z.lnot_eq_pred_opp; lia).
    rewrite /testbit_nat Z.lnot_spec; first lia. by case: (Z.testbit m _).
  - apply: Hsmall. rewrite /M. lia.
Qed.

Lemma tail_testbit (kb : must0_must1) (i : nat) :
  (tail_start kb <= i)%nat -> kb_testbit kb i = tail kb.
Proof.
  move=> Hi. rewrite /kb_testbit /qv_of_bits /tail.
  rewrite !mask_start_bits; try (rewrite /tail_start in Hi; lia).
  by rewrite Z.leb_antisym.
Qed.

Lemma bits_high_false (x : Z) (n : nat) :
  (forall i, (n <= i)%nat -> x.[i] = false) -> 0 <= x < 2 ^ Z.of_nat n.
Proof.
  move=> H. suff -> : x = low_bits n x by exact: ZBitSeq.low_bits_bounds.
  apply: Z_testbit_ext => i. rewrite ZBitSeq.low_bits_spec.
  case: (Nat.ltb_spec i n) => Hi //=. apply: H. lia.
Qed.

Lemma bits_high_true (x : Z) (n : nat) :
  (forall i, (n <= i)%nat -> x.[i] = true) -> - 2 ^ Z.of_nat n <= x < 0.
Proof.
  move=> H. have := bits_high_false (Z.lnot x) n.
  rewrite Z.lnot_eq_pred_opp. move=> Hb.
  suff : 0 <= Z.pred (- x) < 2 ^ Z.of_nat n by lia.
  apply: Hb => i Hi. rewrite -Z.lnot_eq_pred_opp /testbit_nat Z.lnot_spec; first lia.
  by have := H i Hi; rewrite /testbit_nat => ->.
Qed.

Lemma column_comm (k : nat) (S2 S1 : ℘ Z) : column k S2 S1 ⊆⊇ column k S1 S2.
Proof.
  apply/propset_equiv_iff => c. rewrite !columnP.
  by split => -[x [y [Hx [Hy <-]]]]; exists y, x; rewrite Z.mul_comm.
Qed.

(** A least set bit below a given one. *)
Lemma least_index (f : nat -> bool) (n : nat) :
  (exists t, (t <= n)%nat /\ f t) -> exists t, (t <= n)%nat /\ f t /\ forall s, (s < t)%nat -> ~~ f s.
Proof.
  elim: n => [| n IH] [t [Ht Hf]].
  - exists t. split => //. split => // s Hs. lia.
  - have := first_trueP f (S n).
    case: (first_true f (S n)) => [u [Hu Hfu] | Hnone].
    + have Hun : (u <= n)%nat by lia.
      have [v [Hv [Hfv Hmin]]] := IH (ex_intro _ u (conj Hun Hfu)).
      exists v. split; [lia | by split].
    + exists t. split => //. split => // s Hs. apply: Hnone. lia.
Qed.

Section Tails.
Variables (a2 a1 : must0_must1).
Hypotheses (Hnb2 : kb_non_bottom a2) (Hnb1 : kb_non_bottom a1).


Lemma tail_bits (kb : must0_must1) (x : Z) (i : nat) :
  x ∈ γ[knownbits] kb -> (tail_start kb <= i)%nat -> x.[i] ∈ γ[qv] (tail kb).
Proof. move=> /kb_gammaE Hx Hi. rewrite -(tail_testbit kb i) //. Qed.

Lemma tail_nonneg (kb : must0_must1) (x : Z) :
  tail kb = QFalse -> x ∈ γ[knownbits] kb -> 0 <= x < 2 ^ Z.of_nat (tail_start kb).
Proof.
  move=> Ht Hx. apply: bits_high_false => i Hi.
  have := tail_bits kb x i Hx Hi. rewrite Ht. by case: (x.[i]); unfold_set.
Qed.

Lemma tail_neg (kb : must0_must1) (x : Z) :
  tail kb = QTrue -> x ∈ γ[knownbits] kb -> - 2 ^ Z.of_nat (tail_start kb) <= x < 0.
Proof.
  move=> Ht Hx. apply: bits_high_true => i Hi.
  have := tail_bits kb x i Hx Hi. rewrite Ht. by case: (x.[i]); unfold_set.
Qed.

(** Known tails: a product's high bits are its sign. *)
Lemma known_tails_sign (k : nat) (x y : Z) :
  (tail_start a2 + tail_start a1 + 2 <= k)%nat ->
  tail a2 <> QTop -> tail a1 <> QTop ->
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  (x * y).[k] = (x * y <? 0).
Proof using Hnb2 Hnb1.
  move=> Hk H2 H1 Hx Hy.
  have Hb kb (z : Z) : kb_non_bottom kb -> tail kb <> QTop -> z ∈ γ[knownbits] kb ->
    - 2 ^ Z.of_nat (tail_start kb) <= z <= 2 ^ Z.of_nat (tail_start kb).
  { move=> Hnb Ht Hz. have := tail_testbit kb (tail_start kb) (le_n _).
    have := Hnb (tail_start kb). case E: (tail kb) Ht => // _ _ _.
    - have := tail_neg kb z E Hz. lia.
    - have := tail_nonneg kb z E Hz. lia. }
  have := Hb a2 x Hnb2 H2 Hx. have := Hb a1 y Hnb1 H1 Hy.
  move=> Hy' Hx'.
  rewrite /testbit_nat. apply: (sign_bits_high (Z.of_nat (tail_start a2 + tail_start a1 + 1))); try lia.
  have E := pow2_add (tail_start a2) (tail_start a1). have E1 := pow2_S (tail_start a2 + tail_start a1).
  rewrite -Nat.add_1_r in E1. rewrite E1 E.
  have := pow2_pos (tail_start a2). have := pow2_pos (tail_start a1). nia.
Qed.

(** A free tail flips bit [k] of the product with a non-zero partner. *)
Lemma free_tail_both (k : nat) :
  (tail_start a2 + tail_start a1 + 2 <= k)%nat -> tail a2 = QTop -> is_zero a1 = false ->
  true ∈ column k (γ[knownbits] a2) (γ[knownbits] a1) /\
  false ∈ column k (γ[knownbits] a2) (γ[knownbits] a1).
Proof using Hnb2 Hnb1.
  move=> Hk H2 Hz1.
  set y := a1.(must0).
  have Hy : y ∈ γ[knownbits] a1 by exact: kb_must0_member.
  have Hy0 : y <> 0 by move: Hz1; rewrite /is_zero => /Z.eqb_neq.
  (* the least set bit [t] of [y] is at most the tail start of [a1] *)
  have Hex : exists t, (t <= tail_start a1)%nat /\ y.[t].
  { case Ht1: (y.[tail_start a1]); first by exists (tail_start a1).
    have Hhigh i : (tail_start a1 <= i)%nat -> y.[i] = false.
    { move=> Hi.
      have Hms : (mask_start y <= tail_start a1)%nat by rewrite /tail_start /y; lia.
      rewrite mask_start_bits; first lia.
      by rewrite -(mask_start_bits y (tail_start a1)). }
    have := first_trueP (testbit_nat y) (tail_start a1).
    case: (first_true _ _) => [t [Ht Hft] | Hnone]; first by exists t; split => //; lia.
    exfalso. apply: Hy0. apply: Z_testbit_ext => i. rewrite testbit_0.
    case: (Nat.ltb_spec i (tail_start a1)) => Hi; last exact: Hhigh.
    exact: negbTE (Hnone i Hi). }
  have [t [Ht [Hyt Hmin]]] := least_index (testbit_nat y) (tail_start a1) Hex.
  (* [y = 2^t (2 q + 1)] *)
  have Hmod : low_bits t y = 0.
  { rewrite -ZBitSeq.zsum_bits. apply: ZSum.zero => s Hs. by rewrite (negbTE (Hmin s Hs)). }
  set q := y / 2 ^ Z.of_nat (S t).
  have Ey : y = 2 ^ Z.of_nat t * (2 * q + 1).
  { have E := Z.div_mod y (2 ^ Z.of_nat (S t)) (Z.neq_sym _ _ (Z.lt_neq _ _ (pow2_pos _))).
    rewrite -ZBitSeq.low_bits_mod ZBitSeq.low_bits_S Hmod Hyt pow2_S in E. rewrite /q pow2_S.
    cbn [Z.b2z] in E. lia. }
  (* flip bit [k - t] of a member of [γ a2] *)
  set j := (k - t)%nat.
  have Hj : kb_testbit a2 j = QTop by rewrite tail_testbit //; rewrite /j; lia.
  set x0 := setbit_to a2.(must1) j false.
  have Hx0 : x0 ∈ γ[knownbits] a2 by apply: kb_gamma_set_free_bit => //; exact: kb_must1_member.
  have Hx1 : Z.lxor x0 (2 ^ Z.of_nat j) ∈ γ[knownbits] a2.
  { rewrite -setbit_to_flip /x0 testbit_over_setbit_same setbit_to_setbit_to.
    apply: kb_gamma_set_free_bit => //. exact: kb_must1_member. }
  have Ex1 : Z.lxor x0 (2 ^ Z.of_nat j) = x0 + 2 ^ Z.of_nat j
    by rewrite lxor_pow2_value /x0 testbit_over_setbit_same.
  have Hflip : (Z.lxor x0 (2 ^ Z.of_nat j) * y).[k] = negb (x0 * y).[k].
  { rewrite Ex1 Ey.
    have -> : (x0 + 2 ^ Z.of_nat j) * (2 ^ Z.of_nat t * (2 * q + 1))
              = x0 * (2 ^ Z.of_nat t * (2 * q + 1)) + 2 ^ Z.of_nat k * (2 * q + 1).
    { rewrite (pow2_split t k) /j; first lia. ring. }
    apply: testbit_add_pow2_odd. by rewrite Z.add_comm Z.odd_add_mul_2. }
  have Hc0 : (x0 * y).[k] ∈ column k (γ[knownbits] a2) (γ[knownbits] a1)
    by apply/columnP; exists x0, y.
  have Hc1 : (Z.lxor x0 (2 ^ Z.of_nat j) * y).[k] ∈ column k (γ[knownbits] a2) (γ[knownbits] a1)
    by apply/columnP; exists (Z.lxor x0 (2 ^ Z.of_nat j)), y.
  rewrite Hflip in Hc1.
  by case: ((x0 * y).[k]) Hc0 Hc1 => Hc0 Hc1; split.
Qed.

End Tails.

Lemma tail_non_bottom (kb : must0_must1) : kb_non_bottom kb -> tail kb <> QBottom.
Proof. move=> Hnb. rewrite -(tail_testbit kb (tail_start kb)) //. Qed.

(** A non-negative operand against a negative one: the product is negative,
    or zero when the non-negative operand can be zero. *)
Lemma mixed_exact (b2 b1 : must0_must1) (k : nat) :
  kb_non_bottom b2 -> kb_non_bottom b1 -> is_zero b2 = false ->
  (tail_start b2 + tail_start b1 + 2 <= k)%nat ->
  tail b2 = QFalse -> tail b1 = QTrue ->
  ExactlyRepresents (A := qv) (mixed_tail b2) (column k (γ[knownbits] b2) (γ[knownbits] b1)).
Proof.
  move=> Hnb2 Hnb1 Hz2 Hk E2 E1.
  have Hsign x y : x ∈ γ[knownbits] b2 -> y ∈ γ[knownbits] b1 -> (x * y).[k] = (x * y <? 0).
  { move=> Hx Hy. exact: (known_tails_sign b2 b1 Hnb2 Hnb1 k x y Hk ltac:(rewrite E2; discriminate) ltac:(rewrite E1; discriminate) Hx Hy). }
  have Hy := kb_must1_member b1 Hnb1. have Hyneg := tail_neg b1 _ E1 Hy.
  have Hx1 := kb_must1_member b2 Hnb2. have Hx1nn := tail_nonneg b2 _ E2 Hx1.
  rewrite /mixed_tail. case: (Z.eqb_spec b2.(must1) 0) => Hm.
  - apply: qv_exact_top; apply/columnP.
    + have Hx0 := kb_must0_member b2 Hnb2. have := tail_nonneg b2 _ E2 Hx0.
      have Hz : b2.(must0) <> 0 by move: Hz2; rewrite /is_zero => /Z.eqb_neq.
      move=> Hx0nn. exists b2.(must0), b1.(must1). split => //. split => //.
      rewrite Hsign //. apply/Z.ltb_lt. nia.
    + exists b2.(must1), b1.(must1). split => //. split => //.
      by rewrite Hm Z.mul_0_l testbit_0.
  - apply: (qv_exact_single true).
    + apply/columnP. exists b2.(must1), b1.(must1). split => //. split => //.
      rewrite Hsign //. apply/Z.ltb_lt. nia.
    + move=> c /columnP [x [y [Hx [Hy' <-]]]].
      have := kb_must1_least b2 x Hx (proj1 (tail_nonneg b2 _ E2 Hx)).
      have := tail_neg b1 _ E1 Hy'.
      move=> ? ?. rewrite Hsign //. apply/Z.ltb_lt. nia.
Qed.

Theorem tail_exact (a2 a1 : must0_must1) (k : nat) :
  kb_non_bottom a2 -> kb_non_bottom a1 -> is_zero a2 = false -> is_zero a1 = false ->
  (tail_start a2 + tail_start a1 + 2 <= k)%nat ->
  ExactlyRepresents (A := qv) (mul_tail a2 a1) (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  move=> Hnb2 Hnb1 Hz2 Hz1 Hk.
  have Hk' : (tail_start a1 + tail_start a2 + 2 <= k)%nat by lia.
  have Hb2 := tail_non_bottom a2 Hnb2. have Hb1 := tail_non_bottom a1 Hnb1.
  have Hsign x y : tail a2 <> QTop -> tail a1 <> QTop ->
    x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 -> (x * y).[k] = (x * y <? 0)
    by move=> H2 H1 Hx' Hy'; exact: (known_tails_sign a2 a1 Hnb2 Hnb1 k x y Hk H2 H1 Hx' Hy').
  have Hy := kb_must1_member a1 Hnb1. have Hx := kb_must1_member a2 Hnb2.
  (* a free tail on either side *)
  have Htop2 : tail a2 = QTop -> ExactlyRepresents (A := qv) QTop (column k (γ[knownbits] a2) (γ[knownbits] a1)).
  { move=> E2. have [Ht Hf] := free_tail_both a2 a1 Hnb2 Hnb1 k Hk E2 Hz1. exact: qv_exact_top. }
  have Htop1 : tail a1 = QTop -> ExactlyRepresents (A := qv) QTop (column k (γ[knownbits] a2) (γ[knownbits] a1)).
  { move=> E1. have [Ht Hf] := free_tail_both a1 a2 Hnb1 Hnb2 k Hk' E1 Hz2.
    apply: (exactly_represents_set_equiv _ _ _ (column_comm k _ _)). exact: qv_exact_top. }
  (* two tails of the same sign: a non-negative product *)
  have Hsame : (tail a2 = QFalse /\ tail a1 = QFalse) \/ (tail a2 = QTrue /\ tail a1 = QTrue) ->
    ExactlyRepresents (A := qv) QFalse (column k (γ[knownbits] a2) (γ[knownbits] a1)).
  { move=> Hc.
    have Hpos x y : x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 -> 0 <= x * y.
    { move=> Hx' Hy'. case: Hc => -[E2 E1].
      - have := tail_nonneg a2 _ E2 Hx'. have := tail_nonneg a1 _ E1 Hy'. nia.
      - have := tail_neg a2 _ E2 Hx'. have := tail_neg a1 _ E1 Hy'. nia. }
    have Hnt : tail a2 <> QTop /\ tail a1 <> QTop by case: Hc => -[-> ->].
    apply: (qv_exact_single false).
    - apply/columnP. exists a2.(must1), a1.(must1). split => //. split => //.
      rewrite Hsign //; try apply Hnt. have := Hpos _ _ Hx Hy. by case: Z.ltb_spec; lia.
    - move=> c /columnP [x [y [Hx' [Hy' <-]]]].
      rewrite Hsign //; try apply Hnt. have := Hpos _ _ Hx' Hy'. by case: Z.ltb_spec; lia. }
  rewrite /mul_tail.
  case E2: (tail a2) Hb2 Htop2 Hsame => // _ Htop2 Hsame;
    case E1: (tail a1) Hb1 Htop1 Hsame => // _ Htop1 Hsame;
    try exact: Htop1 eq_refl; try exact: Htop2 eq_refl;
    try (by apply: Hsame; tauto).
  - apply: (exactly_represents_set_equiv _ _ _ (column_comm k _ _)).
    exact: (mixed_exact a1 a2 k Hnb1 Hnb2 Hz1 Hk' E1 E2).
  - exact: (mixed_exact a2 a1 k Hnb2 Hnb1 Hz2 Hk E2 E1).
Qed.

(** * Bestness *)

Theorem kb_mul_best (a2 a1 : nb_must0_must1) :
  BestAbstraction (A := knownbits) (kb_mul (`a2) (`a1))
    (collecting_binary_forward Z.mul (γ[knownbits] (`a2)) (γ[knownbits] (`a1))).
Proof.
  apply: is_alpha_is_best_abstraction. apply: kb_is_alpha_of_perbit => k.
  change (ExactlyRepresents (A := qv) (kb_testbit (kb_mul (`a2) (`a1)) k)
            (column k (γ[knownbits] (`a2)) (γ[knownbits] (`a1)))).
  case: a2 a1 => [a2 Hnb2] [a1 Hnb1] /=.
  rewrite /kb_mul. case Hz: (is_zero a2 || is_zero a1).
  - (* an operand is [0], and so is every product *)
    have Hzero kb x : kb_non_bottom kb -> is_zero kb -> x ∈ γ[knownbits] kb -> x = 0.
    { move=> Hnb /Z.eqb_eq H0 Hx. apply: Z_testbit_ext => i. rewrite testbit_0.
      apply: (kb_gamma_must0 kb) => //. by rewrite H0 testbit_0. }
    rewrite kb_singleton_testbit testbit_0.
    apply: (qv_exact_single false).
    + apply/columnP. exists a2.(must1), a1.(must1).
      split; first exact: kb_must1_member. split; first exact: kb_must1_member.
      case/orP: Hz => Hz.
      * by rewrite (Hzero a2 _ Hnb2 Hz (kb_must1_member a2 Hnb2)) Z.mul_0_l testbit_0.
      * by rewrite (Hzero a1 _ Hnb1 Hz (kb_must1_member a1 Hnb1)) Z.mul_0_r testbit_0.
    + move=> c /columnP [x [y [Hx [Hy <-]]]].
      case/orP: Hz => Hz.
      * by rewrite (Hzero a2 _ Hnb2 Hz Hx) Z.mul_0_l testbit_0.
      * by rewrite (Hzero a1 _ Hnb1 Hz Hy) Z.mul_0_r testbit_0.
  - move/norP: Hz => [/negbTE Hz2 /negbTE Hz1].
    set w := (tail_start a2 + tail_start a1 + 2)%nat.
    have [Hclear Hbits] := kb_mul_w_bits w a2 a1.
    have -> : InBits.add (InBits.add (tail_start a2) (tail_start a1)) InBits.two = w
      by rewrite /w; lia.
    have Hhigh p : (Z.lnot (ZInBits.ones w)).[p] = (w <=? p)%nat.
    { rewrite ones_of_nat testbit_lnot -(Z.land_m1_l (ones_nat w)) ZBitSeq.low_bits_spec testbit_m1 andbT.
      case: (Nat.ltb_spec p w); case: (Nat.leb_spec w p) => //; lia. }
    case: (Nat.ltb_spec k w) => Hk.
    + rewrite kb_testbit_or_mask_out; first by rewrite Hhigh; apply/Nat.leb_gt.
      rewrite Hbits. have -> : (k <? w)%nat = true by apply/Nat.ltb_lt.
      exact: kb_mul_bit_exact.
    + have [H0 H1] := Hclear k Hk.
      rewrite kb_testbit_or_mask_in //; first by rewrite Hhigh; apply/Nat.leb_le.
      exact: tail_exact.
Qed.

Theorem kb_mul_sound :
  binary_overapproximation knownbits knownbits knownbits kb_mul (collecting_binary_forward Z.mul).
Proof.
  apply: kb_sound_of_nb => kb2 kb1 Hnb2 Hnb1.
  by case: (kb_mul_best (exist _ kb2 Hnb2) (exist _ kb1 Hnb1)).
Qed.

(** * Negative results *)

(** [kb_mul] is not exact: with [a = α {1,3}], [11 ∈ γ (kb_mul a a)] but
    no product of two elements of [{1,3}] exceeds 9. No known-bits value
    is: the products [{1,3,9}] differ at bits 1 and 3, so any value
    containing them contains 11. *)
Definition kb_one_three : must0_must1 := {| must0 := 3; must1 := 1 |}.

Lemma kb_mul_not_exact :
  ~ binary_exact knownbits knownbits knownbits kb_mul (collecting_binary_forward Z.mul).
Proof.
  move=> /(_ kb_one_three kb_one_three) [Hsub _].
  have H11 : 11 ∈ γ[knownbits] (kb_mul kb_one_three kb_one_three)
    by apply/kb_gammaP; vm_compute.
  have [p [q [Hp [Hq Hpq]]]] :
    exists p q, p ∈ γ[knownbits] kb_one_three /\ q ∈ γ[knownbits] kb_one_three /\ p * q = 11.
  { move: (Hsub _ H11). rewrite /collecting_binary_forward. by unfold_set. }
  have Hb v : v ∈ γ[knownbits] kb_one_three -> 0 <= v < 4.
  { move/kb_gamma_impl => Hv. apply: (bits_high_false v 2) => i Hi.
    apply: (proj1 (Hv i)). apply: ZBitSeq.sign_tail.
    by have -> : ZBitSeq.tail_start (must0 kb_one_three) = 2%nat by vm_compute. }
  have := Hb p Hp. have := Hb q Hq. nia.
Qed.

(** [kb_mul] is not α-complete: [S = {1,7}] has the known bits of
    [{1,3,5,7}], whose products include [9 = 3·3]; but every product of
    [S] has bit 3 clear, so the best abstraction of [S·S] excludes 9. *)
Definition set_one_seven : ℘ Z := {[ x | x = 1 \/ x = 7 ]}.
Definition kb_one_seven : must0_must1 := {| must0 := 7; must1 := 1 |}.

Lemma kb_one_seven_is_alpha : IsAlpha (A := knownbits) kb_one_seven set_one_seven.
Proof.
  have Hmem : forall x, x = 1 \/ x = 7 -> x ∈ set_one_seven.
  { move=> x Hx. by unfold_set. }
  apply: (kb_is_alpha_of_free_bits _ _ 1); first by apply Hmem; tauto.
  - move=> v. unfold_set => -[->|->]; apply/kb_gammaP; by vm_compute.
  - move=> j Hj. have := kb_free_bit_lt kb_one_seven 3 j ltac:(simpl; lia) Hj.
    case: j Hj => [|[|[|j]]] Hj Hlt; try lia; try by vm_compute in Hj.
    + by apply: (bit_takes_both_differ _ _ 1 7) => //; apply Hmem; tauto.
    + by apply: (bit_takes_both_differ _ _ 1 7) => //; apply Hmem; tauto.
Qed.

(** [α {1,7,49}]: bits 1, 2, 4, 5 unknown, bit 0 set, bit 3 clear. *)
Definition kb_one_seven_sq : must0_must1 := {| must0 := 55; must1 := 1 |}.

Lemma one_seven_sq_in :
  collecting_binary_forward Z.mul set_one_seven set_one_seven ⊆ γ[knownbits] kb_one_seven_sq.
Proof.
  move=> x Hx.
  have [p [q [Hp [Hq <-]]]] :
    exists p q, (p = 1 \/ p = 7) /\ (q = 1 \/ q = 7) /\ p * q = x.
  { move: Hx. rewrite /set_one_seven. by unfold_set. }
  case: Hp => ->; case: Hq => ->; apply/kb_gammaP; by vm_compute.
Qed.

Lemma kb_mul_not_alpha_complete_witness :
  ~ binary_alpha_complete knownbits knownbits knownbits kb_mul
      (collecting_binary_forward Z.mul) kb_one_seven kb_one_seven set_one_seven set_one_seven.
Proof.
  move=> Hac.
  have Halpha := Hac kb_one_seven_is_alpha kb_one_seven_is_alpha.
  have Hle : kb_mul kb_one_seven kb_one_seven ⊑[knownbits] kb_one_seven_sq.
  { apply (proj1 (Halpha kb_one_seven_sq)). exact: one_seven_sq_in. }
  have H9 : 9 ∈ γ[knownbits] (kb_mul kb_one_seven kb_one_seven)
    by apply/kb_gammaP; vm_compute.
  move/kb_gamma_impl/(_ 3%nat): (kb_sqsubseteq_sound _ _ Hle _ H9) => [H0 _].
  by move: (H0 (eq_refl _)).
Qed.

Lemma kb_mul_not_alpha_complete :
  ~ (forall (a2 a1 : must0_must1) (S2 S1 : ℘ Z),
       binary_alpha_complete knownbits knownbits knownbits kb_mul
         (collecting_binary_forward Z.mul) a2 a1 S2 S1).
Proof.
  move=> H.
  exact: (kb_mul_not_alpha_complete_witness (H kb_one_seven kb_one_seven set_one_seven set_one_seven)).
Qed.
