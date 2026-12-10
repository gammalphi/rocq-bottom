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
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import ZTheory KnownBits KnownBitsTheory.
Require Import Transfer_function.KnownBits.MulOps.
Require Import Transfer_function.KnownBits.MulColumnTheory.
Require Import Transfer_function.KnownBits.MulKernelTheory.

(** Proofs read bits as 0/1; statements spell out [Z.b2z]. *)
#[local] Coercion Z.b2z : bool >-> Z.

Import MulOps.Private.

Open Scope Z_scope.

(** * The kernel's bits *)

Lemma kb_testbit_or_mask_out (kb : must0_must1) (m : Z) (q : quadrivalent) (p : InBits.t) :
  m.[p] = false -> kb_testbit (kb_or_mask kb m q) p = kb_testbit kb p.
Proof.
  move=> Hm. rewrite /kb_or_mask /kb_testbit.
  by case: q; cbn [must0 must1]; rewrite ?testbit_lor ?Hm ?orbF.
Qed.

Lemma kb_testbit_or_mask_in (kb : must0_must1) (m : Z) (q : quadrivalent) (p : InBits.t) :
  m.[p] = true -> kb.(must0).[p] = false -> kb.(must1).[p] = false ->
  kb_testbit (kb_or_mask kb m q) p = q.
Proof.
  move=> Hm H0 H1. rewrite /kb_or_mask /kb_testbit /qv_of_bits.
  by case: q; cbn [must0 must1]; rewrite ?testbit_lor ?Hm ?H0 ?H1.
Qed.

(** Bits at or above [k] of the accumulator are still clear. *)
Definition clear_from (kb : must0_must1) (k : InBits.t) : Prop :=
  forall p, InBits.le k p -> kb.(must0).[p] = false /\ kb.(must1).[p] = false.

(** The first [m] columns of the kernel. *)
#[local] Definition kb_mul_upto (w : InBits.t) (o2 o1 : mul_operand) (m : InBits.t) : must0_must1 :=
  InBits.for_up m (fun k acc => kb_or_mask acc (ZInBits.pow2 k) (kb_mul_bit (mul_width_of w) o2 o1 k (tsub (tsub w InBits.one) k)))
    {| must0 := 0; must1 := 0 |}.

Lemma kb_mul_upto_bits (w : InBits.t) (o2 o1 : mul_operand) (m : InBits.t) :
  clear_from (kb_mul_upto w o2 o1 m) m /\
  forall p, kb_testbit (kb_mul_upto w o2 o1 m) p
            = if InBits.ltb p m then kb_mul_bit (mul_width_of w) o2 o1 p (tsub (tsub w InBits.one) p) else QFalse.
Proof.
  rewrite /kb_mul_upto. elim/InBits.ind: m => [| k [Hacc Hb]].
  - rewrite InBits.for_up_zero. split => p; first by move=> _; rewrite /= !testbit_0.
    by rewrite /kb_testbit /qv_of_bits /= !testbit_0; InBits.decide_lia.
  - rewrite InBits.for_up_succ. set acc := InBits.for_up k _ _ in Hacc Hb *.
    set acc' := kb_or_mask acc (ZInBits.pow2 k) (kb_mul_bit (mul_width_of w) o2 o1 k (tsub (tsub w InBits.one) k)).
    have Hne p : p <> k -> (ZInBits.pow2 k).[p] = false
      by move=> ?; rewrite testbit_pow2; InBits.decide_lia.
    split.
    { move=> p Hp. have [H0 H1] := Hacc p ltac:(lia).
      have Hm := Hne p ltac:(lia).
      rewrite /acc' /kb_or_mask.
      by case: (kb_mul_bit _ _ _ _ _); cbn [must0 must1]; rewrite ?testbit_lor ?Hm ?H0 ?H1. }
    move=> p. case: (InBits.ltP p (InBits.succ k)) => Hp.
    + case: (InBits.eq_dec p k) => [-> | Hn].
      * have [H0 H1] := Hacc k ltac:(lia).
        by rewrite /acc' kb_testbit_or_mask_in // ?testbit_pow2 ?InBits.eqb_refl.
      * rewrite /acc' kb_testbit_or_mask_out; first exact: Hne.
        rewrite Hb. by InBits.decide_lia.
    + have [H0 H1] := Hacc p ltac:(lia).
      have Hm := Hne p ltac:(lia).
      rewrite /acc' kb_testbit_or_mask_out ?Hm // Hb.
      by InBits.decide_lia.
Qed.

Lemma kb_mul_w_bits (w : InBits.t) (a2 a1 : must0_must1) :
  clear_from (kb_mul_w w a2 a1) w /\
  forall p, kb_testbit (kb_mul_w w a2 a1) p
            = if InBits.ltb p w
              then kb_mul_bit (mul_width_of w) (mul_operand_of w a2) (mul_operand_of w a1) p (tsub (tsub w InBits.one) p)
              else QFalse.
Proof.
  have -> : kb_mul_w w a2 a1 = kb_mul_upto w (mul_operand_of w a2) (mul_operand_of w a1) w
    by rewrite /kb_mul_w for_up_downE.
  have [Hc Hb] := kb_mul_upto_bits w (mul_operand_of w a2) (mul_operand_of w a1) w.
  split; [exact: Hc | exact: Hb].
Qed.

(** * The tails *)

Lemma mask_start_bits (m : Z) (i : InBits.t) :
  InBits.le (mask_start m) i -> m.[i] = (m <? 0).
Proof.
  set M := Z.max (Z.abs m) (Z.abs (Z.lnot m)).
  have HM : 0 <= M by rewrite /M; lia.
  have HN : InBits.to_Z (mask_start m) = Z.log2 (M + 1) + 1
    by rewrite /mask_start -/M (ZInBits.numbits_pos (M + 1) ltac:(lia)).
  move=> Hi.
  have Hl : Z.log2 (M + 1) < InBits.to_Z i by lia.
  have Hsmall z : 0 <= z <= M -> z.[i] = false.
  { move=> Hz. case: (Z.eq_dec z 0) => [-> | Hz0]; first exact: testbit_0.
    rewrite ZInBits.testbitE. apply: Z.bits_above_log2; first lia.
    have := Z.log2_le_mono z (M + 1) ltac:(lia). lia. }
  case: (Z.ltb_spec m 0) => Hm.
  - have := Hsmall (Z.lnot m) ltac:(rewrite /M Z.lnot_eq_pred_opp; lia).
    rewrite testbit_lnot. by case: (m.[i]).
  - apply: Hsmall. rewrite /M. lia.
Qed.

Lemma tail_testbit (kb : must0_must1) (i : InBits.t) :
  InBits.le (tail_start kb) i -> kb_testbit kb i = tail kb.
Proof.
  move=> Hi. rewrite /kb_testbit /qv_of_bits /tail.
  rewrite !mask_start_bits; try (rewrite /tail_start in Hi; lia).
  by rewrite Z.leb_antisym.
Qed.

Lemma bits_high_false (x : Z) (n : InBits.t) :
  (forall i, InBits.le n i -> x.[i] = false) -> 0 <= x < ZInBits.pow2 n.
Proof.
  move=> H. suff -> : x = low_bits n x by exact: ZBitSeq.low_bits_bounds.
  apply: Z_testbit_ext => i. rewrite ZBitSeq.low_bits_spec.
  case: (InBits.ltP i n) => Hi //=. apply: H. lia.
Qed.

Lemma bits_high_true (x : Z) (n : InBits.t) :
  (forall i, InBits.le n i -> x.[i] = true) -> - ZInBits.pow2 n <= x < 0.
Proof.
  move=> H. have := bits_high_false (Z.lnot x) n.
  rewrite Z.lnot_eq_pred_opp. move=> Hb.
  suff : 0 <= Z.pred (- x) < ZInBits.pow2 n by lia.
  apply: Hb => i Hi. by rewrite -Z.lnot_eq_pred_opp testbit_lnot (H i Hi).
Qed.

Lemma column_comm (k : InBits.t) (S2 S1 : ℘ Z) : column k S2 S1 ⊆⊇ column k S1 S2.
Proof.
  apply/propset_equiv_iff => c. rewrite !columnP.
  by split => -[x [y [Hx [Hy <-]]]]; exists y, x; rewrite Z.mul_comm.
Qed.

(** A least set bit below a given one. *)
Lemma least_index (f : InBits.t -> bool) (n : InBits.t) :
  (exists t, InBits.le t n /\ f t) -> exists t, InBits.le t n /\ f t /\ forall s, InBits.lt s t -> ~~ f s.
Proof.
  elim/InBits.ind: n => [| n IH] [t [Ht Hf]].
  - exists t. split => //. split => // s Hs. lia.
  - have := first_trueP f (InBits.succ n).
    case: (first_true f (InBits.succ n)) => [u [Hu Hfu] | Hnone].
    + have Hun : InBits.le u n by lia.
      have [v [Hv [Hfv Hmin]]] := IH (ex_intro _ u (conj Hun Hfu)).
      exists v. split; [lia | by split].
    + exists t. split => //. split => // s Hs. apply: Hnone. lia.
Qed.

(** The width the kernel runs at: two past the operands' tail starts. *)
#[local] Notation kb_mul_width a2 a1 :=
  (InBits.add (InBits.add (tail_start a2) (tail_start a1)) InBits.two).

Section Tails.
Variables (a2 a1 : must0_must1).
Hypotheses (Hnb2 : kb_non_bottom a2) (Hnb1 : kb_non_bottom a1).


Lemma tail_bits (kb : must0_must1) (x : Z) (i : InBits.t) :
  x ∈ γ[knownbits] kb -> InBits.le (tail_start kb) i -> x.[i] ∈ γ[qv] (tail kb).
Proof. move=> /kb_gammaE Hx Hi. rewrite -(tail_testbit kb i) //. Qed.

Lemma tail_nonneg (kb : must0_must1) (x : Z) :
  tail kb = QFalse -> x ∈ γ[knownbits] kb -> 0 <= x < ZInBits.pow2 (tail_start kb).
Proof.
  move=> Ht Hx. apply: bits_high_false => i Hi.
  have := tail_bits kb x i Hx Hi. rewrite Ht. by case: (x.[i]); unfold_set.
Qed.

Lemma tail_neg (kb : must0_must1) (x : Z) :
  tail kb = QTrue -> x ∈ γ[knownbits] kb -> - ZInBits.pow2 (tail_start kb) <= x < 0.
Proof.
  move=> Ht Hx. apply: bits_high_true => i Hi.
  have := tail_bits kb x i Hx Hi. rewrite Ht. by case: (x.[i]); unfold_set.
Qed.

(** Known tails: a product's high bits are its sign. *)
Lemma known_tails_sign (k : InBits.t) (x y : Z) :
  InBits.le (kb_mul_width a2 a1) k ->
  tail a2 <> QTop -> tail a1 <> QTop ->
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  (x * y).[k] = (x * y <? 0).
Proof using Hnb2 Hnb1.
  move=> Hk H2 H1 Hx Hy.
  have Hb kb (z : Z) : kb_non_bottom kb -> tail kb <> QTop -> z ∈ γ[knownbits] kb ->
    - ZInBits.pow2 (tail_start kb) <= z <= ZInBits.pow2 (tail_start kb).
  { move=> Hnb Ht Hz. have := tail_testbit kb (tail_start kb) ltac:(lia).
    have := Hnb (tail_start kb). case E: (tail kb) Ht => // _ _ _.
    - have := tail_neg kb z E Hz. lia.
    - have := tail_nonneg kb z E Hz. lia. }
  have := Hb a2 x Hnb2 H2 Hx. have := Hb a1 y Hnb1 H1 Hy.
  move=> Hy' Hx'.
  apply: (testbit_sign_high (InBits.succ (InBits.add (tail_start a2) (tail_start a1)))); last by lia.
  rewrite pow2S pow2_add.
  have := ZInBits.pow2_pos (tail_start a2). have := ZInBits.pow2_pos (tail_start a1). nia.
Qed.

(** A free tail flips bit [k] of the product with a non-zero partner. *)
Lemma free_tail_both (k : InBits.t) :
  InBits.le (kb_mul_width a2 a1) k -> tail a2 = QTop -> is_zero a1 = false ->
  true ∈ column k (γ[knownbits] a2) (γ[knownbits] a1) /\
  false ∈ column k (γ[knownbits] a2) (γ[knownbits] a1).
Proof using Hnb2 Hnb1.
  move=> Hk H2 Hz1.
  set y := a1.(must0).
  have Hy : y ∈ γ[knownbits] a1 by exact: kb_must0_member.
  have Hy0 : y <> 0 by move: Hz1; rewrite /is_zero => /Z.eqb_neq.
  (* the least set bit [t] of [y] is at most the tail start of [a1] *)
  have Hex : exists t, InBits.le t (tail_start a1) /\ y.[t].
  { case Ht1: (y.[tail_start a1]); first by exists (tail_start a1); split; [lia | exact: Ht1].
    have Hhigh i : InBits.le (tail_start a1) i -> y.[i] = false.
    { move=> Hi.
      have Hms : InBits.le (mask_start y) (tail_start a1) by rewrite /tail_start /y; lia.
      rewrite mask_start_bits; first lia.
      by rewrite -(mask_start_bits y (tail_start a1)). }
    have := first_trueP (fun i => y.[i]) (tail_start a1).
    case: (first_true _ _) => [t [Ht Hft] | Hnone]; first by exists t; split => //; lia.
    exfalso. apply: Hy0. apply: Z_testbit_ext => i. rewrite testbit_0.
    case: (InBits.ltP i (tail_start a1)) => Hi; last by apply: Hhigh; lia.
    exact: negbTE (Hnone i Hi). }
  have [t [Ht [Hyt Hmin]]] := least_index (fun i => y.[i]) (tail_start a1) Hex.
  (* [y = 2^t (2 q + 1)] *)
  have Hmod : low_bits t y = 0.
  { rewrite -ISum.bits. apply: ISum.zero => s Hs. by rewrite (negbTE (Hmin s Hs)). }
  set q := y / ZInBits.pow2 (InBits.succ t).
  have Ey : y = ZInBits.pow2 t * (2 * q + 1).
  { have E := Z.div_mod y (ZInBits.pow2 (InBits.succ t)) (Z.neq_sym _ _ (Z.lt_neq _ _ (ZInBits.pow2_pos _))).
    rewrite -low_bits_mod_pow2 ZBitSeq.low_bits_S Hmod Hyt pow2S in E. rewrite /q pow2S.
    cbn [Z.b2z] in E. lia. }
  (* flip bit [k - t] of a member of [γ a2] *)
  set j := tsub k t.
  have Hj : kb_testbit a2 j = QTop by rewrite tail_testbit //; rewrite /j; lia.
  set x0 := setbit_to a2.(must1) j false.
  have Hx0 : x0 ∈ γ[knownbits] a2 by apply: kb_gamma_set_free_bit => //; exact: kb_must1_member.
  have Hx1 : Z.lxor x0 (ZInBits.pow2 j) ∈ γ[knownbits] a2.
  { rewrite -setbit_to_flip /x0 testbit_over_setbit_same setbit_to_setbit_to.
    apply: kb_gamma_set_free_bit => //. exact: kb_must1_member. }
  have Ex1 : Z.lxor x0 (ZInBits.pow2 j) = x0 + ZInBits.pow2 j
    by rewrite lxor_pow2_value /x0 testbit_over_setbit_same.
  have Hflip : (Z.lxor x0 (ZInBits.pow2 j) * y).[k] = negb (x0 * y).[k].
  { rewrite Ex1 Ey.
    have -> : (x0 + ZInBits.pow2 j) * (ZInBits.pow2 t * (2 * q + 1))
              = x0 * (ZInBits.pow2 t * (2 * q + 1)) + ZInBits.pow2 k * (2 * q + 1).
    { rewrite (pow2_split t k) /j; first lia. ring. }
    apply: testbit_add_pow2_odd. by rewrite Z.add_comm Z.odd_add_mul_2. }
  have Hc0 : (x0 * y).[k] ∈ column k (γ[knownbits] a2) (γ[knownbits] a1)
    by apply/columnP; exists x0, y.
  have Hc1 : (Z.lxor x0 (ZInBits.pow2 j) * y).[k] ∈ column k (γ[knownbits] a2) (γ[knownbits] a1)
    by apply/columnP; exists (Z.lxor x0 (ZInBits.pow2 j)), y.
  rewrite Hflip in Hc1.
  by case: ((x0 * y).[k]) Hc0 Hc1 => Hc0 Hc1; split.
Qed.

End Tails.

Lemma tail_non_bottom (kb : must0_must1) : kb_non_bottom kb -> tail kb <> QBottom.
Proof. move=> Hnb. rewrite -(tail_testbit kb (tail_start kb) ltac:(lia)) //. Qed.

(** A non-negative operand against a negative one: the product is negative,
    or zero when the non-negative operand can be zero. *)
Lemma mixed_exact (b2 b1 : must0_must1) (k : InBits.t) :
  kb_non_bottom b2 -> kb_non_bottom b1 -> is_zero b2 = false ->
  InBits.le (kb_mul_width b2 b1) k ->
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

Theorem tail_exact (a2 a1 : must0_must1) (k : InBits.t) :
  kb_non_bottom a2 -> kb_non_bottom a1 -> is_zero a2 = false -> is_zero a1 = false ->
  InBits.le (kb_mul_width a2 a1) k ->
  ExactlyRepresents (A := qv) (mul_tail a2 a1) (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  move=> Hnb2 Hnb1 Hz2 Hz1 Hk.
  have Hk' : InBits.le (kb_mul_width a1 a2) k by lia.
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
    set w := kb_mul_width a2 a1.
    have Hw : w = kb_mul_width a2 a1 := eq_refl.
    have [Hclear Hbits] := kb_mul_w_bits w a2 a1.
    have Hhigh p : (Z.lnot (ZInBits.ones w)).[p] = InBits.leb w p.
    { rewrite testbit_lnot testbit_ones.
      case: (InBits.ltP p w); case: (InBits.leP w p) => //; lia. }
    case: (InBits.ltP k w) => Hk.
    + rewrite kb_testbit_or_mask_out; first by rewrite Hhigh; case: (InBits.leP w k) => // ?; lia.
      rewrite Hbits. have -> : InBits.ltb k w = true by apply/InBits.ltP.
      exact: (kb_mul_bit_exact a2 a1 w k (tsub (tsub w InBits.one) k) Hnb2 Hnb1 ltac:(lia)).
    + have [H0 H1] := Hclear k ltac:(lia).
      rewrite kb_testbit_or_mask_in //; first by rewrite Hhigh; case: (InBits.leP w k) => // ?; lia.
      exact: (tail_exact a2 a1 k Hnb2 Hnb1 Hz2 Hz1 ltac:(lia)).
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
  have H4 : ZInBits.pow2 InBits.two = 4 := eq_refl.
  have Hb v : v ∈ γ[knownbits] kb_one_three -> 0 <= v < ZInBits.pow2 InBits.two.
  { move/kb_gamma_impl => Hv. apply: (bits_high_false v InBits.two) => i Hi.
    apply: (proj1 (Hv i)). apply: ZBitSeq.sign_tail.
    by have -> : ZBitSeq.tail_start (must0 kb_one_three) = InBits.two by vm_compute. }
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
  have H8 : ZInBits.pow2 (InBits.of_N 3) = 8 := eq_refl.
  apply: (kb_is_alpha_of_free_bits _ _ 1); first by apply Hmem; tauto.
  - move=> v. unfold_set => -[->|->]; apply/kb_gammaP; by vm_compute.
  - move=> j Hj. have Hlt := kb_free_bit_lt kb_one_seven (InBits.of_N 3) j ltac:(rewrite H8; simpl; lia) Hj.
    have Hj3 : j = InBits.zero \/ j = InBits.one \/ j = InBits.two by lia.
    case: Hj3 => [E0|[E0|E0]]; subst j; first by vm_compute in Hj.
    all: by apply: (bit_takes_both_differ _ _ 1 7) => //; apply Hmem; tauto.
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
  move/kb_gamma_impl/(_ (InBits.of_N 3)): (kb_sqsubseteq_sound _ _ Hle _ H9) => [H0 _].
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
