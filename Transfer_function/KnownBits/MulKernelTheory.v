(* MulKernelTheory.v - The executable kernel of [MulOps.v] computes the
   column answer of [MulColumnTheory.v]. Proof-only.

   Two refinements. [fast_block] is the block [h*_k / 2^k] of its operands:
   [h*_k] is the low columns, read by popcount, minus [2^k] times column
   [k], and only [mul_depth] low columns are read because the carry out of
   the others is below [2^d] and shows as a wrap of the product's residue.
   [kb_mul_config] picks the two extremes of [hstar_extreme]: its masks,
   read through the reversals, are the single- and double-unknown pairs of
   the column. *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import ssreflect ssrbool ssrfun.
Require Import base Abstraction AbstractLattice Quadrivalent QuadrivalentTheory.
Require Import Primitives ZTheory KnownBits KnownBitsTheory.
Require Import NatBits.
Require Import Transfer_function.KnownBits.MulOps Transfer_function.KnownBits.MulColumnTheory.

(** Proofs read bits as 0/1; statements spell out [Z.b2z]. *)
#[local] Coercion Z.b2z : bool >-> Z.

Open Scope Z_scope.

#[local] Coercion InBits.of_nat : nat >-> InBits.t.

(** * Bit toolkit *)

Lemma pow2_nat_pow2 (n : nat) : pow2_nat n = 2 ^ Z.of_nat n.
Proof. by []. Qed.

Lemma testbit_reverse_bits (w : nat) (x : Z) (p : nat) :
  (reverse_bits w x).[p] = (p <? w)%nat && x.[w - 1 - p].
Proof.
  rewrite /reverse_bits /InBits.for_up InBits.to_nat_of_nat.
  elim: w p => [| n IH] p; first by rewrite testbit_0.
  rewrite for_up_S testbit_of_nat. set R := for_up n _ 0.
  have E : (if x.[n] then Z.succ (Z.double R) else Z.double R) = 2 * R + Z.b2z x.[n]
    by case: (x.[n]); rewrite Z.double_spec /=; lia.
  rewrite E. case: p => [| q].
  - rewrite /(_.[_]) (_ : Z.of_nat 0 = 0) // Z.testbit_0_r.
    by have -> : (S n - 1 - 0 = n)%nat by lia.
  - rewrite /(_.[_]) Nat2Z.inj_succ Z.testbit_succ_r; first lia.
    rewrite -/(R.[q]) IH.
    by have -> : (S n - 1 - S q = n - 1 - q)%nat by lia.
Qed.

(** The reversal shifted by [w - 1 - k] reads bit [k - i] at [i]. *)
Lemma testbit_diagonal (w k : nat) (m : Z) (i : nat) :
  (k < w)%nat ->
  (shiftr_nat (reverse_bits w m) (w - 1 - k)%nat).[i]
  = (i <=? k)%nat && m.[k - i].
Proof.
  move=> Hk. rewrite ZBitSeq.shiftr testbit_reverse_bits.
  case: (Nat.leb_spec i k) => Hi.
  - have -> : (i + (w - 1 - k)%nat <? w)%nat = true by apply/Nat.ltb_lt; lia.
    by have -> : (w - 1 - (i + (w - 1 - k)%nat) = k - i)%nat by lia.
  - by have -> : (i + (w - 1 - k)%nat <? w)%nat = false by apply/Nat.ltb_ge; lia.
Qed.

Lemma popcount_zsum (n : nat) {x : Z} :
  0 <= x -> x < pow2_nat n -> ZInBits.popcount_Z x = Σ_(i < n) Z.b2z x.[i].
Proof.
  elim: n x => [| n IH] x H Hlt.
  - have -> : x = 0 by move: Hlt; rewrite /pow2_nat /=; lia.
    by [].
  - have Hx2 : 0 <= Z.div2 x < pow2_nat n.
    { move: Hlt. rewrite Z.div2_div /pow2_nat Nat2Z.inj_succ Z.pow_succ_r; first lia.
      move=> Hlt. split; first by apply: Z.div_pos; lia.
      apply: Z.div_lt_upper_bound; lia. }
    rewrite ZSum.shift (ZSum.ext n _ (fun i => (Z.div2 x).[i])).
    { move=> i _. rewrite /testbit_nat Nat2Z.inj_succ Z.div2_div Z.div2_bits //. lia. }
    rewrite -(IH _ Hx2.1 Hx2.2).
    clear IH Hlt Hx2. case: x H => [| p | p] H //=.
    rewrite /testbit_nat.
    case: p {H} => [q | q |];
      cbn [ZInBits.popcount_Z ZInBits.pos_popcount Z.div2 Pos.div2 Z.testbit Z.odd Z.b2z Z.of_nat];
      lia.
Qed.

(** * Columns *)

Lemma col_bounds (j : nat) (x y : Z) : 0 <= col j x y <= Z.of_nat (S j).
Proof.
  rewrite /col. elim: (S j) => [| n IH] /=; first lia.
  have := b2z_bounds x.[n]. have := b2z_bounds y.[j - n]. nia.
Qed.

Lemma packed_col_col (w j : nat) (x y : Z) :
  (j < w)%nat ->
  InBits.to_Z (packed_col (mul_width_of w) (reverse_bits w x) y (w - 1 - j)%nat) = col j x y.
Proof.
  move=> Hj. rewrite /packed_col ZInBits.popcountE. cbn [ones mul_width_of].
  rewrite ones_of_nat shiftr_of_nat.
  rewrite (popcount_zsum w (ZBitSeq.low_bits_bounds w).1 (ZBitSeq.low_bits_bounds w).2).
  have -> : w = (S j + (w - S j))%nat by lia.
  rewrite ZSum.split.
  rewrite (ZSum.zero (w - S j)).
  { move=> i Hi. rewrite ZBitSeq.low_bits_spec !testbit_land testbit_diagonal; first lia.
    have -> : (S j + i <=? j)%nat = false by apply/Nat.leb_gt; lia.
    by rewrite andbF. }
  rewrite Z.add_0_r /col ZSum.rev.
  apply: ZSum.ext => i Hi.
  rewrite ZBitSeq.low_bits_spec !testbit_land testbit_diagonal; first lia.
  have -> : (S j - 1 - i <? S j + (w - S j))%nat = true by apply/Nat.ltb_lt; lia.
  have -> : (S j - 1 - i <=? j)%nat = true by apply/Nat.leb_le; lia.
  have -> : (j - (S j - 1 - i) = i)%nat by lia.
  have -> : (S j - 1 - i = j - i)%nat by lia.
  by case: (x.[i]); case: (y.[j - i]).
Qed.

(** * The popcount block *)

Lemma recent_columns_col (w : nat) (x y : Z) (s d : nat) :
  (d + s < w)%nat ->
  recent_columns (mul_width_of w) (reverse_bits w x) y s d
  = Σ_(u < d) col (w - 1 - s - d + u) x y * 2 ^ Z.of_nat u.
Proof.
  rewrite /recent_columns /InBits.for_range.
  have -> : InBits.to_nat (InBits.succ (InBits.of_nat s)) = S s by lia.
  have -> : (InBits.to_nat (InBits.add (InBits.succ (InBits.of_nat s)) (InBits.of_nat d)) - S s
             = d)%nat by lia.
  elim: d => [| d IH] Hds //.
  rewrite for_up_S IH; first lia.
  have -> : (S s + d = w - 1 - (w - 1 - S (s + d)))%nat by lia.
  rewrite packed_col_col; first lia.
  rewrite ZSum.shift (ZSum.ext d (fun u => col (w - 1 - s - S d + S u) x y * 2 ^ Z.of_nat (S u))
                                (fun u => 2 * (col (w - 1 - s - d + u) x y * 2 ^ Z.of_nat u))).
  { move=> u Hu. have -> : (w - 1 - s - S d + S u = w - 1 - s - d + u)%nat by lia.
    rewrite Nat2Z.inj_succ Z.pow_succ_r; first lia. ring. }
  rewrite ZSum.scale Nat.add_0_r Z.mul_1_r Z.double_spec.
  have -> : (w - 1 - s - S d = w - 1 - S (s + d))%nat by lia.
  ring.
Qed.

Lemma zsum_pow2 (n : nat) : Σ_(c < n) 2 ^ Z.of_nat c = 2 ^ Z.of_nat n - 1.
Proof.
  rewrite (ZSum.ext _ _ (fun c => (-1).[c] * 2 ^ Z.of_nat c)).
  { move=> c _. rewrite /testbit_nat Z.bits_m1; [lia | cbn [Z.b2z]; ring]. }
  by rewrite ZBitSeq.zsum_bits /low_bits Z.land_m1_l /ones_nat /pow2_nat Z.sub_1_r.
Qed.

Lemma mul_depth_bound (w : nat) : Z.of_nat w <= 2 ^ Z.of_nat (mul_depth w).
Proof.
  rewrite /mul_depth ?log2_positive_as_nat /log2_nat_positive /InBits.to_Z /= Z.double_spec.
  set v := Z.max 1 _. have Hv : 0 < v by rewrite /v; lia.
  have Ev : 2 * Z.of_nat w - 1 <= v by rewrite /v; lia.
  have Hl := Z.log2_nonneg v. have [_ H] := Z.log2_spec v Hv.
  rewrite Z2Nat.id //. rewrite Z.pow_succ_r // in H. lia.
Qed.

(** A carry below [T] wraps the residue exactly when it crosses a block. *)
Lemma carry_wrap (T r C : Z) :
  0 < T -> 0 <= C < T ->
  (r + C) / T = r / T + (if (r + C) mod T <? r mod T then 1 else 0).
Proof.
  move=> HT HC.
  have Er := Z_div_mod_eq_full r T. have Br := Z.mod_pos_bound r T HT.
  set q := r / T in Er *. set rho := r mod T in Er Br *.
  case: (Z.ltb_spec (rho + C) T) => Hlt.
  - have E1 : (r + C) / T = q by symmetry; apply: (Z.div_unique_pos _ _ _ (rho + C)); lia.
    have E2 : (r + C) mod T = rho + C by symmetry; apply: (Z.mod_unique_pos _ _ q); lia.
    rewrite E1 E2. have -> : (rho + C <? rho) = false by apply/Z.ltb_ge; lia. lia.
  - have E1 : (r + C) / T = q + 1 by symmetry; apply: (Z.div_unique_pos _ _ _ (rho + C - T)); lia.
    have E2 : (r + C) mod T = rho + C - T by symmetry; apply: (Z.mod_unique_pos _ _ (q + 1)); lia.
    rewrite E1 E2. have -> : (rho + C - T <? rho) = true by apply/Z.ltb_lt; lia. lia.
Qed.

(** The popcount block is the block of [h*_k]. *)
Theorem fast_block_hstar (w k : nat) (x y : Z) :
  (k < w)%nat ->
  fast_block (mul_width_of w) x (reverse_bits w x) y k (w - 1 - k)%nat = hstar k x y / 2 ^ Z.of_nat k.
Proof.
  move=> Hk.
  rewrite /fast_block. cbn [depth mul_width_of].
  have -> : forall a b H, InBits.sub a b H = InBits.of_nat (a - b)
    by move=> a b H; have := InBits.subE a b H; lia.
  set d := Nat.min k (mul_depth w).
  have -> : InBits.min k (mul_depth w) = d by rewrite /d; lia.
  rewrite !InBits.to_nat_of_nat ?shiftr_of_nat ?ones_of_nat.
  have Hdk : (d <= k)%nat by rewrite /d; lia.
  set m := (k - d)%nat.
  rewrite recent_columns_col; first lia.
  have -> : (w - 1 - (w - 1 - k)%nat - d = m)%nat by rewrite /m; lia.
  rewrite packed_col_col //.
  set recent := zsum d _.
  set Lo := Σ_(c < m) 2 ^ Z.of_nat c * col c x y.
  have HTm := pow2_pos m. have HTd := pow2_pos d.
  have Ek : 2 ^ Z.of_nat k = 2 ^ Z.of_nat m * 2 ^ Z.of_nat d.
  { rewrite -pow2_add. congr (_ ^ _). rewrite /m. lia. }
  (* the columns below [k] split at [m] *)
  have EL : Σ_(c < k) 2 ^ Z.of_nat c * col c x y = Lo + 2 ^ Z.of_nat m * recent.
  { have -> : k = (m + d)%nat by rewrite /m; lia.
    rewrite ZSum.split /Lo /recent -ZSum.scale. congr (_ + _).
    apply: ZSum.ext => u _. rewrite pow2_add. ring. }
  (* the carry out of the omitted columns is below [2^d] *)
  have HLo : 0 <= Lo.
  { rewrite -(ZSum.zero m (fun _ => 0)) // /Lo. apply: ZSum.le => c _.
    have := col_bounds c x y. have := pow2_pos c. nia. }
  set C := Lo / 2 ^ Z.of_nat m.
  have HC : 0 <= C < 2 ^ Z.of_nat d.
  { split; first by apply: Z.div_pos; lia.
    have HLoub : Lo <= Z.of_nat m * (2 ^ Z.of_nat m - 1).
    { rewrite -zsum_pow2 -ZSum.scale /Lo. apply: ZSum.le => c Hc.
      have := col_bounds c x y. have := pow2_pos c. nia. }
    case: (Nat.eq_dec m 0) => Hm0.
    + rewrite /C Hm0 /= Z.div_1_r. rewrite Hm0 /= in HLoub. lia.
    + have Hmd : Z.of_nat m <= 2 ^ Z.of_nat d.
      { have Hd : d = mul_depth w by rewrite /d /m in Hm0 *; lia.
        have := mul_depth_bound w. rewrite -Hd. rewrite /m. lia. }
      have : C * 2 ^ Z.of_nat m <= Lo by rewrite /C Z.mul_comm; apply: Z.mul_div_le.
      nia. }
  (* the product agrees with the columns below [k] modulo [2^k] *)
  have [t Ht] : exists t, x * y = Lo + 2 ^ Z.of_nat m * recent + 2 ^ Z.of_nat k * t.
  { have [q Hq] := hstar_congr k x y.
    rewrite hstar_columns EL pow2_S in Hq.
    exists (2 * q - col k x y). lia. }
  have EmL : (Lo + 2 ^ Z.of_nat m * recent) / 2 ^ Z.of_nat m = recent + C.
  { rewrite Z.add_comm Z.mul_comm Z.div_add_l; lia. }
  have Eres : Z.land (shiftr_nat (x * y) m) (ones_nat d) = (recent + C) mod 2 ^ Z.of_nat d.
  { rewrite land_ones_nat pow2_nat_pow2 /shiftr_nat Z.shiftr_div_pow2; first lia.
    have -> : x * y = (Lo + 2 ^ Z.of_nat m * recent) + (t * 2 ^ Z.of_nat d) * 2 ^ Z.of_nat m
      by rewrite Ht Ek; ring.
    rewrite Z.div_add; first lia. by rewrite EmL Z_mod_plus_full. }
  rewrite Eres land_ones_nat pow2_nat_pow2 /shiftr_nat Z.shiftr_div_pow2; first lia.
  rewrite -carry_wrap //.
  rewrite hstar_columns EL.
  have -> : Lo + 2 ^ Z.of_nat m * recent - 2 ^ Z.of_nat k * col k x y
            = (Lo + 2 ^ Z.of_nat m * recent) + (- col k x y) * 2 ^ Z.of_nat k by ring.
  rewrite Z.div_add; first lia.
  rewrite Ek -Z.div_div; [lia | lia |]. rewrite EmL. lia.
Qed.

(** * The power-of-two test *)

Lemma testbit_pow2_add (n r p : Z) :
  0 <= n -> 0 <= r < 2 ^ n -> 0 <= p ->
  Z.testbit (2 ^ n + r) p = if p <? n then Z.testbit r p else p =? n.
Proof.
  move=> Hn Hr Hp. have HT : 0 < 2 ^ n by apply: Z.pow_pos_nonneg.
  case: (Z.ltb_spec p n) => Hpn.
  - rewrite -(Z.mod_pow2_bits_low _ n) //.
    have -> : 2 ^ n + r = r + 1 * 2 ^ n by ring.
    by rewrite Z_mod_plus_full Z.mod_small.
  - case: (Z.eqb_spec p n) => [-> | Hne].
    + apply: Z.b2z_inj. rewrite Z.testbit_spec' //.
      have -> : (2 ^ n + r) / 2 ^ n = 1.
      { symmetry. apply: (Z.div_unique_pos _ _ _ r); lia. }
      by [].
    + apply: Z.bits_above_log2; first lia.
      have : Z.log2 (2 ^ n + r) < Z.succ n.
      { apply/Z.log2_lt_pow2; first lia. rewrite Z.pow_succ_r //. lia. }
      lia.
Qed.

Lemma pow2_land_pred (n : Z) : 0 <= n -> Z.land (2 ^ n) (Z.pred (2 ^ n)) = 0.
Proof.
  move=> Hn. rewrite -Z.ones_equiv Z.land_ones // Z.mod_same //.
  apply: Z.pow_nonzero; lia.
Qed.

(** A positive [d] with [d & (d - 1) = 0] is a power of two; otherwise it
    has two set bits. *)
Lemma pow2_test (d : Z) :
  0 < d ->
  if Z.land d (Z.pred d) =? 0 then d = 2 ^ Z.log2 d
  else exists p q, 0 <= p < q /\ Z.testbit d p /\ Z.testbit d q.
Proof.
  move=> Hd. have [Hl1 Hl2] := Z.log2_spec d Hd. have Hn := Z.log2_nonneg d.
  set n := Z.log2 d in Hl1 Hl2 Hn *.
  set r := d - 2 ^ n.
  have Er : d = 2 ^ n + r by rewrite /r; ring.
  have Hr : 0 <= r < 2 ^ n by rewrite /r; rewrite Z.pow_succ_r // in Hl2; lia.
  case: (Z.eq_dec r 0) => Hr0.
  - have Ed : d = 2 ^ n by lia.
    by rewrite {1 2}Ed pow2_land_pred.
  - have Hrp : 0 < r by lia.
    have Hlr := Z.log2_nonneg r. have Hlrn : Z.log2 r < n by apply/Z.log2_lt_pow2; lia.
    have Hdn : Z.testbit d n by rewrite Er testbit_pow2_add // Z.ltb_irrefl Z.eqb_refl.
    have Hdp : Z.testbit d (Z.log2 r).
    { rewrite Er testbit_pow2_add //. have -> : (Z.log2 r <? n) = true by apply/Z.ltb_lt.
      exact: Z.bit_log2. }
    have Hland : Z.land d (Z.pred d) <> 0.
    { move=> H0. have : Z.testbit (Z.land d (Z.pred d)) n = false by rewrite H0 Z.bits_0.
      rewrite Z.land_spec Hdn /=.
      have -> : Z.pred d = 2 ^ n + (r - 1) by rewrite Er; lia.
      rewrite testbit_pow2_add //; first lia. by rewrite Z.ltb_irrefl Z.eqb_refl. }
    have -> : (Z.land d (Z.pred d) =? 0) = false by apply/Z.eqb_neq.
    by exists (Z.log2 r), n.
Qed.

(** * Operand bits *)

Lemma free_fields (kb : must0_must1) (i : nat) :
  kb_non_bottom kb ->
  free (kb_testbit kb i) = kb.(must0).[i] && ~~ kb.(must1).[i].
Proof.
  move=> Hnb. have := non_bottom_no_bad_pair kb i Hnb.
  rewrite /kb_testbit /qv_of_bits.
  by case: (kb.(must0).[i]); case: (kb.(must1).[i]).
Qed.

(** A free bit has [must1] clear. *)
Lemma free_must1 (kb : must0_must1) (i : nat) :
  kb_non_bottom kb -> free (kb_testbit kb i) -> kb.(must1).[i] = false.
Proof. move=> Hnb. rewrite free_fields //. by case: (kb.(must1).[i]); rewrite ?andbF. Qed.

(** A known bit is [must1]'s, in every member. *)
Lemma known_must1 (kb : must0_must1) (i : nat) (x : Z) :
  kb_non_bottom kb -> ~~ free (kb_testbit kb i) -> x ∈ γ[knownbits] kb ->
  x.[i] = kb.(must1).[i].
Proof.
  move=> Hnb Hk Hx. apply: (known_shared kb i) => //; first by apply/negbTE.
  exact: kb_must1_member.
Qed.

Section Operands.
Variables (w k : nat).

Lemma unknown_bit (kb : must0_must1) (i : nat) :
  kb_non_bottom kb ->
  (mul_operand_of w kb).(unknown).[i] = (i <? w)%nat && free (kb_testbit kb i).
Proof.
  move=> Hnb. rewrite /mul_operand_of /kb_unknown_w /= ones_of_nat ZBitSeq.low_bits_spec.
  congr andb. apply/idP/freeP => /(kb_unknown kb i Hnb) //.
Qed.

Lemma known1_bit (kb : must0_must1) (i : nat) :
  (mul_operand_of w kb).(known1).[i] = (i <? w)%nat && kb.(must1).[i].
Proof. by rewrite /mul_operand_of /kb_value_w /= ones_of_nat ZBitSeq.low_bits_spec. Qed.

Lemma unknown_diag (kb : must0_must1) (i : nat) :
  (k < w)%nat -> kb_non_bottom kb ->
  (shiftr_nat (mul_operand_of w kb).(unknown_rev) (w - 1 - k)%nat).[i]
  = (i <=? k)%nat && free (kb_testbit kb (k - i)).
Proof.
  move=> Hk Hnb. rewrite /mul_operand_of /= testbit_diagonal //.
  have -> : kb_unknown_w w kb = (mul_operand_of w kb).(unknown) by [].
  rewrite unknown_bit //.
  case: (Nat.leb_spec i k) => //= Hi.
  by have -> : (k - i <? w)%nat = true by apply/Nat.ltb_lt; lia.
Qed.

Lemma known1_diag (kb : must0_must1) (i : nat) :
  (k < w)%nat ->
  (shiftr_nat (mul_operand_of w kb).(known1_rev) (w - 1 - k)%nat).[i]
  = (i <=? k)%nat && kb.(must1).[k - i].
Proof.
  move=> Hk. rewrite /mul_operand_of /= testbit_diagonal //.
  have -> : kb_value_w w kb = (mul_operand_of w kb).(known1) by [].
  rewrite known1_bit.
  case: (Nat.leb_spec i k) => //= Hi.
  by have -> : (k - i <? w)%nat = true by apply/Nat.ltb_lt; lia.
Qed.

Lemma fill_bit (o : mul_operand) (pm t : Z) (i : nat) :
  (fill o pm t).[i]
  = o.(known1).[i] || o.(unknown).[i] && ~~ pm.[i] && t.[i].
Proof. by rewrite /fill testbit_lor !testbit_land testbit_lnot. Qed.

End Operands.

(** Members built from chosen low bits: bits below [n] from [z], the
    others from [must1]. *)
Definition realize (kb : must0_must1) (z : Z) (n : nat) : Z := splice xpredT kb.(must1) z n.

Lemma realize_gamma (kb : must0_must1) (z : Z) (n : nat) :
  kb_non_bottom kb ->
  (forall i, (i < n)%nat -> ~~ free (kb_testbit kb i) -> z.[i] = kb.(must1).[i]) ->
  realize kb z n ∈ γ[knownbits] kb.
Proof.
  move=> Hnb Hz. apply/kb_gammaE => i. rewrite /realize testbit_splice.
  have /kb_gammaE Hm := kb_must1_member kb Hnb.
  case: (Nat.ltb_spec i n) => Hi; last exact: Hm.
  case Hf: (free (kb_testbit kb i)); first by move/freeP: Hf => ->; unfold_set.
  by rewrite Hz ?Hf //; apply: Hm.
Qed.

Lemma realize_low (kb : must0_must1) (z : Z) (n i : nat) :
  (i < n)%nat -> (realize kb z n).[i] = z.[i].
Proof. move=> Hi. rewrite /realize testbit_splice. by have -> : (i <? n)%nat = true by apply/Nat.ltb_lt. Qed.

Lemma mul_pow2_mod (z : Z) (n k : nat) :
  (n <= k)%nat -> Z.land (z * 2 ^ Z.of_nat n) (ones_nat k) = 2 ^ Z.of_nat n * (low_bits (k - n) z).
Proof.
  move=> Hn. rewrite land_ones_nat pow2_nat_pow2 ZBitSeq.low_bits_mod (pow2_split n k Hn) [2 ^ Z.of_nat n * _]Z.mul_comm.
  rewrite Z.mul_mod_distr_r; try (apply: Z.pow_nonzero; lia). ring.
Qed.

Lemma testbit_pow2 (n p : nat) : (2 ^ Z.of_nat n).[p] = Nat.eqb p n.
Proof.
  rewrite /testbit_nat Z.pow2_bits_eqb; first lia.
  by case: (Z.eqb_spec (Z.of_nat n) (Z.of_nat p)); case: (Nat.eqb_spec p n) => //; lia.
Qed.

(** * The extremes the kernel picks *)

Section Config.
Variables (a2 a1 : must0_must1) (w k : nat).
Hypotheses (Hnb2 : kb_non_bottom a2) (Hnb1 : kb_non_bottom a1) (Hk : (k < w)%nat).

(** [z] agrees with [kb] on its known bits up to [k]. *)
Definition allowed (kb : must0_must1) (z : Z) : Prop :=
  forall i, (i <= k)%nat -> ~~ free (kb_testbit kb i) -> z.[i] = kb.(must1).[i].

Definition extremes (e : mul_extremes) : Prop :=
  (forall i i', (i <= k)%nat -> (i' <= k)%nat ->
     double a2 a1 k i -> double a2 a1 k i' -> i = i') /\
  allowed a2 e.(min2) /\ allowed a1 e.(min1) /\ allowed a2 e.(max2) /\ allowed a1 e.(max1) /\
  singles_follow a2 a1 k false e.(min2) e.(min1) /\
  (forall i, (i <= k)%nat -> double a2 a1 k i -> double_choice k false e.(min2) e.(min1) i) /\
  singles_follow a2 a1 k true e.(max2) e.(max1) /\
  (forall i, (i <= k)%nat -> double a2 a1 k i -> double_choice k true e.(max2) e.(max1) i).

Theorem config_cases :
  match kb_mul_config (mul_operand_of w a2) (mul_operand_of w a1) k (w - 1 - k)%nat with
  | None => exists i i', (i < i')%nat /\ (i' <= k)%nat /\ double a2 a1 k i /\ double a2 a1 k i'
  | Some e => extremes e
  end.
Proof using Hnb2 Hnb1 Hk.
  rewrite /kb_mul_config ?shiftr_of_nat ?ones_of_nat ?pow2_of_nat.
  set o2 := mul_operand_of w a2. set o1 := mul_operand_of w a1.
  set ams := shiftr_nat o2.(unknown_rev) _. set avs := shiftr_nat o2.(known1_rev) _.
  set bms := shiftr_nat o1.(unknown_rev) _. set bvs := shiftr_nat o1.(known1_rev) _.
  have Hams p : ams.[p] = (p <=? k)%nat && free (kb_testbit a2 (k - p)) by exact: unknown_diag.
  have Hbms p : bms.[p] = (p <=? k)%nat && free (kb_testbit a1 (k - p)) by exact: unknown_diag.
  have Havs p : avs.[p] = (p <=? k)%nat && a2.(must1).[k - p] by exact: known1_diag.
  have Hbvs p : bvs.[p] = (p <=? k)%nat && a1.(must1).[k - p] by exact: known1_diag.
  have Hlt p : (p <= k)%nat -> (p <? w)%nat = true /\ (p <=? k)%nat = true
    by move=> Hp; split; [apply/Nat.ltb_lt | apply/Nat.leb_le]; lia.
  have Hkk p : (p <= k)%nat -> (k - (k - p) = p)%nat by lia.
  (* the fills, up to [k] *)
  have Hfill (o : mul_operand) (kb kb' : must0_must1) (pm t : Z) (up : bool) p :
    o = mul_operand_of w kb -> kb_non_bottom kb -> (p <= k)%nat ->
    pm.[p] = free (kb_testbit kb' (k - p)) ->
    t.[p] = xorb up kb'.(must1).[k - p] ->
    (fill o pm t).[p]
    = kb.(must1).[p] || free (kb_testbit kb p) && ~~ free (kb_testbit kb' (k - p))
                             && xorb up kb'.(must1).[k - p].
  { move=> -> Hnb Hp Hpm Ht. have [Hw _] := Hlt p Hp.
    by rewrite fill_bit known1_bit unknown_bit // Hpm Ht Hw. }
  have Ham0 up p : (p <= k)%nat ->
    (fill o2 bms (if up then Z.lnot bvs else bvs)).[p]
    = a2.(must1).[p] || free (kb_testbit a2 p) && ~~ free (kb_testbit a1 (k - p))
                             && xorb up a1.(must1).[k - p].
  { move=> Hp. have [_ Hk'] := Hlt p Hp. apply: Hfill => //.
    - by rewrite Hbms Hk'.
    - case: up; rewrite ?testbit_lnot Hbvs Hk' //. }
  have Hbm0 up p : (p <= k)%nat ->
    (fill o1 ams (if up then Z.lnot avs else avs)).[p]
    = a1.(must1).[p] || free (kb_testbit a1 p) && ~~ free (kb_testbit a2 (k - p))
                             && xorb up a2.(must1).[k - p].
  { move=> Hp. have [_ Hk'] := Hlt p Hp. apply: Hfill => //.
    - by rewrite Hams Hk'.
    - case: up; rewrite ?testbit_lnot Havs Hk' //. }
  set amin0 := fill o2 bms bvs. set amax0 := fill o2 bms (Z.lnot bvs).
  set bmin0 := fill o1 ams avs. set bmax0 := fill o1 ams (Z.lnot avs).
  (* the double-unknown pairs *)
  set da := Z.land o2.(unknown) bms. set db := Z.land o1.(unknown) ams.
  have Hda p : da.[p] = (p <=? k)%nat && double a2 a1 k p.
  { rewrite testbit_land unknown_bit // Hbms /double.
    case: (Nat.leb_spec p k) => Hp; last by rewrite !andbF.
    by have [-> _] := Hlt p Hp. }
  have Hdb q : db.[q] = (q <=? k)%nat && double a2 a1 k (k - q).
  { rewrite testbit_land unknown_bit // Hams /double.
    case: (Nat.leb_spec q k) => Hq; last by rewrite !andbF.
    have [-> _] := Hlt q Hq. rewrite Hkk //=. by rewrite andbC. }
  (* single-unknown bits, shared by both extremes of both cases *)
  have Hsingles up x y :
    (forall p, (p <= k)%nat -> ~~ double a2 a1 k p -> x.[p] = (fill o2 bms (if up then Z.lnot bvs else bvs)).[p]) ->
    (forall q, (q <= k)%nat -> ~~ double a2 a1 k (k - q) -> y.[q] = (fill o1 ams (if up then Z.lnot avs else avs)).[q]) ->
    allowed a2 x /\ allowed a1 y /\ singles_follow a2 a1 k up x y.
  { move=> Hx Hy.
    have Hndx p : ~~ free (kb_testbit a2 p) || ~~ free (kb_testbit a1 (k - p)) ->
                  ~~ double a2 a1 k p by rewrite /double negb_and.
    have Hndy q : (q <= k)%nat ->
                  ~~ free (kb_testbit a1 q) || ~~ free (kb_testbit a2 (k - q)) ->
                  ~~ double a2 a1 k (k - q).
    { move=> Hq. rewrite /double Hkk // negb_and. by rewrite orbC. }
    split; [| split; [| split]].
    - move=> p Hp Hf. rewrite (Hx p Hp (Hndx p ltac:(by rewrite Hf))) Ham0 //.
      by rewrite (negbTE Hf) /= orbF.
    - move=> q Hq Hf. rewrite (Hy q Hq (Hndy q Hq ltac:(by rewrite Hf))) Hbm0 //.
      by rewrite (negbTE Hf) /= orbF.
    - move=> p Hp Hf Hpf.
      have Hp' : (k - p <= k)%nat by lia.
      rewrite (Hx p Hp (Hndx p ltac:(by rewrite Hpf orbT))).
      rewrite (Hy (k - p)%nat Hp' (Hndy (k - p)%nat Hp' ltac:(by rewrite Hkk // Hf Hpf))).
      rewrite Ham0 // Hbm0 // Hkk // Hf (free_must1 a2) // (negbTE Hpf) /=.
      by clear Hx Hy; case: up; case: (a1.(must1).[k - p]).
    - move=> q Hq Hf Hqf.
      have Hq' : (k - q <= k)%nat by lia.
      rewrite (Hy q Hq (Hndy q Hq ltac:(by rewrite Hqf orbT))).
      rewrite (Hx (k - q)%nat Hq' (Hndx (k - q)%nat ltac:(by rewrite Hqf))).
      rewrite Hbm0 // Ham0 // Hkk // Hf (free_must1 a1) // (negbTE Hqf) /=.
      by clear Hx Hy; case: up; case: (a2.(must1).[k - q]). }
  have Hda_nonneg : 0 <= da.
  { apply/Z.land_nonneg. left. rewrite /o2 /mul_operand_of /kb_unknown_w /=.
    apply/Z.land_nonneg. right. rewrite ?ones_as_nat /ones_nat /pow2_nat; cbn [InBits.to_nat].
    have := pow2_pos w. lia. }
  case: (Z.eqb_spec da 0) => Hda0.
  - (* no double-unknown pair *)
    have Hnod p : (p <= k)%nat -> ~~ double a2 a1 k p.
    { move=> Hp. have := Hda p. rewrite Hda0 testbit_0. have [_ ->] := Hlt p Hp. by move=> /= <-. }
    have [Hal2 [Hal1 Hsmin]] := Hsingles false amin0 bmin0 (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl).
    have [Hal2' [Hal1' Hsmax]] := Hsingles true amax0 bmax0 (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl).
    refine (conj _ (conj Hal2 (conj Hal1 (conj Hal2' (conj Hal1' (conj Hsmin (conj _ (conj Hsmax _)))))))).
    + move=> i i' Hi _ Hd. by rewrite (negbTE (Hnod i Hi)) in Hd.
    + move=> i Hi Hd. by rewrite (negbTE (Hnod i Hi)) in Hd.
    + move=> i Hi Hd. by rewrite (negbTE (Hnod i Hi)) in Hd.
  - have Hpos : 0 < da by lia.
    have := pow2_test da Hpos.
    case: (Z.eqb_spec (Z.land da (Z.pred da)) 0) => _ Hcase.
    + (* exactly one double-unknown pair, at [i] *)
      set i := Z.to_nat (Z.log2 da).
      have Eda : da = 2 ^ Z.of_nat i by rewrite /i Z2Nat.id //; exact: Z.log2_nonneg.
      have Hdi p : da.[p] = Nat.eqb p i by rewrite Eda testbit_pow2.
      have Hik : (i <= k)%nat /\ double a2 a1 k i.
      { have := Hda i. rewrite Hdi Nat.eqb_refl. by case: (Nat.leb_spec i k) => //= Hi <-. }
      case: Hik => Hik Hdbl.
      have Huniq p : (p <= k)%nat -> double a2 a1 k p -> p = i.
      { move=> Hp Hd. have := Hda p. rewrite Hdi. have [_ ->] := Hlt p Hp. rewrite Hd.
        by move/Nat.eqb_eq. }
      have Edb : db = 2 ^ Z.of_nat (k - i).
      { apply: Z_testbit_ext => q. rewrite Hdb testbit_pow2.
        case: (Nat.leb_spec q k) => Hq /=.
        - case: (Nat.eqb_spec q (k - i)) => Hqi.
          + by rewrite Hqi Hkk.
          + apply/negbTE/negP => Hd. have := Huniq (k - q)%nat ltac:(lia) Hd. lia.
        - case: (Nat.eqb_spec q (k - i)) => //; lia. }
      move: Hdbl => /andP [Hf2 Hf1].
      have Hami : amin0.[i] = false /\ amax0.[i] = false.
      { by rewrite (Ham0 false) // (Ham0 true) // (free_must1 a2 i Hnb2 Hf2) Hf1 /= !andbF. }
      have Hki : (k - i <= k)%nat by lia.
      have Hbmi : bmin0.[k - i] = false /\ bmax0.[k - i] = false.
      { by rewrite (Hbm0 false) // (Hbm0 true) // Hkk // (free_must1 a1 _ Hnb1 Hf1) Hf2 /= !andbF. }
      (* the set bit of [da] and [db] *)
      have Hor (x : Z) (b : bool) (n p : nat) :
        (if b then Z.lor x (2 ^ Z.of_nat n) else x).[p] = x.[p] || b && Nat.eqb p n.
      { case: b; rewrite ?testbit_lor ?testbit_pow2 //=. by rewrite orbF. }
      have Hor' (x : Z) (b : bool) (n p : nat) :
        (if b then x else Z.lor x (2 ^ Z.of_nat n)).[p] = x.[p] || ~~ b && Nat.eqb p n.
      { case: b; rewrite ?testbit_lor ?testbit_pow2 //=. by rewrite orbF. }
      rewrite Eda Edb.
      set lmin := (_ <=? pow2_nat k). set lmax := (_ <=? _).
      have Hnd p : (p <= k)%nat -> ~~ double a2 a1 k p -> p <> i.
      { move=> Hp Hd Hpi. by rewrite Hpi /double Hf2 Hf1 in Hd. }
      have Hndq q : (q <= k)%nat -> ~~ double a2 a1 k (k - q) -> q <> (k - i)%nat.
      { move=> Hq Hd Hqi. by rewrite Hqi Hkk // /double Hf2 Hf1 in Hd. }
      have [Hal2 [Hal1 Hsmin]] := Hsingles false
        (if lmin then Z.lor amin0 (2 ^ Z.of_nat i) else amin0)
        (if lmin then Z.lor bmin0 (2 ^ Z.of_nat (k - i)) else bmin0)
        (fun p Hp Hd => ltac:(rewrite Hor; have := Hnd p Hp Hd; case: (Nat.eqb_spec p i) => //; rewrite andbF orbF //))
        (fun q Hq Hd => ltac:(rewrite Hor; have := Hndq q Hq Hd; case: (Nat.eqb_spec q (k - i)) => //; rewrite andbF orbF //)).
      have [Hal2' [Hal1' Hsmax]] := Hsingles true
        (if lmax then Z.lor amax0 (2 ^ Z.of_nat i) else amax0)
        (if lmax then bmax0 else Z.lor bmax0 (2 ^ Z.of_nat (k - i)))
        (fun p Hp Hd => ltac:(rewrite Hor; have := Hnd p Hp Hd; case: (Nat.eqb_spec p i) => //; rewrite andbF orbF //))
        (fun q Hq Hd => ltac:(rewrite Hor'; have := Hndq q Hq Hd; case: (Nat.eqb_spec q (k - i)) => //; rewrite andbF orbF //)).
      refine (conj _ (conj Hal2 (conj Hal1 (conj Hal2' (conj Hal1' (conj Hsmin (conj _ (conj Hsmax _)))))))).
      * move=> p p' Hp Hp' Hd Hd'. by rewrite (Huniq p Hp Hd) (Huniq p' Hp' Hd').
      * move=> p Hp Hd. rewrite (Huniq p Hp Hd) /double_choice !Hor Nat.eqb_refl.
        rewrite Nat.eqb_refl (proj1 Hami) (proj1 Hbmi) /=. split => //.
        rewrite andbT /lmin /pair_alpha /pair_beta.
        rewrite (mul_pow2_mod bmin0 i k Hik) (mul_pow2_mod amin0 (k - i) k Hki).
        rewrite Hkk // (low_bits_ext _ bmin0 (k - i)).
        { move=> q Hq. rewrite Hor. by case: (Nat.eqb_spec q (k - i)) => [ | _]; [lia | rewrite andbF orbF]. }
        rewrite (low_bits_ext _ amin0 i).
        { move=> q Hq. rewrite Hor. by case: (Nat.eqb_spec q i) => [ | _]; [lia | rewrite andbF orbF]. }
        by rewrite /pow2_nat.
      * move=> p Hp Hd. rewrite (Huniq p Hp Hd) /double_choice Hor Hor' !Nat.eqb_refl.
        rewrite (proj2 Hami) (proj2 Hbmi) /=. split; first by rewrite !andbT.
        rewrite /lmax /pair_alpha /pair_beta.
        rewrite (mul_pow2_mod bmax0 i k Hik) (mul_pow2_mod amax0 (k - i) k Hki).
        rewrite Hkk // (low_bits_ext _ bmax0 (k - i)).
        { move=> q Hq. rewrite Hor'. by case: (Nat.eqb_spec q (k - i)) => [ | _]; [lia | rewrite andbF orbF]. }
        rewrite (low_bits_ext _ amax0 i).
        { move=> q Hq. rewrite Hor. by case: (Nat.eqb_spec q i) => [ | _]; [lia | rewrite andbF orbF]. }
        by rewrite andbT.
    + (* two double-unknown pairs *)
      move: Hcase => [p [q [[Hp0 Hpq] [Hp Hq]]]].
      have Hb n : 0 <= n -> Z.testbit da n -> (Z.to_nat n <= k)%nat /\ double a2 a1 k (Z.to_nat n).
      { move=> Hn Hbit. have := Hda (Z.to_nat n). rewrite /testbit_nat Z2Nat.id // Hbit.
        by case: (Nat.leb_spec (Z.to_nat n) k) => //= Hnk <-. }
      have [Hpk Hdp] := Hb p Hp0 Hp. have [Hqk Hdq] := Hb q ltac:(lia) Hq.
      exists (Z.to_nat p), (Z.to_nat q). repeat split => //. lia.
Qed.

End Config.

(** The extremes only read the bits up to [k]. *)
Lemma singles_follow_ext (a2 a1 : must0_must1) (k : nat) (up : bool) (x y x' y' : Z) :
  (forall i, (i <= k)%nat -> x.[i] = x'.[i]) ->
  (forall i, (i <= k)%nat -> y.[i] = y'.[i]) ->
  singles_follow a2 a1 k up x y -> singles_follow a2 a1 k up x' y'.
Proof.
  move=> Hx Hy [H1 H2]. split => i Hi Hf Hp.
  - rewrite -(Hx i Hi) -(Hy (k - i)%nat ltac:(lia)). exact: H1.
  - rewrite -(Hy i Hi) -(Hx (k - i)%nat ltac:(lia)). exact: H2.
Qed.

Lemma double_choice_ext (k : nat) (up : bool) (x y x' y' : Z) (i : nat) :
  (i <= k)%nat ->
  (forall p, (p <= k)%nat -> x.[p] = x'.[p]) ->
  (forall p, (p <= k)%nat -> y.[p] = y'.[p]) ->
  double_choice k up x y i -> double_choice k up x' y' i.
Proof.
  move=> Hi Hx Hy.
  have Ea : pair_alpha k y i = pair_alpha k y' i.
  { rewrite /pair_alpha (low_bits_ext y y') // => p Hp. apply: Hy. lia. }
  have Eb : pair_beta k x i = pair_beta k x' i.
  { rewrite /pair_beta (low_bits_ext x x') // => p Hp. apply: Hx. lia. }
  by rewrite /double_choice -Ea -Eb -(Hx i Hi) -(Hy (k - i)%nat ltac:(lia)).
Qed.

Lemma testbit_nat_block (k : nat) (h : Z) :
  (h / 2 ^ Z.of_nat k).[0] = h.[k].
Proof. by rewrite (ZBitSeq.odd_div k h) /testbit_nat Z.bit0_odd. Qed.

(** * The reversed extremes *)

(** Moved up by [w] and shifted by [S k], a mask reads the diagonal of column
    [k] from the top: the reversal of [testbit_diagonal]. *)
Lemma testbit_hi (w k : nat) (u : Z) (p : nat) :
  (k < w)%nat -> (p < w)%nat ->
  (shiftr_nat (u * pow2_nat w) (S k)).[p] = (w - 1 - p <=? k)%nat && u.[k - (w - 1 - p)%nat].
Proof.
  move=> Hk Hp. rewrite ZBitSeq.shiftr /(_.[_]) /pow2_nat Z.mul_pow2_bits; first lia.
  case: (Nat.leb_spec (w - 1 - p)%nat k) => H /=.
  - congr Z.testbit. lia.
  - apply: Z.testbit_neg_r. lia.
Qed.

Lemma reverse_bits_mirror (w : nat) (x r : Z) :
  (forall p, r.[p] = (p <? w)%nat && x.[w - 1 - p]) -> reverse_bits w x = r.
Proof. move=> H. apply: Z_testbit_ext => p. by rewrite testbit_reverse_bits H. Qed.

#[local] Lemma shiftr_nat_div2 (x : Z) (k : nat) :
  shiftr_nat (Z.div2 x) k = shiftr_nat x (S k).
Proof.
  rewrite /shiftr_nat Z.div2_spec Z.shiftr_shiftr; first lia.
  congr Z.shiftr. lia.
Qed.

(** [kb_mul_config] builds the reversals of its left operands bitwise. *)
Lemma config_rev (a2 a1 : must0_must1) (w k : nat) (e : mul_extremes) :
  (k < w)%nat ->
  kb_mul_config (mul_operand_of w a2) (mul_operand_of w a1) k (w - 1 - k)%nat = Some e ->
  reverse_bits w e.(min2) = e.(min2_rev) /\ reverse_bits w e.(max2) = e.(max2_rev).
Proof.
  move=> Hk.
  rewrite /kb_mul_config ?shiftr_of_nat ?ones_of_nat ?pow2_of_nat.
  set o2 := mul_operand_of w a2. set o1 := mul_operand_of w a1.
  have Hd u p : (p < w)%nat ->
    (shiftr_nat (Z.div2 (u * ZInBits.pow2 w)) k).[p]
    = (shiftr_nat (reverse_bits w u) (w - 1 - k)%nat).[w - 1 - p].
  { move=> Hp. by rewrite pow2_of_nat shiftr_nat_div2 testbit_hi // testbit_diagonal. }
  have Hbms p : (p < w)%nat ->
    (shiftr_nat o1.(unknown_hi) k).[p] = (shiftr_nat o1.(unknown_rev) (w - 1 - k)%nat).[w - 1 - p]
    by exact: Hd.
  have Hbvs p : (p < w)%nat ->
    (shiftr_nat o1.(known1_hi) k).[p] = (shiftr_nat o1.(known1_rev) (w - 1 - k)%nat).[w - 1 - p]
    by exact: Hd.
  have Hfill pm t pm' t' :
    (forall p, (p < w)%nat -> pm'.[p] = pm.[w - 1 - p]) ->
    (forall p, (p < w)%nat -> t'.[p] = t.[w - 1 - p]) ->
    reverse_bits w (fill o2 pm t) = fill_rev o2 pm' t'.
  { move=> Hpm Ht. apply: reverse_bits_mirror => p.
    rewrite fill_bit /fill_rev testbit_lor [in LHS]testbit_land [in LHS]testbit_land testbit_lnot /o2.
    cbn [mul_operand_of known1 unknown known1_rev unknown_rev]. rewrite !testbit_reverse_bits.
    case: (Nat.ltb_spec p w) => Hp //=. by rewrite Hpm // Ht. }
  have Hland m m' :
    (forall p, (p < w)%nat -> m'.[p] = m.[w - 1 - p]) ->
    reverse_bits w (Z.land o2.(unknown) m) = Z.land o2.(unknown_rev) m'.
  { move=> Hm. apply: reverse_bits_mirror => p.
    rewrite [in LHS]testbit_land [in RHS]testbit_land /o2.
    cbn [mul_operand_of unknown unknown_rev]. rewrite testbit_reverse_bits.
    case: (Nat.ltb_spec p w) => Hp //=. by rewrite Hm. }
  have Hlor x y rx ry :
    reverse_bits w x = rx -> reverse_bits w y = ry -> reverse_bits w (Z.lor x y) = Z.lor rx ry.
  { move=> <- <-. apply: reverse_bits_mirror => p.
    rewrite !testbit_lor !testbit_reverse_bits. by case: (p <? w)%nat. }
  have Hnot p : (p < w)%nat ->
    (Z.lnot (shiftr_nat o1.(known1_hi) k)).[p]
    = (Z.lnot (shiftr_nat o1.(known1_rev) (w - 1 - k)%nat)).[w - 1 - p].
  { move=> Hp. by rewrite !testbit_lnot Hbvs. }
  case: ifP => _.
  - move=> [<-] /=. split; exact: Hfill.
  - case: ifP => _ //. move=> [<-] /=.
    split; case: ifP => _.
    + apply: Hlor; [exact: Hfill | exact: Hland].
    + exact: Hfill.
    + apply: Hlor; [exact: Hfill | exact: Hland].
    + exact: Hfill.
Qed.

(** * One output bit of the kernel *)

Theorem kb_mul_bit_exact (a2 a1 : must0_must1) (w k : nat) :
  kb_non_bottom a2 -> kb_non_bottom a1 -> (k < w)%nat ->
  ExactlyRepresents (A := qv)
    (kb_mul_bit (mul_width_of w) (mul_operand_of w a2) (mul_operand_of w a1) k (w - 1 - k)%nat)
    (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  move=> Hnb2 Hnb1 Hk.
  have := config_cases a2 a1 w k Hnb2 Hnb1 Hk.
  rewrite /kb_mul_bit. case E: (kb_mul_config _ _ _ _) => [e | ].
  - have [R2 R2'] := config_rev a2 a1 w k e Hk E. rewrite -R2 -R2'.
    move=> [Huniq [Hal2 [Hal1 [Hal2' [Hal1' [Hsmin [Hdmin [Hsmax Hdmax]]]]]]]].
    have Hreal kb z : kb_non_bottom kb -> allowed k kb z ->
      realize kb z (S k) ∈ γ[knownbits] kb /\
      (forall i, (i <= k)%nat -> z.[i] = (realize kb z (S k)).[i]).
    { move=> Hnb Hal. split.
      - apply: realize_gamma => // i Hi. apply: Hal. lia.
      - move=> i Hi. rewrite realize_low //. lia. }
    have [Hx0 Ex0] := Hreal a2 _ Hnb2 Hal2. have [Hy0 Ey0] := Hreal a1 _ Hnb1 Hal1.
    have [Hx1 Ex1] := Hreal a2 _ Hnb2 Hal2'. have [Hy1 Ey1] := Hreal a1 _ Hnb1 Hal1'.
    set x0 := realize a2 e.(min2) (S k) in Hx0 Ex0. set y0 := realize a1 e.(min1) (S k) in Hy0 Ey0.
    set x1 := realize a2 e.(max2) (S k) in Hx1 Ex1. set y1 := realize a1 e.(max1) (S k) in Hy1 Ey1.
    have Hlo := hstar_extreme a2 a1 k false x0 y0 Hx0 Hy0 Huniq
      (singles_follow_ext a2 a1 k false _ _ _ _ Ex0 Ey0 Hsmin)
      (fun i Hi Hd => double_choice_ext k false _ _ _ _ i Hi Ex0 Ey0 (Hdmin i Hi Hd)).
    have Hhi := hstar_extreme a2 a1 k true x1 y1 Hx1 Hy1 Huniq
      (singles_follow_ext a2 a1 k true _ _ _ _ Ex1 Ey1 Hsmax)
      (fun i Hi Hd => double_choice_ext k true _ _ _ _ i Hi Ex1 Ey1 (Hdmax i Hi Hd)).
    have -> : (if fast_block (mul_width_of w) e.(min2) (reverse_bits w e.(min2)) e.(min1) k (w - 1 - k)%nat
                  =? fast_block (mul_width_of w) e.(max2) (reverse_bits w e.(max2)) e.(max1) k (w - 1 - k)%nat
               then Quadrivalent.singleton
                      ((fast_block (mul_width_of w) e.(min2) (reverse_bits w e.(min2)) e.(min1) k (w - 1 - k)%nat).[0])
               else QTop)
              = block_qv k (hstar k x0 y0) (hstar k x1 y1).
    { rewrite !fast_block_hstar // testbit_nat_block /block_qv.
      by rewrite (hstar_ext k e.(min2) x0 e.(min1) y0) // (hstar_ext k e.(max2) x1 e.(max1) y1). }
    apply: column_exact_extremes => // x y Hx Hy.
    have := Hlo x y Hx Hy. have := Hhi x y Hx Hy. rewrite /towards. lia.
  - move=> [i [i' [Hii' [Hi' [Hd Hd']]]]].
    have [x0 [y0 [x1 [y1 [Hx0 [Hy0 [Hx1 [Hy1 Hsp]]]]]]]] :=
      hstar_two_doubles a2 a1 k i i' a2.(must1) a1.(must1) Hii' Hi' Hd Hd'
        (kb_must1_member a2 Hnb2) (kb_must1_member a1 Hnb1).
    exact: column_exact_spread Hx0 Hy0 Hx1 Hy1 Hsp.
Qed.
