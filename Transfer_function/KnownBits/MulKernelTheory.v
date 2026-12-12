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
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import ZTheory KnownBits KnownBitsTheory.
Require Import Transfer_function.KnownBits.MulOps Transfer_function.KnownBits.MulColumnTheory.

(** Proofs read bits as 0/1; statements spell out [Z.b2z]. *)
#[local] Coercion Z.b2z : bool >-> Z.

Import MulOps.Private.

Open Scope Z_scope.

(** * Bit toolkit *)

Lemma testbit_reverse_bits (w : InBits.t) (x : Z) (p : InBits.t) :
  (reverse_bits w x).[p] = InBits.ltb p w && x.[tsub w (InBits.succ p)].
Proof.
  rewrite /reverse_bits.
  elim/InBits.ind: w p => [| n IH] p.
  - by rewrite InBits.for_up_zero testbit_0; InBits.decide_lia.
  - rewrite InBits.for_up_succ. set R := InBits.for_up n _ 0.
    have -> : (if x.[n] then Z.succ (Z.double R) else Z.double R)
              = 2 * R + (if x.[n] then 1 else 0)
      by case: (x.[n]); rewrite Z.double_spec; lia.
    elim/InBits.ind: p => [| q _].
    + rewrite bitw_double_0; InBits.decide_lia => /=. by congr ZInBits.testbit; lia.
    + rewrite bitw_double_S IH InBits.ltb_succ. by congr (_ && _.[_]); lia.
Qed.

(** The reversal shifted by [s] reads bit [k - i] at [i]. *)
Lemma testbit_diagonal (w k s : InBits.t) (m : Z) (i : InBits.t) :
  InBits.succ (InBits.add k s) = w ->
  (ZInBits.shiftr (reverse_bits w m) s).[i]
  = InBits.leb i k && m.[tsub k i].
Proof.
  move=> Hks. rewrite ZBitSeq.shiftr testbit_reverse_bits.
  case: (InBits.leP i k) => Hi; InBits.decide_lia => //=.
  by congr ZInBits.testbit; lia.
Qed.

Lemma popcount_zsum (n : InBits.t) {x : Z} :
  0 <= x -> x < ZInBits.pow2 n -> ZInBits.popcount_Z x = isum n (fun i => Z.b2z x.[i]).
Proof.
  elim/InBits.ind: n x => [| n IH] x H Hlt.
  - have -> : x = 0 by move: Hlt; rewrite pow2_0; lia.
    by rewrite ISum.zero_terms.
  - have Hx2 : 0 <= Z.div2 x < ZInBits.pow2 n.
    { move: Hlt. rewrite Z.div2_div pow2S => Hlt. split; first by apply: Z.div_pos; lia.
      apply: Z.div_lt_upper_bound; lia. }
    rewrite ISum.shift (ISum.ext n _ (fun i => (Z.div2 x).[i])).
    { move=> i _. by rewrite testbit_succ_div2 Z.div2_div. }
    rewrite -(IH _ Hx2.1 Hx2.2).
    clear IH Hlt Hx2. case: x H => [| p | p] H //=.
    rewrite ZInBits.testbitE InBits.to_Z_zero.
    case: p {H} => [q | q |];
      cbn [ZInBits.popcount_Z ZInBits.pos_popcount Z.div2 Pos.div2 Z.testbit Z.odd Z.b2z];
      lia.
Qed.

(** * Columns *)

Lemma col_bounds (j : InBits.t) (x y : Z) : 0 <= col j x y <= InBits.to_Z j + 1.
Proof.
  rewrite /col -InBits.to_Z_succ. elim/InBits.ind: (InBits.succ j) => [| n IH]; first by rewrite ISum.zero_terms.
  rewrite ISum.succ InBits.to_Z_succ.
  have := b2z_bounds x.[n]. have := b2z_bounds y.[tsub j n]. nia.
Qed.

Lemma packed_col_col (w j s : InBits.t) (x y : Z) :
  InBits.succ (InBits.add j s) = w ->
  InBits.to_Z (packed_col (mul_width_of w) (reverse_bits w x) y s) = col j x y.
Proof.
  move=> Hks. rewrite /packed_col ZInBits.popcountE. cbn [span mul_width_of].
  rewrite ZInBits.extract_positiveE.
  (* the reversal has [w] bits: the extracted [max 1 w] are the masked [w] *)
  have -> : Z.land (Z.land (ZInBits.shiftr (reverse_bits w x) s) (ZInBits.ones (InBits.max InBits.one w))) y
            = Z.land (Z.land (ZInBits.shiftr (reverse_bits w x) s) y) (ZInBits.ones w).
  { apply: Z_testbit_ext => i. rewrite !testbit_land !testbit_ones (testbit_diagonal w j s) //.
    case: (InBits.leP i j) => Hi //=.
    have -> : InBits.ltb i (InBits.max InBits.one w) = true by apply/InBits.ltP; lia.
    have -> : InBits.ltb i w = true by apply/InBits.ltP; lia.
    by rewrite !andbT. }
  rewrite -/(low_bits w _).
  rewrite (popcount_zsum w (ZBitSeq.low_bits_bounds w).1 (ZBitSeq.low_bits_bounds w).2).
  have Hw : w = InBits.add (InBits.succ j) s by lia.
  rewrite {1}Hw ISum.split.
  rewrite (ISum.zero s).
  { move=> i Hi. rewrite ZBitSeq.low_bits_spec !testbit_land (testbit_diagonal w j s) //.
    have -> : InBits.leb (InBits.add (InBits.succ j) i) j = false
      by case: (InBits.leP (InBits.add (InBits.succ j) i) j) => H; [lia | done].
    by rewrite andFb ?andbF. }
  rewrite Z.add_0_r /col ISum.rev.
  apply: ISum.ext => i Hi.
  rewrite ZBitSeq.low_bits_spec !testbit_land (testbit_diagonal w j s) //.
  have -> : InBits.ltb (tsub j i) w = true by apply/InBits.ltP; lia.
  have -> : InBits.leb (tsub j i) j = true by apply/InBits.leP; lia.
  have -> : tsub j (tsub j i) = i by lia.
  by case: (x.[i]); case: (y.[tsub j i]).
Qed.

(** * The popcount block *)

Lemma recent_columns_col (w k s d : InBits.t) (x y : Z) H :
  InBits.succ (InBits.add k s) = w -> InBits.le d k ->
  recent_columns (mul_width_of w) (reverse_bits w x) y s d H
  = isum d (fun u => col (InBits.add (tsub k d) u) x y * ZInBits.pow2 u).
Proof.
  move=> Hks. rewrite /recent_columns (InBits.add_checkedE _ d) InBits.add_checkedE. clear H.
  have -> : InBits.add s InBits.one = InBits.succ s by lia.
  rewrite InBits.for_range_add.
  elim/InBits.ind: d => [| d IH] Hd.
  - by rewrite InBits.for_up_zero ISum.zero_terms.
  - rewrite InBits.for_up_succ (IH ltac:(lia)).
    rewrite (packed_col_col w (tsub k (InBits.succ d)) (InBits.add (InBits.succ s) d)); first lia.
    rewrite ISum.shift pow2_0
      (ISum.ext d (fun u => col (InBits.add (tsub k (InBits.succ d)) (InBits.succ u)) x y
                           * ZInBits.pow2 (InBits.succ u)) (fun u => 2 * (col (InBits.add (tsub k d) u) x y * ZInBits.pow2 u))).
    { move=> u Hu.
      have -> : InBits.add (tsub k (InBits.succ d)) (InBits.succ u) = InBits.add (tsub k d) u by lia.
      by rewrite pow2S; ring. }
    rewrite ISum.scale.
    have -> : InBits.add (tsub k (InBits.succ d)) InBits.zero = tsub k (InBits.succ d) by lia.
    rewrite Z.double_spec. ring.
Qed.

Lemma isum_pow2 (n : InBits.t) : isum n ZInBits.pow2 = ZInBits.pow2 n - 1.
Proof.
  rewrite (ISum.ext _ _ (fun c => Z.b2z (-1).[c] * ZInBits.pow2 c)).
  { move=> c _. rewrite testbit_m1. cbn [Z.b2z]. lia. }
  by rewrite ISum.bits /low_bits Z.land_m1_l ZInBits.ones_pred Z.sub_1_r.
Qed.

Lemma mul_depth_bound (w : InBits.t) : InBits.to_Z w <= ZInBits.pow2 (mul_depth w).
Proof.
  rewrite /mul_depth ZInBits.pow2E ZInBits.log2_positiveE Z.double_spec.
  set v := Z.max 1 _. have Hv : 0 < v by rewrite /v; lia.
  have Ev : 2 * InBits.to_Z w - 1 <= v by rewrite /v; lia.
  have Hl := Z.log2_nonneg v. have [_ H] := Z.log2_spec v Hv.
  rewrite Z.pow_succ_r // in H. lia.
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


Lemma low_ltbE (a b : Z) (off d : InBits.t) :
  low_ltb a b off d
  = Z.ltb (Z.land (ZInBits.shiftr a off) (ZInBits.ones d)) (Z.land b (ZInBits.ones d)).
Proof.
  rewrite /low_ltb. case: (InBits.ltP InBits.zero d) => Hd.
  - rewrite !ZInBits.extract_positiveE.
    have -> : ZInBits.shiftr b InBits.zero = b
      by rewrite ZInBits.shiftrE InBits.to_Z_zero Z.shiftr_0_r.
    done.
  - have -> : d = InBits.zero by lia.
    by rewrite ZInBits.onesE InBits.to_Z_zero !Z.land_0_r.
Qed.

(** The popcount block is the block of [h*_k]. *)
Theorem fast_block_hstar (w k s : InBits.t) (x y : Z)
  (Hks : InBits.succ (InBits.add k s) = w) :
  fast_block (mul_width_of w) x (reverse_bits w x) y k s Hks = hstar k x y / ZInBits.pow2 k.
Proof.
  rewrite /fast_block low_ltbE. cbn [depth mul_width_of].
  have -> : forall H, InBits.sub k (InBits.min k (mul_depth w)) H = tsub k (InBits.min k (mul_depth w))
    by move=> H; have := InBits.subE k (InBits.min k (mul_depth w)) H; lia.
  set d := InBits.min k (mul_depth w).
  have Hdk : InBits.le d k by rewrite /d; lia.
  set m := tsub k d.
  rewrite (recent_columns_col w k s d) //.
  rewrite (packed_col_col w k s) //.
  set recent := isum d _.
  set Lo := isum m (fun c => ZInBits.pow2 c * col c x y).
  have HTm := ZInBits.pow2_pos m. have HTd := ZInBits.pow2_pos d.
  have Ek : ZInBits.pow2 k = ZInBits.pow2 m * ZInBits.pow2 d.
  { rewrite (pow2_split d k Hdk) Z.mul_comm. by []. }
  (* the columns below [k] split at [m] *)
  have EL : isum k (fun c => ZInBits.pow2 c * col c x y) = Lo + ZInBits.pow2 m * recent.
  { have -> : isum k (fun c => ZInBits.pow2 c * col c x y)
              = isum (InBits.add m d) (fun c => ZInBits.pow2 c * col c x y)
      by congr (isum _ _); rewrite /m; lia.
    rewrite ISum.split /Lo /recent -ISum.scale. congr (_ + _).
    apply: ISum.ext => u _. rewrite pow2_add /m. ring. }
  (* the carry out of the omitted columns is below [2^d] *)
  have HLo : 0 <= Lo.
  { rewrite -(ISum.zero m (fun _ => 0)) // /Lo. apply: ISum.le => c _.
    have := col_bounds c x y. have := ZInBits.pow2_pos c. nia. }
  set C := Lo / ZInBits.pow2 m.
  have HC : 0 <= C < ZInBits.pow2 d.
  { split; first by apply: Z.div_pos; lia.
    have HLoub : Lo <= InBits.to_Z m * (ZInBits.pow2 m - 1).
    { rewrite -isum_pow2 -ISum.scale /Lo. apply: ISum.le => c Hc.
      have := col_bounds c x y. have := ZInBits.pow2_pos c. nia. }
    case: (InBits.eq_dec m InBits.zero) => Hm0.
    + rewrite /C Hm0 pow2_0 Z.div_1_r. rewrite Hm0 pow2_0 InBits.to_Z_zero in HLoub. lia.
    + have Hmd : InBits.to_Z m <= ZInBits.pow2 d.
      { have Hd : d = mul_depth w by rewrite /d /m in Hm0 *; lia.
        have := mul_depth_bound w. rewrite -Hd. rewrite /m. lia. }
      have : C * ZInBits.pow2 m <= Lo by rewrite /C Z.mul_comm; apply: Z.mul_div_le.
      nia. }
  (* the product agrees with the columns below [k] modulo [2^k] *)
  have [t Ht] : exists t, x * y = Lo + ZInBits.pow2 m * recent + ZInBits.pow2 k * t.
  { have [q Hq] := hstar_congr k x y.
    rewrite hstar_columns EL pow2S in Hq.
    exists (2 * q - col k x y). lia. }
  have EmL : (Lo + ZInBits.pow2 m * recent) / ZInBits.pow2 m = recent + C.
  { rewrite Z.add_comm Z.mul_comm Z.div_add_l; lia. }
  have Eres : Z.land (ZInBits.shiftr (x * y) m) (ZInBits.ones d) = (recent + C) mod ZInBits.pow2 d.
  { rewrite land_ones ZInBits.shiftr_div.
    have -> : x * y = (Lo + ZInBits.pow2 m * recent) + (t * ZInBits.pow2 d) * ZInBits.pow2 m
      by rewrite Ht Ek; ring.
    rewrite Z.div_add; first lia. by rewrite EmL Z_mod_plus_full. }
  rewrite Eres land_ones ZInBits.shiftr_div.
  rewrite -carry_wrap //.
  rewrite hstar_columns EL.
  have -> : Lo + ZInBits.pow2 m * recent - ZInBits.pow2 k * col k x y
            = (Lo + ZInBits.pow2 m * recent) + (- col k x y) * ZInBits.pow2 k by ring.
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

Lemma free_fields (kb : must0_must1) (i : InBits.t) :
  kb_non_bottom kb ->
  free (kb_testbit kb i) = kb.(must0).[i] && ~~ kb.(must1).[i].
Proof.
  move=> Hnb. have := non_bottom_no_bad_pair kb i Hnb.
  rewrite /kb_testbit /qv_of_bits.
  by case: (kb.(must0).[i]); case: (kb.(must1).[i]).
Qed.

(** A free bit has [must1] clear. *)
Lemma free_must1 (kb : must0_must1) (i : InBits.t) :
  kb_non_bottom kb -> free (kb_testbit kb i) -> kb.(must1).[i] = false.
Proof. move=> Hnb. rewrite free_fields //. by case: (kb.(must1).[i]); rewrite ?andbF. Qed.

(** A known bit is [must1]'s, in every member. *)
Lemma known_must1 (kb : must0_must1) (i : InBits.t) (x : Z) :
  kb_non_bottom kb -> ~~ free (kb_testbit kb i) -> x ∈ γ[knownbits] kb ->
  x.[i] = kb.(must1).[i].
Proof.
  move=> Hnb Hk Hx. apply: (known_shared kb i) => //; first by apply/negbTE.
  exact: kb_must1_member.
Qed.

Section Operands.
Variables (w k s : InBits.t).

Lemma unknown_bit (kb : must0_must1) (i : InBits.t) :
  kb_non_bottom kb ->
  (mul_operand_of w kb).(unknown).[i] = InBits.ltb i w && free (kb_testbit kb i).
Proof.
  move=> Hnb. rewrite /mul_operand_of /kb_unknown_w /= -/(low_bits w _) ZBitSeq.low_bits_spec.
  congr andb. apply/idP/freeP => /(kb_unknown kb i Hnb) //.
Qed.

Lemma known1_bit (kb : must0_must1) (i : InBits.t) :
  (mul_operand_of w kb).(known1).[i] = InBits.ltb i w && kb.(must1).[i].
Proof. by rewrite /mul_operand_of /kb_value_w /= -/(low_bits w _) ZBitSeq.low_bits_spec. Qed.

Lemma unknown_diag (kb : must0_must1) (i : InBits.t) :
  InBits.succ (InBits.add k s) = w -> kb_non_bottom kb ->
  (ZInBits.shiftr (mul_operand_of w kb).(unknown_rev) s).[i]
  = InBits.leb i k && free (kb_testbit kb (tsub k i)).
Proof.
  move=> Hks Hnb. rewrite /mul_operand_of /= (testbit_diagonal w k s) //.
  have -> : kb_unknown_w w kb = (mul_operand_of w kb).(unknown) by [].
  rewrite unknown_bit //.
  case: (InBits.leP i k) => //= Hi.
  by have -> : InBits.ltb (tsub k i) w = true by apply/InBits.ltP; lia.
Qed.

Lemma known1_diag (kb : must0_must1) (i : InBits.t) :
  InBits.succ (InBits.add k s) = w ->
  (ZInBits.shiftr (mul_operand_of w kb).(known1_rev) s).[i]
  = InBits.leb i k && kb.(must1).[tsub k i].
Proof.
  move=> Hks. rewrite /mul_operand_of /= (testbit_diagonal w k s) //.
  have -> : kb_value_w w kb = (mul_operand_of w kb).(known1) by [].
  rewrite known1_bit.
  case: (InBits.leP i k) => //= Hi.
  by have -> : InBits.ltb (tsub k i) w = true by apply/InBits.ltP; lia.
Qed.

Lemma fill_bit (o : mul_operand) (pm t : Z) (i : InBits.t) :
  (fill o pm t).[i]
  = o.(known1).[i] || o.(unknown).[i] && ~~ pm.[i] && t.[i].
Proof. by rewrite /fill testbit_lor !testbit_land testbit_lnot. Qed.

End Operands.

(** Members built from chosen low bits: bits below [n] from [z], the
    others from [must1]. *)
Definition realize (kb : must0_must1) (z : Z) (n : InBits.t) : Z := splice xpredT kb.(must1) z n.

Lemma realize_gamma (kb : must0_must1) (z : Z) (n : InBits.t) :
  kb_non_bottom kb ->
  (forall i, InBits.lt i n -> ~~ free (kb_testbit kb i) -> z.[i] = kb.(must1).[i]) ->
  realize kb z n ∈ γ[knownbits] kb.
Proof.
  move=> Hnb Hz. apply/kb_gammaE => i. rewrite /realize testbit_splice.
  have /kb_gammaE Hm := kb_must1_member kb Hnb.
  case: (InBits.ltP i n) => Hi; last exact: Hm.
  case Hf: (free (kb_testbit kb i)); first by move/freeP: Hf => ->; unfold_set.
  by rewrite Hz ?Hf //; apply: Hm.
Qed.

Lemma realize_low (kb : must0_must1) (z : Z) (n i : InBits.t) :
  InBits.lt i n -> (realize kb z n).[i] = z.[i].
Proof. move=> Hi. rewrite /realize testbit_splice. by have -> : InBits.ltb i n = true by apply/InBits.ltP. Qed.

Lemma mul_pow2_mod (z : Z) (n k : InBits.t) :
  InBits.le n k -> Z.land (z * ZInBits.pow2 n) (ZInBits.ones k) = ZInBits.pow2 n * (low_bits (tsub k n) z).
Proof.
  move=> Hn. rewrite land_ones low_bits_mod_pow2 (pow2_split n k Hn) [ZInBits.pow2 n * _]Z.mul_comm.
  rewrite Z.mul_mod_distr_r; try (apply: Z.pow_nonzero; lia). ring.
Qed.

Lemma testbit_pow2 (n p : InBits.t) : (ZInBits.pow2 n).[p] = InBits.eqb p n.
Proof.
  rewrite ZInBits.testbitE ZInBits.pow2E Z.pow2_bits_eqb; first exact: InBits.to_Z_nonneg.
  by case: (Z.eqb_spec (InBits.to_Z n) (InBits.to_Z p)); case: (InBits.eqP p n) => //; lia.
Qed.

(** * The extremes the kernel picks *)

Section Config.
Variables (a2 a1 : must0_must1) (w k s : InBits.t).
Hypotheses (Hnb2 : kb_non_bottom a2) (Hnb1 : kb_non_bottom a1)
           (Hks : InBits.succ (InBits.add k s) = w).

(** [z] agrees with [kb] on its known bits up to [k]. *)
Definition allowed (kb : must0_must1) (z : Z) : Prop :=
  forall i, InBits.le i k -> ~~ free (kb_testbit kb i) -> z.[i] = kb.(must1).[i].

Definition extremes (e : mul_extremes) : Prop :=
  (forall i i', InBits.le i k -> InBits.le i' k ->
     double a2 a1 k i -> double a2 a1 k i' -> i = i') /\
  allowed a2 e.(min2) /\ allowed a1 e.(min1) /\ allowed a2 e.(max2) /\ allowed a1 e.(max1) /\
  singles_follow a2 a1 k false e.(min2) e.(min1) /\
  (forall i, InBits.le i k -> double a2 a1 k i -> double_choice k false e.(min2) e.(min1) i) /\
  singles_follow a2 a1 k true e.(max2) e.(max1) /\
  (forall i, InBits.le i k -> double a2 a1 k i -> double_choice k true e.(max2) e.(max1) i).

Theorem config_cases :
  match kb_mul_config (mul_operand_of w a2) (mul_operand_of w a1) k s with
  | None => exists i i', InBits.lt i i' /\ InBits.le i' k /\ double a2 a1 k i /\ double a2 a1 k i'
  | Some e => extremes e
  end.
Proof using Hnb2 Hnb1 Hks.
  rewrite /kb_mul_config.
  set o2 := mul_operand_of w a2. set o1 := mul_operand_of w a1.
  set ams := ZInBits.shiftr o2.(unknown_rev) s. set avs := ZInBits.shiftr o2.(known1_rev) s.
  set bms := ZInBits.shiftr o1.(unknown_rev) s. set bvs := ZInBits.shiftr o1.(known1_rev) s.
  have Hams p : ams.[p] = InBits.leb p k && free (kb_testbit a2 (tsub k p)) by exact: unknown_diag.
  have Hbms p : bms.[p] = InBits.leb p k && free (kb_testbit a1 (tsub k p)) by exact: unknown_diag.
  have Havs p : avs.[p] = InBits.leb p k && a2.(must1).[tsub k p] by exact: known1_diag.
  have Hbvs p : bvs.[p] = InBits.leb p k && a1.(must1).[tsub k p] by exact: known1_diag.
  have Hlt p : InBits.le p k -> InBits.ltb p w = true /\ InBits.leb p k = true
    by move=> Hp; split; [apply/InBits.ltP | apply/InBits.leP]; lia.
  have Hkk p : InBits.le p k -> tsub k (tsub k p) = p by lia.
  (* the fills, up to [k] *)
  have Hfill (o : mul_operand) (kb kb' : must0_must1) (pm t : Z) (up : bool) p :
    o = mul_operand_of w kb -> kb_non_bottom kb -> InBits.le p k ->
    pm.[p] = free (kb_testbit kb' (tsub k p)) ->
    t.[p] = xorb up kb'.(must1).[tsub k p] ->
    (fill o pm t).[p]
    = kb.(must1).[p] || free (kb_testbit kb p) && ~~ free (kb_testbit kb' (tsub k p))
                             && xorb up kb'.(must1).[tsub k p].
  { move=> -> Hnb Hp Hpm Ht. have [Hw _] := Hlt p Hp.
    by rewrite fill_bit known1_bit unknown_bit // Hpm Ht Hw. }
  have Ham0 up p : InBits.le p k ->
    (fill o2 bms (if up then Z.lnot bvs else bvs)).[p]
    = a2.(must1).[p] || free (kb_testbit a2 p) && ~~ free (kb_testbit a1 (tsub k p))
                             && xorb up a1.(must1).[tsub k p].
  { move=> Hp. have [_ Hk'] := Hlt p Hp. apply: Hfill => //.
    - by rewrite Hbms Hk'.
    - case: up; rewrite ?testbit_lnot Hbvs Hk' //. }
  have Hbm0 up p : InBits.le p k ->
    (fill o1 ams (if up then Z.lnot avs else avs)).[p]
    = a1.(must1).[p] || free (kb_testbit a1 p) && ~~ free (kb_testbit a2 (tsub k p))
                             && xorb up a2.(must1).[tsub k p].
  { move=> Hp. have [_ Hk'] := Hlt p Hp. apply: Hfill => //.
    - by rewrite Hams Hk'.
    - case: up; rewrite ?testbit_lnot Havs Hk' //. }
  set amin0 := fill o2 bms bvs. set amax0 := fill o2 bms (Z.lnot bvs).
  set bmin0 := fill o1 ams avs. set bmax0 := fill o1 ams (Z.lnot avs).
  (* the double-unknown pairs *)
  set da := Z.land o2.(unknown) bms. set db := Z.land o1.(unknown) ams.
  have Hda p : da.[p] = InBits.leb p k && double a2 a1 k p.
  { rewrite testbit_land unknown_bit // Hbms /double.
    case: (InBits.leP p k) => Hp; last by rewrite !andbF.
    by have [-> _] := Hlt p Hp. }
  have Hdb q : db.[q] = InBits.leb q k && double a2 a1 k (tsub k q).
  { rewrite testbit_land unknown_bit // Hams /double.
    case: (InBits.leP q k) => Hq; last by rewrite !andbF.
    have [-> _] := Hlt q Hq. rewrite Hkk //=. by rewrite andbC. }
  (* single-unknown bits, shared by both extremes of both cases *)
  have Hsingles up x y :
    (forall p, InBits.le p k -> ~~ double a2 a1 k p -> x.[p] = (fill o2 bms (if up then Z.lnot bvs else bvs)).[p]) ->
    (forall q, InBits.le q k -> ~~ double a2 a1 k (tsub k q) -> y.[q] = (fill o1 ams (if up then Z.lnot avs else avs)).[q]) ->
    allowed a2 x /\ allowed a1 y /\ singles_follow a2 a1 k up x y.
  { move=> Hx Hy.
    have Hndx p : ~~ free (kb_testbit a2 p) || ~~ free (kb_testbit a1 (tsub k p)) ->
                  ~~ double a2 a1 k p by rewrite /double negb_and.
    have Hndy q : InBits.le q k ->
                  ~~ free (kb_testbit a1 q) || ~~ free (kb_testbit a2 (tsub k q)) ->
                  ~~ double a2 a1 k (tsub k q).
    { move=> Hq. rewrite /double Hkk // negb_and. by rewrite orbC. }
    split; [| split; [| split]].
    - move=> p Hp Hf. rewrite (Hx p Hp (Hndx p ltac:(by rewrite Hf))) Ham0 //.
      by rewrite (negbTE Hf) /= orbF.
    - move=> q Hq Hf. rewrite (Hy q Hq (Hndy q Hq ltac:(by rewrite Hf))) Hbm0 //.
      by rewrite (negbTE Hf) /= orbF.
    - move=> p Hp Hf Hpf.
      have Hp' : InBits.le (tsub k p) k by lia.
      rewrite (Hx p Hp (Hndx p ltac:(by rewrite Hpf orbT))).
      rewrite (Hy (tsub k p) Hp' (Hndy (tsub k p) Hp' ltac:(by rewrite Hkk // Hf Hpf))).
      rewrite Ham0 // Hbm0 // Hkk // Hf (free_must1 a2) // (negbTE Hpf) /=.
      by clear Hx Hy; case: up; case: (a1.(must1).[tsub k p]).
    - move=> q Hq Hf Hqf.
      have Hq' : InBits.le (tsub k q) k by lia.
      rewrite (Hy q Hq (Hndy q Hq ltac:(by rewrite Hqf orbT))).
      rewrite (Hx (tsub k q) Hq' (Hndx (tsub k q) ltac:(by rewrite Hqf))).
      rewrite Hbm0 // Ham0 // Hkk // Hf (free_must1 a1) // (negbTE Hqf) /=.
      by clear Hx Hy; case: up; case: (a2.(must1).[tsub k q]). }
  have Hda_nonneg : 0 <= da.
  { apply/Z.land_nonneg. left. rewrite /o2 /mul_operand_of /kb_unknown_w /=.
    apply/Z.land_nonneg. right. exact: ZInBits.ones_nonneg. }
  case: (Z.eqb_spec da 0) => Hda0.
  - (* no double-unknown pair *)
    have Hnod p : InBits.le p k -> ~~ double a2 a1 k p.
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
      set i := ZInBits.log2_positive da Hpos.
      have Eda : da = ZInBits.pow2 i by rewrite /i ZInBits.pow2E ZInBits.log2_positiveE.
      have Hdi p : da.[p] = InBits.eqb p i by rewrite Eda testbit_pow2.
      have Hik : InBits.le i k /\ double a2 a1 k i.
      { have := Hda i. rewrite Hdi InBits.eqb_refl. by case: (InBits.leP i k) => //= Hi <-. }
      case: Hik => Hik Hdbl.
      have Huniq p : InBits.le p k -> double a2 a1 k p -> p = i.
      { move=> Hp Hd. have := Hda p. rewrite Hdi. have [_ ->] := Hlt p Hp. rewrite Hd.
        by move/InBits.eqP. }
      have Edb : db = ZInBits.pow2 (tsub k i).
      { apply: Z_testbit_ext => q. rewrite Hdb testbit_pow2.
        case: (InBits.leP q k) => Hq /=.
        - case: (InBits.eqP q (tsub k i)) => Hqi.
          + by rewrite Hqi Hkk.
          + apply/negbTE/negP => Hd. have := Huniq (tsub k q) ltac:(lia) Hd. lia.
        - case: (InBits.eqP q (tsub k i)) => //; lia. }
      move: Hdbl => /andP [Hf2 Hf1].
      have Hami : amin0.[i] = false /\ amax0.[i] = false.
      { by rewrite (Ham0 false) // (Ham0 true) // (free_must1 a2 i Hnb2 Hf2) Hf1 /= !andbF. }
      have Hki : InBits.le (tsub k i) k by lia.
      have Hbmi : bmin0.[tsub k i] = false /\ bmax0.[tsub k i] = false.
      { by rewrite (Hbm0 false) // (Hbm0 true) // Hkk // (free_must1 a1 _ Hnb1 Hf1) Hf2 /= !andbF. }
      (* the set bit of [da] and [db] *)
      have Hor (x : Z) (b : bool) (n p : InBits.t) :
        (if b then Z.lor x (ZInBits.pow2 n) else x).[p] = x.[p] || b && InBits.eqb p n.
      { case: b; rewrite ?testbit_lor ?testbit_pow2 //=. by rewrite orbF. }
      have Hor' (x : Z) (b : bool) (n p : InBits.t) :
        (if b then x else Z.lor x (ZInBits.pow2 n)).[p] = x.[p] || ~~ b && InBits.eqb p n.
      { case: b; rewrite ?testbit_lor ?testbit_pow2 //=. by rewrite orbF. }
      rewrite Eda Edb.
      set lmin := (_ <=? ZInBits.pow2 k). set lmax := (_ <=? _).
      have Hnd p : InBits.le p k -> ~~ double a2 a1 k p -> p <> i.
      { move=> Hp Hd Hpi. by rewrite Hpi /double Hf2 Hf1 in Hd. }
      have Hndq q : InBits.le q k -> ~~ double a2 a1 k (tsub k q) -> q <> tsub k i.
      { move=> Hq Hd Hqi. by rewrite Hqi Hkk // /double Hf2 Hf1 in Hd. }
      have [Hal2 [Hal1 Hsmin]] := Hsingles false
        (if lmin then Z.lor amin0 (ZInBits.pow2 i) else amin0)
        (if lmin then Z.lor bmin0 (ZInBits.pow2 (tsub k i)) else bmin0)
        (fun p Hp Hd => ltac:(rewrite Hor; have := Hnd p Hp Hd; case: (InBits.eqP p i) => //; rewrite andbF orbF //))
        (fun q Hq Hd => ltac:(rewrite Hor; have := Hndq q Hq Hd; case: (InBits.eqP q (tsub k i)) => //; rewrite andbF orbF //)).
      have [Hal2' [Hal1' Hsmax]] := Hsingles true
        (if lmax then Z.lor amax0 (ZInBits.pow2 i) else amax0)
        (if lmax then bmax0 else Z.lor bmax0 (ZInBits.pow2 (tsub k i)))
        (fun p Hp Hd => ltac:(rewrite Hor; have := Hnd p Hp Hd; case: (InBits.eqP p i) => //; rewrite andbF orbF //))
        (fun q Hq Hd => ltac:(rewrite Hor'; have := Hndq q Hq Hd; case: (InBits.eqP q (tsub k i)) => //; rewrite andbF orbF //)).
      refine (conj _ (conj Hal2 (conj Hal1 (conj Hal2' (conj Hal1' (conj Hsmin (conj _ (conj Hsmax _)))))))).
      * move=> p p' Hp Hp' Hd Hd'. by rewrite (Huniq p Hp Hd) (Huniq p' Hp' Hd').
      * move=> p Hp Hd. rewrite (Huniq p Hp Hd) /double_choice !Hor InBits.eqb_refl.
        rewrite InBits.eqb_refl (proj1 Hami) (proj1 Hbmi) /=. split => //.
        rewrite andbT /lmin /pair_alpha /pair_beta.
        rewrite (mul_pow2_mod bmin0 i k Hik) (mul_pow2_mod amin0 (tsub k i) k Hki).
        rewrite Hkk // (low_bits_ext _ bmin0 (tsub k i)).
        { move=> q Hq. rewrite Hor. by case: (InBits.eqP q (tsub k i)) => [ | _]; [lia | rewrite andbF orbF]. }
        rewrite (low_bits_ext _ amin0 i).
        { move=> q Hq. rewrite Hor. by case: (InBits.eqP q i) => [ | _]; [lia | rewrite andbF orbF]. }
        by [].
      * move=> p Hp Hd. rewrite (Huniq p Hp Hd) /double_choice Hor Hor' !InBits.eqb_refl.
        rewrite (proj2 Hami) (proj2 Hbmi) /=. split; first by rewrite !andbT.
        rewrite /lmax /pair_alpha /pair_beta.
        rewrite (mul_pow2_mod bmax0 i k Hik) (mul_pow2_mod amax0 (tsub k i) k Hki).
        rewrite Hkk // (low_bits_ext _ bmax0 (tsub k i)).
        { move=> q Hq. rewrite Hor'. by case: (InBits.eqP q (tsub k i)) => [ | _]; [lia | rewrite andbF orbF]. }
        rewrite (low_bits_ext _ amax0 i).
        { move=> q Hq. rewrite Hor. by case: (InBits.eqP q i) => [ | _]; [lia | rewrite andbF orbF]. }
        by rewrite andbT.
    + (* two double-unknown pairs *)
      move: Hcase => [p [q [[Hp0 Hpq] [Hp Hq]]]].
      have Hb n : 0 <= n -> Z.testbit da n ->
        exists i, InBits.to_Z i = n /\ InBits.le i k /\ double a2 a1 k i.
      { move=> Hn Hbit. exists (InBits.of_Z_unchecked n Hn). have := InBits.of_Z_uncheckedE n Hn.
        have := Hda (InBits.of_Z_unchecked n Hn). rewrite ZInBits.testbitE InBits.of_Z_uncheckedE Hbit.
        by case: (InBits.leP (InBits.of_Z_unchecked n Hn) k) => //= Hnk <-. }
      have [i [Ei [Hik Hdi]]] := Hb p Hp0 Hp. have [i' [Ei' [Hik' Hdi']]] := Hb q ltac:(lia) Hq.
      exists i, i'. repeat split => //. lia.
Qed.

End Config.

(** The extremes only read the bits up to [k]. *)
Lemma singles_follow_ext (a2 a1 : must0_must1) (k : InBits.t) (up : bool) (x y x' y' : Z) :
  (forall i, InBits.le i k -> x.[i] = x'.[i]) ->
  (forall i, InBits.le i k -> y.[i] = y'.[i]) ->
  singles_follow a2 a1 k up x y -> singles_follow a2 a1 k up x' y'.
Proof.
  move=> Hx Hy [H1 H2]. split => i Hi Hf Hp.
  - rewrite -(Hx i Hi) -(Hy (tsub k i) ltac:(lia)). exact: H1.
  - rewrite -(Hy i Hi) -(Hx (tsub k i) ltac:(lia)). exact: H2.
Qed.

Lemma double_choice_ext (k : InBits.t) (up : bool) (x y x' y' : Z) (i : InBits.t) :
  InBits.le i k ->
  (forall p, InBits.le p k -> x.[p] = x'.[p]) ->
  (forall p, InBits.le p k -> y.[p] = y'.[p]) ->
  double_choice k up x y i -> double_choice k up x' y' i.
Proof.
  move=> Hi Hx Hy.
  have Ea : pair_alpha k y i = pair_alpha k y' i.
  { rewrite /pair_alpha (low_bits_ext y y') // => p Hp. apply: Hy. lia. }
  have Eb : pair_beta k x i = pair_beta k x' i.
  { rewrite /pair_beta (low_bits_ext x x') // => p Hp. apply: Hx. lia. }
  by rewrite /double_choice -Ea -Eb -(Hx i Hi) -(Hy (tsub k i) ltac:(lia)).
Qed.

Lemma testbit_block (k : InBits.t) (h : Z) :
  (h / ZInBits.pow2 k).[InBits.zero] = h.[k].
Proof. by rewrite (ZBitSeq.odd_div k h) ZInBits.testbitE InBits.to_Z_zero Z.bit0_odd. Qed.

(** * The reversed extremes *)

(** Moved up by [w] and shifted by [S k], a mask reads the diagonal of column
    [k] from the top: the reversal of [testbit_diagonal]. *)
Lemma testbit_hi (w k : InBits.t) (u : Z) (p : InBits.t) :
  InBits.lt k w -> InBits.lt p w ->
  (ZInBits.shiftr (u * ZInBits.pow2 w) (InBits.succ k)).[p]
  = InBits.leb (tsub w (InBits.succ p)) k && u.[tsub k (tsub w (InBits.succ p))].
Proof.
  move=> Hk Hp. rewrite ZBitSeq.shiftr !ZInBits.testbitE ZInBits.pow2E Z.mul_pow2_bits; first lia.
  case: (InBits.leP (tsub w (InBits.succ p)) k) => H /=.
  - congr Z.testbit. lia.
  - apply: Z.testbit_neg_r. lia.
Qed.

Lemma reverse_bits_mirror (w : InBits.t) (x r : Z) :
  (forall p, r.[p] = InBits.ltb p w && x.[tsub w (InBits.succ p)]) -> reverse_bits w x = r.
Proof. move=> H. apply: Z_testbit_ext => p. by rewrite testbit_reverse_bits H. Qed.

#[local] Lemma shiftr_div2 (x : Z) (k : InBits.t) :
  ZInBits.shiftr (Z.div2 x) k = ZInBits.shiftr x (InBits.succ k).
Proof.
  rewrite !ZInBits.shiftrE Z.div2_spec Z.shiftr_shiftr; first exact: InBits.to_Z_nonneg.
  congr Z.shiftr. lia.
Qed.

(** [kb_mul_config] builds the reversals of its left operands bitwise. *)
Lemma config_rev (a2 a1 : must0_must1) (w k s : InBits.t) (e : mul_extremes) :
  InBits.succ (InBits.add k s) = w ->
  kb_mul_config (mul_operand_of w a2) (mul_operand_of w a1) k s = Some e ->
  reverse_bits w e.(min2) = e.(min2_rev) /\ reverse_bits w e.(max2) = e.(max2_rev).
Proof.
  move=> Hks. have Hkw : InBits.lt k w by lia.
  rewrite /kb_mul_config.
  set o2 := mul_operand_of w a2. set o1 := mul_operand_of w a1.
  have Hd u p : InBits.lt p w ->
    (ZInBits.shiftr (Z.div2 (u * ZInBits.pow2 w)) k).[p]
    = (ZInBits.shiftr (reverse_bits w u) s).[tsub w (InBits.succ p)].
  { move=> Hp. by rewrite shiftr_div2 testbit_hi // (testbit_diagonal w k s). }
  have Hbms p : InBits.lt p w ->
    (ZInBits.shiftr o1.(unknown_hi) k).[p] = (ZInBits.shiftr o1.(unknown_rev) s).[tsub w (InBits.succ p)]
    by exact: Hd.
  have Hbvs p : InBits.lt p w ->
    (ZInBits.shiftr o1.(known1_hi) k).[p] = (ZInBits.shiftr o1.(known1_rev) s).[tsub w (InBits.succ p)]
    by exact: Hd.
  have Hfill pm t pm' t' :
    (forall p, InBits.lt p w -> pm'.[p] = pm.[tsub w (InBits.succ p)]) ->
    (forall p, InBits.lt p w -> t'.[p] = t.[tsub w (InBits.succ p)]) ->
    reverse_bits w (fill o2 pm t) = fill_rev o2 pm' t'.
  { move=> Hpm Ht. apply: reverse_bits_mirror => p.
    rewrite fill_bit /fill_rev testbit_lor [in LHS]testbit_land [in LHS]testbit_land testbit_lnot /o2.
    cbn [mul_operand_of known1 unknown known1_rev unknown_rev]. rewrite !testbit_reverse_bits.
    case: (InBits.ltP p w) => Hp //=. by rewrite Hpm // Ht. }
  have Hland m m' :
    (forall p, InBits.lt p w -> m'.[p] = m.[tsub w (InBits.succ p)]) ->
    reverse_bits w (Z.land o2.(unknown) m) = Z.land o2.(unknown_rev) m'.
  { move=> Hm. apply: reverse_bits_mirror => p.
    rewrite [in LHS]testbit_land [in RHS]testbit_land /o2.
    cbn [mul_operand_of unknown unknown_rev]. rewrite testbit_reverse_bits.
    case: (InBits.ltP p w) => Hp //=. by rewrite Hm. }
  have Hlor x y rx ry :
    reverse_bits w x = rx -> reverse_bits w y = ry -> reverse_bits w (Z.lor x y) = Z.lor rx ry.
  { move=> <- <-. apply: reverse_bits_mirror => p.
    rewrite !testbit_lor !testbit_reverse_bits. by case: (InBits.ltb p w). }
  have Hnot p : InBits.lt p w ->
    (Z.lnot (ZInBits.shiftr o1.(known1_hi) k)).[p]
    = (Z.lnot (ZInBits.shiftr o1.(known1_rev) s)).[tsub w (InBits.succ p)].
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

Theorem kb_mul_bit_exact (a2 a1 : must0_must1) (w k s : InBits.t)
  (Hnb2 : kb_non_bottom a2) (Hnb1 : kb_non_bottom a1)
  (Hks : InBits.succ (InBits.add k s) = w) :
  ExactlyRepresents (A := qv)
    (kb_mul_bit (mul_width_of w) (mul_operand_of w a2) (mul_operand_of w a1) k s Hks)
    (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  have := config_cases a2 a1 w k s Hnb2 Hnb1 Hks.
  rewrite /kb_mul_bit. case E: (kb_mul_config _ _ _ _) => [e | ].
  - have [R2 R2'] := config_rev a2 a1 w k s e Hks E. rewrite -R2 -R2'.
    move=> [Huniq [Hal2 [Hal1 [Hal2' [Hal1' [Hsmin [Hdmin [Hsmax Hdmax]]]]]]]].
    have Hreal kb z : kb_non_bottom kb -> allowed k kb z ->
      realize kb z (InBits.succ k) ∈ γ[knownbits] kb /\
      (forall i, InBits.le i k -> z.[i] = (realize kb z (InBits.succ k)).[i]).
    { move=> Hnb Hal. split.
      - apply: realize_gamma => // i Hi. apply: Hal. lia.
      - move=> i Hi. rewrite realize_low //. lia. }
    have [Hx0 Ex0] := Hreal a2 _ Hnb2 Hal2. have [Hy0 Ey0] := Hreal a1 _ Hnb1 Hal1.
    have [Hx1 Ex1] := Hreal a2 _ Hnb2 Hal2'. have [Hy1 Ey1] := Hreal a1 _ Hnb1 Hal1'.
    set x0 := realize a2 e.(min2) (InBits.succ k) in Hx0 Ex0. set y0 := realize a1 e.(min1) (InBits.succ k) in Hy0 Ey0.
    set x1 := realize a2 e.(max2) (InBits.succ k) in Hx1 Ex1. set y1 := realize a1 e.(max1) (InBits.succ k) in Hy1 Ey1.
    have Hlo := hstar_extreme a2 a1 k false x0 y0 Hx0 Hy0 Huniq
      (singles_follow_ext a2 a1 k false _ _ _ _ Ex0 Ey0 Hsmin)
      (fun i Hi Hd => double_choice_ext k false _ _ _ _ i Hi Ex0 Ey0 (Hdmin i Hi Hd)).
    have Hhi := hstar_extreme a2 a1 k true x1 y1 Hx1 Hy1 Huniq
      (singles_follow_ext a2 a1 k true _ _ _ _ Ex1 Ey1 Hsmax)
      (fun i Hi Hd => double_choice_ext k true _ _ _ _ i Hi Ex1 Ey1 (Hdmax i Hi Hd)).
    have -> : (if fast_block (mul_width_of w) e.(min2) (reverse_bits w e.(min2)) e.(min1) k s Hks
                  =? fast_block (mul_width_of w) e.(max2) (reverse_bits w e.(max2)) e.(max1) k s Hks
               then Quadrivalent.singleton
                      ((fast_block (mul_width_of w) e.(min2) (reverse_bits w e.(min2)) e.(min1) k s Hks).[InBits.zero])
               else QTop)
              = block_qv k (hstar k x0 y0) (hstar k x1 y1).
    { rewrite !fast_block_hstar // testbit_block /block_qv.
      by rewrite (hstar_ext k e.(min2) x0 e.(min1) y0) // (hstar_ext k e.(max2) x1 e.(max1) y1). }
    apply: column_exact_extremes => // x y Hx Hy.
    have := Hlo x y Hx Hy. have := Hhi x y Hx Hy. rewrite /towards. lia.
  - move=> [i [i' [Hii' [Hi' [Hd Hd']]]]].
    have [x0 [y0 [x1 [y1 [Hx0 [Hy0 [Hx1 [Hy1 Hsp]]]]]]]] :=
      hstar_two_doubles a2 a1 k i i' a2.(must1) a1.(must1) Hii' Hi' Hd Hd'
        (kb_must1_member a2 Hnb2) (kb_must1_member a1 Hnb1).
    exact: column_exact_spread Hx0 Hy0 Hx1 Hy1 Hsp.
Qed.
