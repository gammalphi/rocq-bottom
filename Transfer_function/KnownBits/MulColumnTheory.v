(* MulColumnTheory.v - One output bit of the known-bits multiplication, on
   integers. Proof-only.

   Bit [k] of [x * y] is bit [k] of the signed column polynomial
   [h*_k x y = Σ_{i+j<k} 2^(i+j) x_i y_j - 2^k Σ_{i+j=k} x_i y_j]
   (Onderka and Ratschan, VMCAI 2022, eq. 25). Negating the column-[k]
   summand keeps the congruence modulo [2^(k+1)] and makes every one-bit
   change of an operand move [h*_k] by less than [2^k], so over the cube
   [γ a2 × γ a1] the bit-[k] set is that of the interval between the
   extremes of [h*_k]. *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import ssreflect ssrbool.
Require Import base Abstraction AbstractLattice Quadrivalent QuadrivalentTheory.
Require Import Primitives ZTheory KnownBits KnownBitsTheory.
Require Import NatBits.

(** Proofs read bits as 0/1; statements spell out [Z.b2z]. *)
#[local] Coercion Z.b2z : bool >-> Z.

Open Scope Z_scope.

(** * Bits as integers *)

Lemma pow2_pos (n : nat) : 0 < 2 ^ Z.of_nat n.
Proof. apply: Z.pow_pos_nonneg; lia. Qed.

Lemma pow2_add (n m : nat) :
  2 ^ Z.of_nat (n + m) = 2 ^ Z.of_nat n * 2 ^ Z.of_nat m.
Proof. rewrite Nat2Z.inj_add. apply: Z.pow_add_r; lia. Qed.

Lemma pow2_split (i k : nat) :
  (i <= k)%nat -> 2 ^ Z.of_nat k = 2 ^ Z.of_nat i * 2 ^ Z.of_nat (k - i).
Proof. move=> H. rewrite -pow2_add. congr (_ ^ _). lia. Qed.

Lemma pow2_mono (n m : nat) : (n <= m)%nat -> 2 ^ Z.of_nat n <= 2 ^ Z.of_nat m.
Proof. move=> H. apply: Z.pow_le_mono_r; lia. Qed.

(** Residues only read the bits below the modulus. *)
Lemma low_bits_ext (x x' : Z) (n : nat) :
  (forall i, (i < n)%nat -> x.[i] = x'.[i]) ->
  low_bits n x = low_bits n x'.
Proof. rewrite !ZBitSeq.low_bits_mod. exact: mod_pow2_eq_of_bits. Qed.

(** Setting bit [t] adds [2^t] to every residue that sees it. *)
Lemma low_bits_setbit (y : Z) (t m : nat) :
  y.[t] = false ->
  low_bits m (setbit_to y t true)
  = low_bits m y + (if (t <? m)%nat then 2 ^ Z.of_nat t else 0).
Proof.
  move=> Hy. rewrite -!ZBitSeq.zsum_bits.
  case: (Nat.ltb_spec t m) => Htm.
  - rewrite (ZSum.ext _ _ (fun i => y.[i] * 2 ^ Z.of_nat i
                                    + (if Nat.eqb i t then 2 ^ Z.of_nat t else 0))).
    + move=> i Hi. case: (Nat.eqb_spec i t) => [-> | Hne].
      * rewrite testbit_over_setbit_same Hy; cbn [Z.b2z]. ring.
      * rewrite testbit_over_setbit_different; lia.
    + rewrite ZSum.add. congr (_ + _).
      rewrite (ZSum.single _ t) // ?Nat.eqb_refl //.
      by move=> i _ /Nat.eqb_neq ->.
  - rewrite Z.add_0_r. apply: ZSum.ext => i Hi. rewrite testbit_over_setbit_different //. lia.
Qed.

(** * The signed column polynomial

    Row [i] of [h*_k] is what bit [i] of the left operand contributes:
    the low [k-i] bits of [y] at weight [2^i], minus the column-[k] partner
    [y_{k-i}] at weight [2^k]. *)

Definition row (k : nat) (y : Z) (i : nat) : Z :=
  2 ^ Z.of_nat i * (low_bits (k - i) y) - 2 ^ Z.of_nat k * Z.b2z y.[k - i].

Definition hstar (k : nat) (x y : Z) : Z :=
  Σ_(i < S k) Z.b2z x.[i] * row k y i.

Lemma row_bounds (k : nat) (y : Z) (i : nat) :
  (i <= k)%nat -> - 2 ^ Z.of_nat k <= row k y i < 2 ^ Z.of_nat k.
Proof.
  move=> Hi. rewrite /row.
  have := ZBitSeq.low_bits_bounds (k - i) (x := y). have := b2z_bounds y.[k - i].
  have E := pow2_split i k Hi.
  have := pow2_pos i. have := pow2_pos (k - i). nia.
Qed.

(** The low part of a row is non-negative and below [2^k]. *)
Lemma row_low_bounds (k : nat) (y : Z) (i : nat) :
  (i <= k)%nat ->
  0 <= 2 ^ Z.of_nat i * (low_bits (k - i) y) < 2 ^ Z.of_nat k.
Proof.
  move=> Hi. have := ZBitSeq.low_bits_bounds (k - i) (x := y).
  have E := pow2_split i k Hi.
  have := pow2_pos i. nia.
Qed.

Lemma hstar_ext (k : nat) (x x' y y' : Z) :
  (forall i, (i <= k)%nat -> x.[i] = x'.[i]) ->
  (forall i, (i <= k)%nat -> y.[i] = y'.[i]) ->
  hstar k x y = hstar k x' y'.
Proof.
  move=> Hx Hy. apply: ZSum.ext => i Hi.
  have Hb : x.[i] = x'.[i] by apply: Hx; lia.
  have Hm : low_bits (k - i) y = low_bits (k - i) y'
    by apply: low_bits_ext => j Hj; apply: Hy; lia.
  have Hp : y.[k - i] = y'.[k - i] by apply: Hy; lia.
  by rewrite /row Hb Hm Hp.
Qed.

(** Column [j] of [x * y]: the pairs [x_i y_(j-i)]. *)
Definition col (j : nat) (x y : Z) : Z := Σ_(i < S j) Z.b2z x.[i] * Z.b2z y.[j - i].

Lemma col_comm (j : nat) (x y : Z) : col j x y = col j y x.
Proof.
  rewrite /col ZSum.rev. apply: ZSum.ext => i Hi.
  have -> : (S j - 1 - i = j - i)%nat by lia.
  have -> : (j - (j - i) = i)%nat by lia. ring.
Qed.

(** [h*_k] is the columns below [k] minus [2^k] times column [k]. *)
Lemma hstar_columns (k : nat) (x y : Z) :
  hstar k x y = Σ_(c < k) 2 ^ Z.of_nat c * col c x y - 2 ^ Z.of_nat k * col k x y.
Proof.
  have Hlow : forall k, Σ_(i < S k) x.[i] * (2 ^ Z.of_nat i * (low_bits (k - i) y))
                        = Σ_(c < k) 2 ^ Z.of_nat c * col c x y.
  { elim=> [| n IH].
    - cbn [zsum]. rewrite Nat.sub_diag ZBitSeq.low_bits_0. ring.
    - rewrite (ZSum.succ (S n)) (ZSum.succ n (fun c => 2 ^ Z.of_nat c * col c x y)) -IH.
      rewrite Nat.sub_diag ZBitSeq.low_bits_0 Z.mul_0_r Z.mul_0_r Z.add_0_r.
      rewrite (ZSum.ext _ _ (fun i => x.[i] * (2 ^ Z.of_nat i * (low_bits (n - i) y))
                                      + 2 ^ Z.of_nat n * (x.[i] * y.[n - i]))).
      { move=> i Hi. have -> : (S n - i = S (n - i))%nat by lia.
        rewrite ZBitSeq.low_bits_S (pow2_split i n); first lia. ring. }
      rewrite ZSum.add ZSum.scale. reflexivity. }
  rewrite /hstar /row -(Hlow k) /col -ZSum.scale -ZSum.sub.
  apply: ZSum.ext => i Hi. ring.
Qed.

Lemma hstar_comm (k : nat) (x y : Z) : hstar k x y = hstar k y x.
Proof.
  rewrite !hstar_columns (ZSum.ext _ _ (fun c => 2 ^ Z.of_nat c * col c y x)).
  - move=> c _. by rewrite col_comm.
  - by rewrite col_comm.
Qed.

(** ** One-bit steps, in closed form *)

Lemma hstar_step_l (k t : nat) (x y : Z) :
  hstar k (setbit_to x t true) y - hstar k (setbit_to x t false) y
  = if (t <=? k)%nat then row k y t else 0.
Proof.
  rewrite /hstar -ZSum.sub.
  case: (Nat.leb_spec t k) => Htk.
  - rewrite (ZSum.single _ t).
    + lia.
    + move=> i _ Hne. rewrite !testbit_over_setbit_different; lia.
    + rewrite !testbit_over_setbit_same. cbn [Z.b2z]. ring.
  - have -> : 0 = Σ_(i < S k) 0 by elim: (S k) => [| n IH] //=; rewrite -IH.
    apply: ZSum.ext => i Hi. rewrite !testbit_over_setbit_different; lia.
Qed.

(** ** Congruence with the product *)

(** [2^i y] and row [i] agree modulo [2^(k+1)]: the partner bit is worth
    [+2^k] in one and [-2^k] in the other. *)
Lemma row_congr (k : nat) (y : Z) (i : nat) :
  (i <= k)%nat -> (2 ^ Z.of_nat (S k) | 2 ^ Z.of_nat i * y - row k y i).
Proof.
  move=> Hi.
  have E := pow2_split i (S k) ltac:(lia).
  have Hs : (S k - i = S (k - i))%nat by lia. rewrite Hs pow2_S in E.
  have Ek := pow2_split i k Hi.
  have Ey := Z.div_mod y (2 ^ Z.of_nat (S (k - i)))
    (Z.neq_sym _ _ (Z.lt_neq _ _ (pow2_pos _))).
  rewrite -ZBitSeq.low_bits_mod ZBitSeq.low_bits_S pow2_S in Ey.
  rewrite /row.
  set q := y / _ in Ey. set r := low_bits _ y in Ey |- *. set b := y.[k - i] in Ey |- *.
  exists (q + b). rewrite pow2_S E Ek {1}Ey. rewrite pow2_S. ring.
Qed.

Lemma hstar_congr (k : nat) (x y : Z) :
  (2 ^ Z.of_nat (S k) | x * y - hstar k x y).
Proof.
  have Ex := Z.div_mod x (2 ^ Z.of_nat (S k)) (Z.neq_sym _ _ (Z.lt_neq _ _ (pow2_pos _))).
  rewrite -ZBitSeq.low_bits_mod -ZBitSeq.zsum_bits in Ex.
  have -> : x * y - hstar k x y
    = 2 ^ Z.of_nat (S k) * (x / 2 ^ Z.of_nat (S k)) * y
      + Σ_(i < S k) x.[i] * (2 ^ Z.of_nat i * y - row k y i).
  { rewrite {1}Ex /hstar.
    rewrite (ZSum.ext _ (fun i => x.[i] * (2 ^ Z.of_nat i * y - row k y i))
                        (fun i => y * (x.[i] * 2 ^ Z.of_nat i) - x.[i] * row k y i));
      first by move=> i _; ring.
    rewrite ZSum.sub ZSum.scale. ring. }
  apply: Z.divide_add_r.
  - apply: Z.divide_mul_l. exact: Z.divide_factor_l.
  - apply: ZSum.divide => i Hi. apply: Z.divide_mul_r. apply: row_congr. lia.
Qed.

Lemma testbit_congr (k : nat) (a b : Z) :
  (2 ^ Z.of_nat (S k) | a - b) -> a.[k] = b.[k].
Proof.
  move=> [q Hq].
  have Hab : low_bits (S k) a = low_bits (S k) b.
  { have -> : a = b + q * 2 ^ Z.of_nat (S k) by lia.
    by rewrite !ZBitSeq.low_bits_mod Z_mod_plus_full. }
  have Lo c : Z.testbit (low_bits (S k) c) (Z.of_nat k) = Z.testbit c (Z.of_nat k)
    by rewrite ZBitSeq.low_bits_mod; apply: Z.mod_pow2_bits_low; lia.
  by rewrite /testbit_nat -Lo Hab Lo.
Qed.

Lemma testbit_mul_hstar (k : nat) (x y : Z) :
  (x * y).[k] = (hstar k x y).[k].
Proof. apply: testbit_congr. exact: hstar_congr. Qed.

(** * Blocks *)

Lemma testbit_add_pow2 (k : nat) (v : Z) :
  (v + 2 ^ Z.of_nat k).[k] = negb v.[k].
Proof. by have := testbit_add_pow2_odd v 1 k eq_refl; rewrite Z.mul_1_r. Qed.

(** A step of at most [2^k] cannot jump over a whole block. *)
Lemma testbit_between (k : nat) (a b v : Z) :
  a <= v <= b -> b - a <= 2 ^ Z.of_nat k ->
  a.[k] = v.[k] \/ b.[k] = v.[k].
Proof.
  move=> Hv Hab. have HT := pow2_pos k. set T := 2 ^ Z.of_nat k in HT Hab *.
  rewrite !ZBitSeq.odd_div -/T.
  have H1 : a / T <= v / T by apply: Z.div_le_mono; lia.
  have H2 : v / T <= b / T by apply: Z.div_le_mono; lia.
  have H3 : b / T <= a / T + 1.
  { have -> : a / T + 1 = (a + 1 * T) / T by rewrite Z.div_add; lia.
    apply: Z.div_le_mono; lia. }
  case: (Z.eq_dec (a / T) (v / T)) => [-> | Hne]; first by left.
  right. by have -> : b / T = v / T by lia.
Qed.

Lemma testbit_between_abs (k : nat) (a b v : Z) :
  Z.min a b <= v <= Z.max a b -> Z.abs (b - a) <= 2 ^ Z.of_nat k ->
  a.[k] = v.[k] \/ b.[k] = v.[k].
Proof.
  move=> Hv Hab. case: (Z.le_ge_cases a b) => Ho.
  - apply: testbit_between; lia.
  - have [H | H] : b.[k] = v.[k] \/ a.[k] = v.[k]
      by apply: testbit_between; lia.
    + by right. + by left.
Qed.

(** * Paths through a known-bits cube *)

(** [z] with its bits below [n] taken from [z'], where [keep] says so. *)
Fixpoint splice (keep : nat -> bool) (z z' : Z) (n : nat) : Z :=
  match n with
  | O => z
  | S n' => if keep n' then setbit_to (splice keep z z' n') n' z'.[n']
            else splice keep z z' n'
  end.

Lemma testbit_splice (keep : nat -> bool) (z z' : Z) (n i : nat) :
  (splice keep z z' n).[i]
  = if (i <? n)%nat && keep i then z'.[i] else z.[i].
Proof.
  elim: n i => [| n IH] i /=; first by case: i.
  case: (Nat.eq_dec n i) => [<- | Hne].
  - have -> : (n <? S n)%nat = true by apply/Nat.ltb_lt; lia.
    case Hk: (keep n) => /=; first exact: testbit_over_setbit_same.
    rewrite IH. by have -> : (n <? n)%nat = false by apply/Nat.ltb_ge; lia.
  - have -> : (i <? S n)%nat = (i <? n)%nat
      by case: (Nat.ltb_spec i (S n)); case: (Nat.ltb_spec i n) => //; lia.
    case: (keep n); rewrite ?testbit_over_setbit_different //.
Qed.

Lemma splice_gamma (kb : must0_must1) (keep : nat -> bool) (z z' : Z) (n : nat) :
  z ∈ γ[knownbits] kb -> z' ∈ γ[knownbits] kb -> splice keep z z' n ∈ γ[knownbits] kb.
Proof.
  move=> /kb_gammaE Hz /kb_gammaE Hz'. apply/kb_gammaE => i.
  rewrite testbit_splice. by case: (_ && _).
Qed.

Lemma splice_ext (keep keep' : nat -> bool) (z z' : Z) (n : nat) :
  (forall i, (i < n)%nat -> keep i = keep' i) -> splice keep z z' n = splice keep' z z' n.
Proof.
  elim: n => [| n IH] H //=.
  have -> : keep n = keep' n by apply: H; lia.
  have -> : splice keep z z' n = splice keep' z z' n by apply: IH => i Hi; apply: H; lia.
  done.
Qed.

(** Every block between the values of [g] at two members of [γ kb] is
    reached, as long as one bit moves [g] by at most [2^k] and [g] reads
    only the bits up to [k]. *)
Lemma kb_ivt (kb : must0_must1) (g : Z -> Z) (k : nat)
  (Hstep : forall z i, Z.abs (g (setbit_to z i true) - g (setbit_to z i false))
                         <= 2 ^ Z.of_nat k)
  (Hloc : forall z z', (forall i, (i <= k)%nat -> z.[i] = z'.[i]) -> g z = g z')
  (z z' v : Z) :
  z ∈ γ[knownbits] kb -> z' ∈ γ[knownbits] kb ->
  Z.min (g z) (g z') <= v <= Z.max (g z) (g z') ->
  exists u, u ∈ γ[knownbits] kb /\ (g u).[k] = v.[k].
Proof.
  move=> Hz Hz' Hv.
  have Hend : g (splice xpredT z z' (S k)) = g z'.
  { apply: Hloc => i Hi. rewrite testbit_splice.
    by have -> : (i <? S k)%nat = true by apply/Nat.ltb_lt; lia. }
  rewrite -Hend in Hv. move: v Hv. elim: (S k) => [| n IH] v Hv.
  - exists z. split => //. by have -> : v = g z by cbn [splice] in Hv; lia.
  - have Hw : splice xpredT z z' n ∈ γ[knownbits] kb by exact: splice_gamma.
    have Hw' : splice xpredT z z' (S n) ∈ γ[knownbits] kb by exact: splice_gamma.
    have Hd : Z.abs (g (splice xpredT z z' (S n)) - g (splice xpredT z z' n)) <= 2 ^ Z.of_nat k.
    { cbn [splice]. set w := splice xpredT z z' n.
      have := Hstep w n. rewrite -{3 4}(setbit_to_testbit w n) !setbit_to_setbit_to.
      case: (z'.[n]); case: (w.[n]); lia. }
    have [H | H] : Z.min (g z) (g (splice xpredT z z' n)) <= v <= Z.max (g z) (g (splice xpredT z z' n))
      \/ Z.min (g (splice xpredT z z' n)) (g (splice xpredT z z' (S n))) <= v
           <= Z.max (g (splice xpredT z z' n)) (g (splice xpredT z z' (S n))) by lia.
    + exact: IH.
    + have [Ha | Hb] := testbit_between_abs k _ _ _ H Hd.
      * by exists (splice xpredT z z' n).
      * by exists (splice xpredT z z' (S n)).
Qed.

Lemma hstar_ivt_l (kb : must0_must1) (k : nat) (y x x' v : Z) :
  x ∈ γ[knownbits] kb -> x' ∈ γ[knownbits] kb ->
  Z.min (hstar k x y) (hstar k x' y) <= v <= Z.max (hstar k x y) (hstar k x' y) ->
  exists u, u ∈ γ[knownbits] kb /\ (hstar k u y).[k] = v.[k].
Proof.
  apply: kb_ivt.
  - move=> z i. rewrite hstar_step_l.
    case: (Nat.leb_spec i k) => Hi; last by have := pow2_pos k; lia.
    have := row_bounds k y i Hi. lia.
  - move=> z z' H. by apply: hstar_ext.
Qed.

Lemma hstar_ivt_r (kb : must0_must1) (k : nat) (x y y' v : Z) :
  y ∈ γ[knownbits] kb -> y' ∈ γ[knownbits] kb ->
  Z.min (hstar k x y) (hstar k x y') <= v <= Z.max (hstar k x y) (hstar k x y') ->
  exists u, u ∈ γ[knownbits] kb /\ (hstar k x u).[k] = v.[k].
Proof.
  rewrite !(hstar_comm k x) => Hy Hy' Hv.
  have [u [Hu Hb]] := hstar_ivt_l kb k x y y' v Hy Hy' Hv.
  by exists u; rewrite hstar_comm.
Qed.

Lemma hstar_ivt (a2 a1 : must0_must1) (k : nat) (x y x' y' v : Z) :
  x ∈ γ[knownbits] a2 -> x' ∈ γ[knownbits] a2 ->
  y ∈ γ[knownbits] a1 -> y' ∈ γ[knownbits] a1 ->
  Z.min (hstar k x y) (hstar k x' y') <= v <= Z.max (hstar k x y) (hstar k x' y') ->
  exists u u', u ∈ γ[knownbits] a2 /\ u' ∈ γ[knownbits] a1 /\
               (hstar k u u').[k] = v.[k].
Proof.
  move=> Hx Hx' Hy Hy' Hv.
  have [H | H] :
    Z.min (hstar k x y) (hstar k x' y) <= v <= Z.max (hstar k x y) (hstar k x' y) \/
    Z.min (hstar k x' y) (hstar k x' y') <= v <= Z.max (hstar k x' y) (hstar k x' y')
    by lia.
  - have [u [Hu Hb]] := hstar_ivt_l a2 k y x x' v Hx Hx' H. by exists u, y.
  - have [u [Hu Hb]] := hstar_ivt_r a1 k x' y y' v Hy Hy' H. by exists x', u.
Qed.

(** * Exactness of one output bit *)

(** The bits [k] of the products of [S2] and [S1]. *)
Definition column (k : nat) (S2 S1 : ℘ Z) : ℘ bool :=
  collecting_forward (fun v => v.[k]) (collecting_binary_forward Z.mul S2 S1).

Lemma columnP (k : nat) (S2 S1 : ℘ Z) (c : bool) :
  (c ∈ column k S2 S1) <-> exists x y, (x ∈ S2) /\ (y ∈ S1) /\ (x * y).[k] = c.
Proof.
  rewrite /column. unfold_set. split.
  - move=> [v [[x [y [Hx [Hy <-]]]] <-]]. by exists x, y.
  - move=> [x [y [Hx [Hy <-]]]]. exists (x * y). split => //. by exists x, y.
Qed.

Lemma qv_exact_single (b : bool) (S : ℘ bool) :
  b ∈ S -> (forall c, c ∈ S -> c = b) ->
  ExactlyRepresents (A := qv) (Quadrivalent.singleton b) S.
Proof.
  move=> Hb Honly.
  have -> : Quadrivalent.singleton b = to_quadrivalent b (negb b) by case: b {Hb Honly}.
  apply: to_quadrivalent_exact; split.
  - by move=> /Honly <-.
  - by move=> Hb'; rewrite Hb' in Hb.
  - move=> /Honly <-. by case: b {Hb Honly}.
  - by case: b Hb {Honly} => //= Hb _.
Qed.

Lemma qv_exact_top (S : ℘ bool) :
  true ∈ S -> false ∈ S -> ExactlyRepresents (A := qv) QTop S.
Proof.
  move=> Ht Hf. have -> : QTop = to_quadrivalent true true by [].
  apply: to_quadrivalent_exact; split => //.
Qed.

(** The answer of a column whose extremes [lo] and [hi] are known: one bit
    when they share a block, both otherwise. *)
Definition block_qv (k : nat) (lo hi : Z) : quadrivalent :=
  if lo / 2 ^ Z.of_nat k =? hi / 2 ^ Z.of_nat k then
    Quadrivalent.singleton lo.[k]
  else QTop.

Theorem column_exact_extremes (a2 a1 : must0_must1) (k : nat) (x0 y0 x1 y1 : Z) :
  x0 ∈ γ[knownbits] a2 -> y0 ∈ γ[knownbits] a1 ->
  x1 ∈ γ[knownbits] a2 -> y1 ∈ γ[knownbits] a1 ->
  (forall x y, x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
     hstar k x0 y0 <= hstar k x y <= hstar k x1 y1) ->
  ExactlyRepresents (A := qv) (block_qv k (hstar k x0 y0) (hstar k x1 y1))
    (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  move=> Hx0 Hy0 Hx1 Hy1 Hext.
  set lo := hstar k x0 y0. set hi := hstar k x1 y1.
  have HT := pow2_pos k. set T := 2 ^ Z.of_nat k in HT *.
  have Hreach v : lo <= v <= hi -> v.[k] ∈ column k (γ[knownbits] a2) (γ[knownbits] a1).
  { move=> Hv. have [u [u' [Hu [Hu' Hb]]]] := hstar_ivt a2 a1 k x0 y0 x1 y1 v Hx0 Hx1 Hy0 Hy1 ltac:(lia).
    apply/columnP. exists u, u'. by rewrite testbit_mul_hstar Hb. }
  have Hlohi : lo <= hi by have := Hext x0 y0 Hx0 Hy0; lia.
  rewrite /block_qv -/T. case: (Z.eqb_spec (lo / T) (hi / T)) => Hblk.
  - apply: qv_exact_single; first by apply: Hreach; lia.
    move=> c /columnP [x [y [Hx [Hy <-]]]].
    have [H1 H2] := Hext x y Hx Hy.
    rewrite testbit_mul_hstar !ZBitSeq.odd_div -/T.
    have Hr : lo / T <= hstar k x y / T <= hi / T by split; apply: Z.div_le_mono; lia.
    by have -> : hstar k x y / T = lo / T by lia.
  - (* the block boundary [hi / T * T] lies in [lo, hi] *)
    have Hb1 : lo <= hi / T * T - 1 /\ hi / T * T <= hi.
    { have A := Z.mul_succ_div_gt lo T HT.
      have B := Z.mul_div_le hi T HT.
      have Hlt : lo / T + 1 <= hi / T
        by have := Z.div_le_mono lo hi T HT Hlohi; lia.
      nia. }
    have Hpar : (hi / T * T - 1).[k] = negb (hi / T * T).[k].
    { have E1 : (hi / T * T - 1) / T = hi / T - 1.
      { symmetry. apply: (Z.div_unique_pos _ _ _ (T - 1)); [lia | ring]. }
      have E2 : (hi / T * T) / T = hi / T by apply: Z.div_mul; lia.
      rewrite !ZBitSeq.odd_div -/T E1 E2 Z.sub_1_r Z.odd_pred.
      by rewrite -Z.negb_odd. }
    apply: qv_exact_top.
    + case E: ((hi / T * T).[k]).
      * rewrite -E. apply: Hreach. lia.
      * rewrite -[true]/(negb false) -E -Hpar. apply: Hreach. lia.
    + case E: ((hi / T * T).[k]).
      * rewrite -[false]/(negb true) -E -Hpar. apply: Hreach. lia.
      * rewrite -E. apply: Hreach. lia.
Qed.

(** A spread of [2^k] between two members reaches both bits. *)
Theorem column_exact_spread (a2 a1 : must0_must1) (k : nat) (x y x' y' : Z) :
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  x' ∈ γ[knownbits] a2 -> y' ∈ γ[knownbits] a1 ->
  2 ^ Z.of_nat k <= Z.abs (hstar k x' y' - hstar k x y) ->
  ExactlyRepresents (A := qv) QTop (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  move=> Hx Hy Hx' Hy' Hsp.
  set lo := Z.min (hstar k x y) (hstar k x' y').
  have Hreach v : lo <= v <= lo + 2 ^ Z.of_nat k ->
    v.[k] ∈ column k (γ[knownbits] a2) (γ[knownbits] a1).
  { move=> Hv. have [u [u' [Hu [Hu' Hb]]]] := hstar_ivt a2 a1 k x y x' y' v Hx Hx' Hy Hy' ltac:(lia).
    apply/columnP. exists u, u'. by rewrite testbit_mul_hstar Hb. }
  have Hpar := testbit_add_pow2 k lo.
  have := pow2_pos k => HT.
  apply: qv_exact_top.
  - case E: (lo.[k]).
    + rewrite -E. apply: Hreach. lia.
    + rewrite -[true]/(negb false) -E -Hpar. apply: Hreach. lia.
  - case E: (lo.[k]).
    + rewrite -[false]/(negb true) -E -Hpar. apply: Hreach. lia.
    + rewrite -E. apply: Hreach. lia.
Qed.

(** * Setting one bit, in closed form *)

Lemma hstar_setbit_l (k n : nat) (x y : Z) (c : bool) :
  hstar k (setbit_to x n c) y
  = hstar k x y + (Z.b2z c - Z.b2z x.[n]) * (if (n <=? k)%nat then row k y n else 0).
Proof.
  have H := hstar_step_l k n x y.
  rewrite -{2 3}(setbit_to_testbit x n) testbit_over_setbit_same.
  case: c; case: (x.[n]); cbn [Z.b2z]; lia.
Qed.

Lemma hstar_setbit_r (k n : nat) (x y : Z) (c : bool) :
  hstar k x (setbit_to y n c)
  = hstar k x y + (Z.b2z c - Z.b2z y.[n]) * (if (n <=? k)%nat then row k x n else 0).
Proof. by rewrite (hstar_comm k x) hstar_setbit_l (hstar_comm k y). Qed.

(** The sign of a row is its partner bit. *)
Lemma row_partner (k : nat) (y : Z) (i : nat) :
  (i <= k)%nat ->
  if y.[k - i] then row k y i < 0 else 0 <= row k y i.
Proof.
  move=> Hi. have := row_low_bounds k y i Hi. rewrite /row.
  case: (y.[k - i]); cbn [Z.b2z]; lia.
Qed.

(** * The extremes of a column

    A bit of a known-bits value is free ([QTop]) or shared by all its
    members. Bit [i] of the left operand pairs with bit [k - i] of the
    right one in column [k]. *)

Definition free (q : quadrivalent) : bool := qv_eqb q QTop.

Lemma freeP (q : quadrivalent) : reflect (q = QTop) (free q).
Proof. exact: qv_eqbP. Qed.

Lemma known_shared (kb : must0_must1) (i : nat) (x x' : Z) :
  free (kb_testbit kb i) = false ->
  x ∈ γ[knownbits] kb -> x' ∈ γ[knownbits] kb -> x.[i] = x'.[i].
Proof.
  move=> Hk /kb_gammaE Hx /kb_gammaE Hx'. move: (Hx i) (Hx' i) Hk.
  case: (kb_testbit kb i); case: (x.[i]); case: (x'.[i]); by unfold_set.
Qed.

(** Bit [i] of the left operand is in a double-unknown column pair. *)
Definition double (a2 a1 : must0_must1) (k i : nat) : bool :=
  free (kb_testbit a2 i) && free (kb_testbit a1 (k - i)).

(** The single-unknown bits of the left operand follow their known partner
    at an extreme: equal to it at the minimum, opposite at the maximum.
    [up] selects the maximum. *)
Definition follow (a2 a1 : must0_must1) (k : nat) (up : bool) (x0 y0 : Z) : Prop :=
  forall i, (i <= k)%nat -> free (kb_testbit a2 i) -> ~~ free (kb_testbit a1 (k - i)) ->
    x0.[i] = xorb up y0.[k - i].

Definition singles_follow (a2 a1 : must0_must1) (k : nat) (up : bool) (x0 y0 : Z) : Prop :=
  follow a2 a1 k up x0 y0 /\ follow a1 a2 k up y0 x0.

Definition towards (up : bool) (a b : Z) : Prop := if up then b <= a else a <= b.

Lemma towards_refl (up : bool) (a : Z) : towards up a a.
Proof. rewrite /towards. case: up; lia. Qed.

Lemma towards_trans (up : bool) (a b c : Z) :
  towards up a b -> towards up b c -> towards up a c.
Proof. rewrite /towards. case: up; lia. Qed.

(** One bit set to [xorb up p], against a row whose sign is [p]. *)
Lemma towards_setbit (up p b : bool) (h r : Z) :
  (if p then r < 0 else 0 <= r) ->
  towards up (h + (Z.b2z (xorb up p) - Z.b2z b) * r) h.
Proof. rewrite /towards. case: up; case: p; case: b; cbn [xorb negb Z.b2z]; lia. Qed.

(** Moving the single-unknown bits of the left operand to the extreme's
    choice moves [h*_k] towards that extreme, whatever the other bits are. *)
Lemma follow_towards (a2 a1 : must0_must1) (k : nat) (up : bool) (x0 y0 x y : Z) :
  x0 ∈ γ[knownbits] a2 -> x ∈ γ[knownbits] a2 ->
  y0 ∈ γ[knownbits] a1 -> y ∈ γ[knownbits] a1 ->
  follow a2 a1 k up x0 y0 ->
  towards up (hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (S k)) y) (hstar k x y).
Proof.
  move=> Hx0 Hx Hy0 Hy Hs.
  elim: (S k) => [| n IH] /=; first exact: towards_refl.
  case Hd: (double a2 a1 k n) => //=.
  apply: (towards_trans _ _ _ _ _ IH).
  rewrite hstar_setbit_l.
  set w := splice _ x x0 n.
  have Hw : w ∈ γ[knownbits] a2 by exact: splice_gamma.
  case: (Nat.leb_spec n k) => Hn; last by rewrite Z.mul_0_r Z.add_0_r; apply: towards_refl.
  case Hf: (free (kb_testbit a2 n)); last first.
  { rewrite (known_shared a2 n x0 w) ?Hf // Z.sub_diag Z.mul_0_l Z.add_0_r.
    exact: towards_refl. }
  have Hp : ~~ free (kb_testbit a1 (k - n)).
  { apply/negP => Hp. move: Hd. by rewrite /double Hf Hp. }
  have Hyp : y.[k - n] = y0.[k - n]
    by apply: (known_shared a1) => //; apply/negP/negP.
  rewrite (Hs n Hn Hf Hp) -Hyp.
  apply: towards_setbit. exact: row_partner.
Qed.

Section Extremes.
Variables (a2 a1 : must0_must1) (k : nat).

(** Both single-unknown sides, the right one by the symmetry of [h*_k]. *)
Lemma singles_towards (up : bool) (x0 y0 x y : Z) :
  x0 ∈ γ[knownbits] a2 -> y0 ∈ γ[knownbits] a1 ->
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  singles_follow a2 a1 k up x0 y0 ->
  towards up (hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (S k))
                      (splice (fun j => ~~ double a2 a1 k (k - j)) y y0 (S k)))
             (hstar k x y).
Proof.
  move=> Hx0 Hy0 Hx Hy [Hsl Hsr].
  set x' := splice _ x x0 (S k).
  have Hx' : x' ∈ γ[knownbits] a2 by exact: splice_gamma.
  apply: (towards_trans _ _ (hstar k x' y));
    last exact: (follow_towards a2 a1 k up x0 y0 x y Hx0 Hx Hy0 Hy Hsl).
  rewrite !(hstar_comm k x') (splice_ext _ (fun j => ~~ double a1 a2 k j)).
  - move=> j Hj. rewrite /double. have -> : (k - (k - j) = j)%nat by lia. by rewrite andbC.
  - exact: (follow_towards a1 a2 k up y0 x0 y x' Hy0 Hy Hx0 Hx' Hsr).
Qed.

(** ** The one double-unknown pair

    With every other bit fixed, [h*_k] over the pair [(x_i, y_(k-i))] is
    [B + s α + t β - 2^k s t], [α] and [β] in [[0, 2^k)]. *)

Definition pair_alpha (y0 : Z) (i : nat) : Z := 2 ^ Z.of_nat i * (low_bits (k - i) y0).
Definition pair_beta (x0 : Z) (i : nat) : Z := 2 ^ Z.of_nat (k - i) * (low_bits i x0).

Lemma four_corners (x0 y0 : Z) (i : nat) (s t : bool) :
  (i <= k)%nat ->
  hstar k (setbit_to x0 i s) (setbit_to y0 (k - i) t)
  = hstar k (setbit_to x0 i false) (setbit_to y0 (k - i) false)
    + Z.b2z s * pair_alpha y0 i + Z.b2z t * pair_beta x0 i
    - 2 ^ Z.of_nat k * (Z.b2z s * Z.b2z t).
Proof.
  move=> Hi.
  rewrite -{1}(setbit_to_setbit_to x0 i false s) hstar_setbit_l.
  rewrite -{1}(setbit_to_setbit_to y0 (k - i) false t) hstar_setbit_r.
  have -> : (i <=? k)%nat = true by apply/Nat.leb_le.
  have -> : (k - i <=? k)%nat = true by apply/Nat.leb_le; lia.
  rewrite !testbit_over_setbit_same /row /pair_alpha /pair_beta.
  have -> : (k - (k - i) = i)%nat by lia.
  rewrite !testbit_over_setbit_same.
  rewrite (low_bits_ext (setbit_to y0 (k - i) t) y0).
  { move=> j Hj. rewrite testbit_over_setbit_different //. lia. }
  rewrite (low_bits_ext (setbit_to x0 i false) x0).
  { move=> j Hj. rewrite testbit_over_setbit_different //. lia. }
  cbn [Z.b2z]. ring.
Qed.

(** The double pair at an extreme: equal bits, both set exactly when that
    lowers [h*_k], at the minimum; unequal bits, the one with the larger
    gain set, at the maximum. *)
Definition double_choice (up : bool) (x0 y0 : Z) (i : nat) : Prop :=
  if up then
    y0.[k - i] = negb x0.[i] /\
    x0.[i] = (pair_beta x0 i <=? pair_alpha y0 i)
  else
    y0.[k - i] = x0.[i] /\
    x0.[i] = (pair_alpha y0 i + pair_beta x0 i <=? 2 ^ Z.of_nat k).

Lemma double_towards (up : bool) (x0 y0 : Z) (i : nat) (s t : bool) :
  (i <= k)%nat -> double_choice up x0 y0 i ->
  towards up (hstar k x0 y0) (hstar k (setbit_to x0 i s) (setbit_to y0 (k - i) t)).
Proof.
  move=> Hi Hc.
  rewrite -{1}(setbit_to_testbit x0 i) -{1}(setbit_to_testbit y0 (k - i)).
  rewrite (four_corners x0 y0 i x0.[i] y0.[k - i]) //.
  rewrite (four_corners x0 y0 i s t) //.
  have Ha : 0 <= pair_alpha y0 i < 2 ^ Z.of_nat k by apply: row_low_bounds.
  have Hb : 0 <= pair_beta x0 i < 2 ^ Z.of_nat k.
  { rewrite /pair_beta. have := row_low_bounds k x0 (k - i) ltac:(lia).
    by have -> : (k - (k - i) = i)%nat by lia. }
  move: Hc. rewrite /double_choice /towards.
  set A := pair_alpha y0 i in Ha *. set B := pair_beta x0 i in Hb *.
  case: up => -[-> ->].
  - case: (Z.leb_spec B A); case: s; case: t; cbn [negb Z.b2z]; lia.
  - case: (Z.leb_spec (A + B) (2 ^ Z.of_nat k)); case: s; case: t; cbn [Z.b2z]; lia.
Qed.

End Extremes.

(** The first index below [n] where [f] holds. *)
Fixpoint first_true (f : nat -> bool) (n : nat) : option nat :=
  match n with
  | O => None
  | S n' => match first_true f n' with
            | Some i => Some i
            | None => if f n' then Some n' else None
            end
  end.

Lemma first_trueP (f : nat -> bool) (n : nat) :
  match first_true f n with
  | Some i => (i < n)%nat /\ f i
  | None => forall i, (i < n)%nat -> ~~ f i
  end.
Proof.
  elim: n => [| n IH] /=; first by move=> i; lia.
  case: (first_true f n) IH => [i [Hi Hf] | IH]; first by split => //; lia.
  case Hn: (f n); first by split => //; lia.
  move=> i Hi. case: (Nat.eq_dec i n) => [-> | Hne]; first by rewrite Hn.
  apply: IH. lia.
Qed.

Section Extreme.
Variables (a2 a1 : must0_must1) (k : nat).

(** An extreme of [h*_k] over the cube, in the bits up to [k]: the
    single-unknown bits follow their partner, and the at most one double
    pair takes its best corner. *)
Theorem hstar_extreme (up : bool) (x0 y0 : Z) :
  x0 ∈ γ[knownbits] a2 -> y0 ∈ γ[knownbits] a1 ->
  (forall i i', (i <= k)%nat -> (i' <= k)%nat ->
     double a2 a1 k i -> double a2 a1 k i' -> i = i') ->
  singles_follow a2 a1 k up x0 y0 ->
  (forall i, (i <= k)%nat -> double a2 a1 k i -> double_choice k up x0 y0 i) ->
  forall x y, x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  towards up (hstar k x0 y0) (hstar k x y).
Proof.
  move=> Hx0 Hy0 Hone Hs Hd x y Hx Hy.
  apply: (towards_trans _ _ _ _ _ (singles_towards a2 a1 k up x0 y0 x y Hx0 Hy0 Hx Hy Hs)).
  have := first_trueP (double a2 a1 k) (S k).
  case: (first_true _ _) => [i [Hi Hdi] | Hnone].
  - have Hik : (i <= k)%nat by lia.
    suff -> : hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (S k)) (splice (fun j => ~~ double a2 a1 k (k - j)) y y0 (S k))
            = hstar k (setbit_to x0 i x.[i]) (setbit_to y0 (k - i) y.[k - i])
      by exact: (double_towards k up x0 y0 i _ _ Hik (Hd i Hik Hdi)).
    apply: hstar_ext => p Hp.
    + rewrite testbit_splice.
      have -> : (p <? S k)%nat = true by apply/Nat.ltb_lt; lia.
      case: (Nat.eq_dec i p) => [<- | Hne].
      * by rewrite Hdi testbit_over_setbit_same.
      * rewrite testbit_over_setbit_different //.
        case Hdp: (double a2 a1 k p) => //=.
        by have := Hone i p Hik Hp Hdi Hdp.
    + rewrite testbit_splice.
      have -> : (p <? S k)%nat = true by apply/Nat.ltb_lt; lia.
      case: (Nat.eq_dec (k - i) p) => [<- | Hne].
      * have -> : (k - (k - i) = i)%nat by lia.
        by rewrite Hdi testbit_over_setbit_same.
      * rewrite testbit_over_setbit_different //.
        case Hdp: (double a2 a1 k (k - p)) => //=.
        have := Hone i (k - p)%nat Hik ltac:(lia) Hdi Hdp. lia.
  - suff -> : hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (S k)) (splice (fun j => ~~ double a2 a1 k (k - j)) y y0 (S k))
            = hstar k x0 y0 by exact: towards_refl.
    apply: hstar_ext => p Hp.
    + rewrite testbit_splice.
      have -> : (p <? S k)%nat = true by apply/Nat.ltb_lt; lia.
      by rewrite (negbTE (Hnone p ltac:(lia))).
    + rewrite testbit_splice.
      have -> : (p <? S k)%nat = true by apply/Nat.ltb_lt; lia.
      by rewrite (negbTE (Hnone (k - p)%nat ltac:(lia))).
Qed.

(** ** Two double-unknown pairs

    For pairs [(i, k - i)] and [(i', k - i')], [i < i'], flipping the two
    outer bits [x_i'] and [y_(k-i)] moves [h*_k] by [R] when the inner bits
    [x_i], [y_(k-i')] are 0 and by [R - 2^(k+1)] when they are 1: one of the
    two moves spans a whole block. *)
Theorem hstar_two_doubles (i i' : nat) (x y : Z) :
  (i < i')%nat -> (i' <= k)%nat ->
  double a2 a1 k i -> double a2 a1 k i' ->
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  exists x0 y0 x1 y1,
    x0 ∈ γ[knownbits] a2 /\ y0 ∈ γ[knownbits] a1 /\
    x1 ∈ γ[knownbits] a2 /\ y1 ∈ γ[knownbits] a1 /\
    2 ^ Z.of_nat k <= Z.abs (hstar k x1 y1 - hstar k x0 y0).
Proof.
  move=> Hii' Hi' /andP [/freeP Hx2 /freeP Hy2] /andP [/freeP Hx2' /freeP Hy2'] Hx Hy.
  pose X c o := setbit_to (setbit_to x i c) i' o.
  pose Y c o := setbit_to (setbit_to y (k - i') c) (k - i) o.
  have HX c o : X c o ∈ γ[knownbits] a2.
  { by apply: kb_gamma_set_free_bit => //; apply: kb_gamma_set_free_bit. }
  have HY c o : Y c o ∈ γ[knownbits] a1.
  { by apply: kb_gamma_set_free_bit => //; apply: kb_gamma_set_free_bit. }
  pose R := 2 ^ Z.of_nat i' * (low_bits (k - i') y)
            + 2 ^ Z.of_nat (k - i) * (low_bits i x).
  have HR : 0 <= R.
  { have := ZBitSeq.low_bits_bounds (k - i') (x := y). have := ZBitSeq.low_bits_bounds i (x := x).
    have := pow2_pos i'. have := pow2_pos (k - i). nia. }
  have Hmove c : hstar k (X c true) (Y c true) - hstar k (X c false) (Y c false)
                 = R - 2 ^ Z.of_nat (S k) * Z.b2z c.
  { have EX : X c true = setbit_to (X c false) i' true by rewrite /X setbit_to_setbit_to.
    have EY : Y c true = setbit_to (Y c false) (k - i) true by rewrite /Y setbit_to_setbit_to.
    rewrite EX hstar_setbit_l EY hstar_setbit_r -EY.
    have -> : (i' <=? k)%nat = true by apply/Nat.leb_le.
    have -> : (k - i <=? k)%nat = true by apply/Nat.leb_le; lia.
    rewrite /X /Y /row !testbit_over_setbit_same.
    have -> : (k - (k - i) = i)%nat by lia.
    have -> : (setbit_to (setbit_to x i c) i' false).[i] = c.
    { rewrite testbit_over_setbit_different; [lia | exact: testbit_over_setbit_same]. }
    have -> : (setbit_to (setbit_to y (k - i') c) (k - i) true).[k - i'] = c.
    { rewrite testbit_over_setbit_different; [lia | exact: testbit_over_setbit_same]. }
    rewrite (low_bits_ext (setbit_to (setbit_to y (k - i') c) (k - i) true) y).
    { move=> p Hp. rewrite !testbit_over_setbit_different //; lia. }
    rewrite (low_bits_ext (setbit_to (setbit_to x i c) i' false) x).
    { move=> p Hp. rewrite !testbit_over_setbit_different //; lia. }
    rewrite pow2_S /R. cbn [Z.b2z]. ring. }
  have HT := pow2_pos k. rewrite pow2_S in Hmove.
  case: (Z.le_gt_cases (2 ^ Z.of_nat k) R) => HRk.
  - exists (X false false), (Y false false), (X false true), (Y false true).
    do 4 (split => //). have := Hmove false. cbn [Z.b2z]. lia.
  - exists (X true false), (Y true false), (X true true), (Y true true).
    do 4 (split => //). have := Hmove true. cbn [Z.b2z]. lia.
Qed.

End Extreme.

