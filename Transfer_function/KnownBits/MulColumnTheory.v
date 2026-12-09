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
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import ZTheory KnownBits KnownBitsTheory.

(** Proofs read bits as 0/1; statements spell out [Z.b2z]. *)
#[local] Coercion Z.b2z : bool >-> Z.

Open Scope Z_scope.

(** * Bits as integers *)

(** Sums over the indices below a number of bits: [n] counts the terms. *)
Definition isum (n : InBits.t) (f : InBits.t -> Z) : Z :=
  Σ_(i < InBits.to_nat n) f (InBits.of_nat i).

Module ISum.

  Lemma ext (n : InBits.t) (f g : InBits.t -> Z) :
    (forall i, InBits.lt i n -> f i = g i) -> isum n f = isum n g.
  Proof. move=> H. apply: ZSum.ext => i Hi. apply: H. lia. Qed.

  Lemma add (n : InBits.t) (f g : InBits.t -> Z) :
    isum n (fun i => f i + g i) = isum n f + isum n g.
  Proof. by rewrite /isum ZSum.add. Qed.

  Lemma sub (n : InBits.t) (f g : InBits.t -> Z) :
    isum n (fun i => f i - g i) = isum n f - isum n g.
  Proof. by rewrite /isum ZSum.sub. Qed.

  Lemma scale (n : InBits.t) (c : Z) (f : InBits.t -> Z) :
    isum n (fun i => c * f i) = c * isum n f.
  Proof. by rewrite /isum ZSum.scale. Qed.

  Lemma zero (n : InBits.t) (f : InBits.t -> Z) :
    (forall i, InBits.lt i n -> f i = 0) -> isum n f = 0.
  Proof. move=> H. apply: ZSum.zero => i Hi. apply: H. lia. Qed.

  Lemma single (n t : InBits.t) (f : InBits.t -> Z) :
    InBits.lt t n -> (forall i, InBits.lt i n -> i <> t -> f i = 0) -> isum n f = f t.
  Proof.
    move=> Ht H.
    transitivity ((fun i => f (InBits.of_nat i)) (InBits.to_nat t));
      last by rewrite /= InBits.of_nat_to_nat.
    apply: ZSum.single; first lia.
    move=> i Hi Hne. apply: H; lia.
  Qed.

  Lemma divide (M : Z) (n : InBits.t) (f : InBits.t -> Z) :
    (forall i, InBits.lt i n -> (M | f i)) -> (M | isum n f).
  Proof. move=> H. apply: ZSum.divide => i Hi. apply: H. lia. Qed.

  Lemma zero_terms (f : InBits.t -> Z) : isum InBits.zero f = 0.
  Proof. by []. Qed.

  Lemma succ (n : InBits.t) (f : InBits.t -> Z) :
    isum (InBits.succ n) f = isum n f + f n.
  Proof. by rewrite /isum InBits.to_nat_succ /= InBits.of_nat_to_nat. Qed.

  Lemma rev (n : InBits.t) (f : InBits.t -> Z) :
    isum (InBits.succ n) f = isum (InBits.succ n) (fun i => f (tsub n i)).
  Proof.
    rewrite /isum ZSum.rev. apply: ZSum.ext => i Hi. congr f. lia.
  Qed.

  (** A residue is the sum of its bits. *)
  Lemma bits (m : InBits.t) (x : Z) :
    isum m (fun i => Z.b2z x.[i] * ZInBits.pow2 i) = low_bits m x.
  Proof. by rewrite /isum ZBitSeq.zsum_bits InBits.of_nat_to_nat. Qed.

  Lemma shift (n : InBits.t) (f : InBits.t -> Z) :
    isum (InBits.succ n) f = f InBits.zero + isum n (fun i => f (InBits.succ i)).
  Proof.
    rewrite /isum InBits.to_nat_succ ZSum.shift. congr (_ + _).
    apply: ZSum.ext => i _. by rewrite InBits.of_nat_S.
  Qed.

  Lemma split (n m : InBits.t) (f : InBits.t -> Z) :
    isum (InBits.add n m) f = isum n f + isum m (fun i => f (InBits.add n i)).
  Proof.
    rewrite /isum.
    have -> : InBits.to_nat (InBits.add n m) = (InBits.to_nat n + InBits.to_nat m)%nat by lia.
    rewrite ZSum.split. congr (_ + _). apply: ZSum.ext => i _. congr f. lia.
  Qed.

  Lemma le (n : InBits.t) (f g : InBits.t -> Z) :
    (forall i, InBits.lt i n -> f i <= g i) -> isum n f <= isum n g.
  Proof. move=> H. apply: ZSum.le => i Hi. apply: H. lia. Qed.

End ISum.

(** Setting bit [t] adds [2^t] to every residue that sees it. *)
Lemma low_bits_setbit (y : Z) (t m : InBits.t) :
  y.[t] = false ->
  low_bits m (setbit_to y t true)
  = low_bits m y + (if InBits.ltb t m then ZInBits.pow2 t else 0).
Proof.
  move=> Hy. rewrite -!ISum.bits.
  case: (InBits.ltP t m) => Htm.
  - rewrite (ISum.ext _ _ (fun i => y.[i] * ZInBits.pow2 i
                                    + (if InBits.eqb i t then ZInBits.pow2 t else 0))).
    + move=> i Hi. case: (InBits.eqP i t) => [-> | Hne].
      * rewrite testbit_over_setbit_same Hy; cbn [Z.b2z]. ring.
      * rewrite testbit_over_setbit_different; [lia | lia].
    + rewrite ISum.add. congr (_ + _).
      rewrite (ISum.single _ t) //; first by move=> i _ Hne; case: (InBits.eqP i t) => //.
      cbv beta. by have -> : InBits.eqb t t = true by apply/InBits.eqP.
  - rewrite Z.add_0_r. apply: ISum.ext => i Hi. rewrite testbit_over_setbit_different //. lia.
Qed.

(** * The signed column polynomial

    Row [i] of [h*_k] is what bit [i] of the left operand contributes:
    the low [k-i] bits of [y] at weight [2^i], minus the column-[k] partner
    [y_{k-i}] at weight [2^k]. *)

Definition row (k : InBits.t) (y : Z) (i : InBits.t) : Z :=
  ZInBits.pow2 i * (low_bits (tsub k i) y)
  - ZInBits.pow2 k * Z.b2z y.[tsub k i].

Definition hstar (k : InBits.t) (x y : Z) : Z :=
  isum (InBits.succ k) (fun i => Z.b2z x.[i] * row k y i).

Lemma row_bounds (k : InBits.t) (y : Z) (i : InBits.t) :
  InBits.le i k -> - ZInBits.pow2 k <= row k y i < ZInBits.pow2 k.
Proof.
  move=> Hi. rewrite /row.
  have := ZBitSeq.low_bits_bounds (tsub k i) (x := y). have := b2z_bounds y.[tsub k i].
  have E := pow2_split i k Hi.
  have := ZInBits.pow2_pos i. have := ZInBits.pow2_pos (tsub k i). nia.
Qed.

(** The low part of a row is non-negative and below [2^k]. *)
Lemma row_low_bounds (k : InBits.t) (y : Z) (i : InBits.t) :
  InBits.le i k ->
  0 <= ZInBits.pow2 i * (low_bits (tsub k i) y) < ZInBits.pow2 k.
Proof.
  move=> Hi. have := ZBitSeq.low_bits_bounds (tsub k i) (x := y).
  have E := pow2_split i k Hi.
  have := ZInBits.pow2_pos i. nia.
Qed.

Lemma hstar_ext (k : InBits.t) (x x' y y' : Z) :
  (forall i, InBits.le i k -> x.[i] = x'.[i]) ->
  (forall i, InBits.le i k -> y.[i] = y'.[i]) ->
  hstar k x y = hstar k x' y'.
Proof.
  move=> Hx Hy. apply: ISum.ext => i Hi.
  have Hb : x.[i] = x'.[i] by apply: Hx; lia.
  have Hm : low_bits (tsub k i) y = low_bits (tsub k i) y'
    by apply: low_bits_ext => j Hj; apply: Hy; lia.
  have Hp : y.[tsub k i] = y'.[tsub k i] by apply: Hy; lia.
  by rewrite /row Hb Hm Hp.
Qed.

(** Column [j] of [x * y]: the pairs [x_i y_(j-i)]. *)
Definition col (j : InBits.t) (x y : Z) : Z :=
  isum (InBits.succ j) (fun i => Z.b2z x.[i] * Z.b2z y.[tsub j i]).

Lemma col_comm (j : InBits.t) (x y : Z) : col j x y = col j y x.
Proof.
  rewrite /col ISum.rev. apply: ISum.ext => i Hi.
  have -> : tsub j (tsub j i) = i by lia. ring.
Qed.

(** [h*_k] is the columns below [k] minus [2^k] times column [k]. *)
Lemma hstar_columns (k : InBits.t) (x y : Z) :
  hstar k x y
  = isum k (fun c => ZInBits.pow2 c * col c x y) - ZInBits.pow2 k * col k x y.
Proof.
  have Ht (m : InBits.t) : low_bits (tsub m m) y = 0
    by rewrite (_ : tsub m m = InBits.zero); [lia | exact: ZBitSeq.low_bits_0].
  have Hlow : forall k, isum (InBits.succ k) (fun i => x.[i] * (ZInBits.pow2 i * (low_bits (tsub k i) y)))
                        = isum k (fun c => ZInBits.pow2 c * col c x y).
  { elim/InBits.ind=> [| n IH].
    - rewrite ISum.succ !ISum.zero_terms Ht. ring.
    - rewrite (ISum.succ (InBits.succ n)) (ISum.succ n (fun c => ZInBits.pow2 c * col c x y)) -IH.
      rewrite Ht !Z.mul_0_r Z.add_0_r.
      rewrite (ISum.ext _ _ (fun i => x.[i] * (ZInBits.pow2 i * (low_bits (tsub n i) y))
                                      + ZInBits.pow2 n * (x.[i] * y.[tsub n i]))).
      { move=> i Hi. have -> : tsub (InBits.succ n) i = InBits.succ (tsub n i) by lia.
        rewrite ZBitSeq.low_bits_S (pow2_split i n); first lia. ring. }
      rewrite ISum.add ISum.scale. reflexivity. }
  rewrite /hstar /row -(Hlow k) /col -ISum.scale -ISum.sub.
  apply: ISum.ext => i Hi. ring.
Qed.

Lemma hstar_comm (k : InBits.t) (x y : Z) : hstar k x y = hstar k y x.
Proof.
  rewrite !hstar_columns (ISum.ext _ _ (fun c => ZInBits.pow2 c * col c y x)).
  - move=> c _. by rewrite col_comm.
  - by rewrite col_comm.
Qed.

(** ** One-bit steps, in closed form *)

Lemma hstar_step_l (k t : InBits.t) (x y : Z) :
  hstar k (setbit_to x t true) y - hstar k (setbit_to x t false) y
  = if InBits.leb t k then row k y t else 0.
Proof.
  rewrite /hstar -ISum.sub.
  case: (InBits.leP t k) => Htk.
  - have Hs : InBits.lt t (InBits.succ k) by lia.
    rewrite (ISum.single _ t _ Hs).
    + move=> i _ Hne. rewrite !testbit_over_setbit_different; [lia | lia | lia].
    + rewrite !testbit_over_setbit_same. cbn [Z.b2z]. ring.
  - rewrite ISum.zero //. move=> i Hi. rewrite !testbit_over_setbit_different; [lia | lia | lia].
Qed.

(** ** Congruence with the product *)

(** [2^i y] and row [i] agree modulo [2^(k+1)]: the partner bit is worth
    [+2^k] in one and [-2^k] in the other. *)
Lemma row_congr (k : InBits.t) (y : Z) (i : InBits.t) :
  InBits.le i k ->
  (ZInBits.pow2 (InBits.succ k) | ZInBits.pow2 i * y - row k y i).
Proof.
  move=> Hi. rewrite /row.
  have Ek := pow2_split i k Hi.
  have Ey := Z.div_mod y (ZInBits.pow2 (InBits.succ (tsub k i)))
    (Z.neq_sym _ _ (Z.lt_neq _ _ (ZInBits.pow2_pos _))).
  rewrite -low_bits_mod_pow2 ZBitSeq.low_bits_S !pow2S in Ey.
  rewrite pow2S.
  set q := y / _ in Ey. set r := low_bits _ y in Ey |- *. set b := y.[tsub k i] in Ey |- *.
  exists (q + b). rewrite Ek {1}Ey. ring.
Qed.

Lemma hstar_congr (k : InBits.t) (x y : Z) :
  (ZInBits.pow2 (InBits.succ k) | x * y - hstar k x y).
Proof.
  have Ex := Z.div_mod x (ZInBits.pow2 (InBits.succ k)) (Z.neq_sym _ _ (Z.lt_neq _ _ (ZInBits.pow2_pos _))).
  rewrite -low_bits_mod_pow2 -ISum.bits in Ex.
  have -> : x * y - hstar k x y
    = ZInBits.pow2 (InBits.succ k) * (x / ZInBits.pow2 (InBits.succ k)) * y
      + isum (InBits.succ k) (fun i => x.[i] * (ZInBits.pow2 i * y - row k y i)).
  { rewrite {1}Ex /hstar.
    rewrite (ISum.ext _ (fun i => x.[i] * (ZInBits.pow2 i * y - row k y i))
                        (fun i => y * (x.[i] * ZInBits.pow2 i) - x.[i] * row k y i));
      first by move=> i _; ring.
    rewrite ISum.sub ISum.scale. ring. }
  apply: Z.divide_add_r.
  - apply: Z.divide_mul_l. exact: Z.divide_factor_l.
  - apply: ISum.divide => i Hi. apply: Z.divide_mul_r. apply: row_congr. lia.
Qed.

Lemma testbit_congr (k : InBits.t) (a b : Z) :
  (ZInBits.pow2 (InBits.succ k) | a - b) -> a.[k] = b.[k].
Proof.
  move=> [q Hq].
  have Hab : low_bits (InBits.succ k) a = low_bits (InBits.succ k) b.
  { have -> : a = b + ZInBits.pow2 (InBits.succ k) * q by lia.
    exact: ZBitSeq.low_bits_add_mul. }
  have Lo c : (low_bits (InBits.succ k) c).[k] = c.[k]
    by apply: ZBitSeq.low_bits_lt; lia.
  by rewrite -Lo Hab Lo.
Qed.

Lemma testbit_mul_hstar (k : InBits.t) (x y : Z) :
  (x * y).[k] = (hstar k x y).[k].
Proof. apply: testbit_congr. exact: hstar_congr. Qed.

(** * Blocks *)

Lemma testbit_add_pow2 (k : InBits.t) (v : Z) :
  (v + ZInBits.pow2 k).[k] = negb v.[k].
Proof. by have := testbit_add_pow2_odd v 1 k eq_refl; rewrite Z.mul_1_r. Qed.

(** A step of at most [2^k] cannot jump over a whole block. *)
Lemma testbit_between (k : InBits.t) (a b v : Z) :
  a <= v <= b -> b - a <= ZInBits.pow2 k ->
  a.[k] = v.[k] \/ b.[k] = v.[k].
Proof.
  move=> Hv Hab. have HT := ZInBits.pow2_pos k. set T := ZInBits.pow2 k in HT Hab *.
  rewrite !ZBitSeq.odd_div -/T.
  have H1 : a / T <= v / T by apply: Z.div_le_mono; lia.
  have H2 : v / T <= b / T by apply: Z.div_le_mono; lia.
  have H3 : b / T <= a / T + 1.
  { have -> : a / T + 1 = (a + 1 * T) / T by rewrite Z.div_add; lia.
    apply: Z.div_le_mono; lia. }
  case: (Z.eq_dec (a / T) (v / T)) => [-> | Hne]; first by left.
  right. by have -> : b / T = v / T by lia.
Qed.

Lemma testbit_between_abs (k : InBits.t) (a b v : Z) :
  Z.min a b <= v <= Z.max a b -> Z.abs (b - a) <= ZInBits.pow2 k ->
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
Definition splice (keep : InBits.t -> bool) (z z' : Z) (n : InBits.t) : Z :=
  InBits.for_up n (fun i acc => if keep i then setbit_to acc i z'.[i] else acc) z.

Lemma splice_zero (keep : InBits.t -> bool) (z z' : Z) :
  splice keep z z' InBits.zero = z.
Proof. by rewrite /splice InBits.for_up_zero. Qed.

Lemma splice_succ (keep : InBits.t -> bool) (z z' : Z) (n : InBits.t) :
  splice keep z z' (InBits.succ n)
  = if keep n then setbit_to (splice keep z z' n) n z'.[n] else splice keep z z' n.
Proof. by rewrite /splice InBits.for_up_succ. Qed.

Lemma testbit_splice (keep : InBits.t -> bool) (z z' : Z) (n i : InBits.t) :
  (splice keep z z' n).[i]
  = if InBits.ltb i n && keep i then z'.[i] else z.[i].
Proof.
  elim/InBits.ind: n i => [| n IH] i.
  - by rewrite splice_zero; InBits.decide_lia.
  - rewrite splice_succ. case: (InBits.eq_dec n i) => [<- | Hne].
    + InBits.decide_lia. case Hk: (keep n) => /=; first exact: testbit_over_setbit_same.
      by rewrite IH; InBits.decide_lia.
    + have -> : InBits.ltb i (InBits.succ n) = InBits.ltb i n
        by case: (InBits.ltP i (InBits.succ n)); case: (InBits.ltP i n) => //; lia.
      case: (keep n); rewrite ?testbit_over_setbit_different //.
Qed.

Lemma splice_gamma (kb : must0_must1) (keep : InBits.t -> bool) (z z' : Z) (n : InBits.t) :
  z ∈ γ[knownbits] kb -> z' ∈ γ[knownbits] kb -> splice keep z z' n ∈ γ[knownbits] kb.
Proof.
  move=> /kb_gammaE Hz /kb_gammaE Hz'. apply/kb_gammaE => i.
  rewrite testbit_splice. by case: (_ && _).
Qed.

Lemma splice_ext (keep keep' : InBits.t -> bool) (z z' : Z) (n : InBits.t) :
  (forall i, InBits.lt i n -> keep i = keep' i) -> splice keep z z' n = splice keep' z z' n.
Proof.
  elim/InBits.ind: n => [| n IH] H; first by rewrite !splice_zero.
  rewrite !splice_succ (H n ltac:(lia)) IH // => i Hi. apply: H. lia.
Qed.

(** Every block between the values of [g] at two members of [γ kb] is
    reached, as long as one bit moves [g] by at most [2^k] and [g] reads
    only the bits up to [k]. *)
Lemma kb_ivt (kb : must0_must1) (g : Z -> Z) (k : InBits.t)
  (Hstep : forall z i, Z.abs (g (setbit_to z i true) - g (setbit_to z i false))
                         <= ZInBits.pow2 k)
  (Hloc : forall z z', (forall i, InBits.le i k -> z.[i] = z'.[i]) -> g z = g z')
  (z z' v : Z) :
  z ∈ γ[knownbits] kb -> z' ∈ γ[knownbits] kb ->
  Z.min (g z) (g z') <= v <= Z.max (g z) (g z') ->
  exists u, u ∈ γ[knownbits] kb /\ (g u).[k] = v.[k].
Proof.
  move=> Hz Hz' Hv.
  have Hend : g (splice xpredT z z' (InBits.succ k)) = g z'.
  { apply: Hloc => i Hi. rewrite testbit_splice. by InBits.decide_lia. }
  have HP := ZInBits.pow2_pos k.
  rewrite -Hend in Hv. move: v Hv. elim/InBits.ind: (InBits.succ k) => [| n IH] v' Hv'.
  - exists z. split => //. by have -> : v' = g z by rewrite splice_zero in Hv'; lia.
  - have Hw : splice xpredT z z' n ∈ γ[knownbits] kb by exact: splice_gamma.
    have Hw' : splice xpredT z z' (InBits.succ n) ∈ γ[knownbits] kb by exact: splice_gamma.
    have Hd : Z.abs (g (splice xpredT z z' (InBits.succ n)) - g (splice xpredT z z' n))
              <= ZInBits.pow2 k.
    { rewrite splice_succ /=. set w := splice xpredT z z' n.
      have := Hstep w n. have Ew := f_equal g (setbit_to_testbit w n).
      move: Ew. case: (z'.[n]); case: (w.[n]); lia. }
    have [H | H] : Z.min (g z) (g (splice xpredT z z' n)) <= v' <= Z.max (g z) (g (splice xpredT z z' n))
      \/ Z.min (g (splice xpredT z z' n)) (g (splice xpredT z z' (InBits.succ n))) <= v'
           <= Z.max (g (splice xpredT z z' n)) (g (splice xpredT z z' (InBits.succ n))) by lia.
    + exact: IH.
    + have [Ha | Hb] := testbit_between_abs k _ _ _ H Hd.
      * by exists (splice xpredT z z' n).
      * by exists (splice xpredT z z' (InBits.succ n)).
Qed.

Lemma hstar_ivt_l (kb : must0_must1) (k : InBits.t) (y x x' v : Z) :
  x ∈ γ[knownbits] kb -> x' ∈ γ[knownbits] kb ->
  Z.min (hstar k x y) (hstar k x' y) <= v <= Z.max (hstar k x y) (hstar k x' y) ->
  exists u, u ∈ γ[knownbits] kb /\ (hstar k u y).[k] = v.[k].
Proof.
  apply: kb_ivt.
  - move=> z i. rewrite hstar_step_l.
    case: (InBits.leP i k) => Hi; last by have := ZInBits.pow2_pos k; lia.
    have := row_bounds k y i Hi. lia.
  - move=> z z' H. by apply: hstar_ext.
Qed.

Lemma hstar_ivt_r (kb : must0_must1) (k : InBits.t) (x y y' v : Z) :
  y ∈ γ[knownbits] kb -> y' ∈ γ[knownbits] kb ->
  Z.min (hstar k x y) (hstar k x y') <= v <= Z.max (hstar k x y) (hstar k x y') ->
  exists u, u ∈ γ[knownbits] kb /\ (hstar k x u).[k] = v.[k].
Proof.
  rewrite !(hstar_comm k x) => Hy Hy' Hv.
  have [u [Hu Hb]] := hstar_ivt_l kb k x y y' v Hy Hy' Hv.
  by exists u; rewrite hstar_comm.
Qed.

Lemma hstar_ivt (a2 a1 : must0_must1) (k : InBits.t) (x y x' y' v : Z) :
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
Definition column (k : InBits.t) (S2 S1 : ℘ Z) : ℘ bool :=
  collecting_forward (fun v => v.[k]) (collecting_binary_forward Z.mul S2 S1).

Lemma columnP (k : InBits.t) (S2 S1 : ℘ Z) (c : bool) :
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
Definition block_qv (k : InBits.t) (lo hi : Z) : quadrivalent :=
  if lo / ZInBits.pow2 k =? hi / ZInBits.pow2 k then
    Quadrivalent.singleton lo.[k]
  else QTop.

Theorem column_exact_extremes (a2 a1 : must0_must1) (k : InBits.t) (x0 y0 x1 y1 : Z) :
  x0 ∈ γ[knownbits] a2 -> y0 ∈ γ[knownbits] a1 ->
  x1 ∈ γ[knownbits] a2 -> y1 ∈ γ[knownbits] a1 ->
  (forall x y, x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
     hstar k x0 y0 <= hstar k x y <= hstar k x1 y1) ->
  ExactlyRepresents (A := qv) (block_qv k (hstar k x0 y0) (hstar k x1 y1))
    (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  move=> Hx0 Hy0 Hx1 Hy1 Hext.
  set lo := hstar k x0 y0. set hi := hstar k x1 y1.
  have HT := ZInBits.pow2_pos k. set T := ZInBits.pow2 k in HT *.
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
Theorem column_exact_spread (a2 a1 : must0_must1) (k : InBits.t) (x y x' y' : Z) :
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  x' ∈ γ[knownbits] a2 -> y' ∈ γ[knownbits] a1 ->
  ZInBits.pow2 k <= Z.abs (hstar k x' y' - hstar k x y) ->
  ExactlyRepresents (A := qv) QTop (column k (γ[knownbits] a2) (γ[knownbits] a1)).
Proof.
  move=> Hx Hy Hx' Hy' Hsp.
  set lo := Z.min (hstar k x y) (hstar k x' y').
  have Hreach v : lo <= v <= lo + ZInBits.pow2 k ->
    v.[k] ∈ column k (γ[knownbits] a2) (γ[knownbits] a1).
  { move=> Hv. have [u [u' [Hu [Hu' Hb]]]] := hstar_ivt a2 a1 k x y x' y' v Hx Hx' Hy Hy' ltac:(lia).
    apply/columnP. exists u, u'. by rewrite testbit_mul_hstar Hb. }
  have Hpar := testbit_add_pow2 k lo.
  have := ZInBits.pow2_pos k => HT.
  apply: qv_exact_top.
  - case E: (lo.[k]).
    + rewrite -E. apply: Hreach. lia.
    + rewrite -[true]/(negb false) -E -Hpar. apply: Hreach. lia.
  - case E: (lo.[k]).
    + rewrite -[false]/(negb true) -E -Hpar. apply: Hreach. lia.
    + rewrite -E. apply: Hreach. lia.
Qed.

(** * Setting one bit, in closed form *)

Lemma hstar_setbit_l (k n : InBits.t) (x y : Z) (c : bool) :
  hstar k (setbit_to x n c) y
  = hstar k x y + (Z.b2z c - Z.b2z x.[n]) * (if InBits.leb n k then row k y n else 0).
Proof.
  have H := hstar_step_l k n x y.
  rewrite -{2 3}(setbit_to_testbit x n) testbit_over_setbit_same.
  case: c; case: (x.[n]); cbn [Z.b2z]; lia.
Qed.

Lemma hstar_setbit_r (k n : InBits.t) (x y : Z) (c : bool) :
  hstar k x (setbit_to y n c)
  = hstar k x y + (Z.b2z c - Z.b2z y.[n]) * (if InBits.leb n k then row k x n else 0).
Proof. by rewrite (hstar_comm k x) hstar_setbit_l (hstar_comm k y). Qed.

(** The sign of a row is its partner bit. *)
Lemma row_partner (k : InBits.t) (y : Z) (i : InBits.t) :
  InBits.le i k ->
  if y.[tsub k i] then row k y i < 0 else 0 <= row k y i.
Proof.
  move=> Hi. have := row_low_bounds k y i Hi. rewrite /row.
  case: (y.[tsub k i]); cbn [Z.b2z]; lia.
Qed.

(** * The extremes of a column

    A bit of a known-bits value is free ([QTop]) or shared by all its
    members. Bit [i] of the left operand pairs with bit [k - i] of the
    right one in column [k]. *)

Definition free (q : quadrivalent) : bool := qv_eqb q QTop.

Lemma freeP (q : quadrivalent) : reflect (q = QTop) (free q).
Proof. exact: qv_eqbP. Qed.

Lemma known_shared (kb : must0_must1) (i : InBits.t) (x x' : Z) :
  free (kb_testbit kb i) = false ->
  x ∈ γ[knownbits] kb -> x' ∈ γ[knownbits] kb -> x.[i] = x'.[i].
Proof.
  move=> Hk /kb_gammaE Hx /kb_gammaE Hx'. move: (Hx i) (Hx' i) Hk.
  case: (kb_testbit kb i); case: (x.[i]); case: (x'.[i]); by unfold_set.
Qed.

(** Bit [i] of the left operand is in a double-unknown column pair. *)
Definition double (a2 a1 : must0_must1) (k i : InBits.t) : bool :=
  free (kb_testbit a2 i) && free (kb_testbit a1 (tsub k i)).

(** The single-unknown bits of the left operand follow their known partner
    at an extreme: equal to it at the minimum, opposite at the maximum.
    [up] selects the maximum. *)
Definition follow (a2 a1 : must0_must1) (k : InBits.t) (up : bool) (x0 y0 : Z) : Prop :=
  forall i, InBits.le i k -> free (kb_testbit a2 i) -> ~~ free (kb_testbit a1 (tsub k i)) ->
    x0.[i] = xorb up y0.[tsub k i].

Definition singles_follow (a2 a1 : must0_must1) (k : InBits.t) (up : bool) (x0 y0 : Z) : Prop :=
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
Lemma follow_towards (a2 a1 : must0_must1) (k : InBits.t) (up : bool) (x0 y0 x y : Z) :
  x0 ∈ γ[knownbits] a2 -> x ∈ γ[knownbits] a2 ->
  y0 ∈ γ[knownbits] a1 -> y ∈ γ[knownbits] a1 ->
  follow a2 a1 k up x0 y0 ->
  towards up (hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (InBits.succ k)) y) (hstar k x y).
Proof.
  move=> Hx0 Hx Hy0 Hy Hs.
  elim/InBits.ind: (InBits.succ k) => [| n IH].
  - rewrite splice_zero. exact: towards_refl.
  - rewrite splice_succ. case Hd: (double a2 a1 k n) => /=; first exact: IH.
    apply: (towards_trans _ _ _ _ _ IH).
    rewrite hstar_setbit_l.
    set w := splice _ x x0 n.
    have Hw : w ∈ γ[knownbits] a2 by exact: splice_gamma.
    case: (InBits.leP n k) => Hn; last by rewrite Z.mul_0_r Z.add_0_r; apply: towards_refl.
    case Hf: (free (kb_testbit a2 n)); last first.
    { rewrite (known_shared a2 n x0 w) ?Hf // Z.sub_diag Z.mul_0_l Z.add_0_r.
      exact: towards_refl. }
    have Hp : ~~ free (kb_testbit a1 (tsub k n)).
    { apply/negP => Hp. move: Hd. by rewrite /double Hf Hp. }
    have Hyp : y.[tsub k n] = y0.[tsub k n]
      by apply: (known_shared a1) => //; apply/negP/negP.
    rewrite (Hs n Hn Hf Hp) -Hyp.
    apply: towards_setbit. exact: row_partner.
Qed.

Section Extremes.
Variables (a2 a1 : must0_must1) (k : InBits.t).

(** Both single-unknown sides, the right one by the symmetry of [h*_k]. *)
Lemma singles_towards (up : bool) (x0 y0 x y : Z) :
  x0 ∈ γ[knownbits] a2 -> y0 ∈ γ[knownbits] a1 ->
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  singles_follow a2 a1 k up x0 y0 ->
  towards up (hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (InBits.succ k))
                      (splice (fun j => ~~ double a2 a1 k (tsub k j)) y y0 (InBits.succ k)))
             (hstar k x y).
Proof.
  move=> Hx0 Hy0 Hx Hy [Hsl Hsr].
  set x' := splice _ x x0 (InBits.succ k).
  have Hx' : x' ∈ γ[knownbits] a2 by exact: splice_gamma.
  apply: (towards_trans _ _ (hstar k x' y));
    last exact: (follow_towards a2 a1 k up x0 y0 x y Hx0 Hx Hy0 Hy Hsl).
  rewrite !(hstar_comm k x') (splice_ext _ (fun j => ~~ double a1 a2 k j)).
  - move=> j Hj. rewrite /double. have -> : tsub k (tsub k j) = j by lia. by rewrite andbC.
  - exact: (follow_towards a1 a2 k up y0 x0 y x' Hy0 Hy Hx0 Hx' Hsr).
Qed.

(** ** The one double-unknown pair

    With every other bit fixed, [h*_k] over the pair [(x_i, y_(k-i))] is
    [B + s α + t β - 2^k s t], [α] and [β] in [[0, 2^k)]. *)

Definition pair_alpha (y0 : Z) (i : InBits.t) : Z :=
  ZInBits.pow2 i * (low_bits (tsub k i) y0).
Definition pair_beta (x0 : Z) (i : InBits.t) : Z :=
  ZInBits.pow2 (tsub k i) * (low_bits i x0).

Lemma four_corners (x0 y0 : Z) (i : InBits.t) (s t : bool) :
  InBits.le i k ->
  hstar k (setbit_to x0 i s) (setbit_to y0 (tsub k i) t)
  = hstar k (setbit_to x0 i false) (setbit_to y0 (tsub k i) false)
    + Z.b2z s * pair_alpha y0 i + Z.b2z t * pair_beta x0 i
    - ZInBits.pow2 k * (Z.b2z s * Z.b2z t).
Proof.
  move=> Hi.
  rewrite -{1}(setbit_to_setbit_to x0 i false s) hstar_setbit_l.
  rewrite -{1}(setbit_to_setbit_to y0 (tsub k i) false t) hstar_setbit_r.
  have -> : InBits.leb i k = true by apply/InBits.leP.
  have -> : InBits.leb (tsub k i) k = true by apply/InBits.leP; lia.
  rewrite !testbit_over_setbit_same /row /pair_alpha /pair_beta.
  have -> : tsub k (tsub k i) = i by lia.
  rewrite !testbit_over_setbit_same.
  rewrite (low_bits_ext (setbit_to y0 (tsub k i) t) y0).
  { move=> j Hj. rewrite testbit_over_setbit_different //. lia. }
  rewrite (low_bits_ext (setbit_to x0 i false) x0).
  { move=> j Hj. rewrite testbit_over_setbit_different //. lia. }
  cbn [Z.b2z]. ring.
Qed.

(** The double pair at an extreme: equal bits, both set exactly when that
    lowers [h*_k], at the minimum; unequal bits, the one with the larger
    gain set, at the maximum. *)
Definition double_choice (up : bool) (x0 y0 : Z) (i : InBits.t) : Prop :=
  if up then
    y0.[tsub k i] = negb x0.[i] /\
    x0.[i] = (pair_beta x0 i <=? pair_alpha y0 i)
  else
    y0.[tsub k i] = x0.[i] /\
    x0.[i] = (pair_alpha y0 i + pair_beta x0 i <=? ZInBits.pow2 k).

Lemma double_towards (up : bool) (x0 y0 : Z) (i : InBits.t) (s t : bool) :
  InBits.le i k -> double_choice up x0 y0 i ->
  towards up (hstar k x0 y0) (hstar k (setbit_to x0 i s) (setbit_to y0 (tsub k i) t)).
Proof.
  move=> Hi Hc.
  rewrite -{1}(setbit_to_testbit x0 i) -{1}(setbit_to_testbit y0 (tsub k i)).
  rewrite (four_corners x0 y0 i x0.[i] y0.[tsub k i]) //.
  rewrite (four_corners x0 y0 i s t) //.
  have Ha : 0 <= pair_alpha y0 i < ZInBits.pow2 k by apply: row_low_bounds.
  have Hb : 0 <= pair_beta x0 i < ZInBits.pow2 k.
  { rewrite /pair_beta. have := row_low_bounds k x0 (tsub k i) ltac:(lia).
    by have -> : tsub k (tsub k i) = i by lia. }
  move: Hc. rewrite /double_choice /towards.
  set A := pair_alpha y0 i in Ha *. set B := pair_beta x0 i in Hb *.
  case: up => -[-> ->].
  - case: (Z.leb_spec B A); case: s; case: t; cbn [negb Z.b2z]; lia.
  - case: (Z.leb_spec (A + B) (ZInBits.pow2 k)); case: s; case: t; cbn [Z.b2z]; lia.
Qed.

End Extremes.

(** The first index below [n] where [f] holds. *)
Definition first_true (f : InBits.t -> bool) (n : InBits.t) : option InBits.t :=
  InBits.for_up n (fun i acc => match acc with
                                | Some i => Some i
                                | None => if f i then Some i else None
                                end) None.

Lemma first_true_succ (f : InBits.t -> bool) (n : InBits.t) :
  first_true f (InBits.succ n)
  = match first_true f n with
    | Some i => Some i
    | None => if f n then Some n else None
    end.
Proof. by rewrite /first_true InBits.for_up_succ. Qed.

Lemma first_trueP (f : InBits.t -> bool) (n : InBits.t) :
  match first_true f n with
  | Some i => InBits.lt i n /\ f i
  | None => forall i, InBits.lt i n -> ~~ f i
  end.
Proof.
  elim/InBits.ind: n => [| n IH].
  - by rewrite /first_true InBits.for_up_zero /= => i Hi; lia.
  - rewrite first_true_succ.
    case: (first_true f n) IH => [i [Hi Hf] | IH]; first by split => //; lia.
    case Hn: (f n); first by split => //; lia.
    move=> i Hi. case: (InBits.eq_dec i n) => [-> | Hne]; first by rewrite Hn.
    apply: IH. lia.
Qed.

Section Extreme.
Variables (a2 a1 : must0_must1) (k : InBits.t).

(** An extreme of [h*_k] over the cube, in the bits up to [k]: the
    single-unknown bits follow their partner, and the at most one double
    pair takes its best corner. *)
Theorem hstar_extreme (up : bool) (x0 y0 : Z) :
  x0 ∈ γ[knownbits] a2 -> y0 ∈ γ[knownbits] a1 ->
  (forall i i', InBits.le i k -> InBits.le i' k ->
     double a2 a1 k i -> double a2 a1 k i' -> i = i') ->
  singles_follow a2 a1 k up x0 y0 ->
  (forall i, InBits.le i k -> double a2 a1 k i -> double_choice k up x0 y0 i) ->
  forall x y, x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  towards up (hstar k x0 y0) (hstar k x y).
Proof.
  move=> Hx0 Hy0 Hone Hs Hd x y Hx Hy.
  apply: (towards_trans _ _ _ _ _ (singles_towards a2 a1 k up x0 y0 x y Hx0 Hy0 Hx Hy Hs)).
  have := first_trueP (double a2 a1 k) (InBits.succ k).
  case: (first_true _ _) => [i [Hi Hdi] | Hnone].
  - have Hik : InBits.le i k by lia.
    suff -> : hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (InBits.succ k))
                      (splice (fun j => ~~ double a2 a1 k (tsub k j)) y y0 (InBits.succ k))
            = hstar k (setbit_to x0 i x.[i]) (setbit_to y0 (tsub k i) y.[tsub k i])
      by exact: (double_towards k up x0 y0 i _ _ Hik (Hd i Hik Hdi)).
    apply: hstar_ext => p Hp.
    + rewrite testbit_splice. InBits.decide_lia.
      case: (InBits.eq_dec i p) => [<- | Hne].
      * by rewrite Hdi testbit_over_setbit_same.
      * rewrite testbit_over_setbit_different //.
        case Hdp: (double a2 a1 k p) => //=.
        by have := Hone i p Hik Hp Hdi Hdp.
    + rewrite testbit_splice. InBits.decide_lia.
      case: (InBits.eq_dec (tsub k i) p) => [<- | Hne].
      * have -> : tsub k (tsub k i) = i by lia.
        by rewrite Hdi testbit_over_setbit_same.
      * rewrite testbit_over_setbit_different //.
        case Hdp: (double a2 a1 k (tsub k p)) => //=.
        have := Hone i (tsub k p) Hik ltac:(lia) Hdi Hdp. lia.
  - suff -> : hstar k (splice (fun i => ~~ double a2 a1 k i) x x0 (InBits.succ k))
                    (splice (fun j => ~~ double a2 a1 k (tsub k j)) y y0 (InBits.succ k))
            = hstar k x0 y0 by exact: towards_refl.
    apply: hstar_ext => p Hp.
    + rewrite testbit_splice. InBits.decide_lia. by rewrite (negbTE (Hnone p ltac:(lia))).
    + rewrite testbit_splice. InBits.decide_lia. by rewrite (negbTE (Hnone (tsub k p) ltac:(lia))).
Qed.

(** ** Two double-unknown pairs

    For pairs [(i, k - i)] and [(i', k - i')], [i < i'], flipping the two
    outer bits [x_i'] and [y_(k-i)] moves [h*_k] by [R] when the inner bits
    [x_i], [y_(k-i')] are 0 and by [R - 2^(k+1)] when they are 1: one of the
    two moves spans a whole block. *)
Theorem hstar_two_doubles (i i' : InBits.t) (x y : Z) :
  InBits.lt i i' -> InBits.le i' k ->
  double a2 a1 k i -> double a2 a1 k i' ->
  x ∈ γ[knownbits] a2 -> y ∈ γ[knownbits] a1 ->
  exists x0 y0 x1 y1,
    x0 ∈ γ[knownbits] a2 /\ y0 ∈ γ[knownbits] a1 /\
    x1 ∈ γ[knownbits] a2 /\ y1 ∈ γ[knownbits] a1 /\
    ZInBits.pow2 k <= Z.abs (hstar k x1 y1 - hstar k x0 y0).
Proof.
  move=> Hii' Hi' /andP [/freeP Hx2 /freeP Hy2] /andP [/freeP Hx2' /freeP Hy2'] Hx Hy.
  pose X c o := setbit_to (setbit_to x i c) i' o.
  pose Y c o := setbit_to (setbit_to y (tsub k i') c) (tsub k i) o.
  have HX c o : X c o ∈ γ[knownbits] a2.
  { by apply: kb_gamma_set_free_bit => //; apply: kb_gamma_set_free_bit. }
  have HY c o : Y c o ∈ γ[knownbits] a1.
  { by apply: kb_gamma_set_free_bit => //; apply: kb_gamma_set_free_bit. }
  pose R := ZInBits.pow2 i' * (low_bits (tsub k i') y)
            + ZInBits.pow2 (tsub k i) * (low_bits i x).
  have HR : 0 <= R.
  { have := ZBitSeq.low_bits_bounds (tsub k i') (x := y). have := ZBitSeq.low_bits_bounds i (x := x).
    have := ZInBits.pow2_pos i'. have := ZInBits.pow2_pos (tsub k i). nia. }
  have Hmove c : hstar k (X c true) (Y c true) - hstar k (X c false) (Y c false)
                 = R - ZInBits.pow2 (InBits.succ k) * Z.b2z c.
  { have EX : X c true = setbit_to (X c false) i' true by rewrite /X setbit_to_setbit_to.
    have EY : Y c true = setbit_to (Y c false) (tsub k i) true by rewrite /Y setbit_to_setbit_to.
    rewrite EX hstar_setbit_l EY hstar_setbit_r -EY.
    have -> : InBits.leb i' k = true by apply/InBits.leP.
    have -> : InBits.leb (tsub k i) k = true by apply/InBits.leP; lia.
    rewrite /X /Y /row !testbit_over_setbit_same.
    have -> : tsub k (tsub k i) = i by lia.
    have -> : (setbit_to (setbit_to x i c) i' false).[i] = c.
    { rewrite testbit_over_setbit_different; [lia | exact: testbit_over_setbit_same]. }
    have -> : (setbit_to (setbit_to y (tsub k i') c) (tsub k i) true).[tsub k i'] = c.
    { rewrite testbit_over_setbit_different; [lia | exact: testbit_over_setbit_same]. }
    rewrite (low_bits_ext (setbit_to (setbit_to y (tsub k i') c) (tsub k i) true) y).
    { move=> p Hp. rewrite !testbit_over_setbit_different //; lia. }
    rewrite (low_bits_ext (setbit_to (setbit_to x i c) i' false) x).
    { move=> p Hp. rewrite !testbit_over_setbit_different //; lia. }
    rewrite pow2S /R. cbn [Z.b2z]. ring. }
  have HT := ZInBits.pow2_pos k. rewrite pow2S in Hmove.
  case: (Z.le_gt_cases (ZInBits.pow2 k) R) => HRk.
  - exists (X false false), (Y false false), (X false true), (Y false true).
    do 4 (split => //). have := Hmove false. cbn [Z.b2z]. lia.
  - exists (X true false), (Y true false), (X true true), (Y true true).
    do 4 (split => //). have := Hmove true. cbn [Z.b2z]. lia.
Qed.

End Extreme.
