(* ZIntervalCongruenceOps.v - Computational transfer functions for the ZIntervalCongruence
   single-value abstraction. This is the executable core, destined to be
   extracted 1:1 to OCaml. Their proofs are in the matching [*Theory.v]
   files of this directory.

   STATUS: add / sub / mul (ComponentwiseTheory), rem (RemTheory),
   quot (QuotTheory), eqb / leb / ltb (CompareTheory),
   lor / land / lxor (BitwiseTheory), shiftl / shiftr (ShiftTheory).

   [quot_cong_unopt] is named for the [interval_quot_unopt] convention:
   an explicit dispatch written for provability, to be replaced later by
   an optimised form proved equal to it. *)

From Stdlib Require Import ZArith Bool Lia ssreflect.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Import InBits.Notations.
Require Import
  Abstraction AbstractLattice
  AbstractionCombination
  ZInterval
  Quadrivalent
  ZCongruence ZIntervalCongruence ZIntervalCongruenceTheory
  ZTheory
  Transfer_function.Quadrivalent.QuadrivalentOps (* [abs_negb], for ltb *)
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZCongruence.ZCongruenceOps.

Open Scope Z_scope.

(** * Z.add transfer function (raw).

    [add_raw] adds the interval and congruence components independently.
    Each component operation ([interval_add], [cong_add]) is itself
    α-complete, so the pair is already maximally reduced and no [reduce] is
    needed afterwards — [rawzic_is_alpha_split] is where that step is
    explained, [ComponentwiseTheory.add_raw_alpha_complete] where it is taken. *)
Definition add_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  (interval_add i2 i1, cong_add c2 c1).

(** * Z.sub transfer function (raw).

    [add_raw]'s shape and [add_raw]'s justification: [interval_sub] and
    [cong_sub] are each α-complete, so the pair is already maximally
    reduced. See [ComponentwiseTheory.sub_raw_alpha_complete]. *)
Definition sub_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  (interval_sub i2 i1, cong_sub c2 c1).

(** * Z.mul transfer function (raw).

    Again component-wise and again already maximally reduced, on the same
    argument: [interval_mul] and [cong_mul] are both α-complete.
    See [ComponentwiseTheory.mul_raw_alpha_complete]. *)
Definition mul_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  (interval_mul i2 i1, cong_mul c2 c1).

(** * Comparisons. See [CompareTheory.v]. *)

(** Asking each component separately loses precision here, unlike [leb]:
    equality asks whether the two γ's *intersect*, which is a property of the
    pair. [{0,30}] against [{10,15,20}] — intervals [[0,30]] and [[10,20]],
    classes [30ℤ] and [5ℤ] — passes both component tests and is disjoint all
    the same.

    Only the reduction sees it. The CRT meet of the classes is [30ℤ] and the
    interval meet is [[10,20]]; snapping those bounds onto [30ℤ] moves them to
    [30] and [0], which cross, so the meet is empty. That third step is why
    [ZIntervalCongruence.disjointb] has a reduction.

    The remaining case analysis is the [false] half, and it needs no meet:
    [false] is realisable unless both operands are points, and on a maximally
    reduced pair "is a point" is [ZInterval.is_singleton] of the interval. *)
Definition eqb_raw (a2 a1 : ZIntervalCongruence.t) : quadrivalent :=
  if ZIntervalCongruence.disjointb a2 a1
  then QFalse
  else match ZInterval.is_singleton (fst a2), ZInterval.is_singleton (fst a1) with
       | Some _, Some _ => QTrue
       | _, _ => QTop
       end.

(** Comparing the intervals is enough. A comparison reads a set only through
    its extremes, and on a maximally reduced pair the bounds *are* the
    extremes, so [interval_leb] decides both booleans
    ([CompareTheory.leb_raw_alpha_complete]). *)
Definition leb_raw (a2 a1 : ZIntervalCongruence.t) : quadrivalent :=
  interval_leb (fst a2) (fst a1).

(** Swapped and negated, exactly as [interval_ltb] is built from
    [interval_leb]: [Z.ltb a b = negb (Z.leb b a)]. Doing it here rather than
    per component saves a [cong_lt], which does not exist. *)
Definition ltb_raw (a2 a1 : ZIntervalCongruence.t) : quadrivalent :=
  abs_negb (leb_raw a1 a2).

(** * Z.lor and Z.land. See [BitwiseTheory.v].

    Component-wise is not an option here: a congruence has no bitwise transfer
    function worth the name (an odd modulus constrains no individual bit), so
    the congruence component would be [⊤] and the answer would collapse to
    [interval_lor] on the hulls. Instead the two components are used *jointly*,
    through the one place where a congruence does carry bit information: its
    2-power part.

    If [2^k] divides both moduli then the low [k] bits of both operands are
    fixed, and under [Z.lor] the two halves of a split are independent
    ([lor_div_pow2] / [lor_mod_pow2], which hold for all signs):

        x | y  =  2^k * ((x / 2^k) | (y / 2^k))  +  ((x mod 2^k) | (y mod 2^k))

    with the second summand a constant. So: shift both intervals down by [k],
    run [interval_lor], and shift the answer back. Since [z |-> 2^k z + c] is
    strictly increasing it commutes with min and max, which is why this is
    exactly best whenever the two high halves are again plain intervals — see
    [BitwiseTheory.lor_raw_best_itv]. *)

Definition lor_shift (m2 m1 : Z) : InBits.t :=
  let g := Z.gcd m2 m1 in
  match Z_lt_le_dec 0 g with
  | left H => ZInBits.trailing_zeros_positive g H
  | right _ => InBits.one          (** Every result is best here, so 1 is OK. *)
  end.


Definition bound_shiftr (k : InBits.t) (b : WithTop.with_top Z) : WithTop.with_top Z :=
  match b with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop z => WithTop.NotTop (ZInBits.shiftr z k)
  end.

Definition bound_scale (t c : Z) (b : WithTop.with_top Z) : WithTop.with_top Z :=
  match b with
  | WithTop.Top => WithTop.Top
  | WithTop.NotTop z => WithTop.NotTop (t * z + c)
  end.

Definition itv_shiftr (k : InBits.t) (i : interval) : interval :=
  (bound_shiftr k (fst i), bound_shiftr k (snd i)).

Definition itv_scale (t c : Z) (i : interval) : interval :=
  (bound_scale t c (fst i), bound_scale t c (snd i)).

(** The result modulus is a power of two, so the carrier invariant costs
    nothing: [ZInBits.pow2] is positive at every count. *)
Lemma pow2_nonneg (e : Z) : 0 <= 2 ^ e.
Proof. apply Z.pow_nonneg. easy. Qed.

Definition lor_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  let (r2, m2) := `c2 in
  let (r1, m1) := `c1 in
  let t := ZInBits.pow2 (lor_shift m2 m1) in
  let c := Z.lor (mod_positive r2 t (ZInBits.pow2_pos (lor_shift m2 m1)))
                 (mod_positive r1 t (ZInBits.pow2_pos (lor_shift m2 m1))) in
  (itv_scale t c (interval_lor (itv_shiftr (lor_shift m2 m1) i2)
                               (itv_shiftr (lor_shift m2 m1) i1)),
   mk_cong c t (ZInBits.pow2_nonneg (lor_shift m2 m1))).

(** [Z.lnot] is [-x-1], so it maps the class of [r] to the class of [lnot r]
    with the modulus unchanged — exact, like [interval_lnot]. That makes the
    De Morgan reduction of [Z.land] available on the product too. *)
Definition cong_lnot (c : zcongruence) : zcongruence :=
  let '(exist _ (r, m) Hm) := c in mk_cong (Z.lnot r) m Hm.

Definition zic_lnot (a : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let (i, c) := a in (interval_lnot i, cong_lnot c).

Definition land_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  zic_lnot (lor_raw (zic_lnot a2) (zic_lnot a1)).

(** [Z.lxor] gets nothing from De Morgan — it is not [Z.lnot] of anything built
    from itself — but it splits at a power of two exactly as [Z.lor] does
    ([lxor_div_pow2] / [lxor_mod_pow2]), so the same change of variables
    applies verbatim with [interval_lxor] in the middle. *)
Definition lxor_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  let (i2, c2) := a2 in
  let (i1, c1) := a1 in
  let (r2, m2) := `c2 in
  let (r1, m1) := `c1 in
  let t := ZInBits.pow2 (lor_shift m2 m1) in
  let c := Z.lxor (mod_positive r2 t (ZInBits.pow2_pos (lor_shift m2 m1)))
                  (mod_positive r1 t (ZInBits.pow2_pos (lor_shift m2 m1))) in
  (itv_scale t c (interval_lxor (itv_shiftr (lor_shift m2 m1) i2)
                                (itv_shiftr (lor_shift m2 m1) i1)),
   mk_cong c t (ZInBits.pow2_nonneg (lor_shift m2 m1))).

(** * Z.rem. See [RemTheory.v]. *)

(** *** Constant-divisor / single-block detection.

    [const_block a2 a1 = Some (n, q)] when the divisor [a1] is a nonzero
    constant [n] ([is_singleton]) and the dividend's interval [fst a2] lies
    within a single [Z.quot _ n] block (both endpoints have quotient [q]).
    In that case [Z.rem _ n] is the affine map [c2 ↦ c2 - n*q] over
    [γ a2], whose best interval is [fst a2] shifted by [-(n*q)] — the
    shift itself is [itv_add_const] ([ZIntervalOps.v]).  *)
Definition const_block (a2 a1 : ZIntervalCongruence.t) : option (Z * Z) :=
  match ZInterval.is_singleton (fst a1) with
  | Some n =>
      match Z.eq_dec n 0 with
      | left _ => None
      | right Hn =>
          match fst a2 with
          | (WithTop.NotTop l2, WithTop.NotTop h2) =>
              if quot_non_zero l2 n Hn =? quot_non_zero h2 n Hn
              then Some (n, quot_non_zero l2 n Hn) else None
          | _ => None
          end
      end
   | None => None
   end.

Definition narrow_divb (a2 a1 : ZIntervalCongruence.t) : bool :=
  match fst a2, itv_abs_min (fst a1) with
  | (WithTop.NotTop l2, WithTop.NotTop h2), Some B =>
      (Z.abs l2 <? B) && (Z.abs h2 <? B)
  | _, _ => false
  end.

Definition itv_positive_or_zerob (i : interval) : bool :=
  match fst i with
  | WithTop.NotTop l => 0 <=? l
  | WithTop.Top => false
  end.

Definition itv_negative_or_zerob (i : interval) : bool :=
  match snd i with
  | WithTop.NotTop h => h <=? 0
  | WithTop.Top => false
  end.

(** [Z.rem _ n] is constant on the dividend set when [|n|] divides its
    modulus, since every member is then congruent to the residue mod [|n|].
    Which constant depends on the set's sign, because [Z.rem] follows the
    dividend while Rocq's [mod] is floor: on a non-positive set the answer
    lies in [(-|n|, 0]], and [- ((- r) mod |n|)] is that value.

    Not [Z.rem r n]: the stored representative need not be a member, so its
    own sign is no guide. γ(1,4) ∩ [-10,0] is [{-7,-3}], whose remainder mod
    2 is [-1], while [r = 1] gives [1] either way. *)
Definition const_residue (a2 a1 : ZIntervalCongruence.t) : option Z :=
  match ZInterval.is_singleton (fst a1) with
  | Some n =>
      match Z.eq_dec n 0 with
      | left _ => None
      | right Hn =>
          let Hnz : 0 < Z.abs n := proj2 (Z.abs_pos n) Hn in
          if negb (divisible (snd (proj1_sig (snd a2))) (Z.abs n)
                             (not_eq_sym (Z.lt_neq 0 (Z.abs n) Hnz))) then None
          else if itv_positive_or_zerob (fst a2)
          then Some (mod_positive (fst (proj1_sig (snd a2))) (Z.abs n) Hnz)
          else if itv_negative_or_zerob (fst a2)
          then Some (- (mod_positive (- fst (proj1_sig (snd a2))) (Z.abs n) Hnz))
          else None
      end
  | None => None
  end.

Definition rem_itv_envelope (a2 a1 : ZIntervalCongruence.t) : interval :=
  match const_block a2 a1 with
  | Some (n, q) => itv_add_const (- (n * q)) (fst a2)
  | None => if narrow_divb a2 a1 then fst a2
            else match const_residue a2 a1 with
                 | Some rho => ZInterval.singleton rho
                 | None => (WithTop.Top, WithTop.Top)
                 end
  end.

(** Divisor-trivial test for non-bottom arguments: no [is_bottomb] case
    (the argument is structurally non-empty). *)
Definition divisor_trivialb_nb (a1 : ZIntervalCongruence.t) : bool :=
  match fst a1 with
  | (WithTop.NotTop l, WithTop.NotTop h) => (l =? 0) && (h =? 0)
  | _ => false
  end.

(** Projection of a [nbzic] element to its raw [rawzic]
    carrier. The pattern match forces the [abs_car]/[ad_car] reductions
    a bare backtick leaves stuck. *)
Definition rd_car (a : nbzic) : ZIntervalCongruence.t :=
  match a with exist _ a0 _ => a0 end.

Definition rem_cong (g2 g1 : zcongruence) : zcongruence :=
  let '(r2, m2) := `g2 in
  let '(r1, m1) := `g1 in
  mk_cong r2 (Z.gcd m2 (Z.gcd r1 m1)) (Z.gcd_nonneg _ _).

(** Raw (unreduced) result. The interval is [rem_itv_envelope] — best on
    the constant-divisor single-block, narrow-dividend, and
    congruence-pinned-residue cases, the top interval otherwise. The
    congruence is [rem_cong] — sound on all inputs. *)
Definition rem_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  (rem_itv_envelope a2 a1, rem_cong (snd a2) (snd a1)).

Definition rem_final (x y : nbzic) : zic :=
  if divisor_trivialb_nb (rd_car y)
  then bottom_zic
  else reduce_zic (rem_raw (rd_car x) (rd_car y)).

(** * Z.quot (truncating division). See [QuotTheory.v]. *)

(** Total form of [interval_quot]: a γ-empty divisor gives the bottom
    interval, which is what the empty collecting semantics asks for. The
    subset type is what [interval_quot] needs to rule out division by
    zero; here the boolean test provides it. *)
Lemma non_bottomb_non_bottom (i : interval) : non_bottomb i = true -> non_bottom i.
Proof.
  destruct i as [[|l] [|h]]; simpl; try (intros; exact I). apply Z.leb_le.
Qed.

Definition interval_quot_tot (i2 i1 : interval) : interval :=
  match Sumbool.sumbool_of_bool (non_bottomb i1) with
  | left H => interval_quot i2 (exist _ i1 (non_bottomb_non_bottom i1 H))
  | right _ => ZInterval.bottom
  end.

(** ** The two sign halves of the divisor.

    [reduce] makes each half the *best* abstraction of that half of the
    divisor's concretization, so its bounds are the extremal divisors of
    that sign — the one nearest zero included. That is exactly what the
    interval quadrant transfers need, and exactly what a plain interval
    cannot supply: it can only ever claim ∓1, whereas the congruence
    names the divisors that are really there. A half is [is_bottomb]
    when the divisor has no value of that sign. *)
Definition divisor_strictly_negative_half (a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  reduce (ZInterval.meet (fst a1) (WithTop.Top, WithTop.NotTop (-1)), snd a1).

Definition divisor_strictly_positive_half (a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  reduce (ZInterval.meet (fst a1) (WithTop.NotTop 1, WithTop.Top), snd a1).

(** Result interval: divide by each sign half separately — each is a
    sign-definite divisor, where the quotient is monotone and the
    quadrant transfers are α-complete — and join. A divisor of exactly
    [{0}] has both halves empty and yields the bottom interval.

    Only one [non_bottomb] test is written, and it is on the *quotients*
    rather than on the halves. [interval_quot_tot]'s own guard already sends
    an absent sign half to [ZInterval.bottom], and [join_possibly_bottom]
    lets a γ-empty operand act as the identity of the join — where plain
    [ZInterval.join], taking the componentwise min and max, would let its
    stray bounds through. Testing the operands rather than the halves is
    what makes this exactly the join of the collapsed-bottom interval
    domain ([itv_canon_join_eq], [ZIntervalTheory.v]), hence a genuine least
    upper bound; that is what [quot_itv_envelope_alpha_complete] runs on, and it is
    why no case analysis on the two halves survives there.

    [interval_quot_tot] is used rather than threading the
    [exist _ _ (non_bottomb_non_bottom _ H)] construction through each
    branch: it is a single call that [reduce]'s proofs below dispatch on. *)
Definition quot_itv_envelope (a2 a1 : ZIntervalCongruence.t) : interval :=
  ZInterval.join_possibly_bottom
    (interval_quot_tot (fst a2) (fst (divisor_strictly_negative_half a1)))
    (interval_quot_tot (fst a2) (fst (divisor_strictly_positive_half a1))).

(** Result congruence: [cong_quot], with its [Bot] (divisor [{0}])
    mapped to an arbitrary congruence — that case is already bottom on
    the interval side, so [reduce] collapses the pair. *)
Definition quot_cong (g2 g1 : zcongruence) : zcongruence :=
  match cong_quot g2 g1 with
  | WithBottom.NotBot g => g
  | WithBottom.Bot => ZCongruence.singleton 0
  end.

(** ** The dividend's sign parts.

    A dividend of definite sign is where [x ↦ Z.quot x d] is monotone, so the
    dividend is cut at zero. A part has members [ε·(ab + j·m)] for
    [0 ≤ j ≤ J], with [ε = -1] when [part_neg], [J] unbounded when
    [part_steps] is [None], and [m = 0] only for a single member. Its base
    [ab] is read off the reduced class, hence a member: residues are not
    normalised, so γ(-3,4) and γ(1,4) are the same set while [Z.quot (-3) 2]
    is odd and [Z.quot 1 2] is even. *)
Record dividend_part := DividendPart {
  part_base : Z;
  part_modulus : Z;
  part_steps : option Z;
  part_neg : bool;
  part_modulus_nonneg : 0 <= part_modulus }.

Definition single_part (z : Z) : dividend_part :=
  if z <? 0 then DividendPart (- z) 0 (Some 0) true (Z.le_refl 0)
  else DividendPart z 0 (Some 0) false (Z.le_refl 0).

(** The negative part and the non-negative part, each [None] when empty. *)
Definition dividend_parts (a2 : ZIntervalCongruence.t)
  : option dividend_part * option dividend_part :=
  let '((lo, hi), exist _ (r, m) Hm) := a2 in
  match Z_lt_dec 0 m with
  | right _ => if r <? 0 then (Some (single_part r), None) else (None, Some (single_part r))
  | left Hm' =>
      let hn := high_bound_reduce_z
                  (match hi with WithTop.Top => -1 | WithTop.NotTop h => Z.min (-1) h end)
                  r m Hm' in
      let lp := low_bound_reduce_z
                  (match lo with WithTop.Top => 0 | WithTop.NotTop l => Z.max 0 l end)
                  r m Hm' in
      (match lo with
       | WithTop.Top => Some (DividendPart (- hn) m None true Hm)
       | WithTop.NotTop l =>
           if l <=? hn
           then Some (DividendPart (- hn) m (Some (fdiv_non_zero (hn - l) m (Z.neq_sym _ _ (Z.lt_neq _ _ Hm')))) true Hm)
           else None
       end,
       match hi with
       | WithTop.Top => Some (DividendPart lp m None false Hm)
       | WithTop.NotTop h =>
           if lp <=? h
           then Some (DividendPart lp m (Some (fdiv_non_zero (h - lp) m (Z.neq_sym _ _ (Z.lt_neq _ _ Hm')))) false Hm)
           else None
       end)
  end.

(** ** The quotient of a part by one divisor.

    [{⌊(ab + j·m) / ad⌋ | 0 ≤ j ≤ J}] steps by [k = ⌊m / ad⌋] or [k + 1],
    the latter [C = ⌊(ab mod ad + J·(m mod ad)) / ad⌋] times: one kind of
    step alone is a progression, both are ⊤. Unbounded, both occur unless
    [ad | m]. *)
Definition magnitude_quot_modulus (ab m ad : Z) (Had : 0 < ad) (J : option Z) : Z :=
  let k := fdiv_non_zero m ad (Z.neq_sym _ _ (Z.lt_neq _ _ Had)) in
  let rho := mod_positive m ad Had in
  match J with
  | None => if rho =? 0 then k else 1
  | Some j =>
      if j =? 0 then 0
      else
        let c := fdiv_non_zero (mod_positive ab ad Had + j * rho) ad
                   (Z.neq_sym _ _ (Z.lt_neq _ _ Had)) in
        if c =? 0 then k else if c =? j then k + 1 else 1
  end.

Lemma magnitude_quot_modulus_nonneg (ab m ad : Z) (Had : 0 < ad) (J : option Z) :
  0 <= m -> 0 <= magnitude_quot_modulus ab m ad Had J.
Proof.
  move=> Hm. have Hk : 0 <= m / ad by apply: Z.div_pos; lia.
  rewrite /magnitude_quot_modulus /fdiv_non_zero.
  case: J => [j|]; last by case: (_ =? 0); lia.
  case: (j =? 0); first lia.
  case: (_ =? 0); first lia.
  by case: (_ =? j); lia.
Qed.

Definition abs_pos (d : Z) (Hd : d <> 0) : 0 < Z.abs d.
Proof. lia. Qed.

Definition part_piece (p : dividend_part) (d : Z) (Hd : d <> 0) : zcongruence :=
  let ad := Z.abs d in
  let q0 := fdiv_non_zero (part_base p) ad (Z.neq_sym _ _ (Z.lt_neq _ _ (abs_pos d Hd))) in
  mk_cong (if xorb (part_neg p) (d <? 0) then - q0 else q0)
    (magnitude_quot_modulus (part_base p) (part_modulus p) ad (abs_pos d Hd) (part_steps p))
    (magnitude_quot_modulus_nonneg _ _ _ _ _ (part_modulus_nonneg p)).

Definition dividend_piece (parts : option dividend_part * option dividend_part)
    (d : Z) (Hd : d <> 0) : zcongruence :=
  match parts with
  | (Some n, Some p) => cong_join (part_piece n d Hd) (part_piece p d Hd)
  | (Some n, None) => part_piece n d Hd
  | (None, Some p) => part_piece p d Hd
  | (None, None) => top_cong
  end.

(** ** The divisor walk.

    The quotient set is the union over the divisors [d] of the quotients by
    [d], so its best congruence is the join of the pieces. The walk visits
    the divisor's members [l, l+s, …, h] in turn, skipping [0], and stops
    early once the join is ⊤.

    Its fuel is a count of bits plus a budget. When every divisor divides
    the dividend's modulus [m ≠ 0], a progression of divisors of [m] has at
    most [4·numbits m + 1] terms
    ([DivisorProgressionTheory.progression_divisors_bound]), so the walk
    never runs out; otherwise it may, and the fallback answers. *)
Inductive divisor_walk :=
  | WalkAt (d : Z) (acc : option zcongruence)
  | Walked (acc : option zcongruence).

Definition walkingb (w : divisor_walk) : bool :=
  match w with WalkAt _ _ => false | Walked _ => true end.

Definition join_piece (acc : option zcongruence) (c : zcongruence) : zcongruence :=
  match acc with None => c | Some a => cong_join a c end.

Definition walk_next (s h d : Z) (acc : option zcongruence) : divisor_walk :=
  if Z.eqb d h then Walked acc else WalkAt (d + s) acc.

Definition walk_step (parts : option dividend_part * option dividend_part) (s h : Z)
    (w : divisor_walk) : divisor_walk :=
  match w with
  | WalkAt d acc =>
      match Z.eq_dec d 0 with
      | left _ => walk_next s h d acc
      | right Hd =>
          let c := join_piece acc (dividend_piece parts d Hd) in
          if Z.eqb (snd (proj1_sig c)) 1 then Walked (Some c) else walk_next s h d (Some c)
      end
  | w => w
  end.

Definition walk_budget : InBits.t := 64%inbits.

Definition walk_fuel (m : Z) : InBits.t :=
  let n := ZInBits.numbits m in
  let n2 := InBits.add n n in
  InBits.add (InBits.succ (InBits.add n2 n2)) walk_budget.

(** [None] when the walk runs out of fuel or finds no nonzero divisor. *)
Definition divisor_walk_cong (parts : option dividend_part * option dividend_part)
    (m : Z) (a1 : ZIntervalCongruence.t) : option zcongruence :=
  match a1 with
  | ((WithTop.NotTop l, WithTop.NotTop h), c1) =>
      match InBits.for_down_until (walk_fuel m) walkingb
              (fun _ => walk_step parts (snd (proj1_sig c1)) h) (WalkAt l None) with
      | Walked acc => acc
      | WalkAt _ _ => None
      end
  | _ => None
  end.

(** Result congruence on the product, unoptimized: an explicit dispatch,
    written for provability. The divisor walk, or [cong_quot], which sees
    no interval, when it gives no answer. *)
Definition quot_cong_unopt (a2 a1 : ZIntervalCongruence.t) : zcongruence :=
  match divisor_walk_cong (dividend_parts a2) (snd (proj1_sig (snd a2))) a1 with
  | Some c => c
  | None => quot_cong (snd a2) (snd a1)
  end.

Definition quot_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  (quot_itv_envelope a2 a1, quot_cong_unopt a2 a1).

(** No divisor-trivial guard is needed: on a divisor of [{0}] the
    envelope is already the bottom interval, and [reduce_zic] turns
    the pair into [bottom_zic]. *)
Definition quot_final (x y : nbzic) : zic :=
  reduce_zic (quot_raw (rd_car x) (rd_car y)).


(** * Z.shiftl / Z.shiftr. See [ShiftTheory.v].

    The congruence half of a shift is not componentwise: it needs an extreme
    of the *count set*, which is an interval fact. These two witnesses read
    it, and [cong_shiftl_at] / [cong_shiftr_at] do the arithmetic. *)

(** The least element of the count set. On a maximally reduced operand
    that is the interval's low bound. *)
Definition count_min_witness (a1 : ZIntervalCongruence.t) : option Z :=
  match fst (fst a1) with
  | WithTop.Top => None
  | WithTop.NotTop lz => Some lz
  end.

(** The greatest element, for the right shift: shifting further right is
    what loses bits, so it is the *largest* count that fixes the answer. *)
Definition count_max_witness (a1 : ZIntervalCongruence.t) : option Z :=
  match snd (fst a1) with
  | WithTop.Top => None
  | WithTop.NotTop hz => Some hz
  end.

Lemma count_in_range (k : Z)
      (H : ((0 <=? k) && (k <=? shiftl_alloc_limit)) = true) :
  0 <= k <= shiftl_alloc_limit.
Proof.
  apply andb_prop in H. destruct H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(** Result congruence of a left shift. The count's minimum is what the rule
    needs; a count that may be negative is a right shift and is answered ⊤,
    the test being on the witness rather than on the interval bound —
    cheaper, and sharper, since a class may have no point between a negative
    bound and zero.

    The two ranges are tested separately, because out of range each degrades
    rather than tops, as an interval bound does. Only the inner branch — [k]
    and the count modulus both in range — is α-complete; the two others are
    sound only ([cong_shiftl_at_coarse] weakens the count modulus to 1,
    [cong_shiftl_gcd] drops the shift entirely). Nested branches rather than
    a [cap] inside the argument: that keeps the α-complete branch the same
    term it would be without any of this, so its proof takes no rewrite
    under a proof argument. *)
Definition shiftl_cong (a2 a1 : ZIntervalCongruence.t) : zcongruence :=
  match count_min_witness a1 with
  | None => top_cong
  | Some k =>
      match Sumbool.sumbool_of_bool
              ((0 <=? k) && (k <=? shiftl_alloc_limit)) with
      | left Hk =>
          match Sumbool.sumbool_of_bool
                  (snd (` (snd a1)) <=? shiftl_alloc_limit) with
          | left Hm =>
              cong_shiftl_at (snd a2) k (snd (` (snd a1)))
                (count_in_range _ Hk)
                (conj (proj2_sig (snd a1)) (proj1 (Z.leb_le _ _) Hm))
          | right _ => cong_shiftl_at_coarse (snd a2) k (count_in_range _ Hk)
          end
      | right _ =>
          if 0 <=? k then cong_shiftl_gcd (snd a2) else top_cong
      end
  end.

(** Result congruence of a right shift, where the two exact regimes are one
    computation at two counts: a singleton count ([k = h]), and a class
    containing zero, whose shifted classes are nested and so collapse onto
    the one at the largest count. Everything else is ⊤. *)
Definition shiftr_cong (a2 a1 : ZIntervalCongruence.t) : zcongruence :=
  match count_min_witness a1, count_max_witness a1 with
  | Some k, Some h =>
      match Sumbool.sumbool_of_bool ((0 <=? h) && (h <=? shiftl_alloc_limit)) with
      | left Hh =>
          if (0 <=? k) && ((k =? h) || ZCongruence.gammab (snd a2) 0)
          then cong_shiftr_at (snd a2) h (count_in_range h Hh)
          else top_cong
      | right _ => top_cong
      end
  | _, _ => top_cong
  end.

Definition shiftl_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  (interval_shiftl_capped (fst a2) (fst a1), shiftl_cong a2 a1).

Definition shiftr_raw (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
  (interval_shiftr_capped (fst a2) (fst a1), shiftr_cong a2 a1).
