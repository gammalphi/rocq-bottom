(* ZCongruenceOps.v - Computational transfer functions for the Congruence
   single-value abstraction. This is the executable core, destined to be
   extracted 1:1 to OCaml. Their proofs are in the matching [*Theory.v]
   files of this directory.

   STATUS: add, opp, sub (AddTheory), mul (MulTheory), div (DivTheory),
   quot (QuotTheory), le (LeTheory), eqb (EqbTheory). *)

From Stdlib Require Import ZArith Bool Lia.
Require Import Primitives.
Require Import AbstractionCombination Quadrivalent.
Require Import base. (* [`x] notation on [proj1_sig]. *)

Require Import ZCongruence.
Open Scope Z_scope.

(** * Z.add / Z.opp / Z.sub. See [AddTheory.v]. *)

(** γ(r1, m1) + γ(r2, m2) = γ(r1 + r2, gcd(m1, m2)).
    Sum of remainders gives the new remainder; gcd of moduli the new
    modulus — by Bezout, gcd(m1,m2)·Z = m1·Z + m2·Z. *)

Definition cong_add (a2 a1 : zcongruence) : zcongruence :=
  let (r2, m2) := `a2 in
  let (r1, m1) := `a1 in
  mk_cong (r2 + r1) (Z.gcd m2 m1) (Z.gcd_nonneg _ _).

(** -γ(r, m) = γ(-r, m); negation is exact on congruences.  The dependent
    match (not a [let] over [fst/snd]) is what lets γ of the result reduce
    to plain components. *)
Definition cong_opp (a : zcongruence) : zcongruence :=
  let '(exist _ (r, m) Hm) := a in mk_cong (-r) m Hm.

(** Subtraction reduces to addition of the negation. *)
Definition cong_sub (a1 a2 : zcongruence) : zcongruence :=
  cong_add a1 (cong_opp a2).
(* MAYBE: an optimized version. *)

(** * Z.mul. See [MulTheory.v]. *)

(** Granger's rule: (m1·Z + r1) · (m2·Z + r2) ⊆ gcd(r1·m2, r2·m1, m1·m2)·Z + r1·r2.
    Expanding c2·c1 − r1·r2 = r1·(c1−r2) + r2·(c2−r1) + (c2−r1)·(c1−r2)
    shows each summand is divisible by r1·m2, r2·m1, m1·m2 respectively,
    hence by their gcd.

    Note: multiplication is the best (smallest) enclosing congruence but
    is not γ-exact in general. E.g. γ(1,6)·γ(1,10) ⊊ γ(1,2) = odds,
    since 3 ∉ {(6k+1)(10l+1)} (no integer factorization of 3 has that
    form). So we prove soundness only. *)

Definition cong_mul (a1 a2 : zcongruence) : zcongruence :=
  let (r1, m1) := `a1 in
  let (r2, m2) := `a2 in
  mk_cong (r1 * r2) (Z.gcd (Z.gcd (r1 * m2) (r2 * m1)) (m1 * m2))
    (Z.gcd_nonneg _ _).

(** * Z.div (floor division). See [DivTheory.v]. *)

(** The result modulus of a division. Under [0 <= m] the sign of
    [Z.quot m d] is the divisor's, so taking the magnitude is exactly the
    compare-and-negate that keeps the carrier invariant; a bare
    [quot_non_zero] would break it. Divisibility is not needed for that —
    only to identify the value with [m / d], which is
    [modulus_quot_divide]'s job. *)
Definition modulus_quot (m d : Z) (Hd : d <> 0) : Z :=
  Z.abs (quot_non_zero m d Hd).

(** The [Z.div] form, for the [_total] lemmas of [DivTheory.v]: exactness
    is what makes the two divisions agree. The magnitude is invisible to
    divisibility ([Z.divide_abs_l]), so it costs nothing here. *)
Lemma modulus_quot_divide (m d : Z) (Hd : d <> 0) (Hm : 0 <= m)
      (Hdvd : (d | m)) (z : Z) :
  (modulus_quot m d Hd | z) <-> (m / d | z).
Proof.
  unfold modulus_quot, quot_non_zero.
  rewrite Z.divide_abs_l.
  destruct (Z.ltb_spec d 0) as [Hd0|Hd0].
  - (* d < 0: [Z.quot m d = m / d] by exactness of the division. *)
    assert (Hq : Z.quot m d = m / d).
    { pose proof (Z.quot_opp_r m (-d) ltac:(lia)) as H.
      rewrite Z.opp_involutive in H.
      rewrite (Z.quot_div_nonneg m (-d) Hm ltac:(lia)) in H.
      rewrite (Z.div_opp_r_z m d ltac:(lia)
                 (proj2 (Z.mod_divide m d Hd) Hdvd)) in H.
      rewrite Z.opp_involutive in H. exact H. }
    rewrite Hq. reflexivity.
  - rewrite (Z.quot_div_nonneg m d Hm ltac:(lia)). reflexivity.
Qed.

(** The obligations left by the [_]s below are arithmetic facts one unfolded.
    [assumption] comes first and is not redundant with [lia]: [lia] produces
    abstract constants. [cbn [fst snd]] runs before everything because a
    witness taken off the carrier reads [0 <= snd (r, m)], and [lia] works up
    to syntax. [Z.abs_nonneg] is the modulus invariant of the const-divides
    branch, [modulus_quot] being a [Z.abs]. *)
#[local] Obligation Tactic :=
  intros; cbn [fst snd] in *;
  repeat match goal with x := _ |- _ => unfold x in * end;
  unfold mod_positive in *;
  solve [ assumption
        | lia
        | apply Z.abs_nonneg
        | match goal with
          | |- context [?a mod ?b] => pose proof (Z.mod_pos_bound a b ltac:(lia)); lia
          end ].

(** [cong_div] returns a [WithBottom]-wrapped result so that the case
    where the divisor abstraction is exactly {0} (no valid divisor under
    the partial semantics) can be represented as [Bot]. *)
Program Definition cong_div (a1 a2 : zcongruence) : WithBottom.with_bottom zcongruence :=
  let '(r1, m1) := a1 in
  let '(r2, m2) := a2 in
  if m2 =? 0 then
    match Z.eq_dec r2 0 return WithBottom.with_bottom zcongruence with
    | left _ => WithBottom.Bot (* divisor_zero *)
    | right Hr2 =>
        if divisible m1 r2 Hr2 then (* const_divides *)
          WithBottom.NotBot
            (mk_cong (fdiv_non_zero r1 r2 Hr2)
                     (modulus_quot m1 r2 Hr2) _)
        else WithBottom.NotBot top_cong (* const_pos/neg *)
    end
  else
    if (m1 =? 0) && (r1 =? 0)
    then WithBottom.NotBot (singleton 0) (* dividend_zero *)
    else WithBottom.NotBot top_cong (* nonconstant_divisor *).

(** * Z.quot (truncating division). See [QuotTheory.v]. *)

(** Contribution of a single arithmetic progression [d, d+step, d+2*step, ...]
    of divisor magnitudes (with [1 ≤ d], [1 ≤ step]) to the gcd of
    [ar / d'] over its terms [d' ≤ ar]:

    - if [d > ar]: no term in [[1, ar]], contribute [0] (gcd identity);
    - if [d ≤ ar < d + step]: a single term [d], contribute [ar / d];
    - if [d + step ≤ ar]: at least two terms; the gcd collapses to [1]
      (some term lies in [(ar/2, ar]] with quotient [1]). *)
Program Definition quot_gcd_progression (ar d step : Z) (Hd : 1 <= d) (Hstep : 1 <= step) : Z :=
  if ar <? d then 0
  else if ar <? d + step then fdiv_non_zero ar d _
  else 1.

(* Note: examples of interesting runs:
   10/3+8Z = 10/{-13,-5,3,11}.. = {0,-3,2,0} : gcd = 1.
   10/4+8Z = 10/{-12,-4,4,12}.. = {0,-2,2,0} : gcd = 2.
   10/2+30Z = 10/{-28,2,32}.. = {0,5,0} : gcd = 5. *)

(** GCD of all |r1|-div-|c| for nonzero c ∈ γ(r2, m2) with |c| ≤ |r1|.
    Returns 0 when no such c exists (D2a case). The modulus is
    structurally non-negative, so no [Z.abs] on [m2] — [Hm2 : 0 < m2]
    is [0 <= m2] from the carrier joined with [m2 <> 0]. *)
Program Definition quot_gcd_compute (r1 r2 m2 : Z) (Hm2 : 0 < m2) : Z :=
  let ar := Z.abs r1 in
  let rm := mod_positive r2 m2 Hm2 in
  match Z.eq_dec rm 0 return Z with
  | left _ =>
      quot_gcd_progression ar m2 m2 _ _
  | right Hrm =>
      (** This could be replaced by a case split:
          - Either one of the quot_gcd_progression is 0 (we take the other);
          - Otherwise, it returns a value in {1;2;3}, and the end result is 2
            only if both are 2. *)
      Z.gcd (quot_gcd_progression ar rm m2 _ _)
            (quot_gcd_progression ar (m2 - rm) m2 _ _)
  end.

Lemma quot_gcd_compute_nonneg r1 r2 m2 (Hm2 : 0 < m2) :
  0 <= quot_gcd_compute r1 r2 m2 Hm2.
Proof.
  unfold quot_gcd_compute.
  destruct (Z.eq_dec (mod_positive r2 m2 Hm2) 0) as [Hrm0|Hrm].
  - unfold quot_gcd_progression.
    destruct (Z.ltb_spec (Z.abs r1) m2) as [H1|H1].
    + lia.
    + destruct (Z.ltb_spec (Z.abs r1) (m2 + m2)) as [H2|H2].
      * unfold fdiv_non_zero.
        apply Z_div_nonneg_nonneg; [apply Z.abs_nonneg | lia].
      * lia.
  - apply Z.gcd_nonneg.
Qed.

(** As above, plus [quot_gcd_compute_nonneg] for the modulus of [cong_quot]'s
    D2a branch. Restated rather than extended in place because that lemma is
    only in scope from here. *)
#[local] Obligation Tactic :=
  intros; cbn [fst snd] in *;
  repeat match goal with x := _ |- _ => unfold x in * end;
  unfold mod_positive in *;
  solve [ assumption
        | lia
        | apply Z.abs_nonneg
        | apply quot_gcd_compute_nonneg; assumption
        | match goal with
          | |- context [?a mod ?b] => pose proof (Z.mod_pos_bound a b ltac:(lia)); lia
          end ].

(** [a1]'s invariant is unused, so it is destructured with a plain
    pattern — [Program] coerces the subset away and that is welcome here.
    [a2]'s is needed, for [quot_gcd_compute]'s [0 < m2]; the coercion
    would lose it, so that operand keeps the dependent match. *)
Program Definition cong_quot (a1 a2 : zcongruence) : WithBottom.with_bottom zcongruence :=
  let '(r1, m1) := a1 in
  match `a2 as p2 return 0 <= snd p2 -> _ with
  | (r2, m2) => fun Hm2 =>
  match Z.eq_dec m2 0 return WithBottom.with_bottom zcongruence with
  | left _ =>
      match Z.eq_dec r2 0 return WithBottom.with_bottom zcongruence with
      | left _ => WithBottom.Bot                                   (* divisor_zero *)
      | right Hr2 =>
          if (m1 =? 0) || (divisible m1 r2 Hr2 && divisible r1 r2 Hr2)
          then WithBottom.NotBot                                   (* const_divides *)
                 (mk_cong (quot_non_zero r1 r2 Hr2)
                          (modulus_quot m1 r2 Hr2) _)
          else WithBottom.NotBot top_cong                          (* top (const_pos/neg) *)
      end
  | right Hm2nz =>
      if m1 =? 0 then
        WithBottom.NotBot
          (mk_cong 0 (quot_gcd_compute r1 r2 m2 _) _)
                                                                   (* D2a / gcd case *)
      else WithBottom.NotBot top_cong                              (* top (m1 ≠ 0) *)
  end
  end (proj2_sig a2).

(** * Z.leb. See [LeTheory.v]. *)

(** The result of [Z.leb a b] for [a ∈ γ(r1, m1)], [b ∈ γ(r2, m2)] is a
    set of booleans, abstracted by [quadrivalent]. When both inputs are
    constants ([m1 = 0 ∧ m2 = 0]), the comparison is exact: [Z.leb r1 r2].
    Otherwise at least one of γ(r1,m1), γ(r2,m2) is unbounded above and
    below, so both [true] and [false] are realised, giving [QTop] —
    again exact. *)

Definition cong_le (a1 a2 : zcongruence) : quadrivalent :=
  let (r1, m1) := `a1 in
  let (r2, m2) := `a2 in
  if (m1 =? 0) && (m2 =? 0) then
    if r1 <=? r2 then QTrue else QFalse
  else QTop.

(** * Z.eqb. See [EqbTheory.v]. *)



(** [Z.eqb] returns [true] for some pair [(c2, c1) ∈ γ(r1,m1) × γ(r2,m2)]
    iff there exist k1, k2 with r1 + k1·m1 = r2 + k2·m2, equivalently
    [gcd(m1, m2) | (r2 - r1)].  Returning [false] is possible whenever at
    least one set has more than one element, i.e. unless both modulus are
    zero (constants) and the two constants coincide.  In all four
    combinations the result is exact. *)

Definition may_be_true_eqb (r1 m1 r2 m2 : Z) : bool :=
  let g := Z.gcd m1 m2 in
  match Z.eq_dec g 0 with
  | left _ => r1 =? r2
  | right Hg => divisible (r2 - r1) g Hg
  end.

Definition may_be_false_eqb (r1 m1 r2 m2 : Z) : bool :=
  negb ((m1 =? 0) && (m2 =? 0) && (r1 =? r2)).

Definition cong_eqb (a1 a2 : zcongruence) : quadrivalent :=
  let (r1, m1) := `a1 in
  let (r2, m2) := `a2 in
  to_quadrivalent (may_be_true_eqb r1 m1 r2 m2) (may_be_false_eqb r1 m1 r2 m2).
