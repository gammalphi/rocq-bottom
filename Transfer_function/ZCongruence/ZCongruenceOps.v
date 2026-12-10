(* ZCongruenceOps.v - Computational transfer functions for the Congruence
   single-value abstraction. This is the executable core, destined to be
   extracted 1:1 to OCaml. Their proofs are in the matching [*Theory.v]
   files of this directory.

   STATUS: add, opp, sub (AddTheory), mul (MulTheory), div (DivTheory),
   quot (QuotTheory), shiftl, shiftr
   (Transfer_function/ZIntervalCongruence/ShiftTheory), le (LeTheory),
   eqb (EqbTheory). *)

From Stdlib Require Import ZArith Bool Lia.
From FastExtraction Require Import Fuel.
From FastExtraction Require Import ZPrimitives.
Require Import AbstractionCombination Quadrivalent.
Require Import base. (* [`x] notation on [proj1_sig]. *)

Require Import ZCongruence.
Open Scope Z_scope.

Module Private.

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

(** * Z.shiftl / Z.shiftr. See
    [Transfer_function/ZIntervalCongruence/ShiftTheory.v].

    The count arrives as data — the minimum [k] of the count set (its
    maximum, for a right shift) and its modulus [m1] — rather than as a
    congruence, because those are interval facts: the product layer reads
    them off the count operand and passes them here. Both are capped by the
    caller at [shiftl_alloc_limit], which is what makes the shifts
    runnable. *)

(** γ(r2, m2) shifted left by a count set [S1] of minimum [k] and modulus [m1]:

      (r2·2^k,  2^k · gcd(m2, r2·(2^m1 − 1)))

    and that is the best image for every operand. If the count is a singleton
    ([m1 = 0]), then [gcd(m2, 0) = m2] and we recover [(r2·2^k, m2·2^k)],
    which is exact in this class.

    The general case splits the operand's variation from the count's. For a
    generic point [x·2^s] of the image with base point [r2·2^k]:

      ∀ x ∈ γ(r2, m2), ∀ s ∈ S1,
        x·2^s − r2·2^k  =  2^k · [ (x − r2)·2^(s−k)  +  r2·(2^(s−k) − 1) ]

    Each summand ranges over a class through 0, so [cong_add]'s rule closes
    the bracket: [γ(0,a) + γ(0,b) = γ(0, gcd(a,b))] by Bezout. The first
    summand stays in γ(0, m2): [m2 | x − r2], and multiplying by a power of
    two preserves a divisor. The second stays in γ(0, r2·(2^m1 − 1)) — the
    only place the count enters, [m1 | s − k] giving
    [2^m1 − 1 | 2^(s−k) − 1] ([pow2_ones_divide]), since modulo [2^m1 − 1]
    doubling [m1] times is the identity. The [2^k] outside scales the result
    to the stored modulus [2^k · gcd(m2, r2·(2^m1 − 1))]. And [2^m1 − 1] is
    [gcd {2^(s−k) − 1 | s ∈ S1}], which is what makes that modulus best and
    not merely sound.

    [cong_add] is not *called*: its operand would need a [Z.abs] to keep the
    modulus non-negative, where [Z.gcd] already is, and the [2^k] would cost
    a [cong_mul] against a singleton — three gcds where two shifts do.

    At [m1 = 2], [2^m1 − 1] is 3, so γ(1,6) shifted by {0,2} is
    [(1, gcd(6, 3))] = [(1,3)]: the class survives modulo 3 because 2^2 ≡ 1
    there. γ(1,3) is best but not exact: it contains 10, while the original
    image does not.

    [k] must be non-negative and attained; the modulus may be any divisor
    of the count's ([cong_shiftl_at_sound]), which is what lets the caller
    cap it. *)
Definition cong_shiftl_at (c2 : zcongruence) (k m1 : Z)
    (Hk : 0 <= k <= shiftl_alloc_limit) (Hm1 : 0 <= m1 <= shiftl_alloc_limit)
  : zcongruence :=
  let (r2, m2) := `c2 in
  mk_cong (ZInBits.shiftl r2 (ZInBits.of_Z k (shift_count_to_int k Hk)))
          (ZInBits.shiftl (Z.gcd m2 (r2 * ZInBits.ones (ZInBits.of_Z m1 (shift_count_to_int m1 Hm1)))) (ZInBits.of_Z k (shift_count_to_int k Hk)))
          (ZInBits.shiftl_nonneg _ _ (Z.gcd_nonneg _ _)).

(** The [m1] cap: at [m1 = 1] the rule above reads [(r2·2^k, 2^k·gcd(m2, r2))],
    since [2^1 − 1 = 1]. It is sound at *any* count modulus — [1] divides
    every one ([cong_shiftl_at_sound]) — so it is what a caller answers when
    the count's modulus is out of range, instead of ⊤. Spelled out rather
    than [cong_shiftl_at c2 k 1]: that would rebuild [2^1 − 1] through
    [ZInBits.ones] at run time, and the literal [1] is no constant under the
    [positive] extraction. *)
Definition cong_shiftl_at_coarse (c2 : zcongruence) (k : Z)
    (Hk : 0 <= k <= shiftl_alloc_limit) : zcongruence :=
  let (r2, m2) := `c2 in
  mk_cong (ZInBits.shiftl r2 (ZInBits.of_Z k (shift_count_to_int k Hk)))
          (ZInBits.shiftl (Z.gcd m2 r2) (ZInBits.of_Z k (shift_count_to_int k Hk)))
          (ZInBits.shiftl_nonneg _ _ (Z.gcd_nonneg _ _)).

(** The [k] cap: past [shiftl_alloc_limit] no [2^k] can be computed, but
    [gcd(r2, m2)] divides every point of the class and survives every
    non-negative shift, so [(0, gcd(r2, m2))] holds the image with no shift
    at all. ⊤ only when that gcd is 1. *)
Definition cong_shiftl_gcd (c2 : zcongruence) : zcongruence :=
  let (r2, m2) := `c2 in
  mk_cong 0 (Z.gcd r2 m2) (Z.gcd_nonneg _ _).

(** γ(r2, m2) shifted right by the single count [k], exact when [2^k]
    divides [m2]: the division is then affine on the class,
    [⌊(r2 + m2·t)/2^k⌋ = ⌊r2/2^k⌋ + (m2/2^k)·t]. [2^k] dividing [r2] is
    *not* needed. Otherwise ⊤, which is best on a full class — the class
    points then step by both [⌊m2/2^k⌋] and [⌈m2/2^k⌉], whose gcd is 1.

    The divisibility test is the round trip rather than a [mod]: two shifts
    and a compare, against a division. *)
Definition cong_shiftr_at (c2 : zcongruence) (k : Z)
    (Hk : 0 <= k <= shiftl_alloc_limit) : zcongruence :=
  let '(exist _ (r2, m2) Hm2) := c2 in
  let mk := ZInBits.shiftr m2 (ZInBits.of_Z k (shift_count_to_int k Hk)) in
  if Z.eqb (ZInBits.shiftl mk (ZInBits.of_Z k (shift_count_to_int k Hk))) m2
  then mk_cong (ZInBits.shiftr r2 (ZInBits.of_Z k (shift_count_to_int k Hk))) mk
               (ZInBits.shiftr_nonneg m2 _ Hm2)
  else top_cong.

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

(** * Preimage under [· k]. See [DivTheory.v].

    [{ z | z·k ∈ γ c0 }] for [k ≠ 0], exactly. The multiples of [k] in
    [γ c0] are the meet with [kℤ], one class [(r, m)] in which [k] divides
    both [r] and [m]; dividing a class by a divisor of both is exact,
    [(r/k, |m/k|)], as in [cong_div]'s [const_divides] branch — whose
    divisibility test is unnecessary here. [Bot] when [γ c0] holds no
    multiple of [k]. *)
Definition cong_times_preimage (c0 : zcongruence) (k : Z) (Hk : k <> 0)
  : WithBottom.with_bottom zcongruence :=
  match cong_meet c0 (mk_cong 0 (Z.abs k) (Z.abs_nonneg k)) with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot c =>
      let (r, m) := `c in
      WithBottom.NotBot (mk_cong (fdiv_non_zero r k Hk) (modulus_quot m k Hk)
                                 (Z.abs_nonneg _))
  end.

(** * Backward [Z.div] by a positive constant. See [DivTheory.v].

    The best class of [{ x ∈ γ c2 | x / k ∈ γ c0 }]. With [x = k·q + ρ] and
    [0 <= ρ < k], the set is the union over [ρ] of the pieces
    [γ c2 ∩ (k·γ c0 + ρ)], meets of two classes. A piece is non-empty only
    for [ρ ≡ r2 − k·r0 (mod g)], [g = gcd(k·m0, m2)], so for [ρ1] and its
    successors by [g]; successive pieces are translates by one step (a
    Bezout multiple of [m2]), and the join of the first two is the union's.
    [g = 0] is two singletons. *)
Lemma div_piece_modulus_nonneg (k m0 : Z) : 0 < k -> 0 <= m0 -> 0 <= k * m0.
Proof. intros; lia. Qed.

Lemma gcd_pos_of_ne (a b : Z) : Z.gcd a b <> 0 -> 0 < Z.gcd a b.
Proof. pose proof (Z.gcd_nonneg a b). lia. Qed.

Definition cong_div_preimage_in (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k)
  : WithBottom.with_bottom zcongruence :=
  let '(r2, m2) := `c2 in
  let '(exist _ (r0, m0) Hm0) := c0 in
  let km0 := k * m0 in
  let g := Z.gcd km0 m2 in
  match Z.eq_dec g 0 with
  | left _ => if (0 <=? r2 - k * r0) && (r2 - k * r0 <? k) then WithBottom.NotBot c2
              else WithBottom.Bot
  | right Hg =>
      let rho := mod_positive (r2 - k * r0) g (gcd_pos_of_ne _ _ Hg) in
      if rho <? k then
        match cong_meet c2 (mk_cong (k * r0 + rho) km0 (div_piece_modulus_nonneg k m0 Hk Hm0)) with
        | WithBottom.Bot => WithBottom.Bot
        | WithBottom.NotBot p1 =>
            if rho + g <? k then
              match cong_meet c2 (mk_cong (k * r0 + (rho + g)) km0
                                          (div_piece_modulus_nonneg k m0 Hk Hm0)) with
              | WithBottom.Bot => WithBottom.NotBot p1
              | WithBottom.NotBot p2 => WithBottom.NotBot (cong_join p1 p2)
              end
            else WithBottom.NotBot p1
        end
      else WithBottom.Bot
  end.

(** * Backward [Z.quot] by a positive constant, on a dividend [≤ 0]. See
    [DivTheory.v].

    A class of [{ x ∈ γ c2 | x <= 0, x ÷ k ∈ γ c0 }]: there
    [x ÷ k = −((−x) / k)], so [cong_div_preimage_in] conjugated by
    [cong_opp]. On [x >= 0] truncation is floor and [cong_div_preimage_in]
    itself serves; a negative divisor is [x ÷ k = −(x ÷ (−k))]. *)
Definition cong_quot_preimage_nonpos (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k)
  : WithBottom.with_bottom zcongruence :=
  match cong_div_preimage_in (cong_opp c2) (cong_opp c0) k Hk with
  | WithBottom.Bot => WithBottom.Bot
  | WithBottom.NotBot c => WithBottom.NotBot (cong_opp c)
  end.

(** * Backward multiplication by a geometric progression. See
    [TimesProgressionTheory.v].

    The pieces are visited one [t] at a time; no closed form replaces the
    scan. For [q] a unit modulo [m0], piece [t] is non-empty iff
    [r2·p·q^t ≡ r0] modulo [gcd(m2, m0)]: which [t]s contribute is a
    discrete logarithm.

    [cong_times_piece c2 c0 k] is
    [{ x ∈ γ c2 | x·k ∈ γ c0 }], exactly. *)
Definition cong_times_piece (c2 c0 : zcongruence) (k : Z) (Hk : k <> 0)
  : WithBottom.with_bottom zcongruence :=
  WithBottom.meet cong_meet (WithBottom.NotBot c2) (cong_times_preimage c0 k Hk).

Lemma mul_non_zero (p q : Z) : p <> 0 -> q <> 0 -> p * q <> 0.
Proof. intros; apply Z.neq_mul_0; auto. Qed.

Definition notbotb {A : Type} (r : WithBottom.with_bottom A) : bool :=
  match r with WithBottom.Bot => false | WithBottom.NotBot _ => true end.

(** Where the scan of [cong_times_progression_preimage] stands. [d = gcd(p, m0)]
    settles once [gcd(p·q, m0) = d]; from there the pieces are classes
    modulo [m0 / d] stepping by a unit ([TimesProgressionTheory.v]):
    - [Unsettled d]: not yet;
    - [Searching b]: settled, every piece so far empty, [b] more to try;
    - [Found]: settled, one non-empty piece seen. *)
Inductive scan_phase : Type :=
| Unsettled (d : Z)
| Searching (budget : Z)
| Found.

(** The next phase, or [None] to stop. A settled [d] not dividing [r0]
    leaves every later piece empty; the non-empty pieces past settling recur
    with a period at most [gcd(m2, m0)], so that many empty pieces in a row
    end the search; the second non-empty one holds the rest. *)
Definition scan_step (c2 c0 : zcongruence) (p q : Z)
    (here : WithBottom.with_bottom zcongruence) (ph : scan_phase) : option scan_phase :=
  match ph with
  | Unsettled d =>
      let d' := Z.gcd (p * q) (snd (`c0)) in
      if d' =? d then
        if Z.gcd d (fst (`c0)) =? d then
          if notbotb here then Some Found
          else let B := Z.gcd (snd (`c2)) (snd (`c0)) in
               if B =? 1 then None else Some (Searching (B - 1))
        else None
      else Some (Unsettled d')
  | Searching b =>
      if notbotb here then Some Found
      else if b =? 1 then None else Some (Searching (b - 1))
  | Found => if notbotb here then None else Some Found
  end.

(** The best class of [{ x ∈ γ c2 | x·p·q^t ∈ γ c0 }] over the [t >= 0]
    with [m·t <= k] ([m > 0]): the join of the pieces, [acc] the join so
    far, until [scan_step] stops. Sound at any fuel — out of it, [γ c2] —
    and best when [fuel] covers the [t]s. *)
Fixpoint cong_times_progression_scan (fuel : Fuel.t) (c2 c0 : zcongruence)
    (p q : Z) (Hp : p <> 0) (Hq : q <> 0) (k m : Z) (ph : scan_phase)
    (acc : WithBottom.with_bottom zcongruence) : WithBottom.with_bottom zcongruence :=
  let here := cong_times_piece c2 c0 p Hp in
  let acc' := WithBottom.join cong_join acc here in
  if k <? m then acc'
  else match scan_step c2 c0 p q here ph with
       | None => acc'
       | Some ph' =>
           match fuel with
           | Fuel.Stop => WithBottom.NotBot c2
           | Fuel.More f => cong_times_progression_scan f c2 c0 (p * q) q (mul_non_zero p q Hp Hq) Hq
                      (k - m) m ph' acc'
           end
       end.

Definition cong_times_progression_preimage (fuel : Fuel.t) (c2 c0 : zcongruence)
    (p q : Z) (Hp : p <> 0) (Hq : q <> 0) (k m : Z) : WithBottom.with_bottom zcongruence :=
  cong_times_progression_scan fuel c2 c0 p q Hp Hq k m (Unsettled (Z.gcd p (snd (`c0)))) WithBottom.Bot.

(** * Backward [Z.div] by a geometric progression. See
    [TimesProgressionTheory.v].

    The best class of [{ x ∈ γ c2 | x / (p·q^t) ∈ γ c0 }] over the [t >= 0]
    with [m·t <= k] ([m > 0], [p, q > 0]): the join of the
    [cong_div_preimage_in] pieces. Unlike the product's, these do not settle
    into a progression, so every [t] is visited. Sound at any fuel — out of
    it, [γ c2] — and best when [fuel] covers the [t]s. *)
Lemma mul_pos (p q : Z) : 0 < p -> 0 < q -> 0 < p * q.
Proof. intros; apply Z.mul_pos_pos; auto. Qed.

Fixpoint cong_div_progression_preimage (fuel : Fuel.t) (c2 c0 : zcongruence)
    (p q : Z) (Hp : 0 < p) (Hq : 0 < q) (k m : Z) : WithBottom.with_bottom zcongruence :=
  let here := cong_div_preimage_in c2 c0 p Hp in
  if k <? m then here
  else match fuel with
       | Fuel.Stop => WithBottom.NotBot c2
       | Fuel.More f => WithBottom.join cong_join here
                  (cong_div_progression_preimage f c2 c0 (p * q) q (mul_pos p q Hp Hq) Hq (k - m) m)
       end.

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

End Private.

#[local] Definition cong_add := Private.cong_add.
#[local] Definition cong_opp := Private.cong_opp.
#[local] Definition cong_sub := Private.cong_sub.
#[local] Definition cong_mul := Private.cong_mul.
#[local] Definition cong_shiftl_at := Private.cong_shiftl_at.
#[local] Definition cong_shiftl_at_coarse := Private.cong_shiftl_at_coarse.
#[local] Definition cong_shiftl_gcd := Private.cong_shiftl_gcd.
#[local] Definition cong_shiftr_at := Private.cong_shiftr_at.
#[local] Definition cong_div := Private.cong_div.
#[local] Definition cong_times_preimage := Private.cong_times_preimage.
#[local] Definition cong_div_preimage_in := Private.cong_div_preimage_in.
#[local] Definition cong_quot_preimage_nonpos := Private.cong_quot_preimage_nonpos.
#[local] Definition scan_step := Private.scan_step.
#[local] Definition cong_times_progression_preimage := Private.cong_times_progression_preimage.
#[local] Definition cong_div_progression_preimage := Private.cong_div_progression_preimage.
#[local] Definition quot_gcd_compute := Private.quot_gcd_compute.
#[local] Definition cong_quot := Private.cong_quot.
#[local] Definition cong_le := Private.cong_le.
#[local] Definition may_be_true_eqb := Private.may_be_true_eqb.
#[local] Definition may_be_false_eqb := Private.may_be_false_eqb.
#[local] Definition cong_eqb := Private.cong_eqb.
