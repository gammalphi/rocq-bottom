(* DivTheory.v - [Z.div] (floor division) transfer function for the Congruence
   single-value abstraction: [cong_div] takes two congruences (r, m) and
   returns a congruence. Split out of Congruence.v.

   The operations themselves live in [ZCongruenceOps.v]; this file is proofs only. *)

(* STATUS: div (Z.div): best (cong_div_best) — exact in cases A/B/D1.
   The carry/pigeonhole helpers it shares with [QuotTheory.v]
   ([Z_div_add_carry], [exists_no_carry_step], [exists_carry_step],
   [carry_witnesses_divides_one]) stay in Congruence.v. *)

Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Stdlib.Bool.Bool.
Require Import Quadrivalent.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.ZArith.Znumtheory.
Require Import ZTheory.
From FastExtraction Require Import ZPrimitives.
Require Import ZCongruence.
Require Import ZCongruenceTheory.
Require Import Transfer_function.ZCongruence.ZCongruenceOps.
Import ZCongruenceOps.Private.

Open Scope Z_scope.
Generalizable All Variables.

(** * Division. *)

(** Integer division does not preserve congruence structure in general;
    we identify the cases where a tight result exists:

    - Divide by the singleton {0}: Coq's [a / 0 = 0], so the concrete
      result is {0}, exactly represented by (0, 0).

    - Divide by a nonzero constant r2 with r2 ∣ m1: the concrete set is
      γ(r1/r2, m1/r2) exactly, by Z.div_add.

    - Otherwise: fall back to top (0, 1).

    Note: in the generic "r2 ∣ m1" case we no longer require r2 ∣ r1
    (Coq's [/] is [Z.div], which is defined even on non-multiples).
    Best-abstraction proofs below handle each case separately. *)

(** The const-divides result modulus is [modulus_quot m d] — [m / d] with
    a negative divisor negated away. Divisibility is blind to that sign,
    so the [_total] lemmas state the mathematical modulus [m / d] through
    [modulus_quot_divide] (ZCongruenceOps.v). *)

(** [(d | m)] read off [cong_div]'s guard. *)
Definition divide_mod_eq (m d : Z) (Hd : d <> 0) (H : m mod d = 0) : (d | m) :=
  proj1 (Z.mod_divide m d Hd) H.


Lemma cong_div_sound:
  binary_overapproximation cong cong (WithBottom.ad cong) cong_div
    (collecting_div).
Proof.
  move=> a2 a1 c0 [c2 [c1 [Hc2_in_a2 [Hc1_in_a1 [Hc1_ne Hc0]]]]].
  move: a2 a1 Hc2_in_a2 Hc1_in_a1 => [[ra ma] Hma] [[rb mb] Hmb] Ha Hb.
  rewrite /cong_div. cbn [proj1_sig proj2_sig].
  case Hmbz: (mb =? 0); last first.
  { (* mb ≠ 0: dividend_zero if dividend is {0}, else top. *)
    move: Hmbz => /Z.eqb_neq _.
    case Hr1m1 : ((ma =? 0) && (ra =? 0)); last first.
    - (* nonconstant_divisor (top): NotBot top_cong, γ = ℤ. *)
      simpl. move: Hc0 => <-. exact: cong_gamma_top.
    - (* dividend_zero: c2 = 0 forces Z.div 0 c1 = 0 ∈ γ(0,0). *)
      move/andP: Hr1m1 => [/Z.eqb_eq Hmaz /Z.eqb_eq Hraz].
      subst ra ma.
      move/gamma_singleton in Ha.
      simpl. move: Hc0 => <-. rewrite Ha Zdiv_0_l.
      by apply/gamma_singleton. }
  move: Hmbz => /Z.eqb_eq Hmb0.
  case: (Z.eq_dec rb 0) => Hrb.
  { (* divisor_zero: divisor set = {0}, but c1 ≠ 0 is required — contradiction. *)
    move: Hrb => Hrb. subst rb mb.
    move/gamma_singleton in Hb.
    by rewrite Hb in Hc1_ne. }
  case Hma_mod : (divisible ma rb Hrb); last first.
  - (* const_pos/neg (top). *)
    simpl. move: Hc0 => <-. exact: cong_gamma_top.
  - (* const_divides. *)
    move: Hma_mod; rewrite /divisible => /Z.eqb_eq Hma_mod.
    subst mb. move/gamma_singleton in Hb.
    unfold_set in Ha. move: Ha => [k Hk].
    have Hma_eq : ma = rb * (ma / rb) by have := Z.div_mod ma rb Hrb; lia.
    have Hc2 : c2 = ra + (k * (ma / rb)) * rb by nia.
    move: Hc0 => <-. rewrite Hc2 Hb (Z.div_add _ _ _ Hrb).
    rewrite /ZPrimitives.fdiv_non_zero. unfold_set.
    have Hkey : (ma / rb | ra / rb + k * (ma / rb) - ra / rb) by exists k; lia.
    exact (proj2 (modulus_quot_divide ma rb Hrb Hma
                    (divide_mod_eq ma rb Hrb Hma_mod)
                    (ra / rb + k * (ma / rb) - ra / rb))
                 Hkey).
Qed.

(** ** Total-semantics case lemmas (on [cong]).

    Each branch of [cong_div]'s dispatch — keyed by the shape of the
    divisor and dividend — is proved here as a standalone
    [ExactlyRepresents] or [BestAbstraction] over the *total* collecting
    set. The [WithBottom] wrappers further below ([cong_div_best_*]) lift
    these to the partial (divisor ≠ 0) semantics that [cong_div_best]
    dispatches on; the [_total] suffix marks this total-set kernel. *)

(** Divisor is the constant {0}: the result set is {0}, best is (0,0). *)
Lemma cong_div_exact_divisor_zero_total (r1 m1 : Z) (Hm1 : 0 <= m1) :
  ExactlyRepresents (A:=cong) (singleton 0)
    (collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1))
                                     (γ[cong] (singleton 0))).
Proof.
  split.
  - (* γ(0,0) ⊆ S *)
    move=> c. move/gamma_singleton => ->. exists r1, 0. split; [|split].
    + by exists 0; lia.
    + by apply/gamma_singleton.
    + exact: Zdiv_0_r.
  - (* S ⊆ γ(0,0) *)
    move=> c. unfold_set. move=> [c2 [c1 [_ [Hc1 Hdef]]]].
    move/gamma_singleton in Hc1.
    rewrite Hc1 Zdiv_0_r in Hdef. subst c.
    by apply/gamma_singleton.
Qed.

Lemma cong_div_best_divisor_zero_total (r1 m1 : Z) (Hm1 : 0 <= m1) :
  BestAbstraction (A:=cong) (singleton 0)
    (collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1))
                                     (γ[cong] (singleton 0))).
Proof.
  apply: is_alpha_is_best_abstraction.
  apply: exact_is_is_alpha. exact: cong_div_exact_divisor_zero_total.
Qed.

(** Constant divisor r2 ≠ 0 with r2 ∣ m1: then γ(r1,m1) / {r2} =
    γ(r1/r2, m1/r2) exactly; the emitted modulus is
    [modulus_quot], the same set by [modulus_quot_divide]. *)
Lemma cong_div_exact_const_divides_total (r1 m1 r2 : Z) (Hm1 : 0 <= m1)
      (Hr2 : r2 <> 0) (Hdivs : (r2 | m1)) :
  ExactlyRepresents (A:=cong)
    (mk_cong (r1 / r2) (Z.abs (Z.quot m1 r2)) (Z.abs_nonneg _))
    (collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1))
                                     (γ[cong] (singleton r2))).
Proof.
  have Hm1_eq : m1 = (m1 / r2) * r2.
  { case: Hdivs => q ->. by rewrite (Z.div_mul _ _ Hr2). }
  have Hdiv_eq : forall k, (r1 + k * m1) / r2 = r1 / r2 + k * (m1 / r2).
  { move=> k.
    have -> : r1 + k * m1 = r1 + (k * (m1 / r2)) * r2 by nia.
    exact: Z.div_add _ _ _ Hr2. }
  split.
  - (* γ(r1/r2, m1/r2) ⊆ S: given c = r1/r2 + k·(m1/r2), produce
       c2 = r1 + k·m1, c1 = r2 with Z.div c2 r2 = c. *)
    move=> c. unfold_set. move=> [k Hk].
    have Hk' : (m1 / r2 | c - r1 / r2).
      by apply: (proj1 (modulus_quot_divide m1 r2 Hr2 Hm1 Hdivs _)); exists k.
    case: Hk' => k' Hk'.
    exists (r1 + k' * m1), r2. split; [|split].
    + by exists k'; lia.
    + by apply/gamma_singleton.
    + rewrite Hdiv_eq. lia.
  - (* S ⊆ γ(r1/r2, m1/r2): unfold Z.div via Z.div_add. *)
    move=> c. unfold_set.
    move=> [c2 [c1 [[k Hk] [Hc1 Hdef]]]].
    move/gamma_singleton in Hc1. subst c1.
    have Hc2 : c2 = r1 + k * m1 by lia. subst c2.
    rewrite -Hdef Hdiv_eq.
    apply: (proj2 (modulus_quot_divide m1 r2 Hr2 Hm1 Hdivs _)).
    exists k. lia.
Qed.

Lemma cong_div_best_const_divides_total (r1 m1 r2 : Z) (Hm1 : 0 <= m1)
      (Hr2 : r2 <> 0) (Hdivs : (r2 | m1)) :
  BestAbstraction (A:=cong)
    (mk_cong (r1 / r2) (Z.abs (Z.quot m1 r2)) (Z.abs_nonneg _))
    (collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1))
                                     (γ[cong] (singleton r2))).
Proof.
  apply: is_alpha_is_best_abstraction.
  apply: exact_is_is_alpha. exact: cong_div_exact_const_divides_total.
Qed.

(** ** Constant divisor (positive) not dividing m1. Top (0, 1) is the
    best abstraction, but NOT γ-exact: the quotient set
    [{(r1+k·m1)/r2 : k ∈ ℤ}] generally skips integers.

    Proof is constructive (no classical reasoning) so the infrastructure
    ports cleanly to a future Z.quot variant.

    High-level strategy. Let q := m1/r2 and rm := m1 mod r2 (so 0 < rm < r2
    because ¬(r2 ∣ m1)). For any overapproximating abstraction (r', m'), we
    derive m' ∣ 1 — which forces m' = ±1 and hence (0,1) ⊑ (r',m').

    Fix k and look at V(k) := (r1 + k·m1)/r2. Consecutive gaps
    V(k+1) − V(k) equal q + carry(k), where carry(k) ∈ {0, 1}. All gaps
    are divisible by m' (since m' divides each V(k) − r'). So if we can
    exhibit one step with carry = 0 (giving m' ∣ q) and one step with
    carry = 1 (giving m' ∣ q+1), then m' ∣ (q+1) − q = 1.

    Existence of both kinds of step follows from the telescoping sum
    V(r2) − V(0) = m1 = r2·q + rm with 0 < rm < r2: the total carry across
    r2 steps equals rm, which is neither 0 nor r2, so some step carries and
    some doesn't. Helpers [exists_no_carry_step] and [exists_carry_step]
    produce the witnesses constructively via [natlike_ind]. *)


(** Main const-positive lemma: top is best when the divisor is a known
    nonzero positive constant and does not divide m1. *)

Lemma cong_div_best_const_pos_total r1 m1 r2 (Hm1 : 0 <= m1) :
  0 < r2 -> ~(r2 | m1) ->
  BestAbstraction (A:=cong) top_cong
    (collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1))
                                     (γ[cong] (singleton r2))).
Proof.
  move=> Hr2 Hnd.
  split.
  - move=> c _. exact: cong_gamma_top.
  - move=> [[r' m'] Hm'] HS.
    have V_in : forall k, 0 <= k <= r2 -> (m' | (r1 + k*m1) / r2 - r').
    { move=> k _.
      have Hmem : (r1 + k*m1) / r2 ∈ γ[cong] (mk_cong r' m' Hm').
      { apply: HS. unfold_set. exists (r1 + k*m1), r2.
        split; [by exists k; lia
               |split; [by exists 0; lia | reflexivity]]. }
      by unfold_set in Hmem. }
    have Hone := carry_witnesses_divides_one _ _ _ _ _ Hr2 Hnd V_in.
    split; first exact: Hone.
    apply: Z.divide_trans Hone _. exact: Z.divide_1_l.
Qed.

(** Constant negative divisor not dividing m1, by reduction to the positive case.

    Key observation: for c ≠ 0, [Z.div_opp_opp] gives (-a)/(-c) = a/c.
    So for r2 < 0, the quotient set
      {c1/r2 : c1 ∈ γ(r1, m1)}
    equals (via the bijection c1 ↔ -c1)
      {c1'/(-r2) : c1' ∈ γ(-r1, m1)}.
    The latter is exactly the case-C-positive set for (−r1, m1) divided by
    (−r2, 0). We transport [BestAbstraction] across this set equality. *)
Lemma cong_div_best_const_neg_total r1 m1 r2 (Hm1 : 0 <= m1) :
  r2 < 0 -> ~(r2 | m1) ->
  BestAbstraction (A:=cong) top_cong
    (collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1))
                                     (γ[cong] (singleton r2))).
Proof.
  move=> Hr2 Hnd.
  have Hr2_ne : r2 <> 0 by lia.
  have Hr2' : 0 < -r2 by lia.
  have Hnd' : ~(-r2 | m1).
  { move=> [k Hk]. apply: Hnd. by exists (-k); lia. }
  have HC := cong_div_best_const_pos_total (-r1) m1 (-r2) Hm1 Hr2' Hnd'.
  have Hset : forall z,
    z ∈ collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (singleton r2))
    <-> z ∈ collecting_binary_forward Z.div (γ[cong] (mk_cong (-r1) m1 Hm1)) (γ[cong] (singleton (-r2))).
  { move=> z. split.
    - move=> H. unfold_set in H. move: H => [c1 [c2 [Hc1 [Hc2 Hd]]]].
      unfold_set. exists (-c1), (-c2). split; [|split].
      + unfold_set in Hc1. unfold_set. case: Hc1 => k Hk. by exists (-k); lia.
      + move/gamma_singleton :Hc2 => ->.
        by exists 0; lia.
      + have Hc2eq : c2 = r2 by move/gamma_singleton :Hc2.
        rewrite Hc2eq. rewrite (Z.div_opp_opp _ _ Hr2_ne).
        by rewrite -Hc2eq.
    - move=> H. unfold_set in H. move: H => [c1' [c2' [Hc1' [Hc2' Hd]]]].
      unfold_set. exists (-c1'), (-c2'). split; [|split].
      + unfold_set in Hc1'. unfold_set. case: Hc1' => k Hk. by exists (-k); lia.
      + move/gamma_singleton :Hc2' => ->.
        by exists 0; lia.
      + have Hc2eq : c2' = -r2 by move/gamma_singleton :Hc2'.
        have Hne : -r2 <> 0 by lia.
        rewrite Hc2eq in Hd. rewrite Hc2eq.
        by rewrite (Z.div_opp_opp _ _ Hne). }
  case: HC => HO HB. split.
  - move=> c Hc. apply: HO. by apply/Hset.
  - move=> [[r' m'] Hm'] Ha'. apply: HB.
    move=> c Hc. apply: Ha'. by apply/Hset.
Qed.

(** ** Non-constant divisor (m2 ≠ 0), split on the dividend.

    Dividend exactly {0} (r1 = m1 = 0): result = {0}, best (0,0).
    Dividend non-{0}: result contains {0, -1}, best (0,1). *)

(** Dividend exactly {0} is actually γ-exact: γ(r1,m1) = {0} forces c1 = 0,
    so every element of S is Z.div 0 c2 = 0, and conversely 0 is reached by
    picking c1 = 0 and any c2 ∈ γ(r2,m2). Thus S = {0} = γ(0,0). *)
Lemma cong_div_exact_dividend_zero_total r2 m2 (Hm2 : 0 <= m2) :
  m2 <> 0 ->
  ExactlyRepresents (A:=cong) (singleton 0)
    (collecting_binary_forward Z.div (γ[cong] (singleton 0))
                                     (γ[cong] (mk_cong r2 m2 Hm2))).
Proof.
  move=> Hm2nz.
  split.
  - (* γ(0,0) ⊆ S: γ(0,0) = {0}, and 0 ∈ S witnessed by c1 = 0, c2 = r2. *)
    move=> c. move/gamma_singleton => ->.
    unfold_set. exists 0, r2. split; [by apply/gamma_singleton|].
    split; [by exists 0; lia|]. by rewrite Zdiv_0_l.
  - (* S ⊆ γ(0,0): any z ∈ S has z = Z.div c1 c2 with c1 ∈ γ(0,0) = {0},
       so c1 = 0 and z = 0/c2 = 0 ∈ γ(0,0). *)
    move=> c Hc. unfold_set in Hc. case: Hc => [c1 [c2 [Ha [_ Hd]]]].
    move/gamma_singleton in Ha.
    rewrite -Hd Ha Zdiv_0_l. by apply/gamma_singleton.
Qed.

Lemma cong_div_best_dividend_zero_total r2 m2 (Hm2 : 0 <= m2) :
  m2 <> 0 ->
  BestAbstraction (A:=cong) (singleton 0)
    (collecting_binary_forward Z.div (γ[cong] (singleton 0))
                                     (γ[cong] (mk_cong r2 m2 Hm2))).
Proof.
  move=> Hm2nz.
  apply: is_alpha_is_best_abstraction.
  apply: exact_is_is_alpha.
  exact: cong_div_exact_dividend_zero_total.
Qed.

(** Non-constant divisor (m2 ≠ 0) with dividend not exactly {0}. Top (0, 1)
    is best but NOT γ-exact (the quotient set is typically bounded, e.g.
    {r1/c : c ∈ γ(r2,m2)} for m1 = 0 is finite).

    Strategy: force m' ∣ 1 by exhibiting BOTH 0 and −1 in the quotient set.
    Pick any nonzero c1 ∈ γ(r1,m1). Since γ(r2,m2) is an arithmetic
    progression with step |m2| ≥ 1, we can reach divisors of arbitrarily
    large magnitude on both sides: c2p := r2 + A·sgn(m2)·m2 > |c1| and
    c2n := r2 − A·sgn(m2)·m2 < −|c1| (for A := |c1| + |r2| + 1).
    Then c1/c2p and c1/c2n realize {0, −1}:
      - if c1 > 0: c1/c2p = 0 (small nonneg dividend); c1/c2n = −1.
      - if c1 < 0: c1/c2p = −1; c1/c2n = 0 (by symmetric bounds).
    From m' ∣ (0 − r') and m' ∣ (−1 − r'), we get m' ∣ 1. *)
Lemma cong_div_best_nonconstant_divisor_total r1 m1 r2 m2
      (Hm1 : 0 <= m1) (Hm2 : 0 <= m2) :
  m2 <> 0 -> (r1 <> 0 \/ m1 <> 0) ->
  BestAbstraction (A:=cong) top_cong
    (collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1))
                                     (γ[cong] (mk_cong r2 m2 Hm2))).
Proof.
  move=> Hm2nz Hne.
  split.
  - (* γ(0,1) = ℤ, so S ⊆ γ(0,1) trivially. *)
    move=> c _. exact: cong_gamma_top.
  - move=> [[r' m'] Hm'] HS.
    (* Step 1: pick c1 ∈ γ(r1,m1) with c1 ≠ 0. *)
    have [c1 [Hc1_in Hc1_ne]] : exists c1, c1 ∈ γ[cong] (mk_cong r1 m1 Hm1) /\ c1 <> 0.
    { case: (Z.eq_dec r1 0) => [Hr1|Hr1].
      - (* r1 = 0; then m1 ≠ 0 *)
        have Hm1nz : m1 <> 0 by case: Hne => //; rewrite Hr1.
        exists m1. split; last exact Hm1nz.
        unfold_set. exists 1. lia.
      - exists r1. split; last exact Hr1.
        unfold_set. by exists 0; lia. }
    (* Step 2: construct c2p, c2n ∈ γ(r2,m2) with c2p > |c1|, c2n < -|c1|. *)
    pose A := Z.abs c1 + Z.abs r2 + 1.
    have HA1 : 1 <= A.
    { rewrite /A. have := Z.abs_nonneg c1. have := Z.abs_nonneg r2. lia. }
    have Hm2_abs : 1 <= Z.abs m2.
    { have := Z.abs_nonneg m2.
      case: (Z.abs_spec m2) => [[_ ->]|[_ ->]]; lia. }
    have Hsgn_mul : Z.sgn m2 * m2 = Z.abs m2.
    { have := Z.abs_sgn m2. nia. }
    pose c2p := r2 + A * Z.sgn m2 * m2.
    pose c2n := r2 - A * Z.sgn m2 * m2.
    have Hc2p_eq : c2p = r2 + A * Z.abs m2.
    { rewrite /c2p. have := Hsgn_mul. nia. }
    have Hc2n_eq : c2n = r2 - A * Z.abs m2.
    { rewrite /c2n. have := Hsgn_mul. nia. }
    have Hc1_abs : Z.abs c1 <= c1 \/ c1 <= - Z.abs c1.
    { case: (Z.abs_spec c1); lia. }
    have Hr2_abs : - Z.abs r2 <= r2 <= Z.abs r2.
    { case: (Z.abs_spec r2); lia. }
    have Hc2p_big : Z.abs c1 < c2p.
    { rewrite Hc2p_eq /A. nia. }
    have Hc2n_small : c2n < - Z.abs c1.
    { rewrite Hc2n_eq /A. nia. }
    have Hc2p_pos : 0 < c2p.
    { have := Z.abs_nonneg c1. lia. }
    have Hc2n_neg : c2n < 0.
    { have := Z.abs_nonneg c1. lia. }
    have Hc2p_in : c2p ∈ γ[cong] (mk_cong r2 m2 Hm2).
    { unfold_set. exists (A * Z.sgn m2). rewrite /c2p. ring. }
    have Hc2n_in : c2n ∈ γ[cong] (mk_cong r2 m2 Hm2).
    { unfold_set. exists (- (A * Z.sgn m2)). rewrite /c2n. ring. }
    (* Step 3: show 0 ∈ S and -1 ∈ S *)
    have Hc1_bounds : - c2p < c1 < c2p.
    { have := Z.abs_nonneg c1. case: (Z.abs_spec c1); lia. }
    have H0_in : 0 ∈ collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (mk_cong r2 m2 Hm2)).
    { case: (Z_lt_le_dec 0 c1) => Hsgn.
      - (* c1 > 0: c1/c2p = 0 *)
        unfold_set. exists c1, c2p. split; first done. split; first done.
        apply: Z.div_small. lia.
      - (* c1 < 0: c1/c2n = 0 *)
        unfold_set. exists c1, c2n. split; first done. split; first done.
        have Hc2n_ne : c2n <> 0 by lia.
        apply/Z.div_small_iff => //. right. lia. }
    have Hm1_in : (-1) ∈ collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (mk_cong r2 m2 Hm2)).
    { case: (Z_lt_le_dec 0 c1) => Hsgn.
      - (* c1 > 0, c2n < 0 < c1 < -c2n: c1/c2n = -1 *)
        unfold_set. exists c1, c2n. split; first done. split; first done.
        symmetry. apply: (Z.div_unique _ _ (-1) (c1 + c2n)); lia.
      - (* c1 < 0, c2p > -c1 > 0: c1/c2p = -1 *)
        unfold_set. exists c1, c2p. split; first done. split; first done.
        symmetry. apply: (Z.div_unique _ _ (-1) (c1 + c2p)); lia. }
    (* Step 4: both 0 and -1 lie in γ(r',m'), and their difference is 1. *)
    have := HS _ H0_in. unfold_set => H0'.    (* m' | 0 - r' *)
    have := HS _ Hm1_in. unfold_set => Hm1'.  (* m' | -1 - r' *)
    have Hone : (m' | 1).
    { have Hd : (m' | (0 - r') - (-1 - r')) by apply: Z.divide_sub_r.
      have -> : 1 = (0 - r') - (-1 - r') by ring.
      exact Hd. }
    (* order (0, 1) (r', m') = (m' | 1) ∧ (m' | 0 - r'); both established. *)
    split; first exact: Hone.
    exact: H0'.
Qed.

(** ** Lifting helpers to [WithBottom]-wrapped best abstractions.

    The generic lemmas [WithBottom.WithBottom.BestAbstraction_NotBot],
    [WithBottom.BestAbstraction_Bot] (in [AbstractionCombination]) and
    [best_abstraction_equiv] (in [Abstraction]) do the heavy lifting.
    Below we add only a partial/total set-equivalence tailored to
    [collecting_binary_forward(_partial)] when the divisor set has no 0. *)

Lemma collecting_div_partial_total_nz (S2 S1 : propset Z) :
  (forall c, c ∈ S1 -> c <> 0) ->
  collecting_binary_forward Z.div S2 S1 ⊆⊇
  collecting_div S2 S1.
Proof.
  move=> Hnz. split.
  - move=> c [c2 [c1 [Hc2 [Hc1 Hd]]]].
    exists c2, c1. split; [|split; [|split]]; by [|apply: Hnz].
  - by move=> c [c2 [c1 [Hc2 [Hc1 [_ Hd]]]]]; exists c2, c1.
Qed.

(** ** Best-abstraction case lemmas lifted to [WithBottom]. *)

Lemma cong_div_best_divisor_zero (r1 m1 : Z) (Hm1 : 0 <= m1) :
  BestAbstraction (A:=WithBottom.ad cong) WithBottom.Bot
    (collecting_div
       (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (singleton 0))).
Proof.
  apply: WithBottom.BestAbstraction_Bot.
  move=> c [c2 [c1 [_ [Hc1 [Hne _]]]]].
  unfold_set in Hc1. case: Hc1 => [k Hk].
  have : c1 = 0 by nia.
  by move/Hne.
Qed.

(** Shared witness that r1/r2 is in the partial set when r2 ≠ 0. *)
Local Lemma const_divisor_elem r1 m1 r2 (Hm1 : 0 <= m1) :
  r2 <> 0 ->
  (r1 / r2) ∈ collecting_div
                (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (singleton r2)).
Proof.
  move=> Hr2. exists r1, r2.
  split; [by exists 0; lia|].
  split; [by exists 0; lia|].
  split; [exact Hr2 | reflexivity].
Qed.

Lemma cong_div_best_const_divides (r1 m1 r2 : Z) (Hm1 : 0 <= m1)
      (Hr2 : r2 <> 0) (Hdivs : (r2 | m1)) :
  BestAbstraction (A:=WithBottom.ad cong)
    (WithBottom.NotBot
       (mk_cong (r1 / r2) (Z.abs (Z.quot m1 r2)) (Z.abs_nonneg _)))
    (collecting_div
       (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (singleton r2))).
Proof.
  have Hnz : forall c, c ∈ γ[cong] (singleton r2) -> c <> 0.
  { move=> c. move/gamma_singleton => ->. exact: Hr2. }
  have Heq := collecting_div_partial_total_nz _ _ Hnz.
  apply: WithBottom.BestAbstraction_NotBot; first by exists (r1 / r2); exact: const_divisor_elem.
  rewrite -Heq.
  exact: cong_div_best_const_divides_total.
Qed.

Lemma cong_div_best_const_pos (r1 m1 r2 : Z) (Hm1 : 0 <= m1) :
  0 < r2 -> ~(r2 | m1) ->
  BestAbstraction (A:=WithBottom.ad cong) (WithBottom.NotBot top_cong)
    (collecting_div
       (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (singleton r2))).
Proof.
  move=> Hr2 Hnd.
  have Hnz : forall c, c ∈ γ[cong] (singleton r2) -> c <> 0.
  { move=> c. move/gamma_singleton => ->. lia. }
  have Heq := collecting_div_partial_total_nz _ _ Hnz.
  apply: WithBottom.BestAbstraction_NotBot;
    first by exists (r1 / r2); apply: const_divisor_elem; lia.
  rewrite -Heq.
  exact: cong_div_best_const_pos_total.
Qed.

Lemma cong_div_best_const_neg (r1 m1 r2 : Z) (Hm1 : 0 <= m1) :
  r2 < 0 -> ~(r2 | m1) ->
  BestAbstraction (A:=WithBottom.ad cong) (WithBottom.NotBot top_cong)
    (collecting_div
       (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (singleton r2))).
Proof.
  move=> Hr2 Hnd.
  have Hnz : forall c, c ∈ γ[cong] (singleton r2) -> c <> 0.
  { move=> c. move/gamma_singleton => ->. lia. }
  have Heq := collecting_div_partial_total_nz _ _ Hnz.
  apply: WithBottom.BestAbstraction_NotBot;
    first by exists (r1 / r2); apply: const_divisor_elem; lia.
  rewrite -Heq.
  exact: cong_div_best_const_neg_total.
Qed.

(** Dividend = {0}. The total and partial sets differ when 0 ∈ γ(r2,m2)
    (total has 0 from 0/0, partial has 0 from 0/nonzero). Both are exactly
    {0} under m2 ≠ 0, so the transport is direct. *)
Lemma cong_div_best_dividend_zero (r2 m2 : Z) (Hm2 : 0 <= m2) :
  m2 <> 0 ->
  BestAbstraction (A:=WithBottom.ad cong) (WithBottom.NotBot (singleton 0))
    (collecting_div
       (γ[cong] (singleton 0)) (γ[cong] (mk_cong r2 m2 Hm2))).
Proof.
  move=> Hm2nz.
  (* γ(r2, m2) is infinite and has elements ≠ 0. *)
  have [c1 [Hc1_in Hc1_ne]] : exists c1, c1 ∈ γ[cong] (mk_cong r2 m2 Hm2) /\ c1 <> 0.
  { case: (Z.eq_dec r2 0) => Hr2.
    - exists (r2 + m2). split; last by rewrite Hr2; lia.
      unfold_set. by exists 1; lia.
    - exists r2. split; last exact Hr2.
      unfold_set. by exists 0; lia. }
  have Heq : collecting_binary_forward Z.div (γ[cong] (singleton 0)) (γ[cong] (mk_cong r2 m2 Hm2))
             ⊆⊇
             collecting_div
               (γ[cong] (singleton 0)) (γ[cong] (mk_cong r2 m2 Hm2)).
  { split.
    - move=> c [c2 [c1' [Ha [Hb Hd]]]].
      move/gamma_singleton in Ha.
      subst c2. rewrite Zdiv_0_l in Hd. subst c.
      (* c = 0 is still in partial: witness c1 (nonzero). *)
      exists 0, c1. split; [by apply/gamma_singleton|].
      split; [exact Hc1_in|]. split; [exact Hc1_ne|].
      exact: Zdiv_0_l.
    - by move=> c [c2 [c1' [Ha [Hb [_ Hd]]]]]; exists c2, c1'. }
  apply: WithBottom.BestAbstraction_NotBot.
  - exists 0. apply: (proj1 Heq).
    exists 0, c1. split; [by exists 0; lia|].
    split; [exact Hc1_in| exact: Zdiv_0_l].
  - rewrite -Heq.
    exact: cong_div_best_dividend_zero_total.
Qed.

(** Non-constant divisor. When [0 ∈ γ(r2,m2)] the total and partial
    sets differ only in whether [0] comes from a [c2 = 0] pair. We build
    a partial-set witness of [0] by picking any c1 ∈ γ(r1,m1) and a
    nonzero c2 ∈ γ(r2,m2) of matching sign and larger magnitude; the
    quotient is then forced to [0]. With that, partial ⊆⊇ total. *)
Lemma cong_div_d2_partial_total r1 m1 r2 m2 (Hm1 : 0 <= m1) (Hm2 : 0 <= m2) :
  m2 <> 0 ->
  collecting_binary_forward Z.div (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (mk_cong r2 m2 Hm2)) ⊆⊇
  collecting_div
    (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (mk_cong r2 m2 Hm2)).
Proof.
  move=> Hm2nz.
  have Hsgn_mul : Z.sgn m2 * m2 = Z.abs m2 by have := Z.abs_sgn m2; nia.
  have Hm2_abs : 1 <= Z.abs m2.
  { have Hm2' : m2 <> 0 := Hm2nz.
    case: (Z.abs_spec m2) => [[? ->]|[? ->]]; lia. }
  split; last by move=> c [c2 [c1 [Ha [Hb [_ Hd]]]]]; exists c2, c1.
  move=> c [c2 [c1 [Ha [Hb Hd]]]].
  case: (Z.eq_dec c1 0) => [Hc1_0|Hnz]; last by exists c2, c1.
  subst c1. rewrite Zdiv_0_r in Hd. subst c.
  (* Rebuild 0 via a nonzero c1' of same sign as c2 with |c1'| > |c2|. *)
  pose A := Z.abs c2 + Z.abs r2 + 1.
  pose s := Z.sgn c2 + (if c2 =? 0 then 1 else 0).  (* ensures s ≠ 0 *)
  pose c1' := r2 + (s * A) * Z.sgn m2 * m2.
  have HA : 1 <= A.
  { rewrite /A. have := Z.abs_nonneg c2. have := Z.abs_nonneg r2. lia. }
  have Hs_val : s = 1 \/ s = -1.
  { rewrite /s. case: (Z.eqb_spec c2 0) => [->|Hne] /=.
    - by left.
    - case: (Z.lt_trichotomy c2 0) => [Hl|[Hz|Hp]]; [right|done|left].
      + by rewrite Z.sgn_neg //; lia.
      + by rewrite Z.sgn_pos //; lia. }
  have Hs_sgn : (s = 1 -> 0 <= c2) /\ (s = -1 -> c2 <= 0).
  { rewrite /s. case: (Z.eqb_spec c2 0) => [->|Hne] /=.
    - by split; [|lia].
    - have := Z.sgn_null_iff c2. have := Z.sgn_pos_iff c2.
      have := Z.sgn_neg_iff c2.
      case: (Z.sgn c2); lia. }
  have Hr2_abs : - Z.abs r2 <= r2 <= Z.abs r2 by case: (Z.abs_spec r2); lia.
  have Hc2_abs : - Z.abs c2 <= c2 <= Z.abs c2 by case: (Z.abs_spec c2); lia.
  have Hc1'_eq : c1' = r2 + s * A * Z.abs m2.
  { rewrite /c1'. have := Hsgn_mul. nia. }
  have Hc1'_ne : c1' <> 0 by rewrite Hc1'_eq /A; case: Hs_val => ->; nia.
  have Hc1'_in : c1' ∈ γ[cong] (mk_cong r2 m2 Hm2).
  { unfold_set. by exists (s * A * Z.sgn m2); rewrite /c1'; ring. }
  exists c2, c1'. split; first done. split; first done. split; first exact Hc1'_ne.
  apply/Z.div_small_iff => //. rewrite Hc1'_eq /A.
  case: Hs_val => Hs.
  - left. split; [apply (proj1 Hs_sgn); exact Hs | rewrite Hs; nia].
  - right. split; [rewrite Hs; nia | apply (proj2 Hs_sgn); exact Hs].
Qed.

Lemma cong_div_best_nonconstant_divisor (r1 m1 r2 m2 : Z)
      (Hm1 : 0 <= m1) (Hm2 : 0 <= m2) :
  m2 <> 0 -> (r1 <> 0 \/ m1 <> 0) ->
  BestAbstraction (A:=WithBottom.ad cong) (WithBottom.NotBot top_cong)
    (collecting_div
       (γ[cong] (mk_cong r1 m1 Hm1)) (γ[cong] (mk_cong r2 m2 Hm2))).
Proof.
  move=> Hm2nz Hne.
  have Heq := cong_div_d2_partial_total r1 m1 r2 m2 Hm1 Hm2 Hm2nz.
  (* Non-emptiness witness: total contains e.g. r1/r2, hence so does partial. *)
  apply: WithBottom.BestAbstraction_NotBot.
  - exists (r1 / r2). apply: (proj1 Heq).
    exists r1, r2. split; [by exists 0; lia|].
    split; [by exists 0; lia| reflexivity].
  - rewrite -Heq.
    exact: cong_div_best_nonconstant_divisor_total.
Qed.

(** Aggregate: [cong_div] is a best abstraction for [Z.div] under
    partial semantics (divisor ≠ 0). Dispatches on the [if]-structure. *)
Lemma cong_div_best :
  binary_best cong cong (WithBottom.ad cong) cong_div
    (collecting_div).
Proof.
  move=> a2 a1.
  move: a2 a1 => [[r1 m1] Hm1] [[r2 m2] Hm2].
  rewrite /cong_div. cbn [proj1_sig proj2_sig].
  case Hm2z : (m2 =? 0).
  - (* The carrier proof [Hm2] mentions [m2], so it has to be generalised
       before [m2 = 0] can be substituted. *)
    move: Hm2. move/Z.eqb_eq: Hm2z => ->. move=> Hm2.
    case: (Z.eq_dec r2 0) => Hr2.
    + move: Hr2 => ->. exact: cong_div_best_divisor_zero.
    + case Hdvd : (divisible m1 r2 Hr2).
      * (* [Hr2] no longer occurs in the result value, so it is passed
           explicitly rather than found by unification. *)
        apply: (cong_div_best_const_divides r1 m1 r2 Hm1 Hr2).
        by move: Hdvd; rewrite /divisible => /Z.eqb_eq /(Z.mod_divide m1 r2 Hr2).
      * have Hnd : ~(r2 | m1).
        { move=> H. move: Hdvd. rewrite /divisible.
          by rewrite (proj2 (Z.mod_divide m1 r2 Hr2) H). }
        case: (Z_lt_le_dec 0 r2) => Hr2sgn.
        -- exact: cong_div_best_const_pos.
        -- have Hr2lt : r2 < 0 by lia.
           exact: cong_div_best_const_neg.
  - move/Z.eqb_neq: Hm2z => Hm2nz.
    case Hcond : ((m1 =? 0) && (r1 =? 0)).
    + move/andP: Hcond => [/Z.eqb_eq Hm10 /Z.eqb_eq Hr10].
      move: Hm1. rewrite Hm10 Hr10 => Hm1.
      exact: cong_div_best_dividend_zero.
    + apply: cong_div_best_nonconstant_divisor => //.
      case: (Z.eq_dec r1 0) => [Hr1|Hr1]; last by left.
      right. case: (Z.eq_dec m1 0) => [Hm1z|//].
      exfalso. move: Hcond. by rewrite Hr1 Hm1z.
Qed.

(** * Preimage under [· k]: exact. *)

Lemma cong_times_preimage_gammaE (c0 : zcongruence) (k : Z) (Hk : k <> 0) (z : Z) :
  z ∈ γ[WithBottom.ad cong] (cong_times_preimage c0 k Hk) <-> z * k ∈ γ[cong] c0.
Proof.
  have Hmul : forall x, (Z.abs k | x * k - 0).
  { move=> x. rewrite Z.divide_abs_l Z.sub_0_r. exact: Z.divide_factor_r. }
  have Hm := proj1 (propset_equiv_iff _ _)
               (cong_meet_gammaE c0 (mk_cong 0 (Z.abs k) (Z.abs_nonneg k))).
  rewrite /cong_times_preimage. move: Hm.
  case: (cong_meet _ _) => [|[[r m] Hm0]] Hm.
  - split=> // Hz. by apply: (proj2 (Hm (z * k))); split; [|exact: Hmul].
  - (* [k] divides [r] and [m]: the meet is below [kℤ], and the order is exact. *)
    have [[mk Em] [rk Er]] : (k | m) /\ (k | r).
    { have [] : (Z.abs k | m) /\ (Z.abs k | r - 0).
      { apply: (proj2 (cong_exact_order (mk_cong r m Hm0) (mk_cong 0 (Z.abs k) (Z.abs_nonneg k)))).
        by move=> x /(proj1 (Hm x)) []. }
      by rewrite !Z.divide_abs_l Z.sub_0_r. }
    cbn [WithBottom.gamma proj1_sig]. rewrite cong_gammaE.
    rewrite (modulus_quot_divide m k Hk Hm0 ltac:(by exists mk)).
    rewrite /fdiv_non_zero Er Em !Z.div_mul //.
    rewrite -(Z.mul_divide_cancel_r _ _ k Hk) Z.mul_sub_distr_r -Er -Em.
    split.
    + by move=> /(proj1 (Hm (z * k))) [].
    + move=> H. exact: (proj2 (Hm (z * k)) (conj H (Hmul z))).
Qed.

(** * Backward [Z.div] by a positive constant: best. *)

Notation div_preimage c2 c0 k := {[ x | x ∈ γ[cong] c2 /\ x / k ∈ γ[cong] c0 ]}.

(** A piece: [x] in [k·γ(r0, m0) + ρ] is [x / k ∈ γ(r0, m0)] with remainder
    [ρ]. *)
#[local] Lemma div_piece_char (k r0 m0 rho x : Z) :
  0 < k -> 0 <= rho < k ->
  (k * m0 | x - (k * r0 + rho)) <-> (m0 | x / k - r0) /\ x mod k = rho.
Proof.
  move=> Hk Hr. split.
  - move=> [j Ej].
    have Ex : x = k * (r0 + j * m0) + rho by lia.
    have -> : x / k = r0 + j * m0 by symmetry; apply: (Z.div_unique_pos _ _ _ rho).
    split; first by exists j; lia.
    by symmetry; apply: (Z.mod_unique_pos _ _ (r0 + j * m0)).
  - move=> [[j Ej] Er].
    have Ex := Z.div_mod x k ltac:(lia). rewrite Er in Ex.
    exists j. lia.
Qed.

#[local] Lemma div_piece_gammaE (c2 : zcongruence) (k r0 m0 rho : Z) H (x : Z) :
  0 < k -> 0 <= rho < k ->
  x ∈ γ[WithBottom.ad cong] (cong_meet c2 (mk_cong (k * r0 + rho) (k * m0) H)) <->
  x ∈ γ[cong] c2 /\ (m0 | x / k - r0) /\ x mod k = rho.
Proof.
  move=> Hk Hr.
  rewrite (proj1 (propset_equiv_iff _ _) (cong_meet_gammaE _ _) x).
  split=> -[Hx Hp]; split=> //; first exact/div_piece_char.
  exact/div_piece_char.
Qed.

(** Classes are closed under integer affine combinations. *)
#[local] Lemma cong_gamma_affine (c : zcongruence) (x1 x2 t : Z) :
  x1 ∈ γ[cong] c -> x2 ∈ γ[cong] c -> x1 + t * (x2 - x1) ∈ γ[cong] c.
Proof.
  move: c => [[r m] Hm]. rewrite !cong_gammaE => H1 H2.
  have -> : x1 + t * (x2 - x1) - r = (x1 - r) + t * ((x2 - r) - (x1 - r)) by lia.
  apply: Z.divide_add_r => //. apply: Z.divide_mul_r. exact: Z.divide_sub_r.
Qed.

Lemma cong_join_sub_l (p1 p2 : zcongruence) (x : Z) :
  x ∈ γ[cong] p1 -> x ∈ γ[cong] (cong_join p1 p2).
Proof. exact: (sound_order (A:=cong) _ _ (cong_join_compat_l p1 p2) x). Qed.

Lemma cong_join_sub_r (p1 p2 : zcongruence) (x : Z) :
  x ∈ γ[cong] p2 -> x ∈ γ[cong] (cong_join p1 p2).
Proof. exact: (sound_order (A:=cong) _ _ (cong_join_compat_r p1 p2) x). Qed.

Lemma cong_div_preimage_in_sound (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k) :
  div_preimage c2 c0 k ⊆ γ[WithBottom.ad cong] (cong_div_preimage_in c2 c0 k Hk).
Proof.
  move: c2 c0 => [[r2 m2] Hm2] [[r0 m0] Hm0] x [Hx Hq].
  set c2 := mk_cong r2 m2 Hm2. rewrite -/c2 in Hx.
  move: (Hx) (Hq). rewrite !cong_gammaE => Hx' Hq'.
  set rho := x mod k.
  have Hr : 0 <= rho < k by apply: Z.mod_pos_bound.
  have Hpiece : (k * m0 | x - (k * r0 + rho)) by apply/div_piece_char.
  rewrite /cong_div_preimage_in. cbn [proj1_sig].
  set g := Z.gcd (k * m0) m2.
  case: (Z.eq_dec g 0) => [Hg0|Hg].
  - (* Two singletons: [x = r2], [x / k = r0]. *)
    have [Hkm Hm2z] := proj1 (Z.gcd_eq_0 _ _) Hg0.
    have Em0 : m0 = 0 by nia.
    rewrite Hm2z in Hx'. rewrite Em0 in Hq'.
    have Ex1 : x = r2 by move/Z.divide_0_l: Hx'; lia.
    have Eq1 : x / k = r0 by move/Z.divide_0_l: Hq'; lia.
    have Edm := Z.div_mod x k ltac:(lia).
    have -> : (0 <=? r2 - k * r0) && (r2 - k * r0 <? k) by apply/andP; split; apply/Z.leb_spec0 || apply/Z.ltb_spec0; lia.
    exact: Hx.
  - have Hgp : 0 < g by apply: gcd_pos_of_ne.
    have Hgk : (g | k * m0) := Z.gcd_divide_l _ _.
    have Hgm : (g | m2) := Z.gcd_divide_r _ _.
    set rho1 := mod_positive (r2 - k * r0) g _.
    (* [ρ ≡ r2 − k·r0 (mod g)], so [ρ = ρ1 + g·t]. *)
    have Erho1 : rho1 = rho mod g.
    { have H1 : (g | x - r2) := Z.divide_trans _ _ _ Hgm Hx'.
      have H2 : (g | x - (k * r0 + rho)) := Z.divide_trans _ _ _ Hgk Hpiece.
      have [j Ej] : (g | r2 - k * r0 - rho).
      { have -> : r2 - k * r0 - rho = (x - (k * r0 + rho)) - (x - r2) by lia.
        exact: Z.divide_sub_r. }
      rewrite /rho1 /mod_positive.
      have -> : r2 - k * r0 = rho + j * g by lia.
      exact: Z_mod_plus_full. }
    set t := rho / g.
    have Et : rho = rho1 + g * t by rewrite Erho1 /t; have := Z.div_mod rho g ltac:(lia); lia.
    have Ht : 0 <= t by apply: Z.div_pos; lia.
    have Hr1 : 0 <= rho1 < g by rewrite Erho1; apply: Z.mod_pos_bound.
    (* The Bezout step [d]: [d ≡ g (mod k·m0)], [d ≡ 0 (mod m2)]. *)
    have [u [v Euv]] : exists u v, u * (k * m0) + v * m2 = g
      := Z.gcd_bezout (k * m0) m2 g erefl.
    set d := v * m2.
    have Hshift s : 0 <= s <= t ->
      x - s * d ∈ γ[WithBottom.ad cong]
        (cong_meet c2 (mk_cong (k * r0 + (rho1 + g * (t - s))) (k * m0)
                                 (div_piece_modulus_nonneg k m0 Hk Hm0))).
    { move=> Hs. apply/(proj2 (proj1 (propset_equiv_iff _ _) (cong_meet_gammaE _ _) _)).
      split.
      - rewrite /c2 cong_gammaE.
        have -> : x - s * d - r2 = (x - r2) - (s * v) * m2 by rewrite /d; lia.
        apply: Z.divide_sub_r => //. exact: Z.divide_factor_r.
      - rewrite cong_gammaE.
        have -> : x - s * d - (k * r0 + (rho1 + g * (t - s)))
                  = (x - (k * r0 + rho)) + (s * u) * (k * m0) by rewrite /d; nia.
        apply: Z.divide_add_r => //. exact: Z.divide_factor_r. }
    have -> : (rho1 <? k) by apply/Z.ltb_spec0; lia.
    move: (Hshift t ltac:(lia)). rewrite Z.sub_diag Z.mul_0_r Z.add_0_r.
    case: (cong_meet _ _) => [//|p1] Hp1.
    case: (Z.eq_dec t 0) => [Et0|Ht1].
    { rewrite Et0 Z.mul_0_l Z.sub_0_r in Hp1.
      case: (Z.ltb_spec0 (rho1 + g) k) => _; last exact: Hp1.
      case: (cong_meet _ _) => [|p2]; first exact: Hp1.
      exact: cong_join_sub_l Hp1. }
    have -> : (rho1 + g <? k) by apply/Z.ltb_spec0; nia.
    move: (Hshift (t - 1) ltac:(lia)).
    have -> : rho1 + g * (t - (t - 1)) = rho1 + g by lia.
    case: (cong_meet _ _) => [//|p2] Hp2.
    have := cong_gamma_affine (cong_join p1 p2) (x - t * d) (x - (t - 1) * d) t
              (cong_join_sub_l _ _ _ Hp1) (cong_join_sub_r _ _ _ Hp2).
    by have -> : x - t * d + t * (x - (t - 1) * d - (x - t * d)) = x by nia.
Qed.

Lemma cong_rep_mem (p : zcongruence) : fst (`p) ∈ γ[cong] p.
Proof. move: p => [[r m] Hm]. rewrite cong_gammaE Z.sub_diag. exact: Z.divide_0_r. Qed.

(** A class built from pieces of [S] and holding [S] is best. *)
#[local] Lemma best_of_pieces (S : ℘ Z) (j p1 p2 : zcongruence) :
  γ[cong] p1 ⊆ S -> γ[cong] p2 ⊆ S -> j = p1 \/ j = cong_join p1 p2 -> S ⊆ γ[cong] j ->
  BestAbstraction (A:=WithBottom.ad cong) (WithBottom.NotBot j) S.
Proof.
  move=> H1 H2 Hj Hs.
  have Hle (p : zcongruence) a : γ[cong] p ⊆ S -> S ⊆ γ[cong] a -> p ⊑[cong] a.
  { move=> Hp Ha. apply/exact_order => z /Hp. exact: Ha. }
  apply: WithBottom.BestAbstraction_NotBot; first by exists (fst (`p1)); apply: H1; exact: cong_rep_mem.
  split=> // a Ha. case: Hj => ->; first exact: Hle.
  apply: (join_lub (AJSL:=cong)); exact: Hle.
Qed.

Theorem cong_div_preimage_in_best (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k) :
  BestAbstraction (A:=WithBottom.ad cong) (cong_div_preimage_in c2 c0 k Hk) (div_preimage c2 c0 k).
Proof.
  move: (cong_div_preimage_in_sound c2 c0 k Hk).
  move: c2 c0 Hk => [[r2 m2] Hm2] [[r0 m0] Hm0] Hk.
  set c2 := mk_cong r2 m2 Hm2. set c0 := mk_cong r0 m0 Hm0.
  have Hpiece rho p : 0 <= rho < k ->
    cong_meet c2 (mk_cong (k * r0 + rho) (k * m0) (div_piece_modulus_nonneg k m0 Hk Hm0))
      = WithBottom.NotBot p ->
    γ[cong] p ⊆ div_preimage c2 c0 k.
  { move=> Hr E x Hx.
    have := proj1 (div_piece_gammaE c2 k r0 m0 rho (div_piece_modulus_nonneg k m0 Hk Hm0) x Hk Hr). rewrite E => /(_ Hx) [? [? _]].
    by split. }
  have Hbot : div_preimage c2 c0 k ⊆ γ[WithBottom.ad cong] WithBottom.Bot ->
              BestAbstraction (A:=WithBottom.ad cong) WithBottom.Bot (div_preimage c2 c0 k).
  { move=> H. apply: WithBottom.BestAbstraction_Bot => x /H. by []. }
  rewrite /cong_div_preimage_in. cbn [proj1_sig].
  case: (Z.eq_dec _ 0) => [Hg0|Hg].
  - case: andP => [[/Z.leb_spec0 H0 /Z.ltb_spec0 H1]|_]; last exact: Hbot.
    have [Hkm Hm2z] := proj1 (Z.gcd_eq_0 _ _) Hg0.
    have Em0 : m0 = 0 by nia.
    have P : γ[cong] c2 ⊆ div_preimage c2 c0 k.
    { move=> x Hx. have Ex : x = r2 by move: Hx; rewrite /c2 cong_gammaE Hm2z => /Z.divide_0_l; lia.
      split=> //. rewrite /c0 cong_gammaE Em0 Ex.
      have -> : r2 / k = r0 by symmetry; apply: (Z.div_unique_pos _ _ _ (r2 - k * r0)); lia.
      rewrite Z.sub_diag. exact: Z.divide_0_r. }
    move=> Hs. exact: (best_of_pieces _ _ c2 c2 P P (or_introl erefl) Hs).
  - set g := Z.gcd _ _. set rho1 := mod_positive _ _ _.
    have Hr1 : 0 <= rho1.
    { have := Z.mod_pos_bound (r2 - k * r0) g (gcd_pos_of_ne _ _ Hg).
      rewrite /rho1 /mod_positive. lia. }
    case: (Z.ltb_spec0 rho1 k) => Hk1; last exact: Hbot.
    case E1: (cong_meet _ _) => [|p1]; first exact: Hbot.
    have P1 := Hpiece rho1 p1 (conj Hr1 Hk1) E1.
    case: (Z.ltb_spec0 (rho1 + g) k) => Hk2.
    + have Hg' : 0 <= g := Z.gcd_nonneg _ _.
      case E2: (cong_meet _ _) => [|p2].
      * move=> Hs. exact: (best_of_pieces _ _ p1 p1 P1 P1 (or_introl erefl) Hs).
      * move=> Hs. exact: (best_of_pieces _ _ p1 p2 P1 (Hpiece (rho1 + g) p2 ltac:(lia) E2) (or_intror erefl) Hs).
    + move=> Hs. exact: (best_of_pieces _ _ p1 p1 P1 P1 (or_introl erefl) Hs).
Qed.

(** * Backward [Z.quot] by a positive constant, by the dividend's sign. *)

Lemma cong_opp_gammaE (c : zcongruence) (x : Z) :
  x ∈ γ[cong] (cong_opp c) <-> - x ∈ γ[cong] c.
Proof.
  case: c => [[r m] Hm]. rewrite /cong_opp !cong_gammaE.
  have -> : - x - r = - (x - - r) by lia.
  by rewrite Z.divide_opp_r.
Qed.

Lemma cong_quot_preimage_nonneg_sound (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k) :
  {[ x | x ∈ γ[cong] c2 /\ 0 <= x /\ Z.quot x k ∈ γ[cong] c0 ]}
    ⊆ γ[WithBottom.ad cong] (cong_div_preimage_in c2 c0 k Hk).
Proof.
  move=> x [Hx [H0 Hq]]. apply: cong_div_preimage_in_sound.
  have E : x / k = Z.quot x k by rewrite Z.quot_div_nonneg //; lia.
  by split; [|rewrite E].
Qed.

Lemma cong_quot_preimage_nonpos_sound (c2 c0 : zcongruence) (k : Z) (Hk : 0 < k) :
  {[ x | x ∈ γ[cong] c2 /\ x <= 0 /\ Z.quot x k ∈ γ[cong] c0 ]}
    ⊆ γ[WithBottom.ad cong] (cong_quot_preimage_nonpos c2 c0 k Hk).
Proof.
  move=> x [Hx [H0 Hq]].
  have H : - x ∈ γ[WithBottom.ad cong] (cong_div_preimage_in (cong_opp c2) (cong_opp c0) k Hk).
  { apply: cong_quot_preimage_nonneg_sound. split; first by rewrite cong_opp_gammaE Z.opp_involutive.
    split; first lia. have E : Z.quot (- x) k = - Z.quot x k by apply: Z.quot_opp_l; lia.
    by rewrite cong_opp_gammaE E Z.opp_involutive. }
  rewrite /cong_quot_preimage_nonpos. move: H.
  case: (cong_div_preimage_in _ _ _ _) => [//|c] H.
  by rewrite /= cong_opp_gammaE.
Qed.
