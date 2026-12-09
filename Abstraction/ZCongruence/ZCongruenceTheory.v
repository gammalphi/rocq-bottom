(* STATUS: the congruence domain  (r, m) ↦ { z | m | z - r }.
   order : exact (ExactOrder)          join : least upper bound (cong, cong_join_is_lub)
   meet  : exact (cong_meet, cong_meet_gammaE) -- a class or empty, by CRT

   All transfer functions now live in Transfer_function/Congruence/; what is
   left here is the abstraction itself plus the shared γ / carry / α helpers
   ([cong_alpha_shift_rep], [cong_alpha_modulus_iff],
   [cong_alpha_modulus_divide]).
   add  (Z.add)  : sound + exact + α-complete  AddTheory.v
   opp  (Z.opp)  : exact                       AddTheory.v
   sub  (Z.sub)  : exact                       AddTheory.v
   mul  (Z.mul)  : sound + α-complete + best, NOT γ-exact  MulTheory.v
   div  (Z.div)  : best, exact in A/B/D1  DivTheory.v
   quot (Z.quot) : best                 QuotTheory.v
   le   (Z.leb)  : exact + best         LeTheory.v
   eqb  (Z.eqb)  : exact + best         EqbTheory.v *)

Require Import base.
Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Stdlib.Bool.Bool.
Require Import Quadrivalent.
(* From Hammer Require Import Hammer. *)
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
From FastExtraction Require Import ZPrimitives.
Require Import ZCongruence.
Require Import ZTheory.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.ZArith.Znumtheory.
Open Scope Z_scope.             (* Arithmetic operations are all on Z; avoids %Z everywhere. *)
Generalizable All Variables.


From Stdlib Require Export Setoid.
From Stdlib Require Export Classes.Morphisms.
From Stdlib Require Export Morphisms.


(* The idea: we will reuse our boundlattice machinery, by defining a
   concrete order on pairs of values, finding the correct lcm and gcd.

   What we won't have is unbounded things, or two bounds, so things
   should actually be quite simple. We can prove that (0,1) is an
   lower bound (top). We don't have bottom.

   We also won't have unicity (injectivity), unless we require it
   (e.g. we can ask that divisor is positive, and rest between 0 and
   it). No need for most proofs I think; but we could be proving that
   our transfer functions have this invariant.

   The use of preorder instead of complete order (without
   antisymmetry) is nice here. Something to say in the text.

 *)

(* Follows granger definition. The order is aligned with the ⊑ and ⊑γ
   ordering; i.e. smaller multiples represent a larger set of
   numbers. *)
Definition order (a b: zcongruence) :=
  let (ra,ma) := `a in
  let (rb,mb) := `b in
  Z.divide mb ma /\ Z.divide mb (ra - rb).

Lemma order_preorder: PreOrder order.
Proof.
  constructor.
  - move => [[r m] Hm]. rewrite /order. split.
    + reflexivity.
    + replace (r-r) with 0 by lia. apply Z.divide_0_r.
  - move => [[rx mx] Hx] [[ry my] Hy] [[rz mz] Hz]; rewrite /order; simpl;
      move => [Hmxy Hrxy] [Hmyz Hryz]; split.
    + by transitivity my.
    + have H: (mz | rx - ry) by transitivity my.
      replace (rx - rz) with ((rx - ry) + (ry - rz)).
      * by apply: Z.divide_add_r.
      * by lia.
Qed.




(** (0,1) is the maximal (top) element: every pair is below it. *)
Lemma order_top a : order a top_cong.
Proof.
  move: a => [[r m] Hm]. rewrite /order; simpl. split; apply Z.divide_1_l.
Qed.

(** (r,0) elements are minimal: the only element below (r,0) is itself. *)
Lemma order_minimal (r r' m' : Z) (Hm' : 0 <= m') :
  order (mk_cong r' m' Hm') (singleton r) -> r' = r /\ m' = 0.
Proof.
  rewrite /order; simpl. move=> [[k Hk] [j Hj]].
  split; lia.
Qed.

(** [order] is decidable: it is a conjunction of divisibility tests. *)
Lemma order_dec a b : {order a b} + {~ order a b}.
Proof.
  move: a b => [[ra ma] Hma] [[rb mb] Hmb]. rewrite /order; simpl.
  case: (Zdivide_dec mb ma) => Hd1; last by right; tauto.
  case: (Zdivide_dec mb (ra - rb)) => Hd2; last by right;tauto.
  by left.
Qed.

(** Hence [order] goals are [¬¬]-stable. *)
Global Instance order_stable a b : Stable (order a b) :=
  dec_stable (order_dec a b).

(** [ZCongruence.is_included] is the boolean form of [order] — the one the
    API exports, [order_dec] being opaque. *)
Lemma cong_is_includedP a b : reflect (order a b) (ZCongruence.is_included a b).
Proof.
  move: a b => [[ra ma] Hma] [[rb mb] Hmb]. rewrite /ZCongruence.is_included /order.
  cbn [sval proj1_sig]. case: (Z.eq_dec mb 0) => [Hmb0|Hmbnz].
  - subst mb. apply: (iffP andP).
    + case=> [/Z.eqb_eq -> /Z.eqb_eq ->].
      by split; exists 0; lia.
    + case=> [[k Hk] [j Hj]]. split; apply/Z.eqb_eq; lia.
  - rewrite /divisible. apply: (iffP andP).
    + case=> [/Z.eqb_eq H1 /Z.eqb_eq H2].
      by split; apply (Z.mod_divide _ _ Hmbnz).
    + case=> [H1 H2].
      by split; apply/Z.eqb_eq; apply (Z.mod_divide _ _ Hmbnz).
Qed.

(** * Concretization. *)

(** γ(r,m) = {z ∈ Z | m divides (z - r)}.
    When m = 0, Z.divide 0 x iff x = 0, so γ(r,0) = {r}. *)
Definition cong_gamma (a : zcongruence) : ℘ Z :=
  let (r, m) := `a in {[ z | (m | (z - r)) ]}.

(** * Abstract domain. *)

Existing Instance order_preorder.

Program Instance cong_ad_laws :
  abstract_domain_laws (A:=BuildAbstraction cong_gamma) cong_gamma order.
Next Obligation.
  move=> [[r1 m1] Hm1] [[r2 m2] Hm2] [Hm Hr] z Hz.
  have Hz1 : (m1 | z - r1) := Hz.
  have Hd : (m2 | z - r2).
  { replace (z - r2) with ((z - r1) + (r1 - r2)) by lia.
    apply Z.divide_add_r; [by transitivity m1 | done]. }
  exact: Hd.
Qed.

(** * Join operation. *)

(** Equivalence: two congruence pairs represent the same set. *)
Definition cong_equiv (a1 a2 : zcongruence) : Prop :=
  order a1 a2 /\ order a2 a1.

(** Mutual inclusion pins the moduli to each other: both are
    non-negative, so the sign alternative of a raw-pair formulation is
    dead, and the residue divisibility is shared. *)
Lemma cong_equiv_iff r1 m1 r2 m2 (Hm1 : 0 <= m1) (Hm2 : 0 <= m2) :
  cong_equiv (mk_cong r1 m1 Hm1) (mk_cong r2 m2 Hm2) <-> (m1 = m2 /\ (m1 | r1 - r2)).
Proof.
  rewrite /cong_equiv /order. cbn [sval proj1_sig]. split.
  - move=> [[Hd1 Hr1] [Hd2 Hr2]].
    case: (proj1 (Z_divide_antisym_pm m1 m2) (conj Hd2 Hd1)) => E.
    + split; [exact: E | rewrite E; exact: Hr1].
    + split; first by lia. have Hm : m1 = m2 by lia. rewrite Hm. exact: Hr1.
  - move=> [Hm Hd]. split.
    + split; first by rewrite Hm; apply Z.divide_refl.
      rewrite Hm in Hd. exact: Hd.
    + split; first by rewrite -Hm; apply Z.divide_refl.
      case: Hd => k Hk. by exists (- k); lia.
Qed.

(** and [ZCongruence.equiv] its boolean form: the characterisation above is
    already the shape of the test, one case split apart ([divisible] wants a
    non-zero modulus). *)
Lemma cong_equivP a1 a2 : reflect (cong_equiv a1 a2) (ZCongruence.equiv a1 a2).
Proof.
  move: a1 a2 => [[r1 m1] Hm1] [[r2 m2] Hm2].
  apply: (equivP _ (iff_sym (cong_equiv_iff r1 m1 r2 m2 Hm1 Hm2))).
  rewrite /ZCongruence.equiv. cbn [sval proj1_sig].
  case: (Z.eq_dec m1 0) => [Hm10|Hm1nz].
  - subst m1; apply: (iffP andP).
    + case=> [/Z.eqb_eq -> /Z.eqb_eq ->]. split; [lia | exists 0; lia].
    + case=> [Hm [k Hk]]. split; apply/Z.eqb_eq; lia.
  - rewrite /divisible. apply: (iffP andP).
    + case=> [/Z.eqb_eq Hd /Z.eqb_eq Hres]; split.
      * exact: Hd.
      * exact: (proj1 (Z.mod_divide _ _ Hm1nz) Hres).
    + case=> [/Z.eqb_eq Hd Hres]; split.
      * exact: Hd.
      * apply/Z.eqb_eq. apply: (proj2 (Z.mod_divide _ _ Hm1nz) Hres).
Qed.

Lemma conv_equiv1 (a1 a2 : zcongruence) :
  let (r1, m1) := `a1 in
  let (r2, m2) := `a2 in
  cong_equiv a1 a2 ->
  m1 = m2.
Proof. by move: a1 a2 => [[r1 m1] Hm1] [[r2 m2] Hm2] /cong_equiv_iff [H _]. Qed.

Lemma cong_join_compat_l a1 a2 : order a1 (cong_join a1 a2).
Proof.
  move: a1 a2 => [[r1 m1] Hm1] [[r2 m2] Hm2].
  rewrite /cong_join /order. split.
  - transitivity (Z.gcd m1 m2).
    + apply Z.gcd_divide_l.
    + apply Z.gcd_divide_l.
  - replace (r1 - r1) with 0 by lia. apply Z.divide_0_r.
Qed.

Lemma cong_join_compat_r a1 a2 : order a2 (cong_join a1 a2).
Proof.
  move: a1 a2 => [[r1 m1] Hm1] [[r2 m2] Hm2].
  rewrite /cong_join /order. split.
  - transitivity (Z.gcd m1 m2).
    + apply Z.gcd_divide_l.
    + apply Z.gcd_divide_r.
  - apply Z.divide_opp_r. replace (- (r2 - r1)) with (r1 - r2) by lia.
    apply Z.gcd_divide_r.
Qed.

Instance cong_ajsl_laws :
  abstract_join_semilattice_laws
    (BuildAbstractDomain cong_gamma order cong_ad_laws) cong_join cong_equiv.
Proof.
  constructor.
  - exact cong_ad_laws.
  - move=> a1 a2 [H1 H2]. split; done.
  - apply cong_join_compat_l.
  - apply cong_join_compat_r.
Qed.

Definition cong : abstract_join_semilattice Z :=
  BuildAbstractJoinSemilattice
    (BuildAbstractDomain cong_gamma order cong_ad_laws)
    cong_join cong_equiv cong_ajsl_laws.
Global Hint Unfold cong cong_gamma : unfold_gamma.

(** Join is a true LUB: if a1 ⊑ c and a2 ⊑ c, then join(a1,a2) ⊑ c. *)
Instance cong_join_is_lub : JoinIsLUB cong.
Proof.
  move=> [[r1 m1] Hm1] [[r2 m2] Hm2] [[rc mc] Hmc]. rewrite /= /order.
  move=> [Hmc_m1 Hmc_r1] [Hmc_m2 Hmc_r2]. split.
  - apply Z.gcd_greatest.
    + apply Z.gcd_greatest; done.
    + replace (r1 - r2) with ((r1 - rc) - (r2 - rc)) by lia.
      apply Z.divide_sub_r; done.
  - done.
Qed.

(** The γ of [mk_cong r m Hm], in the plain divisibility vocabulary —
    the bridge every element-wise proof goes through (iota reduces
    through the opaque proof component). *)
Lemma cong_gammaE (r m : Z) (Hm : 0 <= m) (z : Z) :
  z ∈ γ[cong] (mk_cong r m Hm) <-> (m | z - r).
Proof. reflexivity. Qed.

(** [ZCongruence.gammab] is the boolean form of γ-membership, the
    companion of [cong_is_includedP] above. *)
Lemma cong_gammaP (a : zcongruence) (z : Z) :
  reflect (z ∈ γ[cong] a) (ZCongruence.gammab a z).
Proof.
  (* [cbn]: [gammab] reads its argument through [sval], which does not
     reduce on its own, and the [Z.eq_dec] below is under that projection. *)
  case: a => [[r m] Hm]. rewrite /ZCongruence.gammab. cbn [sval proj1_sig].
  case: (Z.eq_dec m 0) => [Hm0|Hm0].
  - subst m. apply: (iffP (Z.eqb_spec z r)).
    + move=> ->. have H : (0 | r - r) by rewrite Z.sub_diag; exact: Z.divide_0_r.
      exact: H.
    + move=> Hin. have /Z.divide_0_l H : (0 | z - r) := Hin. lia.
  - rewrite /divisible. apply: (iffP (Z.eqb_spec ((z - r) mod m) 0)).
    + move=> H. have Hd : (m | z - r) by apply (Z.mod_divide _ _ Hm0).
      exact: Hd.
    + move=> Hin. have H : (m | z - r) := Hin.
      by apply (Z.mod_divide _ _ Hm0).
Qed.

Global Instance cong_decide_membership : DecideMembership cong :=
  Build_DecideMembership _ cong ZCongruence.gammab cong_gammaP.

(** * Stability.

    Both leaves of an [IsAlpha (A:=cong) …] are decided by the
    reflections above, hence [¬¬]-stable, and the [∀/↔/→] around them is
    stable by [base.v]'s closure instances. Stated at the [⊑[cong]] /
    [γ[cong]] forms, which is what typeclass resolution keys on; [itv]
    states [itv_le_stable] / [itv_gamma_stable] for the same reason. *)
Global Instance cong_le_stable (a b : zcongruence) :
  Stable (a ⊑[cong] b) := dec_stable (decP (cong_is_includedP a b)).

Global Instance cong_gamma_stable (z : Z) (a : zcongruence) :
  Stable (z ∈ γ[cong] a) := dec_stable (decP (cong_gammaP a z)).

(** * ExactOrder. *)

Instance cong_exact_order : ExactOrder cong.
Proof.
  move=> [[r1 m1] Hm1] [[r2 m2] Hm2]. split.
  - apply sound_order.
  - move=> Hsub.
    have H : forall z : Z, (m1 | z - r1) -> (m2 | z - r2).
    { move=> z Hz. have Hmem : z ∈ γ[cong] (mk_cong r1 m1 Hm1) := Hz.
      have Hmem2 := Hsub z Hmem.
      have Hd : (m2 | z - r2) := Hmem2. exact Hd. }
    split.
    + (* m2 | m1 *)
      replace m1 with ((r1 + m1 - r2) - (r1 - r2)) by lia.
      apply Z.divide_sub_r.
      * apply H. exists 1. lia.
      * apply H. exists 0. lia.
    + (* m2 | (r1 - r2) *)
      apply H. exists 0. lia.
Qed.

(** * γ is never empty. *)

(** Every congruence class is inhabited: r ∈ γ(r, m). *)
Lemma gamma_non_empty (a : zcongruence) : exists z, z ∈ γ[cong] a.
Proof.
  move: a => [[r m] Hm]. exists r. rewrite cong_gammaE. exists 0. lia.
Qed.

(** γ(r, 0) = {r}: the only element of a singleton congruence class is r. *)
Lemma gamma_singleton c r : c ∈ γ[cong] (singleton r) <-> c = r.
Proof.
  split.
  - move=> H. have H' : (0 | c - r) := H. case: H' => k. lia.
  - move=> ->. rewrite cong_gammaE. exists 0. lia.
Qed.

(** [is_singleton c = Some x] exactly when [γ c] is the singleton [{x}].
    The [None] case covers every non-singleton class — one with at least
    two elements (for a congruence, in fact an infinite progression, as
    [γ] is never empty). *)
Lemma is_singleton_spec (c : zcongruence) (x : Z) :
  is_singleton c = Some x <-> (forall z, z ∈ γ[cong] c <-> z = x).
Proof.
  move: c => [[r m] Hm]. unfold is_singleton. cbn [sval proj1_sig]. split.
  - destruct (Z.eqb m 0) eqn:Hmb; [| discriminate].
    apply Z.eqb_eq in Hmb. subst m.
    move=> H. injection H as Heq. subst x.
    move=> z. exact: gamma_singleton.
  - move=> Hchar.
    have Hr : r ∈ γ[cong] (mk_cong r m Hm) by (rewrite cong_gammaE; exists 0; lia).
    have Hrx : r = x := proj1 (Hchar r) Hr.
    have Hm0 : m = 0.
    { have Hrm : r + m ∈ γ[cong] (mk_cong r m Hm)
        by (rewrite cong_gammaE; exists 1; lia).
      have Hrmx : r + m = x := proj1 (Hchar (r + m)) Hrm. lia. }
    subst m. simpl. by rewrite Hrx.
Qed.

(** There is no best abstraction of the empty set: given any (r,m),
    (r+1,0) is also an overapproximation of ∅, but (r,m) ⊑ (r+1,0)
    leads to 0 | -1, a contradiction. *)
Lemma alpha_non_empty a S:
  IsAlpha (A:=cong) a S ->
  (forall z, ~(z ∈ S)) -> False.
Proof.
  move: a => [[r m] Hm].
  rewrite is_alpha_iff_best_abstraction.
  move=> [Hsound Hopt] Hempty.
  have Hsub: Overapproximates (A:=cong) (mk_cong (r + 1) 0 ltac:(lia)) S.
  { move=> z Hz. exfalso. by apply Hempty in Hz. }
  move: (Hopt _ Hsub).
  move=> [_ [k Hk]]. lia.
Qed.

(** Extract a concrete witness of a non-empty abstracted set: to prove
    any [¬¬]-stable goal [G], one may assume [∃z, z ∈ S]. The witness
    cannot be produced unconditionally (that would need classical
    logic), but it is available when the goal is stable. *)
Lemma alpha_non_empty_witness {G : Prop} `{Stable G} (a : zcongruence) (S : ℘ Z) :
  IsAlpha (A:=cong) a S -> ((exists z, z ∈ S) -> G) -> G.
Proof.
  move=> Ha Hf. apply: stable => Hng.
  apply: (alpha_non_empty a S Ha) => z Hz.
  by apply/Hng/Hf; exists z.
Qed.

(** * α of a congruence: the modulus is the gcd of the differences.

    [IsAlpha (r,m) S] pins [m] down as the gcd of the differences between
    members of [S]. The three lemmas below are the usable forms of that
    fact, and they are what stands in for the corner points [r], [r + m]
    of a γ once the abstracted set is an arbitrary [S]. *)

(** Any member of the set may serve as the residue: two congruences with
    the same modulus and mutually congruent residues have the same γ. *)
Lemma cong_alpha_shift_rep (r m b : Z) (Hm : 0 <= m) (S : ℘ Z) :
  IsAlpha (A:=cong) (mk_cong r m Hm) S -> b ∈ S ->
  IsAlpha (A:=cong) (mk_cong b m Hm) S.
Proof.
  move=> Ha Hb a'.
  have Hmb : (m | b - r) := is_alpha_overapproximates _ _ Ha b Hb.
  rewrite (Ha a'); case: a' => [[r' m'] Hm'] /=; split;
    move=> [Hdiv Hres]; (split; first exact: Hdiv).
  - by have [k Hk] := Hmb; have [j Hj] := Hres;
      have [i Hi] := Hdiv; exists (k * i + j); lia.
  - by have [k Hk] := Hmb; have [j Hj] := Hres;
      have [i Hi] := Hdiv; exists (j - k * i); lia.
Qed.

(** With the representative moved onto a member [s], over-approximating [S] is
    pure divisibility of moduli:the residue conjunct of [order] becomes
    trivial. This is the "[mm] is the gcd of the differences" statement in the
    form the callers want. *)
Lemma cong_alpha_modulus_iff (r mm s M : Z) (Hm : 0 <= mm) (HM : 0 <= M)
      (S : ℘ Z) :
  IsAlpha (A:=cong) (mk_cong r mm Hm) S -> s ∈ S ->
  ((S ⊆ γ[cong] (mk_cong s M HM)) <-> (M | mm)).
Proof.
  move=> Ha Hs.
  rewrite (cong_alpha_shift_rep r mm s Hm S Ha Hs (mk_cong s M HM)) /order.
  split; first by move=> [H _].
  by move=> H; split; [exact: H | exists 0; lia].
Qed.

(** The same with both sides scaled by an arbitrary [t]: [mm] being the
    gcd of the differences, one may still replace "every [x - s]" by
    "[mm]" under a common factor [t].

    Scaling is what costs. [∀ x ∈ S, m | (x-s)·t] does confine [S] to a
    congruence around [s], but one of modulus [m/gcd(m,t)] rather than
    [m] — so the hypothesis has to have [t] divided out of [m] before
    [cong_alpha_modulus_iff] applies, and the conclusion has to have it
    put back. [Z_divide_mul_iff_div_gcd] is both of those steps.

    [Hm0] is the non-negativity of the divided modulus, needed to build
    the γ it appears in; [m] is a modulus at every call site. *)
Lemma cong_alpha_modulus_divide (r mm s t m : Z) (Hm : 0 <= mm) (Hm0 : 0 <= m)
      (S : ℘ Z) :
  IsAlpha (A:=cong) (mk_cong r mm Hm) S -> s ∈ S ->
  ((forall x, x ∈ S -> (m | (x - s) * t)) <-> (m | mm * t)).
Proof.
  move=> Ha Hs.
  case: (Z.eq_dec t 0) => [->|Ht].
  { by split=> [_|_ x _]; rewrite Z.mul_0_r; apply Z.divide_0_r. }
  have Hg : 0 <= Z.gcd m t := Z.gcd_nonneg m t.
  have Hdm : 0 <= m / Z.gcd m t by apply Z_div_nonneg_nonneg; lia.
  rewrite (Z_divide_mul_iff_div_gcd m t mm Ht)
          -(cong_alpha_modulus_iff r mm s (m / Z.gcd m t) Hm Hdm S Ha Hs).
  split=> H x Hx.
  - unfold_set. by apply/(Z_divide_mul_iff_div_gcd m t _ Ht); apply: H.
  - apply/(Z_divide_mul_iff_div_gcd m t _ Ht). by move: (H x Hx); unfold_set.
Qed.

(** * LUB layer (proof machinery). *)

Definition lub_ad : abstract_domain zcongruence :=
  BoundAbstraction.LUB.ad order.

(** * StrongAlphaRelation via LUB layer. *)

(** Embed integers into congruence pairs: z ↦ (z, 0). *)
Definition singleton_embed (S : propset Z) : propset zcongruence :=
  {[ p | exists z, z ∈ S /\ p = singleton z ]}.

(** The key bijection: singleton z ≤ (r, m) ⟺ z ∈ γ(r, m). *)
Lemma singleton_order_gamma z r m (Hm : 0 <= m) :
  order (singleton z) (mk_cong r m Hm) <-> z ∈ γ[cong] (mk_cong r m Hm).
Proof.
  rewrite /order. split.
  - move=> [_ H]. exact: H.
  - move=> /cong_gammaE H. split; [apply Z.divide_0_r | exact: H].
Qed.

(** Lifting: membership in γ[lub_ad] via singleton_embed
    is the same as membership in γ[cong]. *)
Lemma singleton_embed_sub_gamma (S : propset Z) (a : zcongruence) :
  singleton_embed S ⊆ γ[lub_ad] a <-> S ⊆ γ[cong] a.
Proof.
  move: a => [[r m] Hm]. split.
  - move=> Hsub z Hz.
    have Hd : (m | z - r).
    { have Hl : order (singleton z) (mk_cong r m Hm)
        := Hsub (singleton z) (ex_intro _ z (conj Hz eq_refl)).
      move: Hl => [_ H]. exact H. }
    exact: Hd.
  - move=> Hsub p Hp. move: Hp => [z [Hz Heq]].
    have Hp1 : p = singleton z := Heq. subst p.
    unfold_set. rewrite /order. cbn [sval proj1_sig]. split.
    + apply Z.divide_0_r.
    + exact (Hsub z Hz).
Qed.

(** IsAlpha on the LUB layer (for singleton-embedded sets)
    is equivalent to IsAlpha on the direct layer. *)
Lemma is_alpha_lub_cong (a : zcongruence) (S : propset Z) :
  IsAlpha (A:=lub_ad) a (singleton_embed S) <-> IsAlpha (A:=cong) a S.
Proof.
  split.
  - move=> Hadj_lub a'. rewrite -singleton_embed_sub_gamma. apply Hadj_lub.
  - move=> Hadj_cong a'. rewrite singleton_embed_sub_gamma. apply Hadj_cong.
Qed.

(** The strong α relation for cong, derived from LUB.is_lub. *)

(* The strong α relation is obtained from the LUB machinery: α(S) is the
   least upper bound of the singleton embedding of S. Since cong has
   ExactOrder, this coincides with MostPrecise; we phrase it as an LUB
   because the bound form is more convenient in the precision proofs. *)
Program Instance cong_strong_alpha : StrongAlphaRelation cong :=
  {| strong_α_relation (a : zcongruence) (S : propset Z) :=
       BoundAbstraction.LUB.is_lub order a (singleton_embed S) |}.
Next Obligation.
  (* is_lub ⟺ IsAlpha(lub_ad) ⟺ IsAlpha(cong) *)
  split.
  - move=> Hlub. apply is_alpha_lub_cong.
    by apply (strong_α_relation_spec (StrongAlphaRelation:=BoundAbstraction.LUB.galois order)).
  - move=> Hadj. apply (strong_α_relation_spec (StrongAlphaRelation:=BoundAbstraction.LUB.galois order)).
    by apply is_alpha_lub_cong.
Qed.



(** * Carry/pigeonhole helpers for division progressions.

    Generic [Z.div] carry facts shared by the [Z.div] and [Z.quot] transfer
    functions ([Transfer_function/Congruence/DivTheory.v], [.../QuotTheory.v]),
    so they stay in the abstraction layer rather than in either operation. *)

(** Carry identity for Z.div: splitting the numerator yields a unit carry
    depending on whether the remainders overflow c. *)
Lemma Z_div_add_carry a b c :
  0 < c ->
  (a + b) / c = a / c + b / c
              + (if (a mod c + b mod c) <? c then 0 else 1).
Proof.
  move=> Hc.
  have Hne : c <> 0 by lia.
  have := Z.mod_pos_bound a c Hc.
  have := Z.mod_pos_bound b c Hc.
  have := Z.div_mod a c Hne.
  have := Z.div_mod b c Hne.
  case: (Z.ltb_spec (a mod c + b mod c) c) => Hcar.
  - rewrite Z.add_0_r.
    symmetry. apply: (Z.div_unique _ _ _ (a mod c + b mod c)); lia.
  - symmetry. apply: (Z.div_unique _ _ _ (a mod c + b mod c - c)); lia.
Qed.

(** Constructive existence of a no-carry step. If the total division
    growth after N steps stays strictly below N·(q+1), at least one of
    those steps must have carry = 0. We find it by induction. *)
Lemma exists_no_carry_step r1 m1 r2 :
  0 < r2 -> forall N, 0 <= N ->
  (r1 + N*m1) / r2 - r1 / r2 < N * (m1 / r2 + 1) ->
  exists k, 0 <= k < N /\ (r1 + k*m1) mod r2 + m1 mod r2 < r2.
Proof.
  move=> Hr2. apply: natlike_ind => [Hc|N HN IH Hbound].
  - exfalso.
    have Heq : r1 + 0*m1 = r1 by ring.
    rewrite Heq in Hc. lia.
  - case: (Z.ltb_spec ((r1 + N*m1) mod r2 + m1 mod r2) r2) => Hstep.
    + (* no carry at step N: take k = N *)
      by exists N; split; [lia | exact Hstep].
    + (* carry at step N: reduce hypothesis to IH's form *)
      have Heq : (r1 + Z.succ N * m1) / r2 = (r1 + N*m1) / r2 + m1 / r2 + 1.
      { have -> : r1 + Z.succ N * m1 = (r1 + N*m1) + m1 by ring.
        rewrite Z_div_add_carry //.
        have -> : ((r1 + N*m1) mod r2 + m1 mod r2 <? r2) = false
          by apply/Z.ltb_ge; lia.
        lia. }
      have Hbound' : (r1 + N*m1) / r2 - r1 / r2 < N * (m1/r2 + 1) by lia.
      have [k [Hk Hnc]] := IH Hbound'.
      by exists k; split; [lia | exact Hnc].
Qed.

(** Constructive existence of a carry step (symmetric). *)
Lemma exists_carry_step r1 m1 r2 :
  0 < r2 -> forall N, 0 <= N ->
  N * (m1 / r2) < (r1 + N*m1) / r2 - r1 / r2 ->
  exists k, 0 <= k < N /\ r2 <= (r1 + k*m1) mod r2 + m1 mod r2.
Proof.
  move=> Hr2. apply: natlike_ind => [Hc|N HN IH Hbound].
  - exfalso.
    have Heq : r1 + 0*m1 = r1 by ring.
    rewrite Heq in Hc. lia.
  - case: (Z.ltb_spec ((r1 + N*m1) mod r2 + m1 mod r2) r2) => Hstep.
    + (* no carry at N: reduce to IH *)
      have Heq : (r1 + Z.succ N * m1) / r2 = (r1 + N*m1) / r2 + m1 / r2.
      { have -> : r1 + Z.succ N * m1 = (r1 + N*m1) + m1 by ring.
        rewrite Z_div_add_carry //.
        have -> : ((r1 + N*m1) mod r2 + m1 mod r2 <? r2) = true
          by apply/Z.ltb_lt; lia.
        lia. }
      have Hbound' : N * (m1/r2) < (r1 + N*m1) / r2 - r1/r2 by lia.
      have [k [Hk Hc]] := IH Hbound'.
      by exists k; split; [lia | exact Hc].
    + (* carry at N: take k = N *)
      by exists N; split; [lia | exact Hstep].
Qed.

(** Core carry argument, parametric over which divisions (Z.div vs
    Z.quot). Given that every [V(k) = Z.div (r1+k·m1) r2] for [k ∈ [0, r2]]
    satisfies [m' ∣ V(k) − r'], and the divisor doesn't divide the step,
    we conclude [m' ∣ 1]. *)
Lemma carry_witnesses_divides_one r1 m1 r2 r' m' :
  0 < r2 -> ~(r2 | m1) ->
  (forall k, 0 <= k <= r2 -> (m' | Z.div (r1 + k*m1) r2 - r')) ->
  (m' | 1).
Proof.
  move=> Hr2 Hnd V_in.
  have Hr2_ne : r2 <> 0 by lia.
  have Hrm : 0 < m1 mod r2 < r2.
  { have := Z.mod_pos_bound m1 r2 Hr2.
    case: (Z.eq_dec (m1 mod r2) 0) => [Heq|Hne0]; [|lia].
    exfalso; apply: Hnd. by apply (proj1 (Z.mod_divide _ _ Hr2_ne)). }
  have gap_div : forall k, 0 <= k < r2 ->
    (m' | (r1 + (k+1)*m1) / r2 - (r1 + k*m1) / r2).
  { move=> k Hk.
    have -> : (r1 + (k+1)*m1) / r2 - (r1 + k*m1) / r2 =
              ((r1 + (k+1)*m1) / r2 - r') - ((r1 + k*m1) / r2 - r') by ring.
    apply: Z.divide_sub_r; apply: V_in; lia. }
  set q := m1 / r2.
  have gap_eq : forall k,
    (r1 + (k+1)*m1) / r2 - (r1 + k*m1) / r2 =
      q + (if (r1 + k*m1) mod r2 + m1 mod r2 <? r2 then 0 else 1).
  { move=> k. have -> : r1 + (k+1)*m1 = (r1 + k*m1) + m1 by ring.
    rewrite Z_div_add_carry //. lia. }
  have Hf_r2 : (r1 + r2*m1) / r2 - r1 / r2 = m1.
  { have -> : r1 + r2*m1 = r1 + m1*r2 by ring.
    rewrite (Z.div_add _ _ _ Hr2_ne). lia. }
  have Hm1 : m1 = r2 * q + m1 mod r2.
  { rewrite /q. exact: Z.div_mod _ _ Hr2_ne. }
  have Hq : (m' | q).
  { have Hbound : (r1 + r2*m1) / r2 - r1 / r2 < r2 * (q + 1).
    { rewrite Hf_r2. nia. }
    have [k [Hk Hnc]] := exists_no_carry_step r1 m1 r2 Hr2 r2 ltac:(lia) Hbound.
    have Hgd := gap_div k ltac:(lia). rewrite gap_eq in Hgd.
    have Hbb : ((r1 + k*m1) mod r2 + m1 mod r2 <? r2) = true
      by apply/Z.ltb_lt; exact Hnc.
    by rewrite Hbb Z.add_0_r in Hgd. }
  have Hq1 : (m' | q + 1).
  { have Hbound : r2 * q < (r1 + r2*m1) / r2 - r1 / r2.
    { rewrite Hf_r2. nia. }
    have [k [Hk Hc]] := exists_carry_step r1 m1 r2 Hr2 r2 ltac:(lia) Hbound.
    have Hgd := gap_div k ltac:(lia). rewrite gap_eq in Hgd.
    have Hbb : ((r1 + k*m1) mod r2 + m1 mod r2 <? r2) = false
      by apply/Z.ltb_ge; exact Hc.
    by rewrite Hbb in Hgd. }
  replace 1 with ((q + 1) - q) by lia.
  exact: Z.divide_sub_r Hq1 Hq.
Qed.


(** * Unboundedness of γ.

    Progression / unboundedness facts about γ(r, m), used by the
    comparison transfer functions ([cong_le], [cong_eqb]). *)

(** Helper: every [r + k·m] lies in [γ(r, m)] — with the modulus
    non-negative no absolute value is needed. *)
Lemma cong_in_progression r m k (Hm : 0 <= m) :
  r + k * m ∈ γ[cong] (mk_cong r m Hm).
Proof.
  rewrite cong_gammaE. exists k. lia.
Qed.

(** When [m ≠ 0], [γ(r, m)] is unbounded above and below. *)
Lemma cong_unbounded_above r m N (Hm : 0 <= m) :
  m <> 0 -> exists z, z ∈ γ[cong] (mk_cong r m Hm) /\ N <= z.
Proof.
  move=> Hm0.
  pose k := Z.abs (N - r) + 1.
  exists (r + k * m). split; first exact: cong_in_progression.
  have Hm_pos : 1 <= m by lia.
  have Habs_ge : N - r <= Z.abs (N - r) by case: (Z.abs_spec (N - r)); lia.
  rewrite /k. nia.
Qed.

Lemma cong_unbounded_below r m N (Hm : 0 <= m) :
  m <> 0 -> exists z, z ∈ γ[cong] (mk_cong r m Hm) /\ z <= N.
Proof.
  move=> Hm0.
  pose k := - (Z.abs (N - r) + 1).
  exists (r + k * m). split; first exact: cong_in_progression.
  have Habs_ge : -(N - r) <= Z.abs (N - r) by case: (Z.abs_spec (N - r)); lia.
  rewrite /k. nia.
Qed.

(** The class does not depend on the representative: moving [r] by a multiple
    of [m] leaves γ where it was. *)
Lemma cong_gamma_rep (r r' m : Z) (Hm Hm' : 0 <= m) :
  (m | r - r') ->
  γ[cong] (mk_cong r m Hm) ⊆⊇ γ[cong] (mk_cong r' m Hm').
Proof.
  move=> Hd. apply/propset_equiv_iff => z. split.
  - move=> Hz. have Hz' : (m | z - r) := Hz.
    have H := Z.divide_add_r _ _ _ Hz' Hd.
    have Hg : (m | z - r') by replace (z - r') with ((z - r) + (r - r')) by lia.
    exact: Hg.
  - move=> Hz. have Hz' : (m | z - r') := Hz.
    have H := Z.divide_sub_r _ _ _ Hz' Hd.
    have Hg : (m | z - r) by replace (z - r) with ((z - r') - (r - r')) by lia.
    exact: Hg.
Qed.

(** * The meet is exact. *)

(** Divisibility of a difference is symmetric in the two terms. *)
Lemma cong_divide_sub_sym (m a b : Z) : (m | a - b) -> (m | b - a).
Proof. move=> [k Hk]. exists (-k). lia. Qed.

(** When one operand is below the other it already *is* the intersection.
    Five of [cong_meet]'s six [Some] branches are this lemma: the
    zero-modulus membership tests and the two [g = m] shortcuts each say
    exactly [order]. *)
Lemma cong_meet_of_order (a2 a1 : zcongruence) :
  order a2 a1 -> γ[cong] a2 ⊆⊇ γ[cong] a2 ∩ γ[cong] a1.
Proof.
  move=> Ho. apply/propset_equiv_iff => z. split; last by case.
  move=> Hz. split; [exact: Hz | exact: (sound_order (A := cong) _ _ Ho z Hz)].
Qed.

(** Dually, all four [Bot] branches: a common element makes [gcd m2 m1]
    divide [r1 - r2], and the zero moduli need no separate argument since
    [Z.gcd] degenerates to the other modulus there. Stated with [∅] on the
    left, the side [γ[WithBottom.ad cong] Bot] reduces to. *)
Lemma cong_meet_empty (r2 m2 r1 m1 : Z) (Hm2 : 0 <= m2) (Hm1 : 0 <= m1) :
  ~ (Z.gcd m2 m1 | r1 - r2) ->
  ∅ ⊆⊇ γ[cong] (mk_cong r2 m2 Hm2) ∩ γ[cong] (mk_cong r1 m1 Hm1).
Proof.
  move=> Hnd. apply/propset_equiv_iff => z. split; first by [].
  move=> [H2 H1]. exfalso. apply: Hnd.
  have Hg2 : (Z.gcd m2 m1 | z - r2) by transitivity m2; [exact: Z.gcd_divide_l|].
  have Hg1 : (Z.gcd m2 m1 | z - r1) by transitivity m1; [exact: Z.gcd_divide_r|].
  have H := Z.divide_sub_r _ _ _ Hg2 Hg1.
  by replace (r1 - r2) with (z - r2 - (z - r1)) by lia.
Qed.

(** cong_meet is exact. *)
Lemma cong_meet_gammaE (c2 c1 : zcongruence) :
  γ[WithBottom.ad cong] (cong_meet c2 c1)
    ⊆⊇ γ[cong] c2 ∩ γ[cong] c1.
Proof.
  move: c2 c1 => [[r2 m2] Hm2] [[r1 m1] Hm1].
  rewrite /cong_meet. cbn [proj1_sig]. cbv zeta.
  case: (Z.eq_dec m2 0) => [Hz2|Hz2]; case: (Z.eq_dec m1 0) => [Hz1|Hz1].
  - (* both operands singletons *)
    subst m2 m1. case: (Z.eqb_spec r2 r1) => [->|Hne].
    + apply: cong_meet_of_order.
      by split; [|rewrite Z.sub_diag]; exact: Z.divide_0_r.
    + apply: cong_meet_empty. rewrite Z.gcd_0_l Z.abs_0.
      by move=> /Z.divide_0_l ?; apply: Hne; lia.
  - (* left singleton: a membership test *)
    subst m2. case Hdv: (gammab (mk_cong r1 m1 Hm1) r2) / (cong_gammaP (mk_cong r1 m1 Hm1) r2) => [Hin|Hnotin].
    + apply: cong_meet_of_order. split; first exact: Z.divide_0_r.
      exact: (proj1 (cong_gammaE r1 m1 Hm1 r2) Hin).
    + apply: cong_meet_empty => Hd. apply: Hnotin.
      apply/(cong_gammaE r1 m1 Hm1 r2). apply: cong_divide_sub_sym.
      by move: Hd; rewrite Z.gcd_0_l Z.abs_eq.
  - (* right singleton, symmetrically *)
    subst m1. case Hdv: (gammab (mk_cong r2 m2 Hm2) r1) / (cong_gammaP (mk_cong r2 m2 Hm2) r1) => [Hin|Hnotin].
    + rewrite propset_intersection_comm. apply: cong_meet_of_order.
      split; first exact: Z.divide_0_r.
      exact: (proj1 (cong_gammaE r2 m2 Hm2 r1) Hin).
    + apply: cong_meet_empty => Hd. apply: Hnotin.
      apply/(cong_gammaE r2 m2 Hm2 r1).
      by move: Hd; rewrite Z.gcd_0_r Z.abs_eq.
  - (* the general case: CRT through the modular inverse *)
    have Hgnz : Z.gcd m2 m1 <> 0 := cong_gcd_non_zero m2 m1 Hz2.
    have Hgpos : 0 < Z.gcd m2 m1 by have := Z.gcd_nonneg m2 m1; lia.
    case Hdv: (divisible (r1 - r2) (Z.gcd m2 m1) (cong_gcd_non_zero m2 m1 Hz2)); last first.
    { apply: cong_meet_empty => Hd.
      move: Hdv. rewrite /divisible. by move/Z.mod_divide: Hd => ->. }
    have Hdvd : (Z.gcd m2 m1 | r1 - r2)
      by apply: (proj1 (Z.mod_divide _ _ (cong_gcd_non_zero m2 m1 Hz2)));
         move: Hdv; rewrite /divisible => /Z.eqb_eq.
    (* [g = m1] is [m1 | m2] and [g = m2] is [m2 | m1]: one operand is below
       the other, and the shortcut is exact for that reason. *)
    case Hn1: (Z.eqb (Z.gcd m2 m1) m1).
    { move/Z.eqb_eq in Hn1. apply: cong_meet_of_order. split.
      - rewrite -Hn1. exact: Z.gcd_divide_l.
      - rewrite -Hn1. exact: cong_divide_sub_sym Hdvd. }
    case Hk1: (Z.eqb (Z.gcd m2 m1) m2).
    { move/Z.eqb_eq in Hk1. rewrite propset_intersection_comm.
      apply: cong_meet_of_order. split.
      - rewrite -Hk1. exact: Z.gcd_divide_r.
      - by rewrite -Hk1. }
    (* otherwise the general formula: the modulus is the lcm, and
       [crt_solution] meets both congruences *)
    have Hnpos := cong_cofactor_pos m2 m1 Hm1 Hz1 (cong_gcd_non_zero m2 m1 Hz2).
    have Hm2' : 0 <= m2 by cbn [snd] in Hm2.
    have HMnn : 0 <= m2 * (m1 / Z.gcd m2 m1) by rewrite /fdiv_non_zero in Hnpos; nia.
    have Hlcm : m2 * fdiv_non_zero m1 (Z.gcd m2 m1) (cong_gcd_non_zero m2 m1 Hz2)
                = Z.lcm m2 m1
      by rewrite /Z.lcm /fdiv_non_zero Z.abs_eq.
    set n := fdiv_non_zero m1 (Z.gcd m2 m1) (cong_gcd_non_zero m2 m1 Hz2).
    set d := fdiv_non_zero (r1 - r2) (Z.gcd m2 m1) (cong_gcd_non_zero m2 m1 Hz2).
    set M := m2 * n.
    have HM : 0 < M by rewrite /M; exact: (cong_meet_modulus_pos m2 m1 Hm2 Hz2 Hm1 Hz1 (cong_gcd_non_zero m2 m1 Hz2)).
    have HlcmM : M = Z.lcm m2 m1 by rewrite /M; exact: Hlcm.
    have HdM : r1 - r2 = d * Z.gcd m2 m1.
    { rewrite /d. have [k Hk] := Hdvd.
      have -> : fdiv_non_zero (r1 - r2) (Z.gcd m2 m1) (cong_gcd_non_zero m2 m1 Hz2) = k
        by rewrite /fdiv_non_zero Hk; exact: (Z.div_mul _ _ (cong_gcd_non_zero m2 m1 Hz2)).
      exact: Hk. }
    apply/propset_equiv_iff => z. split.
    * move=> Hz. rewrite cong_gammaE in Hz.
      have Hcr := proj1 (crt_solution_iff m2 m1 r1 r2 d M HM HlcmM HdM z) Hz.
      by split; apply cong_gammaE; [exact: (proj1 Hcr) | exact: (proj2 Hcr)].
    * move=> [H2 H1]. apply cong_gammaE.
      apply: (proj2 (crt_solution_iff m2 m1 r1 r2 d M HM HlcmM HdM z)).
      by split; [exact: (proj2 (cong_gammaE r2 m2 Hm2 z) H2)
                | exact: (proj2 (cong_gammaE r1 m1 Hm1 z) H1)].
Qed.

(** Everything in γ, top included, in the divisibility vocabulary. *)
Lemma cong_gamma_top (z : Z) : z ∈ γ[cong] top_cong.
Proof. apply/cong_gammaE. exact: Z.divide_1_l. Qed.

(** A class holding [u] and [v] has a modulus dividing [v - u], so it holds
    every point [u] differs from by a multiple of [v - u]. *)
Lemma cong_pin (d : zcongruence) (u v w : Z) :
  u ∈ γ[cong] d -> v ∈ γ[cong] d -> (v - u | w - u) ->
  w ∈ γ[cong] d.
Proof.
  case: d => [[r m] Hm] Hu Hv Hd.
  have Hu' : (m | u - r) := Hu. have Hv' : (m | v - r) := Hv.
  have Hvu : (m | (v - r) - (u - r)) by apply: Z.divide_sub_r.
  have Evu : (v - r) - (u - r) = v - u by lia.
  rewrite Evu in Hvu.
  have Hwu : (m | w - u) by apply: (Z.divide_trans _ _ _ Hvu Hd).
  have Hwr : (m | (w - u) + (u - r)) by apply: Z.divide_add_r.
  have Ewr : (w - u) + (u - r) = w - r by lia.
  rewrite Ewr in Hwr. exact: Hwr.
Qed.
