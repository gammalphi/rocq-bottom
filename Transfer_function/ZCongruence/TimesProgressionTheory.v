(* TimesProgressionTheory.v - Backward multiplication by a geometric
   progression on congruences ([cong_times_progression_preimage]).

   STATUS: sound at any fuel ([cong_times_progression_preimage_sound]),
   best when the fuel covers the progression
   ([cong_times_progression_preimage_best]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import base Abstraction AbstractLattice AbstractionCombination.
Require Import ZCongruence ZCongruenceTheory.
Require Import Transfer_function.ZCongruence.ZCongruenceOps.
Require Import Transfer_function.ZCongruence.DivTheory.
Open Scope Z_scope.

Notation progression_preimage c2 c0 p q k m :=
  {[ x | x ∈ γ[cong] c2 /\ exists t, 0 <= t /\ m * t <= k /\ x * (p * q ^ t) ∈ γ[cong] c0 ]}.

Lemma cong_times_piece_gammaE (c2 c0 : zcongruence) (k : Z) (Hk : k <> 0) (x : Z) :
  x ∈ γ[WithBottom.ad cong] (cong_times_piece c2 c0 k Hk) <-> x ∈ γ[cong] c2 /\ x * k ∈ γ[cong] c0.
Proof.
  rewrite -(cong_times_preimage_gammaE c0 k Hk).
  exact: (proj1 (propset_equiv_iff _ _) (WithBottom.meet_gamma cong cong_meet cong_meet_gammaE
    (WithBottom.NotBot c2) (cong_times_preimage c0 k Hk)) x).
Qed.

(** A γ-exact value is best: the order on classes is exact. *)
Lemma cong_bot_exact_best (a : WithBottom.with_bottom zcongruence) (S : ℘ Z) :
  γ[WithBottom.ad cong] a ⊆⊇ S -> BestAbstraction (A:=WithBottom.ad cong) a S.
Proof.
  move=> /propset_equiv_iff HS. split; first by move=> x /HS.
  case: a HS => [|p] HS [|c] Hc //=.
  - by have /HS /Hc := cong_rep_mem p.
  - apply/exact_order => x Hx. exact/Hc/HS.
Qed.

Section Progression.
  Variables (c2 c0 : zcongruence) (q : Z) (m : Z) (Hm : 0 < m).

  Lemma progression_preimage_split (p k : Z) :
    m <= k ->
    progression_preimage c2 c0 p q k m
      ⊆⊇ {[ x | x ∈ γ[cong] c2 /\ x * p ∈ γ[cong] c0 ]} ∪ progression_preimage c2 c0 (p * q) q (k - m) m.
  Proof using Hm.
    have Ep (t : Z) : 0 <= t -> p * q * q ^ t = p * q ^ (t + 1).
    { move=> Ht. have E := Z.pow_add_r q t 1 Ht ltac:(lia). rewrite E Z.pow_1_r. ring. }
    move=> Hk. apply/propset_equiv_iff => x. split.
    - move=> [Hx [t [Ht [Htk H]]]].
      case: (Z.eq_dec t 0) => [Et|Et].
      + left. split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
      + right. split=> //. exists (t - 1). do 2 (split; first nia).
        rewrite Ep; first lia. by rewrite Z.sub_add.
    - move=> [[Hx H]|[Hx [t [Ht [Htk H]]]]].
      + split=> //. exists 0. rewrite Z.pow_0_r Z.mul_1_r. by do 2 (split; first lia).
      + split=> //. exists (t + 1). do 2 (split; first nia).
        by rewrite -Ep; first lia.
  Qed.

  Lemma progression_preimage_last (p k : Z) :
    0 <= k < m ->
    progression_preimage c2 c0 p q k m ⊆⊇ {[ x | x ∈ γ[cong] c2 /\ x * p ∈ γ[cong] c0 ]}.
  Proof using Hm.
    move=> Hk. apply/propset_equiv_iff => x. split.
    - move=> [Hx [t [Ht [Htk H]]]]. have Et : t = 0 by nia.
      split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
    - move=> [Hx H]. split=> //. exists 0. rewrite Z.pow_0_r Z.mul_1_r.
      split; first lia. split=> //. lia.
  Qed.

  Lemma progression_preimage_last_sub (p k : Z) :
    k < m ->
    progression_preimage c2 c0 p q k m ⊆ {[ x | x ∈ γ[cong] c2 /\ x * p ∈ γ[cong] c0 ]}.
  Proof using Hm.
    move=> Hk x [Hx [t [Ht [Htk H]]]]. have Et : t = 0 by nia.
    split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
  Qed.

  Theorem cong_times_progression_preimage_sound (Hq : q <> 0) (fuel : nat) (p : Z) (Hp : p <> 0) (k : Z) :
    progression_preimage c2 c0 p q k m
      ⊆ γ[WithBottom.ad cong] (cong_times_progression_preimage fuel c2 c0 p q Hp Hq k m).
  Proof using Hm.
    elim: fuel p Hp k => [|f IH] p Hp k /=;
      case: (Z.ltb_spec k m) => Hk.
    - move=> x /(progression_preimage_last_sub _ _ Hk). exact: (proj2 (cong_times_piece_gammaE c2 c0 p Hp x)).
    - by move=> x [].
    - move=> x /(progression_preimage_last_sub _ _ Hk). exact: (proj2 (cong_times_piece_gammaE c2 c0 p Hp x)).
    - rewrite progression_preimage_split // => x [H|H].
      + apply: (WithBottom.join_sub_l cong). exact: (proj2 (cong_times_piece_gammaE c2 c0 p Hp x)).
      + apply: (WithBottom.join_sub_r cong). exact: IH.
  Qed.

  Theorem cong_times_progression_preimage_best (Hq : q <> 0) (fuel : nat) (p : Z) (Hp : p <> 0) (k : Z) :
    0 <= k < m * (Z.of_nat fuel + 1) ->
    BestAbstraction (A:=WithBottom.ad cong)
      (cong_times_progression_preimage fuel c2 c0 p q Hp Hq k m)
      (progression_preimage c2 c0 p q k m).
  Proof using Hm.
    have Hpiece (p' : Z) (Hp' : p' <> 0) :
      BestAbstraction (A:=WithBottom.ad cong) (cong_times_piece c2 c0 p' Hp')
        {[ x | x ∈ γ[cong] c2 /\ x * p' ∈ γ[cong] c0 ]}.
    { apply: cong_bot_exact_best. apply/propset_equiv_iff => x. exact: cong_times_piece_gammaE. }
    elim: fuel p Hp k => [|f IH] p Hp k Hfuel /=;
      case: (Z.ltb_spec k m) => Hk; try by rewrite progression_preimage_last; [lia|].
    - lia.
    - rewrite progression_preimage_split //. apply: (WithBottom.join_best cong) => //.
      apply: IH. lia.
  Qed.
End Progression.
