(* LandBackwardTheory.v - Backward [Z.land] on the interval × congruence
   product ([impl_backward_zic_land]).

   STATUS:
   - sound ([impl_backward_zic_land_overapproximation]);
   - at least as precise as the interval step lifted
     ([impl_backward_zic_land_le_lift]);
   - exact against a point mask [2^k − 1] and a point result
     ([impl_backward_zic_land_exact_at_low_mask]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory Primitives ZTheory
  KnownBits KnownBitsTheory ZCongruenceKnownBits ZCongruenceKnownBitsTheory
  Transfer_function.KnownBits.KnownBitsOps
  Transfer_function.KnownBits.BackwardBitwiseTheory
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZInterval.BitOpBackwardTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.AddTheory
  Transfer_function.ZIntervalCongruence.BackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.AddBackwardTheory
  Transfer_function.ZIntervalCongruence.MulBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps
  Transfer_function.ZIntervalCongruence.BitopSplitOps
  Transfer_function.ZIntervalCongruence.BitopSplitTheory
  Transfer_function.ZIntervalCongruence.BitopCongTheory.
Require BackwardTheory.

Open Scope Z_scope.

(** * The class step. *)

(** Each operand's known bits: its class's, met with its interval's
    ([zic_kb]). *)
Lemma nbzic_kb_sound (a : nbzic) : γ[nbzic] a ⊆ γ[knownbits] (zic_kb (nb_car a)).
Proof. move=> z. rewrite nb_gamma_car. exact: zic_kb_sound. Qed.

Lemma nbzic_kb_non_bottom (a : nbzic) : kb_non_bottom (zic_kb (nb_car a)).
Proof.
  apply/kb_non_bottom_non_empty. have [z Hz] := nb_nonempty a.
  exists z. apply: nbzic_kb_sound. by rewrite nb_gamma_car.
Qed.

(** * The low-mask rule. *)

Notation residues m := (ZCongruence.mk_cong 0 (low_mask (Z.succ m)) (low_mask_nonneg _)).

Lemma is_low_maskbE (m : Z) : is_low_maskb m -> 0 <= m /\ low_mask (Z.succ m) = Z.succ m.
Proof. by move=> /andP [/Z.leb_spec0 ? /Z.eqb_spec ?]. Qed.

Lemma low_mask_window_gamma (m c0 : Z) :
  c0 ∈ γ[rawzic] (low_mask_window m) <-> 0 <= c0 <= m.
Proof.
  rewrite rawzic_gammaE. split.
  - move=> [Hi _]. have := gamma_itv_low _ _ _ Hi. have := gamma_itv_high _ _ _ Hi. lia.
  - move=> H. split; last exact: cong_gamma_top. by split; unfold_set; simpl; lia.
Qed.

Lemma low_mask_window_meetE (a0 : nbzic) (m c0 : Z) :
  c0 ∈ γ[rawzic] (ZIntervalCongruence.meet (nb_car a0) (low_mask_window m)) <->
  c0 ∈ γ[nbzic] a0 /\ 0 <= c0 <= m.
Proof.
  rewrite (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) c0) nb_gamma_car.
  by rewrite -low_mask_window_gamma.
Qed.

(** Against a point low mask [m], each [x] is its residue [x & m], in [a0]
    and in [[0, m]], plus a multiple of [m + 1] ([land_low_mask_char]). *)
Lemma land_low_mask_class_sound (a2 a1 a0 : nbzic) (m : Z) (c : zcongruence) :
  let S2 := collecting_binary_backward_left Z.land (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
  γ[nbzic] a1 ⊆ {[ z | z = m ]} -> S2 ⊆ γ[cong] c ->
  match land_low_mask_class m a0 c with
  | WithBottom.Bot => S2 ⊆⊇ ∅
  | WithBottom.NotBot c' => S2 ⊆ γ[cong] c'
  end.
Proof.
  move=> S2 Hm Hc. rewrite /land_low_mask_class.
  case Hlm: (is_low_maskb m) => //. have [H0 Hl] := is_low_maskbE m Hlm.
  set w := ZIntervalCongruence.meet (nb_car a0) (low_mask_window m).
  have Hx x : x ∈ S2 ->
      Z.land x m ∈ γ[rawzic] w /\ x ∈ γ[cong] (cong_add (snd w) (residues m)).
  { move=> [y [c0 [H2 [H1 [Hc0 E]]]]]. have Ey : y = m := Hm y H1. subst y.
    have [Hd Hr] := proj1 (land_low_mask_char x m c0 H0 Hl) E.
    have Hw : c0 ∈ γ[rawzic] w by apply/low_mask_window_meetE.
    split; first by rewrite E. apply: residue_class_sound Hw _. by rewrite Hl. }
  case Hb: (ZIntervalCongruence.is_bottomb w).
  { split=> // x /Hx [Hw _]. exact: (proj1 (is_bottomb_gamma_empty w Hb) _ Hw). }
  move: (cong_meet_gammaE c (cong_add (snd w) (residues m))).
  case: (cong_meet _ _) => [|c'] [_ E].
  - split=> // x Hx'. have [_ Hxa] := Hx x Hx'. exact: E x (conj (Hc x Hx') Hxa).
  - move=> x Hx'. have [_ Hxa] := Hx x Hx'. exact: E x (conj (Hc x Hx') Hxa).
Qed.

Lemma land_class_sound (a2 a1 a0 : nbzic) (c : zcongruence) :
  let S2 := collecting_binary_backward_left Z.land (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
  S2 ⊆ γ[cong] c ->
  match land_class a1 a0 c with
  | WithBottom.Bot => S2 ⊆⊇ ∅
  | WithBottom.NotBot c' => S2 ⊆ γ[cong] c'
  end.
Proof.
  move=> S2 Hc. rewrite /land_class.
  case E: (ZInterval.is_singleton (fst (`a1))) => [m|//].
  apply: land_low_mask_class_sound Hc => z. exact: (proj1 (nbzic_singleton_gamma a1 m E) z).
Qed.

Lemma land_classes_sound (a2 a1 a0 : nbzic) :
  let S2 := collecting_binary_backward_left Z.land (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
  let S1 := collecting_binary_backward_right Z.land (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
  match land_classes a2 a1 a0 with
  | WithBottom.Bot => S2 ⊆⊇ ∅
  | WithBottom.NotBot (c2, c1) => S2 ⊆ γ[cong] c2 /\ S1 ⊆ γ[cong] c1
  end.
Proof.
  move=> S2 S1.
  set K2 := zic_kb (nb_car a2).
  set K1 := zic_kb (nb_car a1).
  set K0 := zic_kb (nb_car a0).
  have N2 := nbzic_kb_non_bottom a2.
  have N1 := nbzic_kb_non_bottom a1.
  have N0 := nbzic_kb_non_bottom a0.
  have HL : S2 ⊆ γ[knownbits] (kb_backward_land_left K2 K1 K0).
  { have [_ E] := kb_backward_land_left_exact K2 K1 K0 N2 N1 N0.
    etransitivity; last exact: E. apply: collecting_binary_backward_left_mono; exact: nbzic_kb_sound. }
  have HR : S1 ⊆ γ[knownbits] (kb_backward_land_left K1 K2 K0).
  { have [_ E] := kb_backward_land_right_exact K2 K1 K0 N2 N1 N0.
    etransitivity; last exact: E. apply: collecting_binary_backward_right_mono; exact: nbzic_kb_sound. }
  rewrite /land_classes -/K2 -/K1 -/K0.
  case: kb_non_bottomP => Hnb; last first.
  { split=> // z /HL Hz. apply: Hnb. apply/kb_non_bottom_non_empty. by exists z. }
  have C2 := land_class_sound a2 a1 a0 (cong_of_kb (kb_backward_land_left K2 K1 K0))
               (fun z Hz => cong_of_kb_sound _ z (HL z Hz)).
  (* [Z.land] commutes: the right operand's set is a left one, swapped. *)
  have ES1 : S1 ⊆⊇ collecting_binary_backward_left Z.land (γ[nbzic] a1) (γ[nbzic] a2) (γ[nbzic] a0).
  { rewrite /S1 -(collecting_binary_backward_left_comm Z.land Z.land_comm). reflexivity. }
  have C1 := land_class_sound a1 a2 a0 (cong_of_kb (kb_backward_land_left K1 K2 K0))
               (fun z Hz => cong_of_kb_sound _ z (HR z (proj2 ES1 z Hz))).
  move: C2 C1.
  case: (land_class a1 a0 _) => [|c2] C2; case: (land_class a2 a0 _) => [|c1] C1 //.
  - have H1 : S1 ⊆⊇ ∅ by split=> // z /(proj1 ES1) /(proj1 C1).
    exact/(collecting_binary_backward_empty_iff Z.land).
  - split=> // z /(proj1 ES1). exact: C1.
Qed.

(** * The step. *)

Notation L := (collecting_binary_backward_left Z.land).
Notation R := (collecting_binary_backward_right Z.land).

Lemma land_forward_sound (a2 a1 : nbzic) (x y : Z) :
  x ∈ γ[nbzic] a2 -> y ∈ γ[nbzic] a1 -> Z.land x y ∈ γ[rawzic] (land_forward a2 a1).
Proof.
  rewrite !nb_gamma_car => Hx Hy.
  apply: (zic_land_split_raw_sound _ _ (proj2_sig a2) (proj2_sig a1)). by exists x, y.
Qed.

Lemma impl_backward_zic_itv_land_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    (impl_backward_zic_of_itv impl_backward_interval_iand).
Proof.
  apply: impl_backward_zic_of_itv_total_overapproximation.
  exact: BackwardTheory.binary_most_precise_overapproximation
           impl_backward_interval_iand_most_precise.
Qed.

Lemma land_cls_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    (impl_backward_zic_of_cong land_classes).
Proof.
  exact: (impl_backward_zic_of_cong_overapproximation _ _ _
            (collecting_binary_backward_empty_iff Z.land)
            (collecting_binary_backward_left_sub Z.land)
            (collecting_binary_backward_right_sub Z.land)
            land_classes_sound).
Qed.

Lemma land_round_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R land_round.
Proof.
  apply: BackwardTheory.narrow_result_overapproximation;
    first exact: (narrow_zic_spec Z.land land_forward land_forward_sound).
  exact: (BackwardTheory.seq_overapproximation _ _ (collecting_binary_backward_shrink Z.land)
            _ _ impl_backward_zic_itv_land_overapproximation land_cls_overapproximation).
Qed.

Theorem impl_backward_zic_land_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    impl_backward_zic_land.
Proof.
  exact: (BackwardTheory.iterate_overapproximation _ _ (collecting_binary_backward_shrink Z.land)
            _ _ land_round_overapproximation).
Qed.

(** The first round's interval step is the lift's, against a result operand
    the narrowing can only shrink ([impl_backward_zic_of_itv_result_mono]). *)
Theorem impl_backward_zic_land_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_land a2 a1 a0)
    (impl_backward_zic_of_itv impl_backward_interval_iand a2 a1 a0).
Proof.
  apply: BackwardTheory.binary_result_le_trans.
  - exact: (BackwardTheory.iterate_le _ _ (collecting_binary_backward_shrink Z.land)
              _ _ _ _ _ land_round_overapproximation).
  - rewrite /land_round /Backward.narrow_result.
    case E: (narrow_zic land_forward a2 a1 a0) => [a0'|] //.
    have H1 := BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
                 (impl_backward_zic_of_itv impl_backward_interval_iand)
                 _ a2 a1 a0' land_cls_overapproximation.
    have H2 := impl_backward_zic_of_itv_result_mono _ L R
                 (collecting_binary_backward_left_mono Z.land)
                 (collecting_binary_backward_right_mono Z.land)
                 impl_backward_interval_iand_most_precise a2 a1 a0 a0' (narrow_zic_sub _ _ _ _ _ E).
    exact: BackwardTheory.binary_result_le_trans H1 H2.
Qed.

(** * Exact against a point low mask and a point result.

    [x & m = p] is then [x ≡ p (mod m + 1)] with [0 <= p <= m]: the window
    keeps [{p}] or nothing, so the class is [p + (m + 1)ℤ], the whole
    condition. *)

Lemma land_low_mask_class_exact (a2 a1 a0 : nbzic) (m : Z) (c c' : zcongruence) :
  γ[nbzic] a1 ⊆⊇ {[ z | z = m ]} -> is_low_maskb m -> nbzic_point a0 ->
  land_low_mask_class m a0 c = WithBottom.NotBot c' ->
  γ[rawzic] (nb_car a2) ∩ γ[cong] c' ⊆
    collecting_binary_backward_left Z.land (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
Proof.
  move=> Hm Hlm [p Hp]. rewrite /land_low_mask_class Hlm.
  have [H0 Hl] := is_low_maskbE m Hlm.
  case Hb: (ZIntervalCongruence.is_bottomb _) => //.
  move: (cong_meet_gammaE c (cong_add (snd (ZIntervalCongruence.meet (nb_car a0)
           (low_mask_window m))) (residues m))).
  case: (cong_meet _ _) => [|c''] // [E _] [<-] x [H2 /E [_ Hxa]].
  have [Hpw [_ Hpc]] := meet_point_parts a0 (low_mask_window m) p Hp Hb.
  have [Hpa Hpm] := proj1 (low_mask_window_meetE a0 m p) Hpw.
  have Hd := residue_class_point _ _ _ _ _ Hpc Hxa. rewrite Hl in Hd.
  exists m, p. split; first by rewrite nb_gamma_car.
  split; first exact: (proj2 Hm m).
  split=> //. exact/(land_low_mask_char x m p H0 Hl).
Qed.

(** What [land_classes] answers for [a2], against a point mask. *)
Lemma land_classes_low_mask (a2 a1 a0 : nbzic) (m : Z) c2 c1 :
  ZInterval.is_singleton (fst (nb_car a1)) = Some m ->
  land_classes a2 a1 a0 = WithBottom.NotBot (c2, c1) ->
  exists c, land_low_mask_class m a0 c = WithBottom.NotBot c2.
Proof.
  move=> E1. rewrite /land_classes /land_class. move: (E1). rewrite /nb_car => ->.
  case: kb_non_bottomP => // _.
  case E: (land_low_mask_class m a0 _) => [|c2'] //.
  case: (match ZInterval.is_singleton _ with Some _ => _ | None => _ end) => [|c1'] // [<- _].
  eexists; exact: E.
Qed.

(** A point stays the same point under any non-empty refinement. *)
Lemma singleton_refined (a a' : nbzic) (m : Z) :
  ZInterval.is_singleton (fst (nb_car a)) = Some m -> γ[nbzic] a' ⊆ γ[nbzic] a ->
  ZInterval.is_singleton (fst (nb_car a')) = Some m.
Proof.
  move=> E H. have Hm := nbzic_singleton_gamma a m E.
  have [k Ek] := nbzic_point_singleton a' (ex_intro _ m (fun z Hz => proj1 Hm z (H z Hz))).
  have Hk := nbzic_singleton_gamma a' k Ek.
  rewrite Ek. congr Some. apply: (proj1 Hm k). apply: H. exact: (proj2 Hk k erefl).
Qed.

Lemma land_cls_exact (a2 a1 a0 : nbzic) (m : Z) :
  ZInterval.is_singleton (fst (nb_car a1)) = Some m -> is_low_maskb m -> nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (impl_backward_zic_of_cong land_classes a2 a1 a0) a2 a1
    (L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)) (R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  move=> E1 Hlm Hp0. have Hk := nbzic_singleton_gamma a1 m E1.
  move: (land_classes_sound a2 a1 a0). rewrite /impl_backward_zic_of_cong.
  case Ec: (land_classes a2 a1 a0) => [|[c2 c1]].
  { move=> H. split=> //. exact/(collecting_binary_backward_empty_iff Z.land). }
  move=> [C2 C1].
  have Hitv (a : nbzic) (S : ℘ Z) : S ⊆ γ[nbzic] a -> S ⊆ γ[itv] (fst (nb_car a)).
  { move=> HS z /HS. rewrite nb_gamma_car. exact: gamma_fst_itv. }
  have H2 := operand_meet_parts _ _ _ _ (collecting_binary_backward_left_sub _ _ _ _)
               (Hitv _ _ (collecting_binary_backward_left_sub _ _ _ _)) C2.
  have H1 := operand_meet_parts _ _ _ _ (collecting_binary_backward_right_sub _ _ _ _)
               (Hitv _ _ (collecting_binary_backward_right_sub _ _ _ _)) C1.
  apply: (pair_exact_point_right _ _ _ _ _ _ (collecting_binary_backward_empty_iff _ _ _ _)
            (proj1 (collecting_binary_backward_inhabited_iff _ _ _ _))).
  - apply: zic_operand_result_exact.
    rewrite /ExactlyRepresents /refine_zic meet_gamma. split; last exact: H2.
    move=> x [Hx2 /rawzic_gammaE [_ Hxc]].
    have [c Ec2] := land_classes_low_mask a2 a1 a0 m c2 c1 E1 Ec.
    exact: land_low_mask_class_exact Hk Hlm Hp0 Ec2 x (conj Hx2 Hxc).
  - move=> Hne. apply: (zic_operand_result_point_exact _ _ m) => //.
    move=> z. exact: (proj1 Hk z).
Qed.

(** One round is exact: the narrowing keeps the backward sets, the interval
    step is sound, and the class step is exact on what it left. *)
Lemma land_round_exact (a2 a1 a0 : nbzic) (m : Z) :
  ZInterval.is_singleton (fst (nb_car a1)) = Some m -> is_low_maskb m -> nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (land_round a2 a1 a0) a2 a1
    (L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)) (R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  move=> E1 Hlm [p Hp]. rewrite /land_round /Backward.narrow_result.
  move: (narrow_zic_spec Z.land land_forward land_forward_sound a2 a1 a0)
        (narrow_zic_sub land_forward a2 a1 a0).
  case: (narrow_zic land_forward a2 a1 a0) => [a0'|]; last by move=> [? ?] _; split.
  move=> [NL NR] /(_ a0' erefl) H0.
  have EL : L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0') ⊆⊇ L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  { apply/propset_equiv_iff => z. split; last exact: NL.
    move: (collecting_binary_backward_left_mono Z.land _ _ (fun y (H : y ∈ γ[nbzic] a2) => H)
             _ _ (fun y (H : y ∈ γ[nbzic] a1) => H) _ _ H0). by move=> /(_ z). }
  have ER : R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0') ⊆⊇ R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  { apply/propset_equiv_iff => z. split; last exact: NR.
    move: (collecting_binary_backward_right_mono Z.land _ _ (fun y (H : y ∈ γ[nbzic] a2) => H)
             _ _ (fun y (H : y ∈ γ[nbzic] a1) => H) _ _ H0). by move=> /(_ z). }
  apply: (BackwardTheory.binary_spec_at_exact_equiv _ _ _ _ _ _ _ EL ER).
  rewrite /Backward.seq.
  move: (impl_backward_zic_itv_land_overapproximation a2 a1 a0').
  case: (impl_backward_zic_of_itv _ a2 a1 a0') => [|[o2 o1]] [H2 H1]; first by split.
  apply: (BackwardTheory.chain_exact_at L R (collecting_binary_backward_shrink Z.land)
            (collecting_binary_backward_left_mono Z.land)
            (collecting_binary_backward_right_mono Z.land) _ _ _ _ _ _ H2 H1).
  have G1 : γ[nbzic] (Backward.refined a1 o1) ⊆ γ[nbzic] a1
    by apply: sound_order; exact: BackwardTheory.refined_le H1.
  apply: land_cls_exact (singleton_refined _ _ _ E1 G1) Hlm _.
  exists p => z /H0. exact: Hp.
Qed.

Theorem impl_backward_zic_land_exact_at_low_mask (a2 a1 a0 : nbzic) (m : Z) :
  ZInterval.is_singleton (fst (nb_car a1)) = Some m -> is_low_maskb m -> nbzic_point a0 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (impl_backward_zic_land a2 a1 a0) a2 a1
    (L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)) (R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
Proof.
  move=> E1 Hlm Hp0.
  apply: (BackwardTheory.binary_spec_at_exact_le (A2:=nbzic) (A1:=nbzic) _ _ _ (land_round a2 a1 a0)).
  - exact: (BackwardTheory.iterate_le _ _ (collecting_binary_backward_shrink Z.land)
              _ _ _ _ _ land_round_overapproximation).
  - exact: impl_backward_zic_land_overapproximation.
  - exact: land_round_exact E1 Hlm Hp0.
Qed.
