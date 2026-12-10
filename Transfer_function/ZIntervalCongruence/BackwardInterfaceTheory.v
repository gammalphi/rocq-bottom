(* BackwardInterfaceTheory.v - What the refinement interface of
   [ZIntervalCongruenceBackwardInterface.v] promises, for the interval × congruence product: the
   γ of a refinement, the precision each packaged answer carries, and the
   per-operand lemmas the comparisons are assembled from. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
From FastExtraction Require Import Fuel.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  Quadrivalent QuadrivalentTheory
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory ZTheory
  Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.Quadrivalent.OpsTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.AddTheory
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface.
Require BackwardTheory ZIntervalCongruenceAPI.

Open Scope Z_scope.

(** * The meet with a solve set, read on γ.

    [meet] is γ-exact ([meet_gamma]), so the product backward result's γ is
    the operand's γ intersected with the solve set — the congruence
    intersection included. With the solve set's second component [top_cong],
    this is the operand's γ intersected with the interval solve set alone. *)
Lemma backward_zic_gamma (x : nbzic) (solve : interval) :
  γ[rawzic] (refine_zic x (solve, ZCongruence.top_cong))
  ⊆⊇ γ[rawzic] (nb_car x) ∩ γ[itv] solve.
Proof.
  rewrite /refine_zic (meet_gamma (nb_car x) (solve, ZCongruence.top_cong)).
  rewrite (top_cong_gamma solve).
  reflexivity.
Qed.

Lemma backward_zic_gammaE (x : nbzic) (solve : interval) (z : Z) :
  z ∈ γ[rawzic] (refine_zic x (solve, ZCongruence.top_cong))
  <-> z ∈ γ[rawzic] (nb_car x) /\ z ∈ γ[itv] solve.
Proof.
  rewrite /refine_zic.
  move: (meet_gamma (nb_car x) (solve, ZCongruence.top_cong)) => /propset_equiv_iff H.
  rewrite H. unfold_set. split.
  - move=> [Hx [Hs _]]. by split.
  - move=> [Hx Hs]. split=> //. split=> //. exists z. lia.
Qed.

(** The two refinements of a solve-set pair, as functions of the three
    operands: the forms the precision theorems are stated on. *)
Definition refine_left {I0 : Type} (s : nbzic -> nbzic -> I0 -> ZIntervalCongruence.t)
  (a2 a1 : nbzic) (i0 : I0) : ZIntervalCongruence.t := refine_zic a2 (s a2 a1 i0).
Definition refine_right {I0 : Type} (s : nbzic -> nbzic -> I0 -> ZIntervalCongruence.t)
  (a2 a1 : nbzic) (i0 : I0) : ZIntervalCongruence.t := refine_zic a1 (s a2 a1 i0).
Lemma nbqv_gammaE (q : nb_quadrivalent) (b : bool) :
  b ∈ γ[nbqv] q <-> b ∈ γ[qv] (`q).
Proof. exact: iff_refl. Qed.

Lemma nbzic_gamma_itv (a : nbzic) : γ[nbzic] a ⊆ γ[nbitv] (ZIntervalCongruenceAPI.to_nb_interval a).
Proof. move=> z. exact: gamma_fst_itv. Qed.

(** ** Learning nothing, exactly.

    [QTop], and [QFalse] against an operand that is not a point, refine to the
    operand itself: the solve set is the whole of [Z] on both components. *)
Lemma refine_zic_top_gamma (a2 : nbzic) :
  γ[rawzic] (refine_zic a2 zic_top) ⊆⊇ γ[rawzic] (nb_car a2).
Proof.
  rewrite /zic_top.
  transitivity (γ[rawzic] (nb_car a2) ∩ γ[itv] ZInterval.itv_top);
    first exact: (backward_zic_gamma a2 ZInterval.itv_top).
  apply/propset_equiv_iff => z. unfold_set. split.
  - by move=> [H _].
  - move=> H. split=> //. (* the [Top] bounds close on their own *)
Qed.

Lemma refine_zic_top_most_precise (a2 : nbzic) (S : ℘ Z) :
  γ[rawzic] (nb_car a2) ⊆⊇ S -> MostPrecise (A:=rawzic) (refine_zic a2 zic_top) S.
Proof.
  move=> H. apply: exact_is_most_precise.
  by rewrite /ExactlyRepresents refine_zic_top_gamma.
Qed.

(** * Packaging.

    One operand's answer carries whatever precision its meet has
    ([zic_operand_result_spec]); [pair_spec] hoists [Bot] out of the pair. *)

Lemma zic_is_includedP (a2 a1 : rawzic) :
  reflect (a2 ⊑[rawzic] a1) (ZIntervalCongruence.is_included a2 a1).
Proof.
  case: a2 a1 => [i2 c2] [i1 c1].
  rewrite /ZIntervalCongruence.is_included.
  apply: (iffP andP) => -[H1 H2]; split;
    by [apply/is_includedP | apply/cong_is_includedP].
Qed.

(** [BackwardTheory.operand_result_spec] on the product, the claim [relR]
    on the meet read on the answer's carrier; an operand inside the solve set
    is γ-equivalent to the meet, so the claim moves along [Hequiv]. *)
Local Lemma zic_operand_result_ref_spec
  (relR : rawzic -> ℘ Z -> Prop)
  (Hov : forall (y : rawzic) T, relR y T -> Overapproximates (A:=rawzic) y T)
  (Hequiv : forall (y y' : rawzic) T, γ[rawzic] y ⊆⊇ γ[rawzic] y' -> relR y T -> relR y' T)
  (x : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  relR (refine_zic x s) S ->
  BackwardTheory.result_spec (fun a T => relR (nb_car a) T) (zic_operand_result_ref x s) x S.
Proof.
  move=> Hrel.
  have Hsub : γ[rawzic] (refine_zic x s) ⊆ γ[rawzic] (nb_car x).
  { rewrite /refine_zic meet_gamma. by move=> z [Hz _]. }
  have Hs : γ[rawzic] (refine_zic x s) ⊆ γ[rawzic] s.
  { rewrite /refine_zic meet_gamma. by move=> z [_ Hz]. }
  apply: BackwardTheory.operand_result_spec.
  - (* complete: [x] is maximally reduced. *)
    move=> b. move: (ZIntervalCongruenceAPI.to_non_emptyP (refine_zic_pe x s)).
    case: (ZIntervalCongruenceAPI.to_non_empty _) => [b'|] // Hb [<-] Hxb.
    have Eb : nb_car b' = refine_zic x s := Hb.
    apply/zic_is_includedP.
    apply: (best_abstraction_is_optimal (BestAbstraction:=nb_maximally_reduced x)) => z Hz.
    apply: Hs. rewrite -Eb -nb_gamma_car. exact: (sound_order _ _ Hxb).
  - (* [x ⊑ s]: the meet is [x] again. *)
    move=> /zic_is_includedP Hxs. apply: (Hequiv (refine_zic x s)) Hrel.
    split; first exact: Hsub.
    have {}Hxs : γ[rawzic] (nb_car x) ⊆ γ[rawzic] s by apply: sound_order.
    rewrite /refine_zic meet_gamma. move=> z Hz. split=> //. exact: Hxs.
  - move=> b. move: (ZIntervalCongruenceAPI.to_non_emptyP (refine_zic_pe x s)).
    case: (ZIntervalCongruenceAPI.to_non_empty _) => [b'|] // Hb [<-].
    have Eb : nb_car b' = refine_zic x s := Hb.
    rewrite Eb. split=> //.
    apply/(exact_order (A:=nbzic)) => z Hz. apply: Hsub. by rewrite -Eb.
  - move: (ZIntervalCongruenceAPI.to_non_emptyP (refine_zic_pe x s)).
    case: (ZIntervalCongruenceAPI.to_non_empty _) => [//|] Hb _.
    move/zic_gamma_emptyP: Hb. rewrite zic_gamma_car => H0.
    exact: (empty_overapproximation_is_empty _ _ (Hov _ _ Hrel) H0).
Qed.

(** The fused answer and the reference agree: when [x]'s class is inside the
    solve set's, both meets have the same γ, and both answers are maximally
    reduced. *)
Lemma zic_operand_result_equiv (x : nbzic) (s : ZIntervalCongruence.t) :
  BackwardTheory.result_equiv (A:=nbzic) (zic_operand_result_ref x s) (zic_operand_result x s).
Proof.
  rewrite /zic_operand_result.
  case Hc: (ZCongruence.is_included _ _); last exact: BackwardTheory.result_equiv_refl.
  rewrite /zic_operand_result_ref /Backward.operand_result.
  have -> : ZIntervalCongruence.is_included (nb_car x) s = ZInterval.is_included (fst (nb_car x)) (fst s).
  { move: Hc. case: x => [[ix cx] Hx]. case: s => [i1 c1] /= ->. by rewrite andbT. }
  case: (ZInterval.is_included _ _) => //.
  have Hγ : γ[rawzic] (meet_itv_keep_cong x (fst s)) ⊆⊇ γ[rawzic] (refine_zic x s).
  { rewrite meet_itv_keep_cong_E.
    transitivity (γ[rawzic] (ZInterval.meet (fst (nb_car x)) (fst s), snd (nb_car x)));
      first exact: reduce_preserves_gamma.
    have Hcs : γ[cong] (snd (nb_car x)) ⊆ γ[cong] (snd s)
      by apply: sound_order; apply/cong_is_includedP.
    rewrite /refine_zic meet_gamma. apply/propset_equiv_iff => z.
    rewrite !rawzic_gammaE itv_meetE /=. split.
    - move=> [[Hi His] Hcx].
      exact: (conj (proj2 (rawzic_gammaE _ _) (conj Hi Hcx))
                   (proj2 (rawzic_gammaE _ _) (conj His (Hcs z Hcx)))).
    - by move=> [/rawzic_gammaE [Hi Hcx] /rawzic_gammaE [His _]]. }
  move: (ZIntervalCongruenceAPI.to_non_emptyP (refine_zic_pe x s))
        (ZIntervalCongruenceAPI.to_non_emptyP (meet_itv_keep_cong_pe x (fst s))).
  case: (ZIntervalCongruenceAPI.to_non_empty (refine_zic_pe x s)) => [b|];
    case: (ZIntervalCongruenceAPI.to_non_empty (meet_itv_keep_cong_pe x (fst s))) => [b'|] // Hb Hb'.
  - have Eb : nb_car b = refine_zic x s := Hb.
    have Eb' : nb_car b' = meet_itv_keep_cong x (fst s) := Hb'.
    split; apply: (best_abstraction_is_optimal (BestAbstraction:=nb_maximally_reduced _)) => z Hz.
    + change (z ∈ γ[rawzic] (nb_car b')). rewrite Eb'.
      apply/(proj1 (propset_equiv_iff _ _) Hγ z). by rewrite -Eb.
    + change (z ∈ γ[rawzic] (nb_car b)). rewrite Eb.
      apply/(proj1 (propset_equiv_iff _ _) Hγ z). by rewrite -Eb'.
  - have Eb : nb_car b = refine_zic x s := Hb.
    move/zic_gamma_emptyP: Hb'. rewrite zic_gamma_car => /propset_equiv_iff H0.
    have [w Hw] := nb_nonempty b. rewrite Eb in Hw.
    by apply: (proj1 (H0 w)); apply/(proj1 (propset_equiv_iff _ _) Hγ w).
  - have Eb' : nb_car b' = meet_itv_keep_cong x (fst s) := Hb'.
    move/zic_gamma_emptyP: Hb. rewrite zic_gamma_car => /propset_equiv_iff H0.
    have [w Hw] := nb_nonempty b'. rewrite Eb' in Hw.
    by apply: (proj1 (H0 w)); apply/(proj1 (propset_equiv_iff _ _) Hγ w).
Qed.

(** [relR] is the claim on the meet, [relA] its pullback to [nbzic]. *)
Lemma zic_operand_result_spec
  (relR : rawzic -> ℘ Z -> Prop) (relA : nbzic -> ℘ Z -> Prop)
  (Hup : forall (b : nbzic) T, relR (nb_car b) T -> relA b T)
  (Hov : forall (y : rawzic) T, relR y T -> Overapproximates (A:=rawzic) y T)
  (Hequiv : forall (y y' : rawzic) T, γ[rawzic] y ⊆⊇ γ[rawzic] y' -> relR y T -> relR y' T)
  (x : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  relR (refine_zic x s) S ->
  BackwardTheory.result_spec relA (zic_operand_result x s) x S.
Proof.
  move=> Hrel.
  apply: (BackwardTheory.result_spec_weaken (fun a T => relR (nb_car a) T)) => [b T|];
    first exact: Hup.
  apply: (BackwardTheory.result_spec_equiv (A:=nbzic) _ (zic_operand_result_ref x s)).
  - move=> a a' [H1 H2]. apply: Hequiv. rewrite -!nb_gamma_car.
    by split; apply: sound_order.
  - exact: zic_operand_result_equiv.
  - exact: (zic_operand_result_ref_spec relR Hov Hequiv).
Qed.

Section Solve.
  Context {C0 : Type} (A0 : abstraction C0).
  Variables (sleft sright : nbzic -> nbzic -> A0 -> ZIntervalCongruence.t).
  Variables (FL FR : setop3 Z Z C0 Z).
  Hypothesis Hempty : forall S2 S1 S0, FL S2 S1 S0 ⊆⊇ ∅ <-> FR S2 S1 S0 ⊆⊇ ∅.

  Local Lemma impl_backward_zic_solve_spec
    (relR : rawzic -> ℘ Z -> Prop) (relA : nbzic -> ℘ Z -> Prop)
    (Hup : forall (b : nbzic) T, relR (nb_car b) T -> relA b T)
    (Hov : forall (y : rawzic) T, relR y T -> Overapproximates (A:=rawzic) y T)
    (Hequiv : forall (y y' : rawzic) T,
        γ[rawzic] y ⊆⊇ γ[rawzic] y' -> relR y T -> relR y' T) :
    ternary_spec nbzic nbzic A0 rawzic (refine_left sleft) FL relR ->
    ternary_spec nbzic nbzic A0 rawzic (refine_right sright) FR relR ->
    BackwardTheory.binary_spec relA relA FL FR (impl_backward_zic_solve sleft sright).
  Proof using Hempty.
    move=> HL HR. rewrite /impl_backward_zic_solve.
    apply: (BackwardTheory.pair_spec FL FR Hempty).
    - move=> a2 a1 a0.
      exact: (zic_operand_result_spec relR relA Hup Hov Hequiv _ _ _ (HL a2 a1 a0)).
    - move=> a2 a1 a0.
      exact: (zic_operand_result_spec relR relA Hup Hov Hequiv _ _ _ (HR a2 a1 a0)).
  Qed.

  Lemma impl_backward_zic_solve_overapproximation :
    ternary_overapproximation nbzic nbzic A0 rawzic (refine_left sleft) FL ->
    ternary_overapproximation nbzic nbzic A0 rawzic (refine_right sright) FR ->
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=A0)
      FL FR (impl_backward_zic_solve sleft sright).
  Proof using Hempty.
    apply: (impl_backward_zic_solve_spec (Overapproximates (A:=rawzic))
              (Overapproximates (A:=nbzic)) (fun _ _ H => H) (fun _ _ H => H)
              (overapproximates_gamma_equiv (A:=rawzic))).
  Qed.

  Lemma impl_backward_zic_solve_exact :
    ternary_exact nbzic nbzic A0 rawzic (refine_left sleft) FL ->
    ternary_exact nbzic nbzic A0 rawzic (refine_right sright) FR ->
    BackwardTheory.binary_exact (A2:=nbzic) (A1:=nbzic) (A0:=A0)
      FL FR (impl_backward_zic_solve sleft sright).
  Proof using Hempty.
    apply: (impl_backward_zic_solve_spec (ExactlyRepresents (A:=rawzic))
              (ExactlyRepresents (A:=nbzic)) (fun _ _ H => H)
              (fun y T H => Exactly_represents_overapproximates (A:=rawzic) y T)
              (exactly_represents_gamma_equiv (A:=rawzic))).
  Qed.

  Lemma impl_backward_zic_solve_most_precise :
    ternary_best nbzic nbzic A0 rawzic (refine_left sleft) FL ->
    ternary_best nbzic nbzic A0 rawzic (refine_right sright) FR ->
    BackwardTheory.binary_most_precise (A2:=nbzic) (A1:=nbzic) (A0:=A0)
      FL FR (impl_backward_zic_solve sleft sright).
  Proof using Hempty.
    apply: (impl_backward_zic_solve_spec (MostPrecise (A:=rawzic))
              (MostPrecise (A:=nbzic))
              (fun b T H => Induced.Transport.most_precise _ b T H)
              (fun y T H => most_precise_overapproximates)
              (most_precise_gamma_equiv (A:=rawzic))).
  Qed.
End Solve.

(** * Reading an answer off its meet.

    Three ways: computed ([zic_operand_result]), "unchanged" when the operand
    is inside the solve set, and an element built directly with the meet's γ. *)
Lemma zic_operand_result_most_precise (x : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  MostPrecise (A:=rawzic) (refine_zic x s) S ->
  BackwardTheory.result_spec (MostPrecise (A:=nbzic)) (zic_operand_result x s) x S.
Proof.
  apply: (zic_operand_result_spec (MostPrecise (A:=rawzic)) (MostPrecise (A:=nbzic))
            (fun b T H => Induced.Transport.most_precise _ b T H)
            (fun y T H => most_precise_overapproximates)
            (most_precise_gamma_equiv (A:=rawzic))).
Qed.

Lemma zic_operand_result_exact (x : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  ExactlyRepresents (A:=rawzic) (refine_zic x s) S ->
  BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic)) (zic_operand_result x s) x S.
Proof.
  apply: (zic_operand_result_spec (ExactlyRepresents (A:=rawzic))
            (ExactlyRepresents (A:=nbzic)) (fun _ _ H => H)
            (fun y T H => Exactly_represents_overapproximates (A:=rawzic) y T)
            (exactly_represents_gamma_equiv (A:=rawzic))).
Qed.

(** Against a point operand, a sound meet is exact on a non-empty set. *)
Lemma zic_operand_result_point_exact (x : nbzic) (s : ZIntervalCongruence.t) (k : Z) (S : ℘ Z) :
  γ[nbzic] x ⊆ {[ z | z = k ]} -> (exists z, z ∈ S) ->
  S ⊆ γ[rawzic] (nb_car x) ∩ γ[rawzic] s ->
  BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic)) (zic_operand_result x s) x S.
Proof.
  move=> Hk [w Hw] HS. apply: zic_operand_result_exact.
  rewrite /ExactlyRepresents /refine_zic meet_gamma. split=> // z [Hz _].
  have Ez : z = k by apply: Hk; rewrite nb_gamma_car.
  have Ew : w = k by apply: Hk; rewrite nb_gamma_car; exact: (proj1 (HS w Hw)).
  by rewrite Ez -Ew.
Qed.

(** An exact answer that is not [Bot] answers for a non-empty set. *)
Lemma exact_answer_witness (o : option nbzic) (a : nbzic) (S : ℘ Z) :
  BackwardTheory.operand_spec (ExactlyRepresents (A:=nbzic)) o a S -> exists z, z ∈ S.
Proof.
  move=> [H _]. have [w Hw] := nb_nonempty (BackwardTheory.refined_operand a o).
  exists w. apply: (proj1 H w). by rewrite nb_gamma_car.
Qed.

(** Pairing an exact answer with one that is exact only on a non-empty
    backward set — a point operand's. The first supplies the witness, or
    reports [Bot] for both. *)
Lemma pair_exact_point_right (r2 r1 : zic_unary_result) (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  (S2 ⊆⊇ ∅ <-> S1 ⊆⊇ ∅) -> ((exists z, z ∈ S2) -> exists z, z ∈ S1) ->
  BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic)) r2 a2 S2 ->
  ((exists z, z ∈ S1) -> BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic)) r1 a1 S1) ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.pair r2 r1) a2 a1 S2 S1.
Proof.
  move=> Hempty W H2 H1. case: r2 H2 => [|o2] H2.
  - by case: r1 H1 => [|o1] _; split=> //; apply/Hempty.
  - apply: BackwardTheory.pair_spec_at => //. exact: H1 (W (exact_answer_witness _ _ _ H2)).
Qed.

Lemma pair_exact_point_left (r2 r1 : zic_unary_result) (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  (S2 ⊆⊇ ∅ <-> S1 ⊆⊇ ∅) -> ((exists z, z ∈ S1) -> exists z, z ∈ S2) ->
  ((exists z, z ∈ S2) -> BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic)) r2 a2 S2) ->
  BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic)) r1 a1 S1 ->
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    (Backward.pair r2 r1) a2 a1 S2 S1.
Proof.
  move=> Hempty W H2 H1. case: r1 H1 => [|o1] H1.
  - by case: r2 H2 => [|o2] _; split=> //; apply/Hempty.
  - apply: BackwardTheory.pair_spec_at => //. exact: H2 (W (exact_answer_witness _ _ _ H1)).
Qed.

Lemma result_none_most_precise (x : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  MostPrecise (A:=rawzic) (refine_zic x s) S ->
  γ[rawzic] (nb_car x) ⊆ γ[rawzic] s ->
  BackwardTheory.result_spec (MostPrecise (A:=nbzic)) (WithBottom.NotBot None) x S.
Proof.
  move=> H Hxs. split=> //. apply: Induced.Transport.most_precise.
  apply: (most_precise_gamma_equiv (A:=rawzic) (refine_zic x s)) H.
  rewrite /refine_zic meet_gamma.
  split; first by move=> z [Hz _].
  move=> z Hz. split=> //. exact: Hxs.
Qed.

Lemma result_some_most_precise (x b : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  MostPrecise (A:=rawzic) (refine_zic x s) S ->
  γ[rawzic] (nb_car b) ⊆⊇ γ[rawzic] (refine_zic x s) ->
  ~ γ[rawzic] (nb_car x) ⊆ γ[rawzic] (nb_car b) ->
  BackwardTheory.result_spec (MostPrecise (A:=nbzic)) (WithBottom.NotBot (Some b)) x S.
Proof.
  move=> H Hb Hn. split.
  - apply: Induced.Transport.most_precise.
    apply: (most_precise_gamma_equiv (A:=rawzic) (refine_zic x s)) H.
    by symmetry.
  - split.
    + apply/(exact_order (A:=nbzic)) => z Hz.
      have := proj1 (proj1 (propset_equiv_iff _ _) (meet_gamma (nb_car x) s) z)
                (proj1 Hb z Hz).
      by move=> [Hx _].
    + move=> Hle. apply: Hn. exact: (sound_order (A:=nbzic) _ _ Hle).
Qed.

(** The solve set an un-packaged refinement stands for. *)
Definition solve_of (r : zic_refinement) : ZIntervalCongruence.t :=
  match r with
  | Keep => zic_top
  | Meet s => s
  | Refined p => p
  end.

(** A refinement is as precise as the meet with the solve set it stands for,
    once a [Refined] value is a strict refinement inside the operand. *)
Lemma zic_answer_most_precise (x : nbzic) (r : zic_refinement)
  (H : forall p, r = Refined p -> MaximallyReducedSubset.pred rawzic p) (S : ℘ Z) :
  MostPrecise (A:=rawzic) (refine_zic x (solve_of r)) S ->
  (forall p, r = Refined p ->
     γ[rawzic] p ⊆ γ[rawzic] (nb_car x) /\ ~ γ[rawzic] (nb_car x) ⊆ γ[rawzic] p) ->
  BackwardTheory.result_spec (MostPrecise (A:=nbzic)) (zic_answer x r H) x S.
Proof.
  case: r H => [|s|p] H HM Hp.
  - apply: (result_none_most_precise _ zic_top _ HM).
    move=> z _. apply/rawzic_gammaE. split; last exact: cong_gamma_top. done.
  - exact: zic_operand_result_most_precise.
  - have [Hsub Hn] := Hp p erefl.
    apply: (result_some_most_precise x (exist _ p (H p erefl)) p _ HM) => //.
    rewrite /refine_zic meet_gamma.
    split; first by move=> z Hz; split=> //; exact: Hsub.
    by move=> z [_ Hz].
Qed.

(** * Refuting α-completeness. *)

(** A candidate that holds [S] but misses a point of [r] refutes [IsAlpha r S]. *)
Lemma not_is_alpha_witness (r b : rawzic) (S : ℘ Z) (z : Z) :
  S ⊆ γ[rawzic] b -> z ∈ γ[rawzic] r -> ~ z ∈ γ[rawzic] b -> ~ IsAlpha (A:=rawzic) r S.
Proof.
  move=> Hsub Hz Hnz H. apply: Hnz.
  exact: (sound_order (A:=rawzic) _ b (proj1 (H b) Hsub) z Hz).
Qed.

Lemma nbqv_qtrue_is_alpha : IsAlpha (A:=nbqv) nb_qtrue {[ b | b = true ]}.
Proof.
  apply: (@exact_is_is_alpha _ nbqv _ _ (Induced.Induced_ExactOrder qv _)).
  rewrite /ExactlyRepresents. apply/propset_equiv_iff => b.
  rewrite nbqv_gammaE in_QTrue_iff. by unfold_set.
Qed.

(** * Residues: the class [γ (snd w) + nℤ].

    A residue step (a remainder, a low mask) solves [x] from the residues it
    can have, [w]: then [x] is a residue plus a multiple of [n]. Exact when [w]
    is one point. *)

Lemma residue_class_sound (w : rawzic) (n : Z) (Hn : 0 <= n) (x c0 : Z) :
  c0 ∈ γ[rawzic] w -> (n | x - c0) ->
  x ∈ γ[cong] (ZCongruenceOps.cong_add (snd w) (ZCongruence.mk_cong 0 n Hn)).
Proof.
  move=> Hw Hd. apply: cong_add_sound. exists c0, (x - c0).
  split; first exact: gamma_snd_cong _ _ Hw.
  split; last ring. by apply/cong_gammaE; rewrite Z.sub_0_r.
Qed.

Lemma residue_class_point (w : rawzic) (n : Z) (Hn : 0 <= n) (p x : Z) :
  (forall z, z ∈ γ[cong] (snd w) -> z = p) ->
  x ∈ γ[cong] (ZCongruenceOps.cong_add (snd w) (ZCongruence.mk_cong 0 n Hn)) -> (n | x - p).
Proof.
  move=> Hp /(cong_add_gamma_complete _ _ x) [u [v [/Hp -> [/cong_gammaE Hv <-]]]].
  move: Hv. rewrite Z.sub_0_r. by have -> : p + v - p = v by ring.
Qed.

(** * Backward steps inherited from the interval component, sound.

    One theorem for every operation: the product step is the interval one
    met with the operand, and the collecting set only shrinks when its
    operands do. *)

(** One operand's answer is sound once the set it answers for is inside the
    meet. *)
Lemma zic_operand_result_over (x : nbzic) (s : ZIntervalCongruence.t) (S : ℘ Z) :
  S ⊆ γ[rawzic] (nb_car x) ∩ γ[rawzic] s ->
  BackwardTheory.result_spec (Overapproximates (A:=nbzic))
    (zic_operand_result x s) x S.
Proof.
  move=> HS.
  apply: (zic_operand_result_spec (Overapproximates (A:=rawzic))
            (Overapproximates (A:=nbzic)) (fun _ _ H => H) (fun _ _ H => H)
            (overapproximates_gamma_equiv (A:=rawzic))).
  by rewrite /Overapproximates /refine_zic meet_gamma.
Qed.

(** The set the meet with an interval and a class answers for. *)
Lemma operand_meet_parts (x : nbzic) (i : interval) (c : zcongruence) (S : ℘ Z) :
  S ⊆ γ[nbzic] x -> S ⊆ γ[itv] i -> S ⊆ γ[cong] c ->
  S ⊆ γ[rawzic] (nb_car x) ∩ γ[rawzic] (i, c).
Proof.
  move=> Hx Hi Hc z Hz. split; first by rewrite -nb_gamma_car; exact: Hx.
  apply/rawzic_gammaE. split; [exact: Hi | exact: Hc].
Qed.

Section OfItv.
  Variable f : nb_interval -> nb_interval -> nb_interval -> itv_binary_result.
  Variables FL FR : setop3 Z Z Z Z.
  Hypothesis Hempty : forall S2 S1 S0, FL S2 S1 S0 ⊆⊇ ∅ <-> FR S2 S1 S0 ⊆⊇ ∅.
  Hypothesis HmonoL : Proper ((⊆) ==> (⊆) ==> (⊆) ==> (⊆)) FL.
  Hypothesis HmonoR : Proper ((⊆) ==> (⊆) ==> (⊆) ==> (⊆)) FR.
  Hypothesis HsubL : forall S2 S1 S0, FL S2 S1 S0 ⊆ S2.
  Hypothesis HsubR : forall S2 S1 S0, FR S2 S1 S0 ⊆ S1.

  Theorem impl_backward_zic_of_itv_overapproximation :
    backward_itv_overapproximation FL FR f ->
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
      FL FR (impl_backward_zic_of_itv f).
  Proof using Hempty HmonoL HmonoR HsubL HsubR.
    move=> Hf a2 a1 a0.
    have Hitv : forall a : nbzic, γ[nbzic] a ⊆ γ[nbitv] (ZIntervalCongruenceAPI.to_nb_interval a).
    { move=> a. rewrite nb_gamma_car.
      move=> z. exact: gamma_fst_itv. }
    have HL := HmonoL _ _ (Hitv a2) _ _ (Hitv a1) _ _ (Hitv a0).
    have HR := HmonoR _ _ (Hitv a2) _ _ (Hitv a1) _ _ (Hitv a0).
    move: (Hf (ZIntervalCongruenceAPI.to_nb_interval a2) (ZIntervalCongruenceAPI.to_nb_interval a1) (ZIntervalCongruenceAPI.to_nb_interval a0)).
    rewrite /impl_backward_zic_of_itv.
    case: (f _ _ _) => [|[o2 o1]].
    - (* The interval step found the relation empty; so is the product's. *)
      move=> [/propset_equiv_iff HL0 /propset_equiv_iff HR0].
      by split; apply/propset_equiv_iff => z; split => //;
        [move/HL/HL0 | move/HR/HR0].
    - move=> [H2 H1].
      apply: BackwardTheory.pair_spec_at; first exact: Hempty.
      + case: o2 H2 => [i|] [H2 _] /=; last by split=> //; exact: HsubL.
        apply: zic_operand_result_over.
        move=> z Hz. split; first by rewrite -nb_gamma_car; exact: HsubL Hz.
        apply/rawzic_gammaE. split; last exact: cong_gamma_top.
        exact: H2 (HL z Hz).
      + case: o1 H1 => [i|] [H1 _] /=; last by split=> //; exact: HsubR.
        apply: zic_operand_result_over.
        move=> z Hz. split; first by rewrite -nb_gamma_car; exact: HsubR Hz.
        apply/rawzic_gammaE. split; last exact: cong_gamma_top.
        exact: H1 (HR z Hz).
  Qed.
End OfItv.

(** The hypotheses discharged once for a total operation, and for one
    guarded by [is_nonzero]. *)
Corollary impl_backward_zic_of_itv_total_overapproximation
  (op : Z -> Z -> Z) (f : nb_interval -> nb_interval -> nb_interval -> itv_binary_result) :
  backward_itv_overapproximation
    (collecting_binary_backward_left op) (collecting_binary_backward_right op) f ->
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left op) (collecting_binary_backward_right op)
    (impl_backward_zic_of_itv f).
Proof.
  exact: (impl_backward_zic_of_itv_overapproximation f _ _
            (collecting_binary_backward_empty_iff op)
            (collecting_binary_backward_left_mono op)
            (collecting_binary_backward_right_mono op)
            (collecting_binary_backward_left_sub op)
            (collecting_binary_backward_right_sub op)).
Qed.

Corollary impl_backward_zic_of_itv_nonzero_overapproximation
  (op : Z -> Z -> Z) (f : nb_interval -> nb_interval -> nb_interval -> itv_binary_result) :
  backward_itv_overapproximation
    (collecting_binary_backward_left_partial is_nonzero op)
    (collecting_binary_backward_right_partial is_nonzero op) f ->
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left_partial is_nonzero op)
    (collecting_binary_backward_right_partial is_nonzero op)
    (impl_backward_zic_of_itv f).
Proof.
  exact: (impl_backward_zic_of_itv_overapproximation f _ _
            (collecting_binary_backward_partial_empty_iff is_nonzero op)
            (collecting_binary_backward_left_partial_mono is_nonzero op)
            (collecting_binary_backward_right_partial_mono is_nonzero op)
            (collecting_binary_backward_left_partial_sub is_nonzero op)
            (collecting_binary_backward_right_partial_sub is_nonzero op)).
Qed.

(** * A class step ([impl_backward_zic_of_cong]).

    Sound once the class step is: each class holds its operand's backward
    set, and [Bot] means the relation is empty. *)

Section OfCong.
  Variable cls : non_empty -> non_empty -> non_empty -> WithBottom.with_bottom (zcongruence * zcongruence).
  Variables FL FR : setop3 Z Z Z Z.
  Hypothesis Hempty : forall S2 S1 S0, FL S2 S1 S0 ⊆⊇ ∅ <-> FR S2 S1 S0 ⊆⊇ ∅.
  Hypothesis HsubL : forall S2 S1 S0, FL S2 S1 S0 ⊆ S2.
  Hypothesis HsubR : forall S2 S1 S0, FR S2 S1 S0 ⊆ S1.
  Lemma left_class_answer_overapproximation (a2 a1 a0 : nbzic) (r : WithBottom.with_bottom zcongruence) :
    FL (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) ⊆ γ[WithBottom.ad cong] r ->
    BackwardTheory.binary_spec_at (Overapproximates (A:=nbzic)) (Overapproximates (A:=nbzic))
      (left_class_answer a2 r) a2 a1
      (FL (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)) (FR (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0)).
  Proof using Hempty HsubL HsubR.
    case: r => [|c] Hc.
    - have H2 : FL (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) ⊆⊇ ∅ by split=> // x /Hc.
      split=> //. exact/Hempty.
    - apply: BackwardTheory.pair_spec_at; first exact: Hempty.
      + apply/zic_operand_result_over/(operand_meet_parts _ _ _ _ (HsubL _ _ _) _ Hc).
        move=> z /HsubL. rewrite nb_gamma_car. exact: gamma_fst_itv.
      + split=> //. exact: HsubR.
  Qed.

  Hypothesis Hcls : forall a2 a1 a0 : nbzic,
    let S2 := FL (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
    let S1 := FR (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
    match cls a2 a1 a0 with
    | WithBottom.Bot => S2 ⊆⊇ ∅
    | WithBottom.NotBot (c2, c1) => S2 ⊆ γ[cong] c2 /\ S1 ⊆ γ[cong] c1
    end.

  Theorem impl_backward_zic_of_cong_overapproximation :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
      FL FR (impl_backward_zic_of_cong cls).
  Proof using Hcls Hempty HsubL HsubR.
    move=> a2 a1 a0. move: (Hcls a2 a1 a0). rewrite /impl_backward_zic_of_cong.
    case: (cls _ _ _) => [|[c2 c1]]; first by move=> H; split=> //; exact/Hempty.
    have Hitv (a : nbzic) (S : ℘ Z) : S ⊆ γ[nbzic] a -> S ⊆ γ[itv] (fst (nb_car a)).
    { move=> HS z /HS. rewrite nb_gamma_car. exact: gamma_fst_itv. }
    move=> [C2 C1]. apply: BackwardTheory.pair_spec_at; first exact: Hempty.
    + apply/zic_operand_result_over/(operand_meet_parts _ _ _ _ (HsubL _ _ _) (Hitv _ _ (HsubL _ _ _)) C2).
    + apply/zic_operand_result_over/(operand_meet_parts _ _ _ _ (HsubR _ _ _) (Hitv _ _ (HsubR _ _ _)) C1).
  Qed.
End OfCong.
Arguments left_class_answer_overapproximation {FL FR}.
Arguments impl_backward_zic_of_cong_overapproximation {cls FL FR}.

(** * Narrowing the result by a forward image ([narrow_zic]). *)
Lemma narrow_zic_spec (op : Z -> Z -> Z) (fwd : non_empty -> non_empty -> ZIntervalCongruence.t) :
  (forall (a2 a1 : nbzic) x y, x ∈ γ[nbzic] a2 -> y ∈ γ[nbzic] a1 -> op x y ∈ γ[rawzic] (fwd a2 a1)) ->
  forall a2 a1 a0 : nbzic,
    let L S0 := collecting_binary_backward_left op (γ[nbzic] a2) (γ[nbzic] a1) S0 in
    let R S0 := collecting_binary_backward_right op (γ[nbzic] a2) (γ[nbzic] a1) S0 in
    match narrow_zic fwd a2 a1 a0 with
    | None => L (γ[nbzic] a0) ⊆⊇ ∅ /\ R (γ[nbzic] a0) ⊆⊇ ∅
    | Some a0' => L (γ[nbzic] a0) ⊆ L (γ[nbzic] a0') /\ R (γ[nbzic] a0) ⊆ R (γ[nbzic] a0')
    end.
Proof.
  move=> Hf a2 a1 a0 L R.
  have [HL HR] := collecting_binary_backward_narrow_result op (γ[nbzic] a2) (γ[nbzic] a1)
                    (γ[nbzic] a0) (γ[rawzic] (refine_zic a0 (fwd a2 a1))) (fun x y Hx Hy H0 =>
      proj2 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) _)
        (conj (eq_ind _ (fun T => op x y ∈ T) H0 _ (nb_gamma_car a0)) (Hf a2 a1 x y Hx Hy))).
  rewrite /narrow_zic.
  move: (ZIntervalCongruenceAPI.to_non_emptyP (refine_zic_pe a0 (fwd a2 a1))).
  case: (ZIntervalCongruenceAPI.to_non_empty _) => [b|] Hb.
  - have Eb : nb_car b = refine_zic a0 (fwd a2 a1) := Hb.
    by rewrite /L /R (nb_gamma_car b) Eb.
  - have H0 := is_bottomb_gamma_empty _ Hb.
    have Hnil (S : ℘ Z) : S ⊆ collecting_binary_backward_left op (γ[nbzic] a2) (γ[nbzic] a1)
                              (γ[rawzic] (refine_zic a0 (fwd a2 a1))) -> S ⊆⊇ ∅.
    { move=> HS. apply/propset_equiv_iff => z. split=> // /HS [y [c0 [_ [_ [Hc0 _]]]]].
      exact: (proj1 (propset_equiv_iff _ _) H0 c0).1 Hc0. }
    split; first exact: Hnil HL.
    apply/(collecting_binary_backward_empty_iff op). exact: Hnil HL.
Qed.

Lemma narrow_zic_sub fwd (a2 a1 a0 a0' : nbzic) :
  narrow_zic fwd a2 a1 a0 = Some a0' -> γ[nbzic] a0' ⊆ γ[nbzic] a0.
Proof.
  rewrite /narrow_zic. move: (ZIntervalCongruenceAPI.to_non_emptyP (refine_zic_pe a0 (fwd a2 a1))).
  case: (ZIntervalCongruenceAPI.to_non_empty _) => [b|] // Hb [<-] z.
  have Eb : nb_car b = refine_zic a0 (fwd a2 a1) := Hb.
  rewrite !nb_gamma_car Eb /refine_zic => /(proj1 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) z)) [].
  by [].
Qed.

(** * Comparing answers ([BackwardTheory.unary_result_le]).

    [zic_operand_result] is exact for the meet it computes, so every
    comparison below is one between two meets. *)

Lemma zic_operand_result_self (x : nbzic) (s : ZIntervalCongruence.t) :
  BackwardTheory.result_spec (ExactlyRepresents (A:=nbzic)) (zic_operand_result x s) x
    (γ[rawzic] (refine_zic x s)).
Proof. apply: zic_operand_result_exact. rewrite /ExactlyRepresents. reflexivity. Qed.

Lemma zic_operand_result_mono (x : nbzic) (s s' : ZIntervalCongruence.t) :
  γ[rawzic] s ⊆ γ[rawzic] s' ->
  BackwardTheory.unary_result_le x (zic_operand_result x s) (zic_operand_result x s').
Proof.
  move=> Hs.
  have Hm : γ[rawzic] (refine_zic x s) ⊆ γ[rawzic] (refine_zic x s').
  { rewrite /refine_zic !meet_gamma. by apply: propset_intersection_mono. }
  move: (zic_operand_result_self x s) (zic_operand_result_self x s').
  case: (zic_operand_result x s) => [|o] //. case: (zic_operand_result x s') => [|o']; cbn [BackwardTheory.unary_result_le].
  - move=> H He. have [w Hw] := exact_answer_witness _ _ _ H.
    exact: (proj1 He w (Hm w Hw)).
  - move=> [Hx _] [Hx' _]. rewrite /ExactlyRepresents in Hx Hx'. rewrite Hx Hx'. exact: Hm.
Qed.

Lemma zic_operand_result_le_none (x : nbzic) (s : ZIntervalCongruence.t) :
  BackwardTheory.unary_result_le x (zic_operand_result x s) (WithBottom.NotBot None).
Proof.
  move: (zic_operand_result_self x s).
  case: (zic_operand_result x s) => [|o] // [Hx _]. cbn [BackwardTheory.unary_result_le].
  rewrite /ExactlyRepresents in Hx. rewrite Hx /refine_zic meet_gamma nb_gamma_car. by move=> z [].
Qed.

Lemma zic_operand_result_none_le (x : nbzic) (s : ZIntervalCongruence.t) :
  γ[rawzic] (nb_car x) ⊆ γ[rawzic] s ->
  BackwardTheory.unary_result_le x (WithBottom.NotBot None) (zic_operand_result x s).
Proof.
  move=> Hs. move: (zic_operand_result_self x s).
  case: (zic_operand_result x s) => [|o]; cbn [BackwardTheory.unary_result_le].
  - move=> He. have [w Hw] := nb_nonempty x. apply: (proj1 He w).
    rewrite /refine_zic. apply: (proj2 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) w)).
    by split; last exact: Hs.
  - move=> [Hx _]. rewrite /ExactlyRepresents in Hx. rewrite Hx /refine_zic meet_gamma nb_gamma_car.
    by move=> z Hz; split; last exact: Hs.
Qed.

(** An exact answer is at least as precise as any sound one. *)
Lemma exact_le_overapproximation (r r' : zic_binary_result) (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
    r a2 a1 S2 S1 ->
  BackwardTheory.binary_spec_at (Overapproximates (A:=nbzic)) (Overapproximates (A:=nbzic))
    r' a2 a1 S2 S1 ->
  BackwardTheory.binary_result_le a2 a1 r r'.
Proof.
  case: r => [|[o2 o1]] //. case: r' => [|[o2' o1']];
    cbn [BackwardTheory.binary_result_le BackwardTheory.binary_spec_at].
  - move=> [H2 _] [E2 _]. have [w Hw] := exact_answer_witness _ _ _ H2.
    exact: (proj1 E2 w Hw).
  - move=> [[H2 _] [H1 _]] [[H2' _] [H1' _]].
    rewrite /ExactlyRepresents in H2 H1. rewrite H2 H1. by split.
Qed.

Lemma zic_operand_result_empty (x : nbzic) (s : ZIntervalCongruence.t) :
  (forall z, ~ z ∈ γ[rawzic] s) -> zic_operand_result x s = WithBottom.Bot.
Proof.
  move=> Hs. move: (zic_operand_result_self x s).
  case: (zic_operand_result x s) => [|o] // H.
  have [w Hw] := exact_answer_witness _ _ _ H. exfalso. apply: (Hs w).
  by move: Hw; rewrite /refine_zic => /(proj1 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) w)) [].
Qed.

(** * The lift is monotone in the result operand, for a most precise
    interval step.

    The narrower result operand has a narrower backward set, and a most
    precise answer is below every sound one. *)

(** No interval is most precise for the empty set. *)
Lemma nbitv_most_precise_empty (i : nb_interval) (S : ℘ Z) :
  S ⊆⊇ ∅ -> MostPrecise (A:=nbitv) i S -> False.
Proof.
  move=> /propset_equiv_iff E /most_precise_iff [_ U].
  have [z Hz] := proj1 (ZIntervalTheory.non_bottom_non_empty (`i)) (proj2_sig i).
  have Ho : Overapproximates (A:=nbitv) (exist _ (ZInterval.singleton (z + 1)) (Z.le_refl _)) S.
  { move=> y Hy. by have := proj1 (E y) Hy. }
  move: (U _ Ho z Hz). rewrite gamma_nbitv_gamma_itv /= /ZInterval.singleton. unfold_set. simpl. lia.
Qed.

Lemma lift_itv_operand_mono (x : nbzic) o o' :
  γ[nbitv] (BackwardTheory.refined_operand (A:=nbitv) (ZIntervalCongruenceAPI.to_nb_interval x) o')
    ⊆ γ[nbitv] (BackwardTheory.refined_operand (A:=nbitv) (ZIntervalCongruenceAPI.to_nb_interval x) o) ->
  BackwardTheory.unary_result_le x (lift_itv_operand x o') (lift_itv_operand x o).
Proof.
  case: o => [i|].
  - case: o' => [i'|] H /=.
    + apply: zic_operand_result_mono => z /rawzic_gammaE [Hz Hc].
      apply/rawzic_gammaE. split; [exact: H Hz | exact: Hc].
    + move: (zic_operand_result_self x (`i, ZCongruence.top_cong)).
      have Hin : γ[rawzic] (nb_car x) ⊆ γ[rawzic] (refine_zic x (`i, ZCongruence.top_cong)).
      { move=> z Hz. rewrite /refine_zic. apply: (proj2 (proj1 (propset_equiv_iff _ _) (meet_gamma _ _) z)).
        split=> //. apply/rawzic_gammaE. split; last exact: cong_gamma_top.
        apply: H. exact: gamma_fst_itv Hz. }
      case: (zic_operand_result x _) => [|o2] Hs.
      * have [z Hz] := nb_nonempty x. exact: (proj1 (propset_equiv_iff _ _) Hs z).1 (Hin z Hz).
      * have [Hx _] := Hs. move=> z Hz. apply: (proj1 (propset_equiv_iff _ _) Hx z).2.
        apply: Hin. rewrite -nb_gamma_car. exact: Hz.
  - move=> _. case: o' => [i'|]; first exact: zic_operand_result_le_none.
    by move=> z Hz.
Qed.

Section LiftMono.
  Variable f : nb_interval -> nb_interval -> nb_interval -> itv_binary_result.
  Variables FL FR : setop3 Z Z Z Z.
  Hypothesis HmonoL : Proper ((⊆) ==> (⊆) ==> (⊆) ==> (⊆)) FL.
  Hypothesis HmonoR : Proper ((⊆) ==> (⊆) ==> (⊆) ==> (⊆)) FR.
  Hypothesis Hf : backward_itv_most_precise FL FR f.

  Theorem impl_backward_zic_of_itv_result_mono (a2 a1 a0 a0' : nbzic) :
    γ[nbzic] a0' ⊆ γ[nbzic] a0 ->
    BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_of_itv f a2 a1 a0')
      (impl_backward_zic_of_itv f a2 a1 a0).
  Proof using Hf HmonoL HmonoR.
    move=> H0.
    have Hi0 := nbzic_itv_mono a0 a0' H0.
    have HL := HmonoL _ _ (fun z (H : z ∈ γ[nbitv] (ZIntervalCongruenceAPI.to_nb_interval a2)) => H)
                      _ _ (fun z (H : z ∈ γ[nbitv] (ZIntervalCongruenceAPI.to_nb_interval a1)) => H)
                      _ _ Hi0.
    have HR := HmonoR _ _ (fun z (H : z ∈ γ[nbitv] (ZIntervalCongruenceAPI.to_nb_interval a2)) => H)
                      _ _ (fun z (H : z ∈ γ[nbitv] (ZIntervalCongruenceAPI.to_nb_interval a1)) => H)
                      _ _ Hi0.
    move: (Hf (ZIntervalCongruenceAPI.to_nb_interval a2) (ZIntervalCongruenceAPI.to_nb_interval a1)
              (ZIntervalCongruenceAPI.to_nb_interval a0'))
          (Hf (ZIntervalCongruenceAPI.to_nb_interval a2) (ZIntervalCongruenceAPI.to_nb_interval a1)
              (ZIntervalCongruenceAPI.to_nb_interval a0)).
    rewrite /impl_backward_zic_of_itv.
    case: (f _ _ (ZIntervalCongruenceAPI.to_nb_interval a0')) => [|[o2' o1']] //.
    case: (f _ _ (ZIntervalCongruenceAPI.to_nb_interval a0)) => [|[o2 o1]].
    - move=> [[M2 _] _] [E _]. exfalso. exact: nbitv_most_precise_empty (BackwardTheory.subset_empty _ _ HL E) M2.
    - move=> [[M2 _] [M1 _]] [[O2 _] [O1 _]]. apply: BackwardTheory.pair_le.
      + apply: lift_itv_operand_mono.
        have [_ U] := proj1 (most_precise_iff _ _) M2. have [V _] := proj1 (most_precise_iff _ _) O2.
        exact: U _ (fun z Hz => V z (HL z Hz)).
      + apply: lift_itv_operand_mono.
        have [_ U] := proj1 (most_precise_iff _ _) M1. have [V _] := proj1 (most_precise_iff _ _) O1.
        exact: U _ (fun z Hz => V z (HR z Hz)).
  Qed.
End LiftMono.

(** * The round ([product_round]). *)

Section Round.
  Variable op : Z -> Z -> Z.
  Variable fwd : non_empty -> non_empty -> ZIntervalCongruence.t.
  Variable itv : nb_interval -> nb_interval -> nb_interval -> itv_binary_result.
  Variable cls : non_empty -> non_empty -> non_empty -> WithBottom.with_bottom (zcongruence * zcongruence).
  Notation L := (collecting_binary_backward_left op).
  Notation R := (collecting_binary_backward_right op).
  Hypothesis Hfwd : forall (a2 a1 : nbzic) x y,
    x ∈ γ[nbzic] a2 -> y ∈ γ[nbzic] a1 -> op x y ∈ γ[rawzic] (fwd a2 a1).
  Hypothesis Hitv : backward_itv_most_precise L R itv.
  Hypothesis Hcls : forall a2 a1 a0 : nbzic,
    let S2 := L (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
    let S1 := R (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0) in
    match cls a2 a1 a0 with
    | WithBottom.Bot => S2 ⊆⊇ ∅
    | WithBottom.NotBot (c2, c1) => S2 ⊆ γ[cong] c2 /\ S1 ⊆ γ[cong] c1
    end.

  Lemma product_itv_overapproximation :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (impl_backward_zic_of_itv itv).
  Proof using Hitv.
    apply: impl_backward_zic_of_itv_total_overapproximation.
    exact: BackwardTheory.binary_most_precise_overapproximation Hitv.
  Qed.

  Lemma product_cls_overapproximation :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (impl_backward_zic_of_cong cls).
  Proof using Hcls.
    exact: (impl_backward_zic_of_cong_overapproximation
              (collecting_binary_backward_empty_iff op)
              (collecting_binary_backward_left_sub op)
              (collecting_binary_backward_right_sub op) Hcls).
  Qed.

  Lemma product_round_overapproximation :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (product_round fwd itv cls).
  Proof using Hcls Hfwd Hitv.
    apply: BackwardTheory.narrow_result_overapproximation;
      first exact: (narrow_zic_spec op fwd Hfwd).
    exact: (BackwardTheory.seq_overapproximation _ _ (collecting_binary_backward_shrink op)
              _ _ product_itv_overapproximation product_cls_overapproximation).
  Qed.

  Theorem product_iterate_overapproximation (k : Fuel.t) :
    BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
      (Backward.iterate k (product_round fwd itv cls)).
  Proof using Hcls Hfwd Hitv.
    exact: (BackwardTheory.iterate_overapproximation _ _ (collecting_binary_backward_shrink op)
              _ _ product_round_overapproximation).
  Qed.

  (** The first round's interval step is the lift's, against a result operand
      the narrowing can only shrink ([impl_backward_zic_of_itv_result_mono]). *)
  Theorem product_iterate_le_lift (k : Fuel.t) (a2 a1 a0 : nbzic) :
    BackwardTheory.binary_result_le a2 a1 (Backward.iterate k (product_round fwd itv cls) a2 a1 a0)
      (impl_backward_zic_of_itv itv a2 a1 a0).
  Proof using Hcls Hfwd Hitv.
    apply: BackwardTheory.binary_result_le_trans.
    - exact: (BackwardTheory.iterate_le _ _ (collecting_binary_backward_shrink op)
                _ _ _ _ _ product_round_overapproximation).
    - rewrite /product_round /Backward.narrow_result.
      case E: (narrow_zic fwd a2 a1 a0) => [a0'|] //.
      have H1 := BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
                   (impl_backward_zic_of_itv itv) _ a2 a1 a0' product_cls_overapproximation.
      have H2 := impl_backward_zic_of_itv_result_mono _ L R
                   (collecting_binary_backward_left_mono op)
                   (collecting_binary_backward_right_mono op)
                   Hitv a2 a1 a0 a0' (narrow_zic_sub _ _ _ _ _ E).
      exact: BackwardTheory.binary_result_le_trans H1 H2.
  Qed.
End Round.
Arguments product_itv_overapproximation {op itv}.
Arguments product_cls_overapproximation {op cls}.
Arguments product_round_overapproximation {op fwd itv cls}.
Arguments product_iterate_overapproximation {op fwd itv cls}.
Arguments product_iterate_le_lift {op fwd itv cls}.
