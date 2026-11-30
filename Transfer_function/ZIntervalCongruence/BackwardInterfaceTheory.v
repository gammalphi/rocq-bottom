(* BackwardInterfaceTheory.v - What the refinement interface of
   [BackwardInterface.v] promises, for the interval × congruence product: the
   γ of a refinement, the precision each packaged answer carries, and the
   per-operand lemmas the comparisons are assembled from. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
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
  Transfer_function.ZIntervalCongruence.BackwardInterface.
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

(** Mirrors [operand_result_spec] on intervals. [relR] is the claim on the
    meet, [relA] its pullback to [nbzic]; "nothing learned" is decided by the
    order, so the claim moves along a γ-equivalence ([Hequiv]). *)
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
  have Hsub : γ[rawzic] (refine_zic x s) ⊆ γ[rawzic] (nb_car x).
  { rewrite /refine_zic meet_gamma. by move=> z [Hz _]. }
  rewrite /zic_operand_result.
  case Hpre: (ZIntervalCongruence.is_included (nb_car x) s).
  { (* [x ⊑ s]: the meet is [x] again. *)
    split=> //. apply: Hup. apply: (Hequiv (refine_zic x s)) Hrel.
    split; first exact: Hsub.
    have Hxs : γ[rawzic] (nb_car x) ⊆ γ[rawzic] s
      by apply: sound_order; apply/zic_is_includedP.
    rewrite /refine_zic meet_gamma. move=> z Hz. split=> //. exact: Hxs. }
  move: (ZIntervalCongruenceAPI.to_non_emptyP (refine_zic_pe x s)).
  case: (ZIntervalCongruenceAPI.to_non_empty _) => [b|] Hb.
  - have Eb : nb_car b = refine_zic x s := Hb.
    case Hinc: (ZIntervalCongruence.is_included (nb_car x) (`b)).
    + (* [x ⊑ b] and [b ⊑ x]: nothing was learned. *)
      split=> //. apply: Hup. apply: (Hequiv (refine_zic x s)) Hrel.
      split; first exact: Hsub.
      rewrite -Eb. apply: sound_order. exact/zic_is_includedP.
    + (* [x ⋢ b]: a strict refinement, and the failed test is its second half. *)
      split; first by apply: Hup; rewrite Eb.
      split.
      * apply/(exact_order (A:=nbzic)) => z Hz. apply: Hsub. by rewrite -Eb.
      * move=> Hle. by move: Hinc => /zic_is_includedP; apply.
  - move/zic_gamma_emptyP: Hb. rewrite zic_gamma_car => H0.
    exact: (empty_overapproximation_is_empty _ _ (Hov _ _ Hrel) H0).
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
  x ∈ γ[cong] (cong_add (snd w) (ZCongruence.mk_cong 0 n Hn)).
Proof.
  move=> Hw Hd. apply: cong_add_sound. exists c0, (x - c0).
  split; first exact: gamma_snd_cong _ _ Hw.
  split; last ring. by apply/cong_gammaE; rewrite Z.sub_0_r.
Qed.

Lemma residue_class_point (w : rawzic) (n : Z) (Hn : 0 <= n) (p x : Z) :
  (forall z, z ∈ γ[cong] (snd w) -> z = p) ->
  x ∈ γ[cong] (cong_add (snd w) (ZCongruence.mk_cong 0 n Hn)) -> (n | x - p).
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
