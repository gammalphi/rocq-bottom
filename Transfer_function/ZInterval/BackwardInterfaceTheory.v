(* BackwardInterfaceTheory.v - The ZInterval instance of the low-level
   refinement interface shared by every backward transfer function of the
   ZInterval abstraction.

   The main contents are the helper for stating theorems about backward transfer
   functions [backward_itv-*], and helpers to prove this theorem
   [impl_backward_itv*].

   The generic backward specification lives in [BackwardTheory.v], and works for
   any abstract domain. The proof of this spec is split into two steps:

   - [pair_spec] is the generic one, combining two 1-argument proofs into a
     2-argument proof.

   - [operand_result_spec] is domain-specific, relying on a γ-emptiness test and
     a comparison of the operand with its refinement.

   [operand_result_spec] below is [ZInterval]'s implementation of that step,
   proved once for all three precisions and for every operation. *)

Require Import Abstraction AbstractLattice AbstractionCombination.
(* Qualified: [BackwardTheory.unary_spec] / [binary_spec] would otherwise
   shadow [Abstraction.v]'s. *)
Require BackwardTheory.
Require Import ssreflect ssrbool ssrfun.
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import ZIntervalAPI.
(* [nbqv], the result operand of the two comparisons. *)
Require Import QuadrivalentTheory.
Require Import Transfer_function.ZInterval.BackwardInterface.
Open Scope Z_scope.
(* [Section Impl] below abstracts over the result operand's abstraction. *)
Generalizable All Variables.

(** The three conclusions, at the three precisions. [nbitv] is
    [NonEmpty.ad itv non_bottom], i.e. a [Subset] carrier over [itv], which
    is what [BackwardTheory]'s specification is stated on. *)
Notation backward_itv_overapproximation :=
  (BackwardTheory.binary_overapproximation (A2:=nbitv) (A1:=nbitv) (A0:=nbitv)).
Notation backward_itv_most_precise :=
  (BackwardTheory.binary_most_precise (A2:=nbitv) (A1:=nbitv) (A0:=nbitv)).
Notation backward_itv_exact :=
  (BackwardTheory.binary_exact (A2:=nbitv) (A1:=nbitv) (A0:=nbitv)).

(** The same for a *comparison*, whose result operand is a quadrivalent:
    [Z.eqb] and [Z.leb]. *)
Notation backward_itv_qv_overapproximation :=
  (BackwardTheory.binary_overapproximation (A2:=nbitv) (A1:=nbitv) (A0:=nbqv)).
Notation backward_itv_qv_most_precise :=
  (BackwardTheory.binary_most_precise (A2:=nbitv) (A1:=nbitv) (A0:=nbqv)).
Notation backward_itv_qv_exact :=
  (BackwardTheory.binary_exact (A2:=nbitv) (A1:=nbitv) (A0:=nbqv)).


(** [ZIntervalAPI.to_non_empty] in the form the packaging asks for: on
    success it changes nothing, on failure the interval is γ-empty. Both
    halves are already proved there; this only packs them into one [if]. *)
Local Lemma to_non_empty_spec (r : interval) :
  if ZIntervalAPI.to_non_empty r is Some b then `b = r else γ[itv] r ⊆⊇ ∅.
Proof.
  move: (ZIntervalAPI.to_non_emptyP r) (@ZIntervalAPI.to_non_empty_none r).
  case: (ZIntervalAPI.to_non_empty r) => [b|] //= _ H. exact: (H erefl).
Qed.

(** Reading a result back as bare intervals. An [Example] cannot compare an
    [nb_interval] with [reflexivity]: the [non_bottom] proof
    [ZIntervalAPI.to_non_empty] builds is not convertible to the one written
    at the call site. [view] drops the proof components — [None] for a
    detected contradiction, [Some (o2, o1)] otherwise. *)
Definition view (r : itv_binary_result) : option (option interval * option interval) :=
  match r with
  | WithBottom.Bot => None
  | WithBottom.NotBot (o2, o1) =>
      Some (option_map (@proj1_sig _ _) o2, option_map (@proj1_sig _ _) o1)
  end.


(** [operand_result] with the emptiness test first: against a non-empty
    operand, an inclusion [`i ⊑ r] makes [r] non-empty. *)
Lemma operand_resultE (i : nb_interval) (r : interval) :
  operand_result i r =
  match ZIntervalAPI.to_non_empty r with
  | Some b => WithBottom.NotBot (if ZInterval.is_included (`i) r then None else Some b)
  | None => WithBottom.Bot
  end.
Proof.
  rewrite /operand_result /Backward.operand_result.
  case Hinc: (ZInterval.is_included _ _); last by case: (ZIntervalAPI.to_non_empty r).
  move: (to_non_empty_spec r). case: (ZIntervalAPI.to_non_empty r) => [//|] /propset_equiv_iff H0.
  have [z Hz] := proj1 (ZIntervalTheory.non_bottom_non_empty (`i)) (proj2_sig i).
  exfalso. apply: (proj1 (H0 z)).
  exact: (sound_order _ _ (elimT (is_includedP _ _) Hinc) z Hz).
Qed.

(** Connects the fused runtime operation [refine_operand] to [ZInterval.meet].

    At runtime, [refine_operand] avoids calling [ZInterval.meet] directly by using 
    inclusion tests ([meet_lb_E] / [meet_ub_E]) to select bounds. This lemma proves 
    it computes the exact same result as [operand_result] applied to [ZInterval.meet], 
    allowing downstream specifications to be stated uniformly. *)
Local Lemma refine_operandE (i : nb_interval) (solve : interval) :
  refine_operand i solve = operand_result i (ZInterval.meet (`i) solve).
Proof.
  case: i => [[il ih] Hi]; case: solve => [sl sh].
  rewrite /refine_operand /operand_result /Backward.operand_result /= meet_lb_E meet_ub_E.
  have Hgr : ZInterval.glbtop_is_includedb il il = true
    by case: il {Hi} => //= x; exact: Z.leb_refl.
  have Hlr : ZInterval.lubtop_is_includedb ih ih = true
    by case: ih {Hi} => //= x; exact: Z.leb_refl.
  case Hkl: (ZInterval.glbtop_is_includedb il sl);
    case Hkh: (ZInterval.lubtop_is_includedb ih sh) => //=;
    rewrite /ZInterval.is_included ?Hgr ?Hlr ?Hkl ?Hkh //=.
Qed.

(** Bridges the solve-set interface and the refinement interface.

    Proves that [impl_backward_itv_solve] is extensionally equal to 
    [impl_backward_itv] when the solve sets are wrapped in [refine_by]. 
    This equality means the three precision lemmas at the bottom of the file 
    ([impl_backward_itv_overapproximation], etc.) can be applied to solve-set 
    implementations without duplicating proofs. *)
Lemma impl_backward_itv_solve_eq {I0 : Type}
  (sl sr : nb_interval -> nb_interval -> I0 -> interval)
  (i2 i1 : nb_interval) (i0 : I0) :
  impl_backward_itv_solve sl sr i2 i1 i0
  = impl_backward_itv (fun a b c => refine_by a (sl a b c))
                      (fun a b c => refine_by b (sr a b c)) i2 i1 i0.
Proof.
  by rewrite /impl_backward_itv_solve /impl_backward_itv /hoist_itv /refine_by
             !refine_operandE.
Qed.

(** The same for the fused form, where one call returns both solve sets: the
   pair is destructured and each half goes through [refine_operandE] exactly as
   above. Only the arity differs — the packaging, and everything proved of it
   below, is [impl_backward_itv]'s. *)
Lemma impl_backward_itv_pair_eq {I0 : Type}
  (solve : nb_interval -> nb_interval -> I0 -> interval * interval)
  (i2 i1 : nb_interval) (i0 : I0) :
  impl_backward_itv_pair solve i2 i1 i0
  = impl_backward_itv (fun a b c => refine_by a (fst (solve a b c)))
                      (fun a b c => refine_by b (snd (solve a b c))) i2 i1 i0.
Proof.
  rewrite /impl_backward_itv_pair /impl_backward_itv /hoist_itv /refine_by.
  by case: (solve i2 i1 i0) => [s2 s1] /=; rewrite !refine_operandE.
Qed.

(** The meet against an operand that already contains the answer is a
   γ-identity. *)
Lemma refine_by_gamma_eq (i : nb_interval) (r : interval) :
  γ[itv] r ⊆ γ[itv] (`i) -> γ[itv] r ⊆⊇ γ[itv] (refine_by i r).
Proof.
  move=> Hsub. rewrite /refine_by. apply/propset_equiv_iff => c.
  rewrite itv_meetE. split; last by move=> [_ Hc].
  move=> Hc. by split; [exact: Hsub | exact Hc].
Qed.

(** * One operand's answer is correct.

    [BackwardTheory.operand_result_spec], with the meet the refinement itself.
    The relation is stated on two carriers: [relR] is the precision claim on
    the raw interval [r] the function computed, and [relA] its pullback to the
    non-empty carrier. "Nothing learned" is [`i ⊑ r], which together with the
    caller's [r ⊑ `i] says the refinement and the operand are ⊑⊒-equivalent —
    not that they are equal — so the claim is carried from [r] to [`i] along a
    γ-equivalence ([Hequiv]). *)
Local Lemma operand_result_spec
  (relR : interval -> ℘ Z -> Prop) (relA : nbitv -> ℘ Z -> Prop)
  (Hup : forall (b : nb_interval) T, relR (`b) T -> relA b T)
  (Hov : forall (x : interval) T, relR x T -> Overapproximates (A:=itv) x T)
  (Hequiv : forall (x y : interval) T, γ[itv] x ⊆⊇ γ[itv] y -> relR x T -> relR y T)
  (i : nb_interval) (r : interval) (S : ℘ Z) :
  r ⊑[itv] (`i) -> relR r S ->
  BackwardTheory.result_spec relA (operand_result i r) i S.
Proof.
  move=> Hle Hrel. apply: BackwardTheory.operand_result_spec.
  - (* complete: the meet is [r]. *)
    move=> b. move: (to_non_empty_spec r).
    case: (ZIntervalAPI.to_non_empty r) => [b'|] // Hb' [<-] Hib.
    apply/is_includedP. rewrite -Hb'. exact: Hib.
  - (* [`i ⊑ r] and [r ⊑ `i]: nothing was learned. *)
    move=> /is_includedP Hir.
    have Hg : γ[itv] r ⊆⊇ γ[itv] (`i) := ad_equiv_proper itv r (`i) (conj Hle Hir).
    apply: Hup. exact: (Hequiv _ _ _ Hg Hrel).
  - move=> b. move: (to_non_empty_spec r).
    case: (ZIntervalAPI.to_non_empty r) => [b'|] // Hb' [<-].
    split; first by apply: Hup; rewrite Hb'.
    apply: Induced.Transport.le. by rewrite Hb'.
  - move: (to_non_empty_spec r).
    case: (ZIntervalAPI.to_non_empty r) => [//|] Hbe _.
    exact: (empty_overapproximation_is_empty _ _ (Hov _ _ Hrel) Hbe).
Qed.

(** The result operand's abstraction is a parameter here for the same reason
    it is one in [impl_backward_itv]: a comparison's result is a
    [quadrivalent], not an interval, so [Z.eqb] and [Z.leb] instantiate [A0]
    at [nbqv] ([EqbBackwardTheory.v], [LeBackwardTheory.v]).  Nothing in the
    proofs looks at it -- [operand_result_spec] only ever speaks about
    operands 2 and 1, and [pair_spec] is generic in all three.

    [A0] is **explicit**, and every call site names it -- [nbitv] for the
    arithmetic operations, [nbqv] for the two comparisons -- exactly as the
    forward specifications already spell out their three abstractions
    ([binary_exact nbitv nbitv qv], [LeTheory.v]).  Inference is not an option
    here: [bleft]'s type reads [nb_interval -> nb_interval -> A0 -> interval]
    through the carrier coercion, so unifying it against a concrete backward
    function asks to solve [carrier ?A0 =?= nb_interval], which no elaborator
    will. *)
Section Impl.
  Context `(A0 : abstraction C0).
  Variables (bleft bright : nb_interval -> nb_interval -> A0 -> interval).
  Variables (FL FR : setop3 Z Z C0 Z).

  Hypothesis Hempty : forall S2 S1 S0, FL S2 S1 S0 ⊆⊇ ∅ <-> FR S2 S1 S0 ⊆⊇ ∅.
  Hypothesis HleL : forall i2 i1 i0, bleft  i2 i1 i0 ⊑[itv] (`i2).
  Hypothesis HleR : forall i2 i1 i0, bright i2 i1 i0 ⊑[itv] (`i1).

  (** Generic: parameterised by the precision relation, so one proof covers
      soundness, optimality and exactness. Each operand's claim is carried by
      [operand_result_spec]; [pair_spec] only hoists [Bot] out of the pair,
      using [Hempty]. [rewrite /impl_backward_itv /hoist_itv] first: [pair_spec]
      recovers the two per-operand functions from the [Backward.pair] in the
      goal by higher-order unification, which needs the [pair] to be visible. *)
  Local Lemma impl_backward_itv_spec
    (relR : interval -> ℘ Z -> Prop) (relA : nbitv -> ℘ Z -> Prop)
    (Hup : forall (b : nb_interval) T, relR (`b) T -> relA b T)
    (Hov : forall (x : interval) T, relR x T -> Overapproximates (A:=itv) x T)
    (Hequiv : forall (x y : interval) T, γ[itv] x ⊆⊇ γ[itv] y -> relR x T -> relR y T) :
    ternary_spec nbitv nbitv A0 itv bleft FL relR ->
    ternary_spec nbitv nbitv A0 itv bright FR relR ->
    BackwardTheory.binary_spec relA relA FL FR (impl_backward_itv bleft bright).
  Proof using A0 C0 Hempty HleL HleR.
    move=> HL HR. rewrite /impl_backward_itv /hoist_itv.
    apply: (BackwardTheory.pair_spec FL FR Hempty).
    - move=> i2 i1 i0. exact: (operand_result_spec relR relA Hup Hov Hequiv
       i2 (bleft i2 i1 i0) _ (HleL _ _ _) (HL i2 i1 i0)).
    - move=> i2 i1 i0. exact: (operand_result_spec relR relA Hup Hov Hequiv
       i1 (bright i2 i1 i0) _ (HleR _ _ _) (HR i2 i1 i0)).
  Qed.

  (** The three precisions, as three instances of [impl_backward_itv_spec].
      Each only pins [operand_result_spec]'s three hypotheses to the lemma that
      provides it — [Induced.Transport.*] to move the claim onto the non-empty
      carrier, the [Overapproximates] component for the [Bot] branch, and the
      γ-equivalence transport for "nothing was learned" — so there is no proof
      here, only a choice of arguments. *)
  Lemma impl_backward_itv_overapproximation :
    ternary_overapproximation nbitv nbitv A0 itv bleft FL ->
    ternary_overapproximation nbitv nbitv A0 itv bright FR ->
    BackwardTheory.binary_overapproximation (A2:=nbitv) (A1:=nbitv) (A0:=A0)
      FL FR (impl_backward_itv bleft bright).
  Proof using A0 C0 Hempty HleL HleR.
    move=> HL HR.
    apply: (impl_backward_itv_spec (Overapproximates (A:=itv))
              (Overapproximates (A:=nbitv))
              (Induced.Transport.over (R:=itv) (@proj1_sig _ non_bottom))
              (fun _ _ Hx => Hx) (overapproximates_gamma_equiv (A:=itv)) HL HR).
  Qed.

  Lemma impl_backward_itv_most_precise :
    ternary_best nbitv nbitv A0 itv bleft FL ->
    ternary_best nbitv nbitv A0 itv bright FR ->
    BackwardTheory.binary_most_precise (A2:=nbitv) (A1:=nbitv) (A0:=A0)
      FL FR (impl_backward_itv bleft bright).
  Proof using A0 C0 Hempty HleL HleR.
    move=> HL HR.
    apply: (impl_backward_itv_spec (MostPrecise (A:=itv)) (MostPrecise (A:=nbitv))
              (Induced.Transport.most_precise (R:=itv) (@proj1_sig _ non_bottom))
              (fun x T Hx => most_precise_overapproximates) (most_precise_gamma_equiv (A:=itv)) HL HR).
  Qed.

  Lemma impl_backward_itv_exact :
    ternary_exact nbitv nbitv A0 itv bleft FL ->
    ternary_exact nbitv nbitv A0 itv bright FR ->
    BackwardTheory.binary_exact (A2:=nbitv) (A1:=nbitv) (A0:=A0)
      FL FR (impl_backward_itv bleft bright).
  Proof using A0 C0 Hempty HleL HleR.
    move=> HL HR.
    apply: (impl_backward_itv_spec (ExactlyRepresents (A:=itv)) (ExactlyRepresents (A:=nbitv))
              (Induced.Transport.exact (R:=itv) (@proj1_sig _ non_bottom))
              (fun x T Hx => Exactly_represents_overapproximates (A:=itv) x T)
              (exactly_represents_gamma_equiv (A:=itv)) HL HR).
  Qed.
End Impl.
