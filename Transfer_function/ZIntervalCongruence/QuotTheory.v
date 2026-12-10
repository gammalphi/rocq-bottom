(* QuotTheory.v - [Z.quot] (truncating division) transfer function for the
   ZIntervalCongruence single-value abstraction.

   STATUS:
   - interval component *best* on every input with a nonzero divisor
     ([quot_itv_envelope_alpha_complete]), with the dividend's operand set left
     universally quantified;
   - product sound on all inputs ([quot_final_sound]);
   - product *best* — both components — wherever the divisor walk
     completes ([quot_final_best_walked]): in particular when every nonzero
     divisor divides the dividend's modulus ([quot_final_best]), and on a
     constant divisor ([quot_final_best_const]).

   The walk joins, over the divisor's members, the exact quotient of each
   sign part of the dividend ([magnitude_quot_is_alpha]). What remains open
   is a bound on the walk outside the dividing case: it stops at the first
   ⊤, but no polylogarithmic bound on the members it visits before that is
   known, so past its fuel the answer falls back on [cong_quot]. The fuel
   is [4·numbits m + 1] plus a budget of 64.

   Style note: wherever the object of a proof is a γ-inclusion, this file
   (and its [ZInterval.QuotTheory] dependency) reasons calculationally —
   split the collecting set at the set level, abstract each piece with a
   published [_alpha_complete] lemma, recombine with [is_alpha_join_split].
   The abstract-value *equalities* that connect the transfer chain to its
   executable form ([interval_quot_across_*_join_eq], the [*_opt_eq]
   collapses, [interval_quot_unopt_eq]) are arithmetic by necessity: an
   equality of intervals, not a containment of sets, has no set-level
   form, so those proofs read as [quot_signs; lia] rather than as
   set rewrites.

   The definitions ([interval_quot_tot], [divisor_strictly_negative_half],
   [divisor_strictly_positive_half], [quot_itv_envelope], [quot_raw], [quot_final])
   are in [ZIntervalCongruenceOps.v].

   The design in one line: divide by each *sign half* of the divisor
   separately and join. Each half is computed by [reduce], hence is the
   best abstraction of that half of the divisor's concretization — so its
   bounds are the extremal divisors of that sign, the one nearest zero
   included. That is exactly the datum the interval quadrant transfers
   are α-complete relative to, and exactly what a plain interval cannot
   supply: it can only ever claim ∓1 ([quot_across_no_alpha_complete]),
   whereas the congruence names the divisors that are really there. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice
  AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  ZTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.QuotTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.QuotTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  DivisorProgressionTheory.

Import ZIntervalCongruenceOps.Private.

Open Scope Z_scope.

(** * Inverting [classify_divisor] on a sign-definite interval.

    [classify_divisor] sanitizes: it drops a [0] bound before handing the
    interval to a quadrant transfer. On an interval that is already
    strictly of one sign there is nothing to drop, so it returns its
    argument unchanged, in the branch that sign names.

    These two lemmas are what lets a caller feed the sign-definite
    quadrant lemmas — which are α-complete for *arbitrary* operand sets —
    through the extracted [interval_quot], whose dispatch is otherwise
    opaque. They belong with [classify_divisor] in [ZIntervalTheory.v];
    they are here only to keep this work out of a file under edit. *)

Lemma classify_divisor_high_neg (i : nb_interval) :
  is_high_strictly_negative (snd (`i)) ->
  exists nn : strictly_negative_interval, `nn = `i /\ classify_divisor i = DivNeg nn.
Proof.
  case: i => [[l h] Hnb] /=.
  case: h Hnb => [|h'] Hnb; first by move=> [].
  move=> Hh; case: l Hnb => [|l'] Hnb.
  - rewrite /classify_divisor /=.
    case: (Z_lt_dec h' 0) => [Hlt|Hlt]; last by simpl in Hh; lia.
    by exists (exist _ (WithTop.Top, WithTop.NotTop h') (conj Hnb Hlt)).
  - rewrite /classify_divisor /=.
    case: (Z_lt_dec 0 l') => [Hlt|Hlt]; first by simpl in Hnb, Hh; lia.
    case: (Z_lt_dec h' 0) => [Hlt2|Hlt2]; last by simpl in Hh; lia.
    by exists (exist _ (WithTop.NotTop l', WithTop.NotTop h') (conj Hnb Hlt2)).
Qed.

Lemma classify_divisor_low_pos (i : nb_interval) :
  is_low_strictly_positive (fst (`i)) ->
  exists pp : strictly_positive_interval, `pp = `i /\ classify_divisor i = DivPos pp.
Proof.
  case: i => [[l h] Hnb] /=.
  case: l Hnb => [|l'] Hnb; first by move=> [].
  move=> Hl; rewrite /classify_divisor /=.
  case: (Z_lt_dec 0 l') => [Hlt|Hlt]; last by simpl in Hl; lia.
  by exists (exist _ (WithTop.NotTop l', h) (conj Hnb Hlt)).
Qed.

(** * From a set-level sign fact to an interval-level one.

    The best interval abstraction of a non-empty set of strictly negative
    integers has a strictly negative high bound, and dually. This is what
    turns "this half of the divisor is negative" — which is how the split
    is stated on sets — into the [is_high_strictly_negative] that [classify_divisor]
    dispatches on. *)

Lemma alpha_neg_high_neg (i : interval) (S : ℘ Z) (c : Z) :
  IsAlpha (A:=itv) i S -> c ∈ S -> (forall z, z ∈ S -> z < 0) ->
  is_high_strictly_negative (snd i).
Proof.
  move=> Ha Hc Hneg.
  have Hnb : non_bottom i := non_bottom_of_is_alpha i S c Ha Hc.
  have Hle : i ⊑[itv] (WithTop.Top, WithTop.NotTop (-1)).
  { apply: (proj1 (Ha _)) => z Hz; unfold_set; simpl;
      have := Hneg z Hz; repeat split; lia. }
  have Hsubg : i ⊑γ[itv] (WithTop.Top, WithTop.NotTop (-1)) by apply: sound_order; exact: Hle.
  have Hsub : γ[itv] i ⊆ γ[itv] (WithTop.Top, WithTop.NotTop (-1)) := Hsubg.
  clear Ha Hle Hsubg.
  case: i Hnb Hsub => [l h] Hnb Hsub /=.
  case: h Hnb Hsub => [|h'] Hnb Hsub; last first.
  - (* a finite high bound belongs to γ, hence is at most -1 *)
    have Hmem : h' ∈ γ[itv] (l, WithTop.NotTop h')
      by case: l Hnb {Hsub} => [|l'] Hnb;
         unfold_set; simpl in *; repeat split=> //; lia.
    have := Hsub h' Hmem; unfold_set; simpl in *; lia.
  - (* unbounded above: γ meets the non-negatives *)
    exfalso; case: l Hnb Hsub => [|l'] Hnb Hsub.
    + have Hmem : 0 ∈ γ[itv] (WithTop.Top, WithTop.Top)
        by unfold_set; simpl in *; repeat split=> //.
      have := Hsub 0 Hmem; unfold_set; simpl in *; lia.
    + have Hmem : Z.max l' 0 ∈ γ[itv] (WithTop.NotTop l', WithTop.Top)
        by unfold_set; simpl in *; repeat split=> //; lia.
      have := Hsub _ Hmem; unfold_set; simpl in *; lia.
Qed.

Lemma alpha_pos_low_pos (i : interval) (S : ℘ Z) (c : Z) :
  IsAlpha (A:=itv) i S -> c ∈ S -> (forall z, z ∈ S -> 0 < z) ->
  is_low_strictly_positive (fst i).
Proof.
  move=> Ha Hc Hpos.
  have Hnb : non_bottom i := non_bottom_of_is_alpha i S c Ha Hc.
  have Hle : i ⊑[itv] (WithTop.NotTop 1, WithTop.Top).
  { apply: (proj1 (Ha _)) => z Hz; unfold_set; simpl;
      have := Hpos z Hz; repeat split; lia. }
  have Hsubg : i ⊑γ[itv] (WithTop.NotTop 1, WithTop.Top) by apply: sound_order; exact: Hle.
  have Hsub : γ[itv] i ⊆ γ[itv] (WithTop.NotTop 1, WithTop.Top) := Hsubg.
  clear Ha Hle Hsubg.
  case: i Hnb Hsub => [l h] Hnb Hsub /=.
  case: l Hnb Hsub => [|l'] Hnb Hsub; last first.
  - (* a finite low bound belongs to γ, hence is at least 1 *)
    have Hmem : l' ∈ γ[itv] (WithTop.NotTop l', h)
      by case: h Hnb {Hsub} => [|h'] Hnb;
         unfold_set; simpl in *; repeat split=> //; lia.
    have := Hsub l' Hmem; unfold_set; simpl in *; lia.
  - (* unbounded below: γ meets the non-positives *)
    exfalso; case: h Hnb Hsub => [|h'] Hnb Hsub.
    + have Hmem : 0 ∈ γ[itv] (WithTop.Top, WithTop.Top)
        by unfold_set; simpl in *; repeat split=> //.
      have := Hsub 0 Hmem; unfold_set; simpl in *; lia.
    + have Hmem : Z.min h' 0 ∈ γ[itv] (WithTop.Top, WithTop.NotTop h')
        by unfold_set; simpl in *; repeat split=> //; lia.
      have := Hsub _ Hmem; unfold_set; simpl in *; lia.
Qed.

(** * [interval_quot] on a sign-definite divisor, for arbitrary sets.

    The extracted [interval_quot] dispatches through [classify_divisor],
    so its published α-completeness is stated per quadrant on the
    *unoptimized* chain. These two lemmas re-package the six relevant
    quadrant lemmas (three dividend classes × two divisor signs) as one
    statement about [interval_quot] itself, under the only hypothesis the
    product layer can offer: the divisor *set* is of one sign.

    Nothing here pins the operand sets to a concretization — that is the
    whole point. [S1] is a set of divisors sharpened by a congruence, and
    is in general strictly smaller than [γ] of the interval that
    abstracts it. *)

Lemma interval_quot_neg_div_alpha_complete
    (i2 : interval) (i1 : nb_interval) (S2 S1 : ℘ Z) :
  non_bottom i2 ->
  (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
  (forall z, z ∈ S1 -> z < 0) ->
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) (`i1) S1 ->
  IsAlpha (A:=itv) (ZIntervalOps.interval_quot i2 i1) (collecting_quot S2 S1).
Proof.
  move=> Hnb2 Hex2 Hex1 Hneg Ha2 Ha1.
  have [c1 Hc1] := Hex1.
  have [nn [Hnn Hcd]] := classify_divisor_high_neg i1
                           (alpha_neg_high_neg _ _ c1 Ha1 Hc1 Hneg).
  have Ha1' : IsAlpha (A:=itv) (`nn) S1 by rewrite Hnn.
  rewrite /ZIntervalOps.interval_quot (interval_quot_unopt_eq i2 i1 Hnb2)
          /interval_quot_unopt /itv_divisor_snap Hcd.
  case: i2 Hnb2 Ha2 => [l2 h2] Hnb2 Ha2.
  case Hc2 : (classify (l2, h2)).
  - have [l2' [Hl2eq Hl2']] := classify_Pos_inv _ _ Hc2.
    move: Ha2; rewrite Hl2eq => Ha2.
    exact: interval_quot_pos_neg_alpha_complete l2' h2 nn S2 S1
             Hl2' Hex2 Hex1 Ha2 Ha1'.
  - have [h2' [Hh2eq Hh2']] := classify_Neg_inv _ _ Hc2.
    move: Ha2; rewrite Hh2eq => Ha2.
    exact: interval_quot_neg_neg_alpha_complete l2 h2' nn S2 S1
             Hh2' Hex2 Hex1 Ha2 Ha1'.
  - have [Hl2 Hh2] := classify_Across_inv _ _ Hnb2 Hc2.
    exact: interval_quot_across_neg_alpha_complete l2 h2 nn S2 S1
             Hl2 Hh2 Hex2 Hex1 Ha2 Ha1'.
Qed.

Lemma interval_quot_pos_div_alpha_complete
    (i2 : interval) (i1 : nb_interval) (S2 S1 : ℘ Z) :
  non_bottom i2 ->
  (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
  (forall z, z ∈ S1 -> 0 < z) ->
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) (`i1) S1 ->
  IsAlpha (A:=itv) (ZIntervalOps.interval_quot i2 i1) (collecting_quot S2 S1).
Proof.
  move=> Hnb2 Hex2 Hex1 Hpos Ha2 Ha1.
  have [c1 Hc1] := Hex1.
  have [pp [Hpp Hcd]] := classify_divisor_low_pos i1
                           (alpha_pos_low_pos _ _ c1 Ha1 Hc1 Hpos).
  have Ha1' : IsAlpha (A:=itv) (`pp) S1 by rewrite Hpp.
  rewrite /ZIntervalOps.interval_quot (interval_quot_unopt_eq i2 i1 Hnb2)
          /interval_quot_unopt /itv_divisor_snap Hcd.
  case: i2 Hnb2 Ha2 => [l2 h2] Hnb2 Ha2.
  case Hc2 : (classify (l2, h2)).
  - have [l2' [Hl2eq Hl2']] := classify_Pos_inv _ _ Hc2.
    move: Ha2; rewrite Hl2eq => Ha2.
    exact: interval_quot_pos_alpha_complete l2' h2 pp S2 S1
             Hl2' Hex2 Hex1 Ha2 Ha1'.
  - have [h2' [Hh2eq Hh2']] := classify_Neg_inv _ _ Hc2.
    move: Ha2; rewrite Hh2eq => Ha2.
    exact: interval_quot_neg_pos_alpha_complete l2 h2' pp S2 S1
             Hh2' Hex2 Hex1 Ha2 Ha1'.
  - have [Hl2 Hh2] := classify_Across_inv _ _ Hnb2 Hc2.
    exact: interval_quot_across_pos_alpha_complete l2 h2 pp S2 S1
             Hl2 Hh2 Hex2 Hex1 Ha2 Ha1'.
Qed.

(** Total form: [interval_quot_tot] is [interval_quot] guarded by the
    boolean non-bottom test, so the two lemmas above apply verbatim (the
    operand sets are non-empty, hence the interval abstracting them is
    non-bottom and the guard passes). *)

Lemma interval_quot_tot_neg_div_alpha_complete (i2 ih : interval) (S2 S1 : ℘ Z) :
  (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
  (forall z, z ∈ S1 -> z < 0) ->
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) ih S1 ->
  IsAlpha (A:=itv) (interval_quot_tot i2 ih) (collecting_quot S2 S1).
Proof.
  move=> Hex2 Hex1 Hneg Ha2 Ha1.
  have [c2 Hc2] := Hex2; have [c1 Hc1] := Hex1.
  have Hnb2 : non_bottom i2 := non_bottom_of_is_alpha i2 S2 c2 Ha2 Hc2.
  have Hnb1 : non_bottom ih := non_bottom_of_is_alpha ih S1 c1 Ha1 Hc1.
  rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|H]; last first.
  - by move: (introT (non_bottombP ih) Hnb1); rewrite H.
  - exact: (interval_quot_neg_div_alpha_complete i2
              (exist _ ih (elimT (non_bottombP ih) H)) S2 S1
              Hnb2 Hex2 Hex1 Hneg Ha2 Ha1).
Qed.

Lemma interval_quot_tot_pos_div_alpha_complete (i2 ih : interval) (S2 S1 : ℘ Z) :
  (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
  (forall z, z ∈ S1 -> 0 < z) ->
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) ih S1 ->
  IsAlpha (A:=itv) (interval_quot_tot i2 ih) (collecting_quot S2 S1).
Proof.
  move=> Hex2 Hex1 Hpos Ha2 Ha1.
  have [c2 Hc2] := Hex2; have [c1 Hc1] := Hex1.
  have Hnb2 : non_bottom i2 := non_bottom_of_is_alpha i2 S2 c2 Ha2 Hc2.
  have Hnb1 : non_bottom ih := non_bottom_of_is_alpha ih S1 c1 Ha1 Hc1.
  rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|H]; last first.
  - by move: (introT (non_bottombP ih) Hnb1); rewrite H.
  - exact: (interval_quot_pos_div_alpha_complete i2
              (exist _ ih (elimT (non_bottombP ih) H)) S2 S1
              Hnb2 Hex2 Hex1 Hpos Ha2 Ha1).
Qed.

(** The same guard read backwards. [quot_itv_envelope] tests its *operands*
    for non-bottomness rather than the divisor halves they came from, so the
    two lemmas above — which want the half — have to be reached from the
    quotient. One direction suffices, and it is just the [right] branch of
    [interval_quot_tot] contraposed: a γ-empty half gives [ZInterval.bottom],
    which is not non-bottom. *)
Lemma interval_quot_tot_non_bottomb (i2 ih : interval) :
  non_bottomb (interval_quot_tot i2 ih) = true -> non_bottomb ih = true.
Proof.
  rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|_].
  - by move=> _.
  - by [].
Qed.

(** * The divisor's two sign halves.

    Each half is the divisor cut at the sign and [reduce]d. Two facts are
    needed of it, and they are the two halves of [reduce]'s own
    specification: it concretizes to exactly that part of the divisor's
    concretization, and it is the best abstraction of it. The second is
    where the congruence is spent — the half's interval bounds are the
    extremal divisors of that sign, the one nearest zero included. *)

Lemma divisor_strictly_negative_half_gamma (a1 : ZIntervalCongruence.t) :
  γ[rawzic] (divisor_strictly_negative_half a1) ⊆⊇
  {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}.
Proof.
  case: a1 => [i c]; rewrite /divisor_strictly_negative_half /=.
  move/propset_equiv_iff: (reduce_preserves_gamma
    (ZInterval.meet i (WithTop.Top, WithTop.NotTop (-1)), c)) => Hred.
  move/propset_equiv_iff: (itv_meet_exact i (WithTop.Top, WithTop.NotTop (-1)))
    => Hmeet.
  apply/propset_equiv_iff => z; split.
  - move=> Hz; move: (proj1 (Hred z) Hz) => [Hmi Hc].
    move: (proj1 (Hmeet z) Hmi) => [Hi Hcap].
    split; first by split.
    by move: Hcap; unfold_set; simpl; lia.
  - move=> [[Hi Hc] Hlt]; apply/(Hred z); split; last exact: Hc.
    apply/(Hmeet z); split; first exact: Hi.
    by unfold_set; simpl; lia.
Qed.

Lemma divisor_strictly_positive_half_gamma (a1 : ZIntervalCongruence.t) :
  γ[rawzic] (divisor_strictly_positive_half a1) ⊆⊇
  {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}.
Proof.
  case: a1 => [i c]; rewrite /divisor_strictly_positive_half /=.
  move/propset_equiv_iff: (reduce_preserves_gamma
    (ZInterval.meet i (WithTop.NotTop 1, WithTop.Top), c)) => Hred.
  move/propset_equiv_iff: (itv_meet_exact i (WithTop.NotTop 1, WithTop.Top))
    => Hmeet.
  apply/propset_equiv_iff => z; split.
  - move=> Hz; move: (proj1 (Hred z) Hz) => [Hmi Hc].
    move: (proj1 (Hmeet z) Hmi) => [Hi Hcap].
    split; first by split.
    by move: Hcap; unfold_set; simpl; lia.
  - move=> [[Hi Hc] Hlt]; apply/(Hred z); split; last exact: Hc.
    apply/(Hmeet z); split; first exact: Hi.
    by unfold_set; simpl; lia.
Qed.

(** Pointwise form, which is how the callers below use it. *)
Lemma divisor_strictly_negative_half_mem (a1 : ZIntervalCongruence.t) (z : Z) :
  z ∈ γ[rawzic] (divisor_strictly_negative_half a1) <->
  z ∈ {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}.
Proof. exact: (proj1 (propset_equiv_iff _ _) (divisor_strictly_negative_half_gamma a1) z). Qed.

Lemma divisor_strictly_positive_half_mem (a1 : ZIntervalCongruence.t) (z : Z) :
  z ∈ γ[rawzic] (divisor_strictly_positive_half a1) <->
  z ∈ {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}.
Proof. exact: (proj1 (propset_equiv_iff _ _) (divisor_strictly_positive_half_gamma a1) z). Qed.

(** The interval component of a half is the best interval abstraction of
    that half of the divisor's concretization: [reduce] is maximally
    reduced, and [rawzic_is_alpha_split] projects the product statement onto
    the interval. This is the step a plain interval cannot take.

    [c1] is the γ-witness that carries [reduce]'s optimality off the
    collapsed order onto [rawzic], where the split has no side condition. *)
Lemma divisor_strictly_negative_half_is_alpha (a1 : ZIntervalCongruence.t) (c1 : Z) :
  c1 ∈ γ[rawzic] a1 -> c1 < 0 ->
  IsAlpha (A:=itv) (fst (divisor_strictly_negative_half a1))
    {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}.
Proof.
  move=> Hc1 Hneg.
  have Hne : exists z, z ∈ γ[rawzic] (divisor_strictly_negative_half a1)
    by exists c1; apply/divisor_strictly_negative_half_mem; split.
  have Halpha : IsAlpha (A:=rawzic) (divisor_strictly_negative_half a1)
                  {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}.
  { apply: (is_alpha_set_equiv _
              (γ[rawzic] (divisor_strictly_negative_half a1)));
      first exact: divisor_strictly_negative_half_gamma.
    apply/is_alpha_iff_best_abstraction.
    apply/(collapsbot_rawzic_maximally_reduced_nonempty _ Hne).
    exact: reduce_maximally_reduced. }
  move: Halpha; case E : (divisor_strictly_negative_half a1) => [i c] Halpha.
  by have [Hi _] := proj1 (rawzic_is_alpha_split i c _) Halpha.
Qed.

Lemma divisor_strictly_positive_half_is_alpha (a1 : ZIntervalCongruence.t) (c1 : Z) :
  c1 ∈ γ[rawzic] a1 -> 0 < c1 ->
  IsAlpha (A:=itv) (fst (divisor_strictly_positive_half a1))
    {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}.
Proof.
  move=> Hc1 Hpos.
  have Hne : exists z, z ∈ γ[rawzic] (divisor_strictly_positive_half a1)
    by exists c1; apply/divisor_strictly_positive_half_mem; split.
  have Halpha : IsAlpha (A:=rawzic) (divisor_strictly_positive_half a1)
                  {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}.
  { apply: (is_alpha_set_equiv _
              (γ[rawzic] (divisor_strictly_positive_half a1)));
      first exact: divisor_strictly_positive_half_gamma.
    apply/is_alpha_iff_best_abstraction.
    apply/(collapsbot_rawzic_maximally_reduced_nonempty _ Hne).
    exact: reduce_maximally_reduced. }
  move: Halpha; case E : (divisor_strictly_positive_half a1) => [i c] Halpha.
  by have [Hi _] := proj1 (rawzic_is_alpha_split i c _) Halpha.
Qed.

(** A [reduce]d element is γ-empty exactly when its interval component is:
    [reduce]'s output is either γ-non-empty or [is_bottom]
    ([reduce_nonempty_or_bottom]), and [is_bottom] is a γ-empty interval. So the
    [non_bottomb] test in [quot_itv_envelope] decides whether that sign
    half of the divisor exists. *)
Lemma reduced_non_bottomb_nonempty (p : rawzic) :
  non_bottomb (fst (reduce p)) = true ->
  exists z, z ∈ γ[rawzic] (reduce p).
Proof.
  move=> H.
  case: (reduce_nonempty_or_bottom p)
    => [Hne|Hbot]; first exact: Hne.
  exfalso; move: Hbot H; case: (reduce p) => [i c] /= Hbot H.
  exact: (Hbot (elimT (non_bottombP i) H)).
Qed.

Lemma reduced_bottomb_empty (p : rawzic) (z : Z) :
  non_bottomb (fst (reduce p)) = false ->
  z ∈ γ[rawzic] (reduce p) -> False.
Proof.
  case: (reduce p) => [i c] /= H [Hi _].
  have Hnb : non_bottom i by apply/non_bottom_non_empty; exists z.
  by move: (introT (non_bottombP i) Hnb); rewrite H.
Qed.

(** * The result interval is the best abstraction of the collecting quotient.

    Calculational, and the calculation is short because every step is a
    published equality or α-completeness:

    - [collecting_quot_split_divisor_set] splits the concrete quotient set
      by the sign of the divisor. This is a set-level identity — no
      interval appears in it — and it is available precisely because
      [collecting_quot] has already discarded the zero divisors;
    - each half of the divisor is best-abstracted by [divisor_*_half_is_alpha],
      which is [reduce]'s specification and nothing else;
    - each piece of the split is then abstracted by [interval_quot] through
      [interval_quot_*_div_alpha_complete], the sign-definite quadrant
      lemmas, which quantify over *arbitrary* operand sets — the divisor
      set here is an interval ∩ congruence, strictly smaller than the
      interval that abstracts it;
    - [is_alpha_join_split] recombines the two best abstractions into the
      best abstraction of the union — on [itv_canon_ad], the collapsed-bottom
      interval domain, which is where [quot_itv_envelope]'s
      [join_possibly_bottom] is a least upper bound. Raw [ZInterval.join] is
      not one, so on [itv] the recombination would have to argue an absent
      sign half away by hand; here it is ⊑-least and drops out.

    No bound configuration is ever inspected. The dividend's set [S2] stays
    universally quantified (α-complete); the divisor is pinned to a
    concretization, as it must be — for a divisor crossing zero no
    α-complete transfer function of the abstract values exists at all
    ([quot_across_no_alpha_complete]), and what breaks that impasse here is
    that the congruence *computes* the extremal divisors of each sign. *)

(** * The product's [divisor_snap].

    This is where the domain earns its precision.  [classify_divisor] can only
    say "the divisor straddles zero" and cap at ∓1; [reduce] *computes* the
    extremal non-zero divisor of each sign, and the choice of constructor
    records which signs actually occur — a divisor whose negative half reduces
    to bottom classifies as [SnapPos], not [SnapAcross].  Feeding that to
    [interval_quot_unopt] gives the product its quotient with no transfer
    function of its own. *)

Lemma divisor_strictly_negative_half_high_neg (a1 : ZIntervalCongruence.t) :
  non_bottomb (fst (divisor_strictly_negative_half a1)) = true ->
  is_high_strictly_negative (snd (fst (divisor_strictly_negative_half a1))).
Proof.
  move=> Hn.
  have [z Hz] := reduced_non_bottomb_nonempty _ Hn.
  have HzN := (divisor_strictly_negative_half_mem a1 z).1 Hz.
  have [HzS Hzneg] := HzN.
  exact: (alpha_neg_high_neg _ _ z (divisor_strictly_negative_half_is_alpha a1 z HzS Hzneg) HzN
            (fun w Hw => proj2 Hw)).
Qed.

Lemma divisor_strictly_positive_half_low_pos (a1 : ZIntervalCongruence.t) :
  non_bottomb (fst (divisor_strictly_positive_half a1)) = true ->
  is_low_strictly_positive (fst (fst (divisor_strictly_positive_half a1))).
Proof.
  move=> Hp.
  have [z Hz] := reduced_non_bottomb_nonempty _ Hp.
  have HzP := (divisor_strictly_positive_half_mem a1 z).1 Hz.
  have [HzS Hzpos] := HzP.
  exact: (alpha_pos_low_pos _ _ z (divisor_strictly_positive_half_is_alpha a1 z HzS Hzpos) HzP
            (fun w Hw => proj2 Hw)).
Qed.

Program Definition zic_divisor_snap (a1 : ZIntervalCongruence.t) : divisor_snap :=
  match Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_negative_half a1))),
        Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_positive_half a1))) with
  | left Hn, left Hp =>
      SnapAcross (exist _ (fst (divisor_strictly_negative_half a1)) _)
                 (exist _ (fst (divisor_strictly_positive_half a1)) _)
  | left Hn, right _ => SnapNeg (exist _ (fst (divisor_strictly_negative_half a1)) _)
  | right _, left Hp => SnapPos (exist _ (fst (divisor_strictly_positive_half a1)) _)
  | right _, right _ => SnapZero
  end.
Next Obligation.
  split; [exact/non_bottombP | exact: divisor_strictly_negative_half_high_neg].
Qed.
Next Obligation.
  split; [exact/non_bottombP | exact: divisor_strictly_positive_half_low_pos].
Qed.
Next Obligation.
  split; [exact/non_bottombP | exact: divisor_strictly_negative_half_high_neg].
Qed.
Next Obligation.
  split; [exact/non_bottombP | exact: divisor_strictly_positive_half_low_pos].
Qed.

(** The product discharges [divisor_snap_is_alpha], stated on the divisor's
    *non-zero* part.  That restriction is not slack: [interval_quot_unopt]'s
    sign-definite branches abstract only the values of that sign, and a divisor
    like [{-3, 0}] has no positive half at all — it is [SnapNeg], and [-3,-3]
    is the best abstraction of its non-zero part, not of the whole.  The
    quotient does not notice, [collecting_quot] having discarded the zero
    divisors already ([collecting_quot_restrict_equiv]). *)
Lemma zic_divisor_snap_is_alpha (a1 : ZIntervalCongruence.t) :
  divisor_snap_is_alpha (zic_divisor_snap a1)
    {[ z | z ∈ γ[rawzic] a1 /\ z <> 0 ]}.
Proof.
  set S1 := {[ z | z ∈ γ[rawzic] a1 /\ z <> 0 ]}.
  have HN : {[ z | z ∈ S1 /\ z < 0 ]} ⊆⊇
            {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}.
  { split=> z Hz.
    - by move: Hz => [[Hg _] Hlt]; split.
    - by move: Hz => [Hg Hlt]; split; [split=> //; lia | ]. }
  have HP : {[ z | z ∈ S1 /\ 0 < z ]} ⊆⊇
            {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}.
  { split=> z Hz.
    - by move: Hz => [[Hg _] Hlt]; split.
    - by move: Hz => [Hg Hlt]; split; [split=> //; lia | ]. }
  rewrite /zic_divisor_snap.
  case: (Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_negative_half a1))))
    => [Hn|Hn];
  case: (Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_positive_half a1))))
    => [Hp|Hp] //=.
  - (* both signs present *)
    have [zn Hzn] := reduced_non_bottomb_nonempty _ Hn.
    have [HznS Hznneg] := (divisor_strictly_negative_half_mem a1 zn).1 Hzn.
    have [zp Hzp] := reduced_non_bottomb_nonempty _ Hp.
    have [HzpS Hzppos] := (divisor_strictly_positive_half_mem a1 zp).1 Hzp.
    split; first by exists zn; (split; last exact: Hznneg); split=> //; lia.
    split; first by exists zp; (split; last exact: Hzppos); split=> //; lia.
    split.
    + rewrite HN.
      exact: (divisor_strictly_negative_half_is_alpha a1 zn HznS Hznneg).
    + rewrite HP.
      exact: (divisor_strictly_positive_half_is_alpha a1 zp HzpS Hzppos).
  - (* no positive divisor: the non-zero part is the negative half *)
    have [zn Hzn] := reduced_non_bottomb_nonempty _ Hn.
    have [HznS Hznneg] := (divisor_strictly_negative_half_mem a1 zn).1 Hzn.
    have Heq : S1 ⊆⊇ {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}.
    { split=> z Hz.
      - move: Hz => [Hg Hnz]; split=> //.
        case: (Z.lt_total z 0) => [//|[Hz0|Hgt]]; first by exfalso; apply: Hnz.
        by exfalso; apply: (reduced_bottomb_empty _ z Hp);
           apply/(divisor_strictly_positive_half_mem a1 z); split.
      - by move: Hz => [Hg Hlt]; split=> //; lia. }
    split; first by exists zn; apply: (proj2 Heq); split.
    rewrite Heq.
    exact: (divisor_strictly_negative_half_is_alpha a1 zn HznS Hznneg).
  - (* no negative divisor: symmetric *)
    have [zp Hzp] := reduced_non_bottomb_nonempty _ Hp.
    have [HzpS Hzppos] := (divisor_strictly_positive_half_mem a1 zp).1 Hzp.
    have Heq : S1 ⊆⊇ {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}.
    { split=> z Hz.
      - move: Hz => [Hg Hnz]; split=> //.
        case: (Z.lt_total z 0) => [Hlt|[Hz0|//]]; last by exfalso; apply: Hnz.
        by exfalso; apply: (reduced_bottomb_empty _ z Hn);
           apply/(divisor_strictly_negative_half_mem a1 z); split.
      - by move: Hz => [Hg Hlt]; split=> //; lia. }
    split; first by exists zp; apply: (proj2 Heq); split.
    rewrite Heq.
    exact: (divisor_strictly_positive_half_is_alpha a1 zp HzpS Hzppos).
Qed.

(** * [quot_itv_envelope] *is* the generic chain, at the product's snap.

    This is what the [divisor_snap] indirection buys: the product defines no
    quotient of its own, it defines a snap and reads the quotient off
    [interval_quot_unopt].  Proved as an equality of values rather than by
    redefinition, because [quot_itv_envelope] lives in the computational
    [ZIntervalCongruenceOps.v], which cannot import the chain. *)

(** A half's quotient is non-bottom, so [join_possibly_bottom] is the plain
    join the chain uses: a sign-definite half contains a non-zero divisor, and
    a non-empty dividend divided by it is non-empty. *)
Lemma interval_quot_tot_non_bottom (i2 ih : interval) (S2 S1 : ℘ Z) :
  (exists c, c ∈ S2) -> (exists c, c ∈ S1) ->
  ((forall z, z ∈ S1 -> z < 0) \/ (forall z, z ∈ S1 -> 0 < z)) ->
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) ih S1 ->
  non_bottom (interval_quot_tot i2 ih).
Proof.
  move=> Hex2 Hex1 Hsign Ha2 Ha1.
  have [c2 Hc2] := Hex2. have [c1 Hc1] := Hex1.
  have Hnz : c1 <> 0 by case: Hsign => H; have := H c1 Hc1; lia.
  have Halpha : IsAlpha (A:=itv) (interval_quot_tot i2 ih) (collecting_quot S2 S1)
    by case: Hsign => H;
       [ exact: (interval_quot_tot_neg_div_alpha_complete i2 ih S2 S1 Hex2 Hex1 H Ha2 Ha1)
       | exact: (interval_quot_tot_pos_div_alpha_complete i2 ih S2 S1 Hex2 Hex1 H Ha2 Ha1) ].
  apply: (non_bottom_of_is_alpha _ _ (Z.quot c2 c1) Halpha).
  by exists c2, c1.
Qed.

(** One half, routed through the chain.  [interval_quot_tot] guards, then calls
    the extracted [interval_quot]; [interval_quot_unopt_eq] turns that into the
    chain, and [classify_divisor_high_neg] identifies the branch it lands in. *)
(** * [quot_itv_envelope] is the generic chain, at the product's snap.

    This is what the [divisor_snap] indirection buys: the product defines no
    quotient of its own — it defines a snap, and reads the quotient off
    [interval_quot_unopt].  Stated as an equality of values rather than by
    redefinition, because [quot_itv_envelope] lives in the computational
    [ZIntervalCongruenceOps.v], which cannot import the chain. *)

(** Two payloads with the same carrier give the same quotient.  Not proof
    irrelevance: the sign proofs are consumed only by the transparent
    [ZPrimitives.quot_non_zero] the chain divides through, so once the carriers
    are substituted the two terms are *convertible*. *)
Lemma snap_neg_carrier (i2 : interval) (n n' : strictly_negative_interval) :
  `n = `n' -> interval_quot_unopt i2 (SnapNeg n) = interval_quot_unopt i2 (SnapNeg n').
Proof.
  destruct n as [c p]; destruct n' as [c' p']; simpl; intros Hc; subst.
  reflexivity.
Qed.

Lemma snap_pos_carrier (i2 : interval) (q q' : strictly_positive_interval) :
  `q = `q' -> interval_quot_unopt i2 (SnapPos q) = interval_quot_unopt i2 (SnapPos q').
Proof.
  destruct q as [c p]; destruct q' as [c' p']; simpl; intros Hc; subst.
  reflexivity.
Qed.

(** One half, routed through the chain: [interval_quot_tot] guards and calls the
    extracted [interval_quot], [interval_quot_unopt_eq] turns that into the
    chain, and [classify_divisor_high_neg] names the branch it lands in. *)
Lemma interval_quot_tot_as_snap_neg (i2 ih : interval) (nn : strictly_negative_interval) :
  non_bottom i2 -> `nn = ih -> non_bottomb ih = true ->
  interval_quot_tot i2 ih = interval_quot_unopt i2 (SnapNeg nn).
Proof.
  move=> Hnb2 Hcar Hnbb; rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|H]; last by rewrite H in Hnbb.
  rewrite /ZIntervalOps.interval_quot (interval_quot_unopt_eq _ _ Hnb2) /itv_divisor_snap.
  have Hhn : is_high_strictly_negative (snd ih) by case: nn Hcar => [[l h] [_ Hh]] /= <-.
  have [nn' [Hnn' Hcd]] := classify_divisor_high_neg
                             (exist _ ih (elimT (non_bottombP ih) H)) Hhn.
  rewrite Hcd. apply: snap_neg_carrier. by rewrite Hnn' /= Hcar.
Qed.

Lemma interval_quot_tot_as_snap_pos (i2 ih : interval) (pp : strictly_positive_interval) :
  non_bottom i2 -> `pp = ih -> non_bottomb ih = true ->
  interval_quot_tot i2 ih = interval_quot_unopt i2 (SnapPos pp).
Proof.
  move=> Hnb2 Hcar Hnbb; rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|H]; last by rewrite H in Hnbb.
  rewrite /ZIntervalOps.interval_quot (interval_quot_unopt_eq _ _ Hnb2) /itv_divisor_snap.
  have Hlp : is_low_strictly_positive (fst ih) by case: pp Hcar => [[l h] [_ Hl]] /= <-.
  have [pp' [Hpp' Hcd]] := classify_divisor_low_pos
                             (exist _ ih (elimT (non_bottombP ih) H)) Hlp.
  rewrite Hcd. apply: snap_pos_carrier. by rewrite Hpp' /= Hcar.
Qed.

(** The envelope, end to end.  Under the theorem's own hypotheses — a non-bottom
    dividend and a divisor with a non-zero element — each live half's quotient is
    non-bottom, so [join_possibly_bottom] is the plain join the chain's crossing
    branch uses, and each half routes to the branch its sign names. *)
Lemma quot_itv_envelope_unopt_eq (a2 a1 : ZIntervalCongruence.t) (d : Z) :
  non_bottom (fst a2) -> d ∈ γ[rawzic] a1 -> d <> 0 ->
  quot_itv_envelope a2 a1 = interval_quot_unopt (fst a2) (zic_divisor_snap a1).
Proof.
  move=> Hnb2 Hd Hdnz.
  have /non_bottom_non_empty Hex2 := Hnb2.
  have Ha2 := non_bottom_is_alpha_gamma _ Hnb2.
  (* Each half, with the α and non-emptiness facts its branch needs. *)
  have HN : non_bottomb (fst (divisor_strictly_negative_half a1)) = true ->
      IsAlpha (A:=itv) (fst (divisor_strictly_negative_half a1))
        {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}
      /\ exists c, c ∈ {[ z | z ∈ γ[rawzic] a1 /\ z < 0 ]}.
  { move=> Hn; have [z Hz] := reduced_non_bottomb_nonempty _ Hn.
    have HzN := (divisor_strictly_negative_half_mem a1 z).1 Hz; have [HzS Hzn] := HzN.
    by split; [exact: (divisor_strictly_negative_half_is_alpha a1 z HzS Hzn) | exists z]. }
  have HP : non_bottomb (fst (divisor_strictly_positive_half a1)) = true ->
      IsAlpha (A:=itv) (fst (divisor_strictly_positive_half a1))
        {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}
      /\ exists c, c ∈ {[ z | z ∈ γ[rawzic] a1 /\ 0 < z ]}.
  { move=> Hp; have [z Hz] := reduced_non_bottomb_nonempty _ Hp.
    have HzP := (divisor_strictly_positive_half_mem a1 z).1 Hz; have [HzS Hzp] := HzP.
    by split; [exact: (divisor_strictly_positive_half_is_alpha a1 z HzS Hzp) | exists z]. }
  (* A dead half's quotient is [bottom], by [interval_quot_tot]'s own guard. *)
  have Hdead : forall ih, non_bottomb ih = false ->
      interval_quot_tot (fst a2) ih = ZInterval.bottom.
  { move=> ih E; rewrite /interval_quot_tot.
    by case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [E'|//]; rewrite E' in E. }
  rewrite /quot_itv_envelope /zic_divisor_snap.
  case: (Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_negative_half a1))))
    => [Hn|Hn];
  case: (Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_positive_half a1))))
    => [Hp|Hp].
  - (* both halves live: both quotients are non-bottom, so the guard is vacuous *)
    have [Han Hexn] := HN Hn; have [Hap Hexp] := HP Hp.
    have Hqn := interval_quot_tot_non_bottom (fst a2) _ _ _ Hex2 Hexn
                  (or_introl (fun z Hz => proj2 Hz)) Ha2 Han.
    have Hqp := interval_quot_tot_non_bottom (fst a2) _ _ _ Hex2 Hexp
                  (or_intror (fun z Hz => proj2 Hz)) Ha2 Hap.
    rewrite /ZInterval.join_possibly_bottom.
    rewrite (introT (non_bottombP _) Hqn) (introT (non_bottombP _) Hqp).
    rewrite (interval_quot_tot_as_snap_neg (fst a2) _
               (exist _ _ (conj (elimT (non_bottombP _) Hn)
                                (divisor_strictly_negative_half_high_neg a1 Hn))) Hnb2 eq_refl Hn)
            (interval_quot_tot_as_snap_pos (fst a2) _
               (exist _ _ (conj (elimT (non_bottombP _) Hp)
                                (divisor_strictly_positive_half_low_pos a1 Hp))) Hnb2 eq_refl Hp)
            interval_quot_unopt_across_split.
    by [].
  - (* only the negative half *)
    have [Han Hexn] := HN Hn.
    have Hqn := interval_quot_tot_non_bottom (fst a2) _ _ _ Hex2 Hexn
                  (or_introl (fun z Hz => proj2 Hz)) Ha2 Han.
    rewrite /ZInterval.join_possibly_bottom (introT (non_bottombP _) Hqn)
            (Hdead _ Hp).
    rewrite (interval_quot_tot_as_snap_neg (fst a2) _
               (exist _ _ (conj (elimT (non_bottombP _) Hn)
                                (divisor_strictly_negative_half_high_neg a1 Hn))) Hnb2 eq_refl Hn).
    by [].
  - (* only the positive half *)
    rewrite /ZInterval.join_possibly_bottom (Hdead _ Hn).
    rewrite (interval_quot_tot_as_snap_pos (fst a2) _
               (exist _ _ (conj (elimT (non_bottombP _) Hp)
                                (divisor_strictly_positive_half_low_pos a1 Hp))) Hnb2 eq_refl Hp).
    by [].
  - (* neither: the witness [d] rules this out *)
    exfalso; case: (Z.lt_total d 0) => [Hlt|[Heq|Hgt]].
    + apply: (reduced_bottomb_empty _ d Hn).
      by apply: (proj2 (divisor_strictly_negative_half_mem a1 d)); split.
    + exact: Hdnz Heq.
    + apply: (reduced_bottomb_empty _ d Hp).
      by apply: (proj2 (divisor_strictly_positive_half_mem a1 d)); split.
Qed.

Lemma quot_itv_envelope_alpha_complete (a2 a1 : ZIntervalCongruence.t) (S2 : ℘ Z) (d : Z) :
  (exists c, c ∈ S2) -> IsAlpha (A:=itv) (fst a2) S2 ->
  d ∈ γ[rawzic] a1 -> d <> 0 ->
  IsAlpha (A:=itv) (quot_itv_envelope a2 a1)
    (collecting_quot S2 (γ[rawzic] a1)).
Proof.
  move=> Hex2 Ha2 Hd Hdnz.
  have [c2 Hc2] := Hex2.
  have Hnb2 : non_bottom (fst a2) := non_bottom_of_is_alpha _ _ c2 Ha2 Hc2.
  rewrite (quot_itv_envelope_unopt_eq a2 a1 d Hnb2 Hd Hdnz).
  (* The divisor's zero is dropped on both sides: the snap abstracts only the
     non-zero part ([zic_divisor_snap_is_alpha]), and [collecting_quot] never had
     the zero divisors to begin with ([collecting_quot_restrict_equiv]). *)
  have Hzero : {[ z | z ∈ γ[rawzic] a1 /\ z <> 0 ]} ⊆⊇
               {[ z | z ∈ γ[rawzic] a1 /\ z <> 0 ]} by split.
  rewrite -(collecting_quot_restrict_equiv _ _ _ Hzero).
  apply: (interval_quot_unopt_alpha_complete _ _ S2 _ _ Hnb2 Hex2 Ha2
            (zic_divisor_snap_is_alpha a1)).
  (* [SnapZero] would mean the divisor has no non-zero value, which [d] is. *)
  rewrite /zic_divisor_snap.
  case: (Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_negative_half a1))))
    => [Hn|Hn];
  case: (Sumbool.sumbool_of_bool (non_bottomb (fst (divisor_strictly_positive_half a1))))
    => [Hp|Hp] //.
  exfalso; case: (Z.lt_total d 0) => [Hlt|[Heq|Hgt]].
  - apply: (reduced_bottomb_empty _ d Hn).
    by apply: (proj2 (divisor_strictly_negative_half_mem a1 d)); split.
  - exact: Hdnz Heq.
  - apply: (reduced_bottomb_empty _ d Hp).
    by apply: (proj2 (divisor_strictly_positive_half_mem a1 d)); split.
Qed.

(** * The congruence component.

    The dividend's sign is what the congruence domain cannot see. On a part
    of definite sign the quotient by one divisor is a monotone sequence
    stepping by two neighbouring values, whose best congruence is computed
    exactly; the walk joins those pieces over the divisor's members. *)

(* Restated from [RemTheory]; they belong next to [itv_positive_or_zerob] /
   [itv_negative_or_zerob] in [ZIntervalCongruenceOps.v]. *)
Lemma itv_positive_or_zerob_mem (i : interval) (c : Z) :
  itv_positive_or_zerob i -> c ∈ γ[itv] i -> 0 <= c.
Proof.
  rewrite /itv_positive_or_zerob; case: i => [[|l] h] //.
  move=> /Z.leb_le Hl [Hlo _].
  have Hlc : l <= c by exact: Hlo.
  lia.
Qed.

Lemma itv_negative_or_zerob_mem (i : interval) (c : Z) :
  itv_negative_or_zerob i -> c ∈ γ[itv] i -> c <= 0.
Proof.
  rewrite /itv_negative_or_zerob; case: i => [l [|h]] //.
  move=> /Z.leb_le Hh [_ Hhi].
  have Hch : c <= h by exact: Hhi.
  lia.
Qed.


(** A constant divisor set: [is_singleton] on the interval plus
    non-emptiness pins γ of the whole pair to [{d}]. *)
Lemma const_divisor_set (a1 : ZIntervalCongruence.t) (d z : Z) :
  ZInterval.is_singleton (fst a1) = Some d ->
  z ∈ γ[rawzic] a1 ->
  forall y, y ∈ γ[rawzic] a1 <-> y = d.
Proof.
  case: a1 => [[l h] c] /= Hs Hz y.
  (* [is_singleton_spec] is ambiguous here: ZCongruence's shadows
     ZInterval's, which is the one meant. *)
  have Hspec := proj1 (ZIntervalTheory.is_singleton_spec l h d) Hs.
  have [Hzi Hzc] := Hz.
  have Hzd : z = d by apply/Hspec.
  split; first by move=> [Hyi _]; apply/Hspec.
  by move=> ->; split; [apply/Hspec | rewrite -Hzd].
Qed.


(** ** Best congruences of explicit sets. *)

Lemma cong_is_alpha_intro (r g : Z) (Hg : 0 <= g) (S : ℘ Z) :
  (forall z, z ∈ S -> (g | z - r)) ->
  (forall r' g', 0 <= g' -> (forall z, z ∈ S -> (g' | z - r')) -> (g' | g) /\ (g' | r - r')) ->
  IsAlpha (A:=cong) (mk_cong r g Hg) S.
Proof.
  move=> Hsub Hopt [[r' g'] Hg']; split.
  - move=> HS; rewrite /= /order. exact: Hopt r' g' Hg' HS.
  - move=> Hle z Hz. apply: (sound_order _ _ Hle z). exact: Hsub z Hz.
Qed.

Lemma cong_is_alpha_opp (r g : Z) (Hg : 0 <= g) (S : ℘ Z) :
  IsAlpha (A:=cong) (mk_cong r g Hg) S ->
  IsAlpha (A:=cong) (mk_cong (- r) g Hg) {[ z | - z ∈ S ]}.
Proof.
  move=> Ha; apply: cong_is_alpha_intro.
  - move=> z Hz. have := is_alpha_overapproximates _ _ Ha _ Hz.
    rewrite cong_gammaE => Hd.
    have -> : z - - r = (-1) * (- z - r) by ring. exact: Z.divide_mul_r.
  - move=> r' g' Hg' HS.
    have Hsub : S ⊆ γ[cong] (mk_cong (- r') g' Hg').
    { move=> w Hw; rewrite cong_gammaE.
      have Hw' : - - w ∈ S by rewrite Z.opp_involutive.
      have := HS (- w) Hw'. have -> : w - - r' = (-1) * (- w - r') by ring.
      exact: Z.divide_mul_r. }
    have := proj1 (Ha (mk_cong (- r') g' Hg')) Hsub; rewrite /= /order => -[H1 H2].
    split=> //. have -> : - r - r' = (-1) * (r - - r') by ring. exact: Z.divide_mul_r.
Qed.

(** ** The quotient of a part by one divisor.

    [⌊(ab + j·m) / ad⌋ = ⌊ab/ad⌋ + j·⌊m/ad⌋ + C j], with the carry count
    [C j = ⌊(ab mod ad + j·(m mod ad)) / ad⌋] rising by [0] or [1] per
    step. *)

Definition steps_within (J : option Z) (j : Z) : Prop :=
  match J with None => True | Some n => j <= n end.

Definition magnitude_set (ab m ad : Z) (J : option Z) : ℘ Z :=
  {[ z | exists j, 0 <= j /\ steps_within J j /\ z = (ab + j * m) / ad ]}.

#[local] Lemma unit_steps_mono (f : Z -> Z) (N : Z) :
  (forall j, 0 <= j < N -> f j <= f (j + 1) <= f j + 1) ->
  forall t, 0 <= t -> forall i, 0 <= i -> i + t <= N -> f i <= f (i + t) <= f i + t.
Proof.
  move=> Hstep; apply: natlike_ind => [i _ _|t Ht IH i Hi Hit].
  - by rewrite Z.add_0_r; lia.
  - have := IH i Hi ltac:(lia). have := Hstep (i + t) ltac:(lia).
    rewrite -Z.add_assoc Z.add_1_r. lia.
Qed.

(** A unit-step sequence that rises, but not at every step, has a step of
    each kind. *)
#[local] Lemma unit_steps_both (f : Z -> Z) (N : Z) :
  (forall j, 0 <= j < N -> f j <= f (j + 1) <= f j + 1) ->
  0 <= N -> f 0 < f N < f 0 + N ->
  (exists j, 0 <= j < N /\ f (j + 1) = f j) /\
  (exists j, 0 <= j < N /\ f (j + 1) = f j + 1).
Proof.
  move=> Hstep HN.
  have Hgen : forall t, 0 <= t -> t <= N ->
      (f t = f 0 \/ exists j, 0 <= j < t /\ f (j + 1) = f j + 1) /\
      (f t = f 0 + t \/ exists j, 0 <= j < t /\ f (j + 1) = f j).
  { apply: natlike_ind => [_|t Ht IH Ht1]; first by split; left; lia.
    have [IH1 IH2] := IH ltac:(lia).
    have Hs := Hstep t ltac:(lia). rewrite Z.add_1_r in Hs.
    case: (Z.eq_dec (f (Z.succ t)) (f t)) => Ht'.
    - split.
      + case: IH1 => [E|[j [Hj E]]]; [left; lia | right; exists j; split; [lia | done]].
      + right; exists t; rewrite Z.add_1_r; split; [lia | done].
    - split.
      + right; exists t; rewrite Z.add_1_r; split; lia.
      + case: IH2 => [E|[j [Hj E]]]; [left; lia | right; exists j; split; [lia | done]]. }
  move=> Hlt; case: (Hgen N HN (Z.le_refl N)) => [[E1|H1] [E2|H2]];
    [exfalso; lia | exfalso; lia | exfalso; lia | by split].
Qed.

Lemma magnitude_quot_is_alpha (ab m ad : Z) (Had : 0 < ad) (J : option Z)
    (g : Z) (Hg : 0 <= g) :
  0 <= ab -> 0 <= m -> (m = 0 -> J = Some 0) -> (forall n, J = Some n -> 0 <= n) ->
  g = magnitude_quot_modulus ab m ad Had J ->
  IsAlpha (A:=cong) (mk_cong (ab / ad) g Hg) (magnitude_set ab m ad J).
Proof.
  move=> Hab Hm Hm0 HJ Eg.
  set q0 := ab / ad; set k := m / ad.
  set C := fun j => (ab mod ad + j * (m mod ad)) / ad.
  have Hb := Z.mod_pos_bound ab ad Had.
  have Hr := Z.mod_pos_bound m ad Had.
  have Hq : forall j, (ab + j * m) / ad = q0 + j * k + C j.
  { move=> j. rewrite /q0 /k /C.
    have Ea := Z.div_mod ab ad ltac:(lia). have Em := Z.div_mod m ad ltac:(lia).
    have -> : ab + j * m = (ab / ad + j * (m / ad)) * ad + (ab mod ad + j * (m mod ad))
      by rewrite {1}Ea {1}Em; ring.
    rewrite Z.div_add_l; lia. }
  have HC0 : C 0 = 0 by rewrite /C Z.mul_0_l Z.add_0_r Z.div_small.
  have Hstep : forall j, 0 <= j -> C j <= C (j + 1) <= C j + 1.
  { move=> j Hj; rewrite /C.
    have Hy : 0 <= ab mod ad + j * (m mod ad) by nia.
    have -> : ab mod ad + (j + 1) * (m mod ad)
              = ab mod ad + j * (m mod ad) + m mod ad by ring.
    split; first by apply: Z.div_le_mono; lia.
    rewrite -(Z.div_add (ab mod ad + j * (m mod ad)) 1 ad); first lia.
    apply: Z.div_le_mono; lia. }
  have Hmono := fun N => unit_steps_mono C N (fun j Hj => Hstep j (proj1 Hj)).
  have Hmem : forall j, 0 <= j -> steps_within J j -> (ab + j * m) / ad ∈ magnitude_set ab m ad J
    by move=> j Hj HjJ; exists j.
  have Hq1 : forall j, 0 <= j -> (ab + (j + 1) * m) / ad - (ab + j * m) / ad = k + (C (j + 1) - C j).
  { move=> j Hj; rewrite !Hq; ring. }
  (* Every member is [q0 + j·k + C j]; [q0] is a member. *)
  have Hq0 : q0 ∈ magnitude_set ab m ad J.
  { exists 0; split; first lia. split; last by rewrite Z.mul_0_l Z.add_0_r.
    by case: J HJ {Hm0 Eg Hmem} => [n|] HJ //=; have := HJ n eq_refl; lia. }
  apply: cong_is_alpha_intro.
  - move=> z [j [Hj [HjJ ->]]]. rewrite Hq Eg /magnitude_quot_modulus /fdiv_non_zero -/k.
    rewrite /mod_positive.
    case: J HJ Hm0 HjJ {Eg Hmem Hq0} => [n|] HJ Hm0 HjJ /=.
    + have Hn := HJ n eq_refl. have HjJ' : j <= n := HjJ.
      case: (Z.eqb_spec n 0) => [Hn0|Hn0].
      * have -> : j = 0 by lia. by rewrite HC0; exists 0; lia.
      * case: (Z.eqb_spec (C n) 0) => [HCn|HCn].
        -- have [HCj _] := Hmono n j ltac:(lia) 0 (Z.le_refl 0) ltac:(lia).
           have [HCj' _] := Hmono n (n - j) ltac:(lia) j Hj ltac:(lia).
           rewrite Z.add_0_l HC0 in HCj. have E : j + (n - j) = n by ring. rewrite E in HCj'.
           have -> : C j = 0 by lia. by exists j; lia.
        -- case: (Z.eqb_spec (C n) n) => [HCn'|HCn'].
           ++ have [_ HCj] := Hmono n j ltac:(lia) 0 (Z.le_refl 0) ltac:(lia).
              have [_ HCj'] := Hmono n (n - j) ltac:(lia) j Hj ltac:(lia).
              rewrite Z.add_0_l HC0 in HCj. have E : j + (n - j) = n by ring. rewrite E in HCj'.
              have -> : C j = j by lia. by exists j; lia.
           ++ exact: Z.divide_1_l.
    + case: (Z.eqb_spec (m mod ad) 0) => [Hr0|Hr0]; last exact: Z.divide_1_l.
      have -> : C j = 0 by rewrite /C Hr0 Z.mul_0_r Z.add_0_r Z.div_small.
      by exists j; lia.
  - move=> r' g' Hg' HS.
    have Hq0' := HS q0 Hq0.
    split; last exact: Hq0'.
    (* [g'] divides the difference of any two members *)
    have Hdiff : forall j, 0 <= j -> steps_within J (j + 1) ->
        (g' | k + (C (j + 1) - C j)).
    { move=> j Hj HjJ.
      have HjJ' : steps_within J j by case: J HjJ {Hm0 HJ Eg Hmem Hq0 HS} => [n|] //=; lia.
      have := HS _ (Hmem (j + 1) ltac:(lia) HjJ). have := HS _ (Hmem j Hj HjJ').
      rewrite -(Hq1 j Hj) => H1 H2.
      have -> : (ab + (j + 1) * m) / ad - (ab + j * m) / ad
                = ((ab + (j + 1) * m) / ad - r') - ((ab + j * m) / ad - r') by ring.
      exact: Z.divide_sub_r. }
    (* both kinds of step: [g' | 1] *)
    have Htop : forall N, 0 <= N -> steps_within J N -> C 0 < C N < C 0 + N -> (g' | 1).
    { move=> N HN HNJ HCN.
      have HJN : forall j, 0 <= j < N -> steps_within J (j + 1)
        by move=> j Hj; case: J HNJ {Hm0 HJ Eg Hmem Hq0 HS Hdiff} => [n|] //=; lia.
      have [[j1 [Hj1 E1]] [j2 [Hj2 E2]]] :=
        unit_steps_both C N (fun j Hj => Hstep j (proj1 Hj)) HN HCN.
      have D1 := Hdiff j1 (proj1 Hj1) (HJN j1 Hj1).
      have D2 := Hdiff j2 (proj1 Hj2) (HJN j2 Hj2).
      rewrite E1 Z.sub_diag Z.add_0_r in D1.
      have E2' : k + (C (j2 + 1) - C j2) = k + 1 by lia.
      rewrite E2' in D2.
      have -> : 1 = (k + 1) - k by ring. exact: Z.divide_sub_r. }
    rewrite Eg /magnitude_quot_modulus /fdiv_non_zero /mod_positive -/k.
    case: J HJ Hm0 Hdiff Htop {Hmem Hq0 HS Eg} => [n|] HJ Hm0 Hdiff Htop /=.
    + have Hn := HJ n eq_refl.
      case: (Z.eqb_spec n 0) => [_|Hn0]; first exact: Z.divide_0_r.
      have D0 := Hdiff 0 (Z.le_refl 0) ltac:(rewrite /=; lia).
      rewrite Z.add_0_l HC0 Z.sub_0_r in D0.
      case: (Z.eqb_spec (C n) 0) => [HCn|HCn].
      * have [H _] := Hmono n 1 ltac:(lia) 0 (Z.le_refl 0) ltac:(lia).
        have [H' _] := Hmono n (n - 1) ltac:(lia) 1 ltac:(lia) ltac:(lia).
        rewrite Z.add_0_l HC0 in H. have E : 1 + (n - 1) = n by ring. rewrite E in H'.
        have -> : k = k + C 1 by lia. exact: D0.
      * case: (Z.eqb_spec (C n) n) => [HCn'|HCn'].
        -- have [_ H] := Hmono n 1 ltac:(lia) 0 (Z.le_refl 0) ltac:(lia).
           have [_ H'] := Hmono n (n - 1) ltac:(lia) 1 ltac:(lia) ltac:(lia).
           rewrite Z.add_0_l HC0 in H. have E : 1 + (n - 1) = n by ring. rewrite E in H'.
           have -> : k + 1 = k + C 1 by lia. exact: D0.
        -- have [H _] := Hmono n n ltac:(lia) 0 (Z.le_refl 0) ltac:(lia).
           have [_ H'] := Hmono n n ltac:(lia) 0 (Z.le_refl 0) ltac:(lia).
           rewrite Z.add_0_l in H H'.
           exact: (Htop n Hn ltac:(rewrite /=; lia) ltac:(lia)).
    + case: (Z.eqb_spec (m mod ad) 0) => [Hr0|Hr0].
      * have D0 := Hdiff 0 (Z.le_refl 0) I.
        have HC1 : C 1 = 0 by rewrite /C Hr0 Z.mul_0_r Z.add_0_r Z.div_small.
        by rewrite Z.add_0_l HC1 HC0 Z.sub_0_r Z.add_0_r in D0.
      * (* within the first [ad] steps the carry count reaches [m mod ad] *)
        have HCad : C ad = m mod ad.
        { rewrite /C Z.mul_comm Z.div_add; first lia. rewrite Z.div_small; lia. }
        exact: (Htop ad ltac:(lia) I ltac:(lia)).
Qed.


Definition part_mem (p : dividend_part) (z : Z) : Prop :=
  exists j, 0 <= j /\ steps_within (part_steps p) j /\
    z = (if part_neg p then - (part_base p + j * part_modulus p)
         else part_base p + j * part_modulus p).

Definition part_wf (p : dividend_part) : Prop :=
  0 <= part_base p /\ (part_modulus p = 0 -> part_steps p = Some 0) /\
  (forall n, part_steps p = Some n -> 0 <= n).

Lemma collecting_quot_mem (S2 S1 : ℘ Z) (z : Z) :
  z ∈ collecting_quot S2 S1 <->
  exists x d, x ∈ S2 /\ d ∈ S1 /\ d <> 0 /\ Z.quot x d = z.
Proof. reflexivity. Qed.

(** The quotient of a part by one divisor is the magnitude set, negated
    when exactly one of the part and the divisor is negative. *)
Lemma part_piece_is_alpha (p : dividend_part) (d : Z) (Hd : d <> 0) (S : ℘ Z) :
  part_wf p -> (forall z, z ∈ S <-> part_mem p z) ->
  IsAlpha (A:=cong) (part_piece p d Hd) (collecting_quot S {[ z | z = d ]}).
Proof.
  case: p => ab m J neg Hm [/= Hab [Hm0 HJ]] HS.
  rewrite /part_piece /=.
  have Had := abs_pos d Hd.
  have Hmag := magnitude_quot_is_alpha ab m (Z.abs d) Had J _
                 (magnitude_quot_modulus_nonneg ab m (Z.abs d) Had J Hm) Hab Hm Hm0 HJ erefl.
  have Hpos : forall y, 0 <= y ->
      Z.quot y d = if d <? 0 then - (y / Z.abs d) else y / Z.abs d.
  { move=> y Hy. case: (Z.ltb_spec d 0) => Hd0.
    - have E : Z.quot y d = - Z.quot y (- d).
      { by rewrite -Z.quot_opp_r ?Z.opp_involutive //; lia. }
      rewrite E Z.quot_div_nonneg; [lia|lia|]. by have -> : Z.abs d = - d by lia.
    - rewrite Z.quot_div_nonneg; [lia|lia|]. by have -> : Z.abs d = d by lia. }
  have Hquot : forall (e : bool) y, 0 <= y ->
      Z.quot (if e then - y else y) d
      = if xorb e (d <? 0) then - (y / Z.abs d) else y / Z.abs d.
  { move=> e y Hy. rewrite (fun_if (fun x => Z.quot x d)) Z.quot_opp_l // Hpos //.
    by case: e; case: (d <? 0) => //=; rewrite Z.opp_involutive. }
  have Hset : forall z, z ∈ collecting_quot S {[ z | z = d ]} <->
      (if xorb neg (d <? 0) then - z else z) ∈ magnitude_set ab m (Z.abs d) J.
  { move=> z; rewrite collecting_quot_mem; split.
    - move=> [x [d' [/HS [j [Hj [HjJ ->]]] [Hdd [_ <-]]]]].
      have Hdd' : d' = d := Hdd. subst d'.
      exists j; split=> //; split=> //.
      rewrite (Hquot neg (ab + j * m)); first nia.
      by case: (xorb neg (d <? 0)); rewrite ?Z.opp_involutive.
    - move=> [j [Hj [HjJ Hz]]].
      exists (if neg then - (ab + j * m) else ab + j * m), d.
      split; first by apply/HS; exists j.
      split=> //; split=> //.
      rewrite (Hquot neg (ab + j * m)); first nia.
      move: Hz; case: (xorb neg (d <? 0)) => Hz; lia. }
  move: Hset; case: (xorb neg (d <? 0)) => Hset.
  - apply: IsAlpha_set_equiv (cong_is_alpha_opp _ _ _ _ Hmag) => z.
    by rewrite Hset.
  - apply: IsAlpha_set_equiv Hmag => z. by rewrite Hset.
Qed.

Definition parts_ok (op : option dividend_part) (S : ℘ Z) : Prop :=
  match op with
  | None => forall z, z ∈ S -> False
  | Some p => part_wf p /\ forall z, z ∈ S <-> part_mem p z
  end.

#[local] Lemma itv_memE (lo hi : WithTop.with_top Z) (z : Z) :
  z ∈ γ[itv] (lo, hi) <->
  (match lo with WithTop.Top => True | WithTop.NotTop l => l <= z end) /\
  (match hi with WithTop.Top => True | WithTop.NotTop h => z <= h end).
Proof. case: lo hi => [|l] [|h]; unfold_set; simpl; intuition. Qed.

#[local] Definition upto (b : WithTop.with_top Z) (y : Z) : Prop :=
  match b with WithTop.Top => True | WithTop.NotTop h => y <= h end.

#[local] Lemma rawzic_uptoE (lo hi : WithTop.with_top Z) (r m : Z) Hm (z : Z) :
  z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) <->
  (upto (ZIntervalOps.bound_opp lo) (- z) /\ upto hi z) /\ (m | z - r).
Proof. rewrite rawzic_gammaE itv_memE. case: lo hi => [|l] [|h] /=; intuition lia. Qed.

#[local] Lemma prog_from (x r m z : Z) : 0 < m -> (m | x - r) ->
  ((m | z - r) /\ x <= z) <-> exists j, 0 <= j /\ z = x + j * m.
Proof.
  move=> Hm [k Hk]; split.
  - move=> [[k' Hk'] Hz]. exists (k' - k). split; nia.
  - move=> [j [Hj ->]]. split; last nia. exists (j + k). nia.
Qed.

#[local] Lemma prog_part_ok (x m : Z) Hm Hm' (neg : bool) (b : WithTop.with_top Z) (S : ℘ Z) :
  0 <= x -> upto b x ->
  (forall z, z ∈ S <-> upto b (if neg then - z else z) /\
                       exists j, 0 <= j /\ (if neg then - z else z) = x + j * m) ->
  parts_ok (Some (prog_part x m Hm Hm' neg b)) S.
Proof.
  move=> Hx Hb HS; split.
  - split; first done. split; first by move=> /= E; exfalso; move: Hm'; rewrite E; lia.
    case: b Hb {HS} => [|h] /= Hb n; first done.
    case=> <-. rewrite /fdiv_non_zero. apply: Z.div_pos; lia.
  - move=> z; rewrite HS /part_mem {HS}; cbn [part_base part_modulus part_steps part_neg]; split.
    + move=> [Hu [j [Hj Hy]]]. exists j; split=> //; split.
      * case: b Hb Hu => [|h] //= Hb Hu. rewrite /fdiv_non_zero.
        apply: Z.div_le_lower_bound; nia.
      * case: neg Hy {Hu} => /= Hy; lia.
    + move=> [j [Hj [Hs Hz]]].
      have Hy : (if neg then - z else z) = x + j * m by move: Hz; clear; case: neg => /= ->; lia.
      rewrite Hy {Hz}. split; last by exists j.
      case: b Hb Hs => [|h] //= Hb Hs. move: Hs; rewrite /fdiv_non_zero => Hs.
      have := Z.mul_div_le (h - x) m Hm'. nia.
Qed.

(** The non-negative members from [x], the least of them. *)
#[local] Lemma pos_part_ok (lo hi : WithTop.with_top Z) (r m x : Z) Hm Hm' :
  0 <= x -> (m | x - r) -> upto (ZIntervalOps.bound_opp lo) (- x) -> upto hi x ->
  (forall z, 0 <= z -> upto (ZIntervalOps.bound_opp lo) (- z) -> (m | z - r) -> x <= z) ->
  parts_ok (Some (prog_part x m Hm Hm' false hi))
    {[ z | z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) /\ 0 <= z ]}.
Proof.
  move=> Hx Hxr Hxl Hxh Hmin.
  apply: prog_part_ok => // z; split.
  - move=> [/rawzic_uptoE [[Hl Hh] Hr] Hz]. split=> //.
    apply/(prog_from x r m z Hm' Hxr). split=> //. exact: Hmin.
  - move=> [Hh /(prog_from x r m z Hm' Hxr) [Hr Hxz]]. split; last lia.
    apply/rawzic_uptoE. split=> //. split=> //.
    move: Hxl; case: lo {Hmin} => [|l] //=; lia.
Qed.

(** The negative members from [- y], the greatest of them. *)
#[local] Lemma neg_part_ok (lo hi : WithTop.with_top Z) (r m y : Z) Hm Hm' :
  0 < y -> (m | - y - r) -> upto (ZIntervalOps.bound_opp lo) y -> upto hi (- y) ->
  (forall z, z < 0 -> upto hi z -> (m | z - r) -> z <= - y) ->
  parts_ok (Some (prog_part y m Hm Hm' true (ZIntervalOps.bound_opp lo)))
    {[ z | z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) /\ z < 0 ]}.
Proof.
  move=> Hy Hyr Hyl Hyh Hmax.
  have Hyr' : (m | y - - r).
  { have -> : y - - r = - (- y - r) by ring. exact/Z.divide_opp_r. }
  have Hopp : forall z, (m | z - r) <-> (m | - z - - r).
  { move=> z. have -> : - z - - r = - (z - r) by ring. by rewrite -Z.divide_opp_r. }
  apply: prog_part_ok; [lia | done | move=> z; split].
  - move=> [/rawzic_uptoE [[Hl Hh] Hr] Hz]. split=> //.
    apply/(prog_from y (- r) m (- z) Hm' Hyr'). split; first exact/Hopp.
    have := Hmax z Hz Hh Hr. lia.
  - move=> [Hl /(prog_from y (- r) m (- z) Hm' Hyr') [/Hopp Hr Hyz]]. split; last lia.
    apply/rawzic_uptoE. split=> //. split=> //.
    move: Hyh; case: hi {Hmax} => [|h] //=; lia.
Qed.

(** The dividend's parts are exactly its negative and non-negative
    members. On a reduced dividend, since the single-sign shortcuts read
    the part off a bound. *)
Lemma dividend_parts_spec (a2 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 ->
  parts_ok (fst (dividend_parts a2)) {[ z | z ∈ γ[rawzic] a2 /\ z < 0 ]} /\
  parts_ok (snd (dividend_parts a2)) {[ z | z ∈ γ[rawzic] a2 /\ 0 <= z ]}.
Proof.
  case: a2 => [[lo hi] [[r m] Hm]] Hmr.
  have [z0 Hz0] := rawzic_maximally_reduced_nonempty _ Hmr.
  have Hmem : forall z, z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) <->
      ((match lo with WithTop.Top => True | WithTop.NotTop l => l <= z end) /\
       (match hi with WithTop.Top => True | WithTop.NotTop h => z <= h end)) /\ (m | z - r).
  { move=> z; rewrite rawzic_gammaE itv_memE. reflexivity. }
  have Hm' : 0 <= m := Hm.
  rewrite /dividend_parts.
  case: (Z_lt_dec 0 m) => Hmpos.
  - have [Hbl Hbh] := maximally_reduced_bound_reduced _ _ _ _ _ Hmr Hmpos.
    have [[Hz0l Hz0h] _] := proj1 (rawzic_uptoE _ _ _ _ _ _) Hz0.
    clear Hmem Hmr Hz0.
    have Hacross : (forall l, lo = WithTop.NotTop l -> l < 0) ->
                   (forall h, hi = WithTop.NotTop h -> 0 <= h) ->
      parts_ok (fst (dividend_parts_across r m Hm Hmpos lo hi))
        {[ z | z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) /\ z < 0 ]} /\
      parts_ok (snd (dividend_parts_across r m Hm Hmpos lo hi))
        {[ z | z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) /\ 0 <= z ]}.
    { move=> Hl Hh. rewrite /dividend_parts_across. cbn [fst snd].
      have Hhn := high_bound_reduce_z_le (-1) r m Hmpos.
      have Hhnr := high_bound_reduce_z_cong (-1) r m Hmpos.
      have Hhnl := fun z => high_bound_reduce_z_largest (-1) r m z Hmpos.
      have Hlp := low_bound_reduce_z_ge 0 r m Hmpos.
      have Hlpr := low_bound_reduce_z_cong 0 r m Hmpos.
      have Hlps := fun z => low_bound_reduce_z_smallest 0 r m z Hmpos.
      move: Hhn Hhnr Hhnl Hlp Hlpr Hlps.
      move: (high_bound_reduce_z (-1) r m Hmpos) (low_bound_reduce_z 0 r m Hmpos) => hn lp.
      move=> Hhn Hhnr Hhnl Hlp Hlpr Hlps.
      split.
      - apply: neg_part_ok.
        + lia.
        + by rewrite Z.opp_involutive.
        + move: Hbl; case: lo Hl {Hz0l} => [|l] //= Hl Hbl.
          have Hl0 := Hl l erefl.
          have := Hhnl l ltac:(lia) Hbl. lia.
        + case: hi Hh {Hbh Hz0h} => [|h] //= Hh. have := Hh h erefl. lia.
        + move=> z Hz _ Hr. rewrite Z.opp_involutive. apply: Hhnl => //; lia.
      - apply: pos_part_ok.
        + done.
        + done.
        + case: lo Hl {Hbl Hz0l} => [|l] //= Hl. have := Hl l erefl. lia.
        + move: Hbh; case: hi Hh {Hz0h} => [|h] //= Hh Hbh.
          have Hh0 := Hh h erefl.
          have := Hlps h Hh0 Hbh. lia.
        + move=> z Hz _ Hr. exact: Hlps. }
    have Hbelow : (forall l, lo = WithTop.NotTop l -> l < 0) ->
      parts_ok (fst (dividend_parts_below r m Hm Hmpos lo hi))
        {[ z | z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) /\ z < 0 ]} /\
      parts_ok (snd (dividend_parts_below r m Hm Hmpos lo hi))
        {[ z | z ∈ γ[rawzic] ((lo, hi), exist _ (r, m) Hm) /\ 0 <= z ]}.
    { move=> Hl. rewrite /dividend_parts_below.
      case Ehi : hi Hacross Hbh Hz0h => [|h] Hacross Hbh Hz0h.
      - by apply: Hacross.
      - case: (Z.ltb_spec h 0) => Hh; last by apply: Hacross => // h' [<-].
        split.
        + apply: neg_part_ok.
          * lia.
          * by rewrite Z.opp_involutive.
          * move: Hz0l; case: lo {Hl Hbl Hacross} => [|l] //=; cbn in Hz0h; lia.
          * cbn; lia.
          * move=> z Hz Hzh _. cbn in Hzh; lia.
        + move=> z [/rawzic_uptoE [[_ Hzh] _] Hz]. cbn in Hzh; lia. }
    case Elo : lo Hbl Hz0l Hbelow => [|l] Hbl Hz0l Hbelow; first by apply: Hbelow.
    case: (Z.leb_spec 0 l) => Hl; last by apply: Hbelow => l' [<-].
    split.
    + move=> z [/rawzic_uptoE [[Hzl _] _] Hz]. cbn in Hzl; lia.
    + apply: pos_part_ok.
      * done.
      * exact: Hbl.
      * cbn; lia.
      * move: Hz0h; case: hi {Hbh Hacross Hbelow} => [|h] //=; cbn in Hz0l; lia.
      * move=> z _ Hzl _. cbn in Hzl; lia.
  - (* a single member [r] *)
    have Hm0 : m = 0 by lia. subst m.
    have Hrz : forall z, z ∈ γ[rawzic] ((lo, hi), exist _ (r, 0) Hm) <-> z = r.
    { move=> z; rewrite !Hmem; split.
      - move=> [_ [k Hk]]; lia.
      - move=> ->. have [Hi [k Hk]] := proj1 (Hmem z0) Hz0.
        have Ez : z0 = r by lia. subst z0. split=> //; exists 0; lia. }
    rewrite /single_part.
    case: (Z.ltb_spec r 0) => Hr /=.
    + split.
      * split; first by split=> /=; [lia | split=> [_ //|n [<-]]; lia].
        move=> z; split.
        -- move=> [/Hrz -> _]; exists 0; split; [lia | split; [cbn; lia | cbn [part_neg part_base part_modulus part_steps]; ring]].
        -- move=> [j [Hj [/= HjJ Ez]]]. have Hj0 : j = 0 by lia. subst j z. cbn [part_neg part_base part_modulus part_steps].
           split; last lia. apply/Hrz; ring.
      * by move=> z [/Hrz -> Hz]; lia.
    + split.
      * by move=> z [/Hrz -> Hz]; lia.
      * split; first by split=> /=; [lia | split=> [_ //|n [<-]]; lia].
        move=> z; split.
        -- move=> [/Hrz -> _]; exists 0; split; [lia | split; [cbn; lia | cbn [part_neg part_base part_modulus part_steps]; ring]].
        -- move=> [j [Hj [/= HjJ Ez]]]. have Hj0 : j = 0 by lia. subst j z. cbn [part_neg part_base part_modulus part_steps].
           split; last lia. apply/Hrz; ring.
Qed.

Lemma dividend_piece_is_alpha (a2 : rawzic) (d : Z) (Hd : d <> 0) :
  MaximallyReduced (A:=rawzic) a2 ->
  IsAlpha (A:=cong) (dividend_piece (dividend_parts a2) d Hd)
    (collecting_quot (γ[rawzic] a2) {[ z | z = d ]}).
Proof.
  move=> Hmr.
  have [z0 Hz0] := rawzic_maximally_reduced_nonempty _ Hmr.
  have [Hn Hp] := dividend_parts_spec a2 Hmr.
  set N := {[ z | z ∈ γ[rawzic] a2 /\ z < 0 ]} in Hn.
  set P := {[ z | z ∈ γ[rawzic] a2 /\ 0 <= z ]} in Hp.
  have Hsplit : forall z, z ∈ collecting_quot (γ[rawzic] a2) {[ z | z = d ]} <->
      z ∈ collecting_quot N {[ z | z = d ]} \/ z ∈ collecting_quot P {[ z | z = d ]}.
  { move=> z; rewrite !collecting_quot_mem; split.
    - move=> [x [d' [Hx Hrest]]]. case: (Z_lt_le_dec x 0) => Hx0;
        [left | right]; by exists x, d'.
    - by move=> [] [x [d' [[Hx _] Hrest]]]; exists x, d'. }
  rewrite /dividend_piece.
  case: (dividend_parts a2) Hn Hp => [[n|] [p|]] /= Hn Hp.
  - apply: (is_alpha_join_split cong _ _ _ _ _ _
              (part_piece_is_alpha n d Hd N (proj1 Hn) (proj2 Hn))
              (part_piece_is_alpha p d Hd P (proj1 Hp) (proj2 Hp))).
    exact/propset_equiv_iff.
  - apply: IsAlpha_set_equiv (part_piece_is_alpha n d Hd N (proj1 Hn) (proj2 Hn)) => z.
    rewrite Hsplit; split; [by left | case=> // /collecting_quot_mem [x [_ [Hx _]]]].
    by case: (Hp x Hx).
  - apply: IsAlpha_set_equiv (part_piece_is_alpha p d Hd P (proj1 Hp) (proj2 Hp)) => z.
    rewrite Hsplit; split; [by right | case=> // /collecting_quot_mem [x [_ [Hx _]]]].
    by case: (Hn x Hx).
  - exfalso; case: (Z_lt_le_dec z0 0) => Hz; [exact: (Hn z0) | exact: (Hp z0)].
Qed.


(** ** The divisor walk.

    The invariant after visiting the divisors [X]: the accumulated
    congruence is the best abstraction of the quotients by [X], or nothing
    was accumulated and [X] holds no divisor at all. *)

Definition walk_inv (S2 : ℘ Z) (acc : option zcongruence) (X : ℘ Z) : Prop :=
  match acc with
  | None => forall z, z ∈ X -> z = 0
  | Some c => IsAlpha (A:=cong) c (collecting_quot S2 X)
  end.

Lemma walk_inv_add_zero (S2 : ℘ Z) (acc : option zcongruence) (X X' : ℘ Z) :
  (forall z, z ∈ X' <-> z ∈ X \/ z = 0) ->
  walk_inv S2 acc X -> walk_inv S2 acc X'.
Proof.
  move=> HX; case: acc => [c|] /=.
  - apply: IsAlpha_set_equiv => z; rewrite !collecting_quot_mem.
    split=> -[x [d [Hx [Hd [Hd0 Hq]]]]]; exists x, d; split=> //; split=> //.
    + by apply/HX; left.
    + by case/HX: Hd.
  - by move=> H0 z /HX [/H0|].
Qed.

(** A ⊤ found on part of the divisors is ⊤ on all of them. *)
Lemma walk_inv_top (S2 X Y : ℘ Z) (c : zcongruence) :
  IsAlpha (A:=cong) c (collecting_quot S2 X) -> snd (`c) = 1 ->
  (forall z, z ∈ X -> z ∈ Y) ->
  IsAlpha (A:=cong) c (collecting_quot S2 Y).
Proof.
  case: c => [[r g] Hg] /= Ha Hg1 HXY; subst g.
  apply: cong_is_alpha_intro => [z _|r' g' Hg' HS]; first exact: Z.divide_1_l.
  have Hsub : collecting_quot S2 X ⊆ γ[cong] (mk_cong r' g' Hg').
  { move=> z /collecting_quot_mem [x [d [Hx [Hd Hrest]]]].
    apply/cong_gammaE; apply: HS; apply/collecting_quot_mem.
    by exists x, d; split=> //; split=> //; apply: HXY. }
  by have := proj1 (Ha (mk_cong r' g' Hg')) Hsub; rewrite /= /order.
Qed.

Section DivisorWalk.
Variables (S2 : ℘ Z) (parts : option dividend_part * option dividend_part).
Hypothesis Hpiece : forall d (Hd : d <> 0),
  IsAlpha (A:=cong) (dividend_piece parts d Hd) (collecting_quot S2 {[ z | z = d ]}).

Lemma walk_inv_add_piece (acc : option zcongruence) (X X' : ℘ Z) (d : Z) (Hd : d <> 0) :
  (forall z, z ∈ X' <-> z ∈ X \/ z = d) ->
  walk_inv S2 acc X ->
  IsAlpha (A:=cong) (join_piece acc (dividend_piece parts d Hd)) (collecting_quot S2 X').
Proof using Hpiece.
  move=> HX.
  have Hp := Hpiece d Hd.
  case: acc => [c|] /= Hinv.
  - apply: (is_alpha_join_split cong c (dividend_piece parts d Hd) _ _ _ _ Hinv Hp).
    apply/propset_equiv_iff => z; rewrite !collecting_quot_mem; split.
    + move=> [x [d' [Hx [Hd' [Hd0 Hq]]]]].
      case/HX: Hd' => Hd'; [left|right]; by exists x, d'.
    + move=> [] [x [d' [Hx [Hd' [Hd0 Hq]]]]]; exists x, d'; split=> //; split=> //;
        apply/HX; by [left|right].
  - apply: IsAlpha_set_equiv Hp => z; rewrite !collecting_quot_mem.
    split=> -[x [d' [Hx [Hd' [Hd0 Hq]]]]]; exists x, d'; split=> //; split=> //.
    + by apply/HX; right.
    + by case/HX: Hd' => // /Hinv.
Qed.

Variables (l s : Z).

Definition visited (k : nat) : ℘ Z :=
  {[ z | exists j, (j < k)%nat /\ z = l + Z.of_nat j * s ]}.

Lemma visited_S (k : nat) (z : Z) :
  z ∈ visited (S k) <-> z ∈ visited k \/ z = l + Z.of_nat k * s.
Proof using.
  split.
  - move=> [j [Hj ->]]. case: (Nat.eq_dec j k) => [->|Hjk]; first by right.
    left; exists j; split=> //; lia.
  - move=> [[j [Hj ->]]|->]; [exists j | exists k]; split=> //; lia.
Qed.

Lemma visited_mono (k k' : nat) (z : Z) :
  (k <= k')%nat -> z ∈ visited k -> z ∈ visited k'.
Proof using. move=> Hk [j [Hj ->]]; exists j; split=> //; lia. Qed.

Variables (h : Z) (n : nat).
Hypothesis Hh : h = l + Z.of_nat (n - 1) * s.
Hypothesis Hstop : forall j, (j < n - 1)%nat -> l + Z.of_nat j * s <> h.

Lemma walk_stopped (f : InBits.t) (F : InBits.t -> divisor_walk -> divisor_walk)
    (w : divisor_walk) :
  walkingb w = true -> InBits.for_down_until f walkingb F w = w.
Proof using.
  move=> Hw; elim/InBits.ind: f => [//|f _].
  by rewrite InBits.for_down_until_succ Hw.
Qed.

Lemma walk_loop (f : nat) : forall (k : nat) (acc : option zcongruence),
  (k < n)%nat -> walk_inv S2 acc (visited k) ->
  let w := InBits.for_down_until (InBits.of_nat f) walkingb
             (fun _ => walk_step parts s h) (WalkAt (l + Z.of_nat k * s) acc) in
  (forall acc', w = Walked acc' -> walk_inv S2 acc' (visited n)) /\
  ((n - k <= f)%nat -> exists acc', w = Walked acc').
Proof using Hpiece Hh Hstop.
  elim: f => [|f IH] k acc Hk Hinv.
  - split=> [acc' //|Hf]; lia.
  - rewrite InBits.of_nat_S InBits.for_down_until_succ; cbn [walkingb].
    set t := l + Z.of_nat k * s.
    (* After [t], the walk continues from [walk_next] with the invariant
       extended to [visited (S k)]. *)
    have Hnext : forall acc'', walk_inv S2 acc'' (visited (S k)) ->
      let w := InBits.for_down_until (InBits.of_nat f) walkingb
                 (fun _ => walk_step parts s h) (walk_next s h t acc'') in
      (forall acc', w = Walked acc' -> walk_inv S2 acc' (visited n)) /\
      ((n - k <= S f)%nat -> exists acc', w = Walked acc').
    { move=> acc'' Hinv'' /=; rewrite /walk_next.
      case: (Z.eqb_spec t h) => Hth.
      - have Hkn : k = (n - 1)%nat.
        { case: (Nat.lt_ge_cases k (n - 1)) => Hlt; last lia.
          by have := Hstop k Hlt. }
        rewrite walk_stopped //.
        have -> : n = S k by lia.
        by split=> [acc' [<-] //|_]; exists acc''.
      - have Hk' : (S k < n)%nat.
        { case: (Nat.lt_ge_cases (S k) n) => Hlt //.
          exfalso; apply: Hth; rewrite /t Hh; have -> : k = (n - 1)%nat by lia. done. }
        have -> : t + s = l + Z.of_nat (S k) * s by rewrite /t; lia.
        have [IH1 IH2] := IH (S k) acc'' Hk' Hinv''.
        split=> // Hf; apply: IH2; lia. }
    rewrite /walk_step.
    case: (Z.eq_dec t 0) => [Ht0|Htn].
    + have HX : forall z, z ∈ visited (S k) <-> z ∈ visited k \/ z = 0
        by move=> z; rewrite visited_S -/t Ht0.
      have [H1 H2] := Hnext acc (walk_inv_add_zero S2 acc _ _ HX Hinv). by split.
    + have Hc := walk_inv_add_piece acc _ _ t Htn (visited_S k) Hinv.
      case: (Z.eqb_spec (snd (` (join_piece acc (dividend_piece parts t Htn)))) 1) => Htop.
      * rewrite walk_stopped //; split=> [acc' [<-]|_]; last by eexists.
        apply: (walk_inv_top S2 (visited (S k))) => // z; apply: visited_mono; lia.
      * have [H1 H2] := Hnext (Some (join_piece acc (dividend_piece parts t Htn))) Hc.
        by split.
Qed.

End DivisorWalk.

(** A reduced divisor with finite bounds is the progression [l, l+s, …, h]
    of its modulus [s], read off its bounds: they are members. *)
Lemma walk_divisor_set (a1 : rawzic) (l h : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  fst a1 = (WithTop.NotTop l, WithTop.NotTop h) ->
  let s := snd (proj1_sig (snd a1)) in
  exists n : nat, (0 < n)%nat /\ h = l + Z.of_nat (n - 1) * s /\
    (forall j, (j < n - 1)%nat -> l + Z.of_nat j * s <> h) /\
    (forall z, z ∈ γ[rawzic] a1 <-> exists j, (j < n)%nat /\ z = l + Z.of_nat j * s).
Proof.
  case: a1 => [i [[r s] Hs]] Hmr /= Hi; subst i.
  case: (Z.eq_dec s 0) => [Hs0|Hs0].
  - subst s.
    have Hsing : ZCongruence.is_singleton (exist _ (r, 0) Hs) = Some r by [].
    have [Hl Hh] : l = r /\ h = r.
    { by have [= -> ->] := maximally_reduced_singleton_itv _ _ r Hmr Hsing. }
    subst l h; exists 1%nat; split; first lia.
    split; first by cbn; lia.
    split; first lia.
    move=> z; rewrite (rawzic_gamma_finE r r r 0 Hs z); split.
    + move=> [Hz _]; exists 0%nat; split; [lia | cbn; lia].
    + move=> [j [Hj ->]]; split; first lia. by exists 0; lia.
  - have Hs' : 0 <= s := Hs.
    have Hspos : 0 < s by lia.
    have [Hlr Hhr] := maximally_reduced_bound_reduced _ _ r s Hs Hmr Hspos.
    rewrite /bound_reduced in Hlr Hhr.
    have [z Hz] := rawzic_maximally_reduced_nonempty _ Hmr.
    have [[Hlz Hzh] _] := proj1 (rawzic_gamma_finE l h r s Hs z) Hz.
    have [q Hq] : (s | h - l).
    { have -> : h - l = (h - r) - (l - r) by lia. exact: Z.divide_sub_r. }
    have Hq0 : 0 <= q by nia.
    exists (S (Z.to_nat q)); split; first lia.
    split; first by rewrite Nat.sub_succ Nat.sub_0_r Z2Nat.id //; lia.
    split; first by move=> j Hj; nia.
    move=> y; rewrite (rawzic_gamma_finE l h r s Hs y); split.
    + move=> [[Hly Hyh] Hy].
      have [t Ht] : (s | y - l).
      { have -> : y - l = (y - r) - (l - r) by lia. exact: Z.divide_sub_r. }
      have Ht0 : 0 <= t by nia.
      have Htq : t <= q by nia.
      exists (Z.to_nat t); split; first lia.
      rewrite Z2Nat.id //; lia.
    + move=> [j [Hj ->]]; split; first nia.
      have -> : l + Z.of_nat j * s - r = (l - r) + Z.of_nat j * s by lia.
      apply: Z.divide_add_r => //; exact: Z.divide_mul_r (Z.divide_refl s).
Qed.


(** An infinite divisor set holds a member beyond [|m|], which cannot
    divide [m ≠ 0]. *)
Lemma walk_divisor_unbounded (a1 : rawzic) (m : Z) :
  MaximallyReduced (A:=rawzic) a1 -> m <> 0 ->
  (forall d, d ∈ γ[rawzic] a1 -> d <> 0 -> (d | m)) ->
  exists l h, fst a1 = (WithTop.NotTop l, WithTop.NotTop h).
Proof.
  case: a1 => [[lo hi] [[r s] Hs]] Hmr Hm Hall /=.
  have [z Hz] := rawzic_maximally_reduced_nonempty _ Hmr.
  have Hfar : forall y, y ∈ γ[rawzic] ((lo, hi), exist _ (r, s) Hs) ->
      Z.abs m < Z.abs y -> False.
  { move=> y Hy Hmy.
    have Hy0 : y <> 0 by lia.
    have Hd : (Z.abs y | Z.abs m)
      by apply/Z.divide_abs_l; apply/Z.divide_abs_r; exact: Hall y Hy Hy0.
    have := Z.divide_pos_le _ _ (proj2 (Z.abs_pos m) Hm) Hd; lia. }
  case: (Z.eq_dec s 0) => [Hs0|Hs0].
  - subst s.
    have Hsing : ZCongruence.is_singleton (exist _ (r, 0) Hs) = Some r by [].
    have -> := maximally_reduced_singleton_itv _ _ r Hmr Hsing.
    by exists r, r.
  - have Hs' : 0 <= s := Hs.
    have Hspos : 0 < s by lia.
    have [[Hzl Hzh] Hzc] := proj1 (rawzic_gammaE _ z) Hz.
    set k := Z.abs m + Z.abs z + 1.
    clear Hall; cbn [snd] in Hzc; case: lo hi Hmr Hz Hzl Hzh Hfar => [|l] [|h] Hmr Hz Hzl Hzh Hfar.
    + exfalso; apply: (Hfar (z + k * s)); last nia.
      apply/rawzic_gammaE; split; first by split.
      move: Hzc; rewrite !ZCongruenceTheory.cong_gammaE /= => Hzc.
      have -> : z + k * s - r = (z - r) + k * s by lia.
      apply: Z.divide_add_r => //; exact: Z.divide_mul_r (Z.divide_refl s).
    + exfalso; apply: (Hfar (z - k * s)); last nia.
      apply/rawzic_gammaE; split.
      * split; first done.
        have Hzh' : z <= h by exact: Hzh.
        by unfold_set; cbn; nia.
      * move: Hzc; rewrite !ZCongruenceTheory.cong_gammaE /= => Hzc.
        have -> : z - k * s - r = (z - r) - k * s by lia.
        apply: Z.divide_sub_r => //; exact: Z.divide_mul_r (Z.divide_refl s).
    + exfalso; apply: (Hfar (z + k * s)); last nia.
      apply/rawzic_gammaE; split.
      * split; last done.
        have Hzl' : l <= z by exact: Hzl.
        by unfold_set; cbn; nia.
      * move: Hzc; rewrite !ZCongruenceTheory.cong_gammaE /= => Hzc.
        have -> : z + k * s - r = (z - r) + k * s by lia.
        apply: Z.divide_add_r => //; exact: Z.divide_mul_r (Z.divide_refl s).
    + by exists l, h.
Qed.



Lemma walk_fuelE (m : Z) :
  InBits.to_Z (walk_fuel m) = 4 * InBits.to_Z (ZInBits.numbits m) + 1 + 64.
Proof. rewrite /walk_fuel /walk_budget; lia. Qed.

(** A completed walk is the best abstraction of the quotient set. *)
Lemma divisor_walk_cong_is_alpha (a1 : rawzic) (S2 : ℘ Z)
    (parts : option dividend_part * option dividend_part) (m : Z) (c : zcongruence) :
  MaximallyReduced (A:=rawzic) a1 ->
  (forall d (Hd : d <> 0),
     IsAlpha (A:=cong) (dividend_piece parts d Hd) (collecting_quot S2 {[ z | z = d ]})) ->
  divisor_walk_cong parts m a1 = Some c ->
  IsAlpha (A:=cong) c (collecting_quot S2 (γ[rawzic] a1)).
Proof.
  move=> Hmr Hpiece.
  case: a1 Hmr => [[[|l] [|h]] c1] Hmr //=.
  have [n [Hn [Hh [Hstop Hset]]]] := walk_divisor_set _ l h Hmr eq_refl.
  set s := snd (proj1_sig c1) in Hh Hstop Hset *.
  have [H1 _] := walk_loop S2 parts Hpiece l s h n Hh Hstop
                   (InBits.to_nat (walk_fuel m)) 0 None Hn
                   ltac:(by move=> z [j [Hj _]]; lia).
  rewrite InBits.of_nat_to_nat /= Z.add_0_r in H1.
  case E : (InBits.for_down_until _ _ _ _) => [|acc] //= Hacc; subst acc.
  have := H1 _ E => /=.
  apply: IsAlpha_set_equiv => z; rewrite !collecting_quot_mem.
  by split=> -[x [d [Hx [Hd Hq]]]]; exists x, d; split=> //; split=> //; apply/Hset.
Qed.

(** The walk completes when the fuel covers the divisor's members. *)
Lemma divisor_walk_cong_complete (a1 : rawzic) (S2 : ℘ Z)
    (parts : option dividend_part * option dividend_part) (m l h d0 : Z) (n : nat) :
  MaximallyReduced (A:=rawzic) a1 ->
  (forall d (Hd : d <> 0),
     IsAlpha (A:=cong) (dividend_piece parts d Hd) (collecting_quot S2 {[ z | z = d ]})) ->
  fst a1 = (WithTop.NotTop l, WithTop.NotTop h) ->
  let s := snd (proj1_sig (snd a1)) in
  h = l + Z.of_nat (n - 1) * s ->
  (forall j, (j < n - 1)%nat -> l + Z.of_nat j * s <> h) ->
  (forall z, z ∈ γ[rawzic] a1 <-> exists j, (j < n)%nat /\ z = l + Z.of_nat j * s) ->
  (0 < n)%nat -> (n <= InBits.to_nat (walk_fuel m))%nat ->
  d0 ∈ γ[rawzic] a1 -> d0 <> 0 ->
  exists c, divisor_walk_cong parts m a1 = Some c.
Proof.
  move=> Hmr Hpiece Hi s Hh Hstop Hset Hn Hbound Hd0 Hd0nz.
  have [H1 H2] := walk_loop S2 parts Hpiece l s h n Hh Hstop
                   (InBits.to_nat (walk_fuel m)) 0 None Hn
                   ltac:(by move=> z [j [Hj _]]; lia).
  rewrite InBits.of_nat_to_nat /= Z.add_0_r in H1 H2.
  have [acc Hacc] := H2 ltac:(lia).
  have Hinv := H1 acc Hacc.
  case: acc Hacc Hinv => [c|] Hacc Hinv.
  - exists c.
    have Hdw : forall a : rawzic, fst a = (WithTop.NotTop l, WithTop.NotTop h) ->
        divisor_walk_cong parts m a =
        match InBits.for_down_until (walk_fuel m) walkingb
                (fun _ => walk_step parts (snd (proj1_sig (snd a))) h) (WalkAt l None) with
        | Walked acc => acc
        | WalkAt _ _ => None
        end.
    { by move=> [i c1] /= ->. }
    by rewrite (Hdw a1 Hi) -/s Hacc.
  - exfalso; apply: Hd0nz; apply: Hinv; exact/Hset.
Qed.

(** When every nonzero divisor divides the dividend's modulus [m ≠ 0], the
    divisor is a progression of divisors of [m], short enough for the fuel
    ([progression_divisors_bound]). *)
Lemma divisor_walk_cong_complete_divides (a1 : rawzic) (S2 : ℘ Z)
    (parts : option dividend_part * option dividend_part) (m d0 : Z) :
  MaximallyReduced (A:=rawzic) a1 -> m <> 0 ->
  (forall d (Hd : d <> 0),
     IsAlpha (A:=cong) (dividend_piece parts d Hd) (collecting_quot S2 {[ z | z = d ]})) ->
  d0 ∈ γ[rawzic] a1 -> d0 <> 0 ->
  (forall d, d ∈ γ[rawzic] a1 -> d <> 0 -> (d | m)) ->
  exists c, divisor_walk_cong parts m a1 = Some c.
Proof.
  move=> Hmr Hm0 Hpiece Hd0 Hd0nz Hall.
  have [l [h Hi]] := walk_divisor_unbounded a1 m Hmr Hm0 Hall.
  have [n [Hn [Hh [Hstop Hset]]]] := walk_divisor_set _ l h Hmr Hi.
  move: Hh Hstop Hset; set s := snd (proj1_sig (snd a1)) => Hh Hstop Hset.
  apply: (divisor_walk_cong_complete a1 S2 parts m l h d0 n Hmr Hpiece Hi Hh Hstop Hset Hn)
    => //.
  have Hs : 0 < s \/ n = 1%nat.
  { case: (Nat.eq_dec n 1) => [|Hn1]; [by right | left].
    have Hs0 : 0 <= s := proj2_sig (snd a1).
    have := Hstop 0%nat ltac:(lia); rewrite Hh. nia. }
  have Hz : Z.of_nat n <= InBits.to_Z (walk_fuel m).
  { rewrite walk_fuelE.
    have := InBits.to_Z_nonneg (ZInBits.numbits m).
    case: Hs => [Hs|->]; last lia.
    have := progression_divisors_bound l s m n Hs Hm0
              (fun k Hk Hk0 => Hall _ (proj2 (Hset _) (ex_intro _ k (conj Hk erefl))) Hk0).
    lia. }
  rewrite InBits.to_ZE in Hz; lia.
Qed.

(** A constant divisor is a walk of one step. *)
Lemma divisor_walk_cong_complete_const (a1 : rawzic) (S2 : ℘ Z)
    (parts : option dividend_part * option dividend_part) (m d : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  (forall d (Hd : d <> 0),
     IsAlpha (A:=cong) (dividend_piece parts d Hd) (collecting_quot S2 {[ z | z = d ]})) ->
  ZInterval.is_singleton (fst a1) = Some d -> d <> 0 ->
  exists c, divisor_walk_cong parts m a1 = Some c.
Proof.
  move=> Hmr Hpiece Hsing Hd.
  have [z1 Hz1] := rawzic_maximally_reduced_nonempty _ Hmr.
  have HS1 := const_divisor_set a1 d z1 Hsing Hz1.
  have Hi : fst a1 = (WithTop.NotTop d, WithTop.NotTop d).
  { move: Hsing; case: a1 {Hmr Hpiece Hz1 HS1} => [[[|l] [|h]] c] //=.
    by case: (Z.eqb_spec l h) => // <- [<-]. }
  have [n [Hn [Hh [Hstop Hset]]]] := walk_divisor_set _ d d Hmr Hi.
  move: Hh Hstop Hset; set s := snd (proj1_sig (snd a1)) => Hh Hstop Hset.
  apply: (divisor_walk_cong_complete a1 S2 parts m d d d n Hmr Hpiece Hi Hh Hstop Hset Hn)
    => //; last exact/HS1.
  have Hn1 : n = 1%nat.
  { case: (Nat.lt_ge_cases n 2) => Hn2; first lia.
    have Hd1 : d + Z.of_nat 1 * s ∈ γ[rawzic] a1
      by apply/Hset; exists 1%nat; split; [lia | done].
    move: (proj1 (HS1 _) Hd1) (Hstop 0%nat ltac:(lia)) => Hds Hst.
    have Hs0 : s = 0 by lia.
    exfalso; apply: Hst; rewrite Hh Hs0; ring. }
  have := walk_fuelE m; have := InBits.to_Z_nonneg (ZInBits.numbits m).
  rewrite InBits.to_ZE; lia.
Qed.

(** The congruence component: the walk where it completes. *)
Lemma quot_cong_unopt_walked (a2 a1 : ZIntervalCongruence.t) (c : zcongruence) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  divisor_walk_cong (dividend_parts a2) (snd (proj1_sig (snd a2))) a1 = Some c ->
  quot_cong_unopt a2 a1 = c /\
  IsAlpha (A:=cong) c (collecting_quot (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> Hmr2 Hmr Hw. rewrite /quot_cong_unopt Hw; split=> //.
  apply: (divisor_walk_cong_is_alpha a1 _ _ _ c Hmr _ Hw) => d Hd.
  exact: dividend_piece_is_alpha a2 d Hd Hmr2.
Qed.

(** Stated on [nbzic] operands: maximal reduction is their carrier proof. *)
Lemma quot_raw_best_walked (x y : nbzic) (d0 : Z) (c : zcongruence) :
  d0 ∈ γ[rawzic] (rd_car y) -> d0 <> 0 ->
  divisor_walk_cong (dividend_parts (rd_car x)) (snd (proj1_sig (snd (rd_car x)))) (rd_car y)
    = Some c ->
  IsAlpha (A:=rawzic) (quot_raw (rd_car x) (rd_car y))
    (collecting_quot (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hd0 Hd0nz Hw.
  have [z2 Hz2] := nb_nonempty x.
  have [Ec Hc] := quot_cong_unopt_walked _ _ c (nb_maximally_reduced x) (nb_maximally_reduced y) Hw.
  apply/(rawzic_is_alpha_split (quot_itv_envelope (rd_car x) (rd_car y))
           (quot_cong_unopt (rd_car x) (rd_car y)) _).
  split; last by rewrite Ec.
  exact: (quot_itv_envelope_alpha_complete (rd_car x) (rd_car y) _ d0
            (ex_intro _ z2 Hz2) (nb_itv_is_alpha x) Hd0 Hd0nz).
Qed.


Lemma quot_raw_best (x y : nbzic) (d0 : Z) :
  snd (proj1_sig (snd (rd_car x))) <> 0 ->
  d0 ∈ γ[rawzic] (rd_car y) -> d0 <> 0 ->
  (forall d, d ∈ γ[rawzic] (rd_car y) -> d <> 0 ->
     (d | snd (proj1_sig (snd (rd_car x))))) ->
  IsAlpha (A:=rawzic) (quot_raw (rd_car x) (rd_car y))
    (collecting_quot (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hm Hd0 Hd0nz Hall.
  have [c Hw] := divisor_walk_cong_complete_divides (rd_car y) _ _ _ d0
                   (nb_maximally_reduced y) Hm
                   (fun d Hd => dividend_piece_is_alpha _ d Hd (nb_maximally_reduced x)) Hd0 Hd0nz Hall.
  exact: quot_raw_best_walked x y d0 c Hd0 Hd0nz Hw.
Qed.

Lemma quot_raw_best_const (x y : nbzic) (d : Z) :
  ZInterval.is_singleton (fst (rd_car y)) = Some d -> d <> 0 ->
  IsAlpha (A:=rawzic) (quot_raw (rd_car x) (rd_car y))
    (collecting_quot (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hsing Hd.
  have [z1 Hz1] := nb_nonempty y.
  have HS1 := const_divisor_set (rd_car y) d z1 Hsing Hz1.
  have [c Hw] := divisor_walk_cong_complete_const (rd_car y) _ _
                   (snd (proj1_sig (snd (rd_car x)))) d (nb_maximally_reduced y)
                   (fun d Hd => dividend_piece_is_alpha _ d Hd (nb_maximally_reduced x)) Hsing Hd.
  exact: quot_raw_best_walked x y d c (proj2 (HS1 d) erefl) Hd Hw.
Qed.

(** * The product transfer function [quot_final].

    Sound on all inputs. The congruence component is best where the
    divisor walk completes; elsewhere it falls back on [cong_quot], best
    for [γ] of the two congruences, which is strictly larger than the
    interval ∩ congruence sets this product concretizes to. *)

Lemma quot_final_sound (x y : nbzic) :
  Overapproximates (A:=zic) (quot_final x y)
    (collecting_quot (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> c Hc.
  rewrite !nb_gamma_car in Hc.
  have [c2 [c1 [Hc2 [Hc1 [Hc1nz Heq]]]]] := Hc.
  rewrite /quot_final.
  have [_ Hsub] := reduce_zic_gamma (quot_raw (rd_car x) (rd_car y)).
  apply: (Hsub c); split.
  - (* interval: soundness is the [Overapproximates] half of bestness *)
    have Hitv := quot_itv_envelope_alpha_complete (rd_car x) (rd_car y)
                   (γ[rawzic] (rd_car x)) c1 (ex_intro _ c2 Hc2)
                   (nb_itv_is_alpha x) Hc1 Hc1nz.
    exact: (is_alpha_overapproximates _ _ Hitv c Hc).
  - (* congruence: best where the constant-divisor rule fires, else
       [cong_quot], which is sound on the larger congruence-only sets *)
    have Hfallback : c ∈ γ[cong] (quot_cong (snd (rd_car x)) (snd (rd_car y))).
    { have Hcong : c ∈ collecting_quot
                         (γ[cong] (snd (rd_car x))) (γ[cong] (snd (rd_car y))).
      { exists c2, c1; split; last split; last split => //;
          [exact: gamma_snd_cong Hc2 | exact: gamma_snd_cong Hc1]. }
      have Hbest := cong_quot_best (snd (rd_car x)) (snd (rd_car y)).
      have Hover := best_abstraction_overapproximates (A:=WithBottom.ad cong)
                      _ _ (BestAbstraction:=Hbest).
      move: (Hover c Hcong); rewrite /quot_cong.
      rewrite /ZCongruenceOps.cong_quot.
      by case: (ZCongruenceOps.Private.cong_quot (snd (rd_car x)) (snd (rd_car y))). }
    case Hw : (divisor_walk_cong (dividend_parts (rd_car x))
                 (snd (proj1_sig (snd (rd_car x)))) (rd_car y)) => [c'|];
      last by rewrite /quot_cong_unopt Hw.
    have [-> Halpha] := quot_cong_unopt_walked _ _ c' (nb_maximally_reduced x) (nb_maximally_reduced y) Hw.
    exact: (is_alpha_overapproximates _ _ Halpha c Hc).
Qed.

(** * What the congruence buys, computed.

    Dividend [[0,10] ∩ 5Z = {0,5,10}], divisor [[-3,3] ∩ (1+4Z) = {-3,1}].
    The two halves [reduce] to the singletons [{-3}] and [{1}] — the
    extremal divisor of each sign — and the envelope is [[-3,10]], which
    is [α] of [{0,-1,-3} ∪ {0,5,10}].

    Keep the same interval divisor and weaken its congruence to top, and
    the answer degrades to [[-10,10]]: an interval alone can only claim
    that the divisors nearest zero are ∓1. *)
Example quot_itv_envelope_cong_sharpens :
  quot_itv_envelope ((WithTop.NotTop 0, WithTop.NotTop 10), mk_cong 0 5 ltac:(lia))
                    ((WithTop.NotTop (-3), WithTop.NotTop 3), mk_cong 1 4 ltac:(lia))
  = (WithTop.NotTop (-3), WithTop.NotTop 10).
Proof. by []. Qed.

Example quot_itv_envelope_interval_only :
  quot_itv_envelope ((WithTop.NotTop 0, WithTop.NotTop 10), mk_cong 0 5 ltac:(lia))
                    ((WithTop.NotTop (-3), WithTop.NotTop 3), mk_cong 0 1 Z.le_0_1)
  = (WithTop.NotTop (-10), WithTop.NotTop 10).
Proof. by []. Qed.

(** * Lifting to [quot_final] : [nbzic -> nbzic -> zic].

    [quot_raw] is best for the collecting set, hence maximally reduced,
    so [reduce_zic] cannot lose anything — but the two live in
    different domains ([rawzic] and [zic]) and the optimality has
    to hop between them. It does so through the shared raw carrier: an
    over-approximating [zic] element *is* an over-approximating
    [rawzic] element, [quot_raw]'s optimality applies there, and
    [sound_order] turns the resulting ⊑ into the γ-inclusion
    [reduce_zic_best] wants. *)

Lemma quot_final_best_of_raw (x y : nbzic) :
  IsAlpha (A:=rawzic) (quot_raw (rd_car x) (rd_car y))
    (collecting_quot (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))) ->
  BestAbstraction (A:=zic) (quot_final x y)
    (collecting_quot (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> Hraw.
  rewrite !nb_gamma_car /quot_final.
  have [Hover Hopt] := proj1 (best_abstraction_iff _ _)
                         (reduce_zic_best (quot_raw (rd_car x) (rd_car y))).
  apply/best_abstraction_iff; split.
  - move=> c Hc; apply: Hover; exact: (is_alpha_overapproximates _ _ Hraw c Hc).
  - move=> a' Ha'.
    have Hsub : collecting_quot (γ[rawzic] (rd_car x))
                                (γ[rawzic] (rd_car y))
                ⊆ γ[rawzic] (zic_car a').
    { move=> w Hw; rewrite -(zic_gamma_car a'); exact: Ha' w Hw. }
    have Hle := proj1 (Hraw (zic_car a')) Hsub.
    have Hγ : γ[rawzic] (quot_raw (rd_car x) (rd_car y))
              ⊆ γ[rawzic] (zic_car a') := sound_order _ _ Hle.
    apply: Hopt => c Hc; rewrite (zic_gamma_car a'); exact: Hγ c Hc.
Qed.

(** Best wherever the walk completes; it does when every nonzero divisor
    divides the dividend's modulus, and on a constant divisor. *)
Lemma quot_final_best_walked (x y : nbzic) (d0 : Z) (c : zcongruence) :
  d0 ∈ γ[nbzic] y -> d0 <> 0 ->
  divisor_walk_cong (dividend_parts (rd_car x)) (snd (proj1_sig (snd (rd_car x)))) (rd_car y)
    = Some c ->
  BestAbstraction (A:=zic) (quot_final x y)
    (collecting_quot (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  rewrite nb_gamma_car => Hd0 Hd0nz Hw.
  exact/quot_final_best_of_raw/(quot_raw_best_walked x y d0 c Hd0 Hd0nz Hw).
Qed.

Lemma quot_final_best (x y : nbzic) (d0 : Z) :
  snd (proj1_sig (snd (rd_car x))) <> 0 ->
  d0 ∈ γ[nbzic] y -> d0 <> 0 ->
  (forall d, d ∈ γ[nbzic] y -> d <> 0 -> (d | snd (proj1_sig (snd (rd_car x))))) ->
  BestAbstraction (A:=zic) (quot_final x y)
    (collecting_quot (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  rewrite !nb_gamma_car => Hm Hd0 Hd0nz Hall.
  exact/quot_final_best_of_raw/(quot_raw_best x y d0 Hm Hd0 Hd0nz Hall).
Qed.

Lemma quot_final_best_const (x y : nbzic) (d : Z) :
  ZInterval.is_singleton (fst (rd_car y)) = Some d -> d <> 0 ->
  BestAbstraction (A:=zic) (quot_final x y)
    (collecting_quot (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> Hsing Hd.
  exact/quot_final_best_of_raw/(quot_raw_best_const x y d Hsing Hd).
Qed.
