(* QuotTheory.v - [Z.quot] (truncating division) transfer function for the
   ZIntervalCongruence single-value abstraction.

   STATUS:
   - interval component *best* on every input with a nonzero divisor
     ([quot_itv_envelope_alpha]), with the dividend's operand set left
     universally quantified;
   - product sound on all inputs ([quot_final_sound]);
   - product *best* — both components — when the divisor is a nonzero
     constant dividing the dividend's modulus and the dividend has a
     definite sign ([quot_final_best_const], via [quot_raw_best_const]).
     That constant-divisor case is *closed*; nothing below is missing for
     it.

   What remains open is only the congruence component *outside* that
   case — non-constant divisors, and a constant divisor that does not
   divide the modulus. It is not a missing rule in [cong_quot], which is
   already best for its own domain: γ of a congruence is a two-sided
   progression, always crossing zero, and truncation there really does
   collapse the quotient's modulus to 1. What the product adds is the
   interval's sign information, and that is exactly what
   [ZCongruence.QuotTheory.cong_quot_const_sign_alpha_complete] takes as
   a hypothesis. The conjecture for the open cases is that the fallback
   ⊤ is genuinely best; for a constant divisor not dividing the modulus
   that is best only once the dividend progression is long enough to
   wrap, so the dividend's interval width enters.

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
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.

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
  have Hnb : non_bottom i := non_bottom_of_alpha i S c Ha Hc.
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
  have Hnb : non_bottom i := non_bottom_of_alpha i S c Ha Hc.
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
  IsAlpha (A:=itv) (interval_quot i2 i1) (collecting_quot S2 S1).
Proof.
  move=> Hnb2 Hex2 Hex1 Hneg Ha2 Ha1.
  have [c1 Hc1] := Hex1.
  have [nn [Hnn Hcd]] := classify_divisor_high_neg i1
                           (alpha_neg_high_neg _ _ c1 Ha1 Hc1 Hneg).
  have Ha1' : IsAlpha (A:=itv) (`nn) S1 by rewrite Hnn.
  rewrite (interval_quot_unopt_eq i2 i1 Hnb2) /interval_quot_unopt /itv_divisor_snap Hcd.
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
  IsAlpha (A:=itv) (interval_quot i2 i1) (collecting_quot S2 S1).
Proof.
  move=> Hnb2 Hex2 Hex1 Hpos Ha2 Ha1.
  have [c1 Hc1] := Hex1.
  have [pp [Hpp Hcd]] := classify_divisor_low_pos i1
                           (alpha_pos_low_pos _ _ c1 Ha1 Hc1 Hpos).
  have Ha1' : IsAlpha (A:=itv) (`pp) S1 by rewrite Hpp.
  rewrite (interval_quot_unopt_eq i2 i1 Hnb2) /interval_quot_unopt /itv_divisor_snap Hcd.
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
  have Hnb2 : non_bottom i2 := non_bottom_of_alpha i2 S2 c2 Ha2 Hc2.
  have Hnb1 : non_bottom ih := non_bottom_of_alpha ih S1 c1 Ha1 Hc1.
  rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|H]; last first.
  - by move: (introT (non_bottombP ih) Hnb1); rewrite H.
  - exact: (interval_quot_neg_div_alpha_complete i2
              (exist _ ih (non_bottomb_non_bottom ih H)) S2 S1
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
  have Hnb2 : non_bottom i2 := non_bottom_of_alpha i2 S2 c2 Ha2 Hc2.
  have Hnb1 : non_bottom ih := non_bottom_of_alpha ih S1 c1 Ha1 Hc1.
  rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|H]; last first.
  - by move: (introT (non_bottombP ih) Hnb1); rewrite H.
  - exact: (interval_quot_pos_div_alpha_complete i2
              (exist _ ih (non_bottomb_non_bottom ih H)) S2 S1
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
  γ[collapsbot_rawzic] (divisor_strictly_negative_half a1) ⊆⊇
  {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}.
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
  γ[collapsbot_rawzic] (divisor_strictly_positive_half a1) ⊆⊇
  {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}.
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
  z ∈ γ[collapsbot_rawzic] (divisor_strictly_negative_half a1) <->
  z ∈ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}.
Proof. exact: (proj1 (propset_equiv_iff _ _) (divisor_strictly_negative_half_gamma a1) z). Qed.

Lemma divisor_strictly_positive_half_mem (a1 : ZIntervalCongruence.t) (z : Z) :
  z ∈ γ[collapsbot_rawzic] (divisor_strictly_positive_half a1) <->
  z ∈ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}.
Proof. exact: (proj1 (propset_equiv_iff _ _) (divisor_strictly_positive_half_gamma a1) z). Qed.

(** The interval component of a half is the best interval abstraction of
    that half of the divisor's concretization: [reduce] is maximally
    reduced, and [collapsbot_rawzic_is_alpha_split] projects the product statement onto
    the interval. This is the step a plain interval cannot take. *)
Lemma divisor_strictly_negative_half_alpha (a1 : ZIntervalCongruence.t) (c1 : Z) :
  c1 ∈ γ[collapsbot_rawzic] a1 -> c1 < 0 ->
  IsAlpha (A:=itv) (fst (divisor_strictly_negative_half a1))
    {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}.
Proof.
  move=> Hc1 Hneg.
  have Hne : exists z, z ∈ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}
    by exists c1; split.
  have Halpha : IsAlpha (A:=collapsbot_rawzic) (divisor_strictly_negative_half a1)
                  {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}.
  { apply: (is_alpha_set_equiv _
              (γ[collapsbot_rawzic] (divisor_strictly_negative_half a1)));
      first exact: divisor_strictly_negative_half_gamma.
    apply/is_alpha_iff_best_abstraction; exact: reduce_maximally_reduced. }
  move: Halpha; case E : (divisor_strictly_negative_half a1) => [i c] Halpha.
  by have [Hi _] := proj1 (collapsbot_rawzic_is_alpha_split i c _ Hne) Halpha.
Qed.

Lemma divisor_strictly_positive_half_alpha (a1 : ZIntervalCongruence.t) (c1 : Z) :
  c1 ∈ γ[collapsbot_rawzic] a1 -> 0 < c1 ->
  IsAlpha (A:=itv) (fst (divisor_strictly_positive_half a1))
    {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}.
Proof.
  move=> Hc1 Hpos.
  have Hne : exists z, z ∈ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}
    by exists c1; split.
  have Halpha : IsAlpha (A:=collapsbot_rawzic) (divisor_strictly_positive_half a1)
                  {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}.
  { apply: (is_alpha_set_equiv _
              (γ[collapsbot_rawzic] (divisor_strictly_positive_half a1)));
      first exact: divisor_strictly_positive_half_gamma.
    apply/is_alpha_iff_best_abstraction; exact: reduce_maximally_reduced. }
  move: Halpha; case E : (divisor_strictly_positive_half a1) => [i c] Halpha.
  by have [Hi _] := proj1 (collapsbot_rawzic_is_alpha_split i c _ Hne) Halpha.
Qed.

(** A [reduce]d element is γ-empty exactly when its interval component is:
    [reduce]'s output is either γ-non-empty or [is_bottom]
    ([reduce_reduced_shape]), and [is_bottom] is a γ-empty interval. So the
    [non_bottomb] test in [quot_itv_envelope] decides whether that sign
    half of the divisor exists. *)
Lemma reduced_non_bottomb_nonempty (p : collapsbot_rawzic) :
  non_bottomb (fst (reduce p)) = true ->
  exists z, z ∈ γ[collapsbot_rawzic] (reduce p).
Proof.
  move=> H.
  case: (reduced_shape_nonempty_or_bottom (reduce p) (reduce_reduced_shape p))
    => [Hne|Hbot]; first exact: Hne.
  exfalso; move: Hbot H; case: (reduce p) => [i c] /= Hbot H.
  exact: (Hbot (elimT (non_bottombP i) H)).
Qed.

Lemma reduced_bottomb_empty (p : collapsbot_rawzic) (z : Z) :
  non_bottomb (fst (reduce p)) = false ->
  z ∈ γ[collapsbot_rawzic] (reduce p) -> False.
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
    - each half of the divisor is best-abstracted by [divisor_*_half_alpha],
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
  exact: (alpha_neg_high_neg _ _ z (divisor_strictly_negative_half_alpha a1 z HzS Hzneg) HzN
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
  exact: (alpha_pos_low_pos _ _ z (divisor_strictly_positive_half_alpha a1 z HzS Hzpos) HzP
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
  split; [exact: non_bottomb_non_bottom | exact: divisor_strictly_negative_half_high_neg].
Qed.
Next Obligation.
  split; [exact: non_bottomb_non_bottom | exact: divisor_strictly_positive_half_low_pos].
Qed.
Next Obligation.
  split; [exact: non_bottomb_non_bottom | exact: divisor_strictly_negative_half_high_neg].
Qed.
Next Obligation.
  split; [exact: non_bottomb_non_bottom | exact: divisor_strictly_positive_half_low_pos].
Qed.

(** The product discharges [divisor_snap_alpha], stated on the divisor's
    *non-zero* part.  That restriction is not slack: [interval_quot_unopt]'s
    sign-definite branches abstract only the values of that sign, and a divisor
    like [{-3, 0}] has no positive half at all — it is [SnapNeg], and [-3,-3]
    is the best abstraction of its non-zero part, not of the whole.  The
    quotient does not notice, [collecting_quot] having discarded the zero
    divisors already ([collecting_quot_restrict_equiv]). *)
Local Lemma pequiv_sym (A B : ℘ Z) : A ⊆⊇ B -> B ⊆⊇ A.
Proof. by move=> [H1 H2]; split. Qed.

Lemma zic_divisor_snap_alpha (a1 : ZIntervalCongruence.t) :
  divisor_snap_alpha (zic_divisor_snap a1)
    {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z <> 0 ]}.
Proof.
  set S1 := {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z <> 0 ]}.
  have HN : {[ z | z ∈ S1 /\ z < 0 ]} ⊆⊇
            {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}.
  { split=> z Hz.
    - by move: Hz => [[Hg _] Hlt]; split.
    - by move: Hz => [Hg Hlt]; split; [split=> //; lia | ]. }
  have HP : {[ z | z ∈ S1 /\ 0 < z ]} ⊆⊇
            {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}.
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
    + apply: (is_alpha_set_equiv _ _ _ (pequiv_sym _ _ HN)).
      exact: (divisor_strictly_negative_half_alpha a1 zn HznS Hznneg).
    + apply: (is_alpha_set_equiv _ _ _ (pequiv_sym _ _ HP)).
      exact: (divisor_strictly_positive_half_alpha a1 zp HzpS Hzppos).
  - (* no positive divisor: the non-zero part is the negative half *)
    have [zn Hzn] := reduced_non_bottomb_nonempty _ Hn.
    have [HznS Hznneg] := (divisor_strictly_negative_half_mem a1 zn).1 Hzn.
    have Heq : S1 ⊆⊇ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}.
    { split=> z Hz.
      - move: Hz => [Hg Hnz]; split=> //.
        case: (Z.lt_total z 0) => [//|[Hz0|Hgt]]; first by exfalso; apply: Hnz.
        by exfalso; apply: (reduced_bottomb_empty _ z Hp);
           apply/(divisor_strictly_positive_half_mem a1 z); split.
      - by move: Hz => [Hg Hlt]; split=> //; lia. }
    split; first by exists zn; apply: (proj2 Heq); split.
    apply: (is_alpha_set_equiv _ _ _ (pequiv_sym _ _ Heq)).
    exact: (divisor_strictly_negative_half_alpha a1 zn HznS Hznneg).
  - (* no negative divisor: symmetric *)
    have [zp Hzp] := reduced_non_bottomb_nonempty _ Hp.
    have [HzpS Hzppos] := (divisor_strictly_positive_half_mem a1 zp).1 Hzp.
    have Heq : S1 ⊆⊇ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}.
    { split=> z Hz.
      - move: Hz => [Hg Hnz]; split=> //.
        case: (Z.lt_total z 0) => [Hlt|[Hz0|//]]; last by exfalso; apply: Hnz.
        by exfalso; apply: (reduced_bottomb_empty _ z Hn);
           apply/(divisor_strictly_negative_half_mem a1 z); split.
      - by move: Hz => [Hg Hlt]; split=> //; lia. }
    split; first by exists zp; apply: (proj2 Heq); split.
    apply: (is_alpha_set_equiv _ _ _ (pequiv_sym _ _ Heq)).
    exact: (divisor_strictly_positive_half_alpha a1 zp HzpS Hzppos).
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
  apply: (non_bottom_of_alpha _ _ (Z.quot c2 c1) Halpha).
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
    [Primitives.quot_non_zero] the chain divides through, so once the carriers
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
  rewrite (interval_quot_unopt_eq _ _ Hnb2) /itv_divisor_snap.
  have Hhn : is_high_strictly_negative (snd ih) by case: nn Hcar => [[l h] [_ Hh]] /= <-.
  have [nn' [Hnn' Hcd]] := classify_divisor_high_neg
                             (exist _ ih (non_bottomb_non_bottom ih H)) Hhn.
  rewrite Hcd. apply: snap_neg_carrier. by rewrite Hnn' /= Hcar.
Qed.

Lemma interval_quot_tot_as_snap_pos (i2 ih : interval) (pp : strictly_positive_interval) :
  non_bottom i2 -> `pp = ih -> non_bottomb ih = true ->
  interval_quot_tot i2 ih = interval_quot_unopt i2 (SnapPos pp).
Proof.
  move=> Hnb2 Hcar Hnbb; rewrite /interval_quot_tot.
  case: (Sumbool.sumbool_of_bool (non_bottomb ih)) => [H|H]; last by rewrite H in Hnbb.
  rewrite (interval_quot_unopt_eq _ _ Hnb2) /itv_divisor_snap.
  have Hlp : is_low_strictly_positive (fst ih) by case: pp Hcar => [[l h] [_ Hl]] /= <-.
  have [pp' [Hpp' Hcd]] := classify_divisor_low_pos
                             (exist _ ih (non_bottomb_non_bottom ih H)) Hlp.
  rewrite Hcd. apply: snap_pos_carrier. by rewrite Hpp' /= Hcar.
Qed.

(** The envelope, end to end.  Under the theorem's own hypotheses — a non-bottom
    dividend and a divisor with a non-zero element — each live half's quotient is
    non-bottom, so [join_possibly_bottom] is the plain join the chain's crossing
    branch uses, and each half routes to the branch its sign names. *)
Lemma quot_itv_envelope_unopt_eq (a2 a1 : ZIntervalCongruence.t) (d : Z) :
  non_bottom (fst a2) -> d ∈ γ[collapsbot_rawzic] a1 -> d <> 0 ->
  quot_itv_envelope a2 a1 = interval_quot_unopt (fst a2) (zic_divisor_snap a1).
Proof.
  move=> Hnb2 Hd Hdnz.
  have /non_bottom_non_empty Hex2 := Hnb2.
  have Ha2 := non_bottom_is_alpha_gamma _ Hnb2.
  (* Each half, with the α and non-emptiness facts its branch needs. *)
  have HN : non_bottomb (fst (divisor_strictly_negative_half a1)) = true ->
      IsAlpha (A:=itv) (fst (divisor_strictly_negative_half a1))
        {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}
      /\ exists c, c ∈ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z < 0 ]}.
  { move=> Hn; have [z Hz] := reduced_non_bottomb_nonempty _ Hn.
    have HzN := (divisor_strictly_negative_half_mem a1 z).1 Hz; have [HzS Hzn] := HzN.
    by split; [exact: (divisor_strictly_negative_half_alpha a1 z HzS Hzn) | exists z]. }
  have HP : non_bottomb (fst (divisor_strictly_positive_half a1)) = true ->
      IsAlpha (A:=itv) (fst (divisor_strictly_positive_half a1))
        {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}
      /\ exists c, c ∈ {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ 0 < z ]}.
  { move=> Hp; have [z Hz] := reduced_non_bottomb_nonempty _ Hp.
    have HzP := (divisor_strictly_positive_half_mem a1 z).1 Hz; have [HzS Hzp] := HzP.
    by split; [exact: (divisor_strictly_positive_half_alpha a1 z HzS Hzp) | exists z]. }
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
               (exist _ _ (conj (non_bottomb_non_bottom _ Hn)
                                (divisor_strictly_negative_half_high_neg a1 Hn))) Hnb2 eq_refl Hn)
            (interval_quot_tot_as_snap_pos (fst a2) _
               (exist _ _ (conj (non_bottomb_non_bottom _ Hp)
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
               (exist _ _ (conj (non_bottomb_non_bottom _ Hn)
                                (divisor_strictly_negative_half_high_neg a1 Hn))) Hnb2 eq_refl Hn).
    by [].
  - (* only the positive half *)
    rewrite /ZInterval.join_possibly_bottom (Hdead _ Hn).
    rewrite (interval_quot_tot_as_snap_pos (fst a2) _
               (exist _ _ (conj (non_bottomb_non_bottom _ Hp)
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

Lemma quot_itv_envelope_alpha (a2 a1 : ZIntervalCongruence.t) (S2 : ℘ Z) (d : Z) :
  (exists c, c ∈ S2) -> IsAlpha (A:=itv) (fst a2) S2 ->
  d ∈ γ[collapsbot_rawzic] a1 -> d <> 0 ->
  IsAlpha (A:=itv) (quot_itv_envelope a2 a1)
    (collecting_quot S2 (γ[collapsbot_rawzic] a1)).
Proof.
  move=> Hex2 Ha2 Hd Hdnz.
  have [c2 Hc2] := Hex2.
  have Hnb2 : non_bottom (fst a2) := non_bottom_of_alpha _ _ c2 Ha2 Hc2.
  rewrite (quot_itv_envelope_unopt_eq a2 a1 d Hnb2 Hd Hdnz).
  (* The divisor's zero is dropped on both sides: the snap abstracts only the
     non-zero part ([zic_divisor_snap_alpha]), and [collecting_quot] never had
     the zero divisors to begin with ([collecting_quot_restrict_equiv]). *)
  have Hzero : {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z <> 0 ]} ⊆⊇
               {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z <> 0 ]} by split.
  apply: (is_alpha_set_equiv _ _ _
            (collecting_quot_restrict_equiv S2
               {[ z | z ∈ γ[collapsbot_rawzic] a1 /\ z <> 0 ]}
               (γ[collapsbot_rawzic] a1) Hzero)).
  apply: (interval_quot_unopt_alpha _ _ S2 _ _ Hnb2 Hex2 Ha2
            (zic_divisor_snap_alpha a1)).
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

    The dividend's sign is what the congruence domain cannot see, so
    [ZCongruence.QuotTheory.cong_quot_const_sign_alpha_complete] states the
    sharpened rule with the sign as a hypothesis. Everything here is the
    work of discharging its hypotheses from the product's data. *)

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

(** The witness is a member of the dividend *set*, and the set has the
    sign the detector claims. Both come from [reduce]'s bound-reduction lemmas, so
    neither needs the operand to be maximally reduced — only non-empty. *)
Lemma dividend_witness_spec (a2 : ZIntervalCongruence.t) (b z : Z) :
  z ∈ γ[collapsbot_rawzic] a2 ->
  dividend_witness a2 = Some b ->
  b ∈ γ[collapsbot_rawzic] a2 /\
  ((forall y, y ∈ γ[collapsbot_rawzic] a2 -> 0 <= y)
   \/ (forall y, y ∈ γ[collapsbot_rawzic] a2 -> y <= 0)).
Proof.
  case: a2 => [[l h] [[r m] Hmge]] Hz.
  cbn [snd] in Hmge.
  have [Hzi Hzc] := Hz.
  rewrite /dividend_witness /=.
  case Hm : (m =? 0) => //.
  move/Z.eqb_neq: Hm => Hm.
  have Hma : 0 < m by lia.
  have Hzc' : (m | z - r) by exact: Hzc.
  case Hnn : (itv_positive_or_zerob (l, h)).
  - (* non-negative dividend: reduce the low bound up onto the progression *)
    move: Hnn Hzi Hz; rewrite /itv_positive_or_zerob /=.
    case: l => [|lz] //= /Z.leb_le Hlz Hzi Hz Heq.
    have Hb : b = low_bound_reduce_z lz r m by case: Heq.
    have Hlow : lz <= b by rewrite Hb; exact: low_bound_reduce_z_ge.
    have Hzlow : lz <= z by move: Hzi; unfold_set; simpl; lia.
    have Hbz : b <= z by rewrite Hb; exact: low_bound_reduce_z_smallest.
    split.
    + split; last by rewrite Hb; exact: low_bound_reduce_z_cong.
      by move: Hzi; case: h {Hz Heq} => [|hz];
         unfold_set; simpl in *; repeat split=> //; lia.
    + by left => y [Hyi _]; move: Hyi; unfold_set; simpl; lia.
  - case Hnp : (itv_negative_or_zerob (l, h)) => //.
    (* non-positive dividend: reduce the high bound down *)
    clear Hnn; move: Hnp Hzi Hz; rewrite /itv_negative_or_zerob /=.
    case: h => [|hz] //= /Z.leb_le Hhz Hzi Hz Heq.
    have Hb : b = high_bound_reduce_z hz r m by case: Heq.
    have Hhigh : b <= hz by rewrite Hb; exact: high_bound_reduce_z_le.
    have Hzhigh : z <= hz by move: Hzi; unfold_set; simpl; lia.
    have Hzb : z <= b by rewrite Hb; exact: high_bound_reduce_z_largest.
    split.
    + split; last by rewrite Hb; exact: high_bound_reduce_z_cong.
      by move: Hzi; case: l {Hz Heq} => [|lz];
         unfold_set; simpl in *; repeat split=> //; lia.
    + by right => y [Hyi _]; move: Hyi; unfold_set; simpl; lia.
Qed.

(** Companion of [nb_itv_alpha]: the congruence half of maximal reduction. *)
Lemma nb_cong_alpha (x : nbzic) :
  IsAlpha (A:=cong_ad) (snd (rd_car x)) (γ[collapsbot_rawzic] (rd_car x)).
Proof.
  case: x => [[i c] m] /=.
  have Ha : IsAlpha (A:=rawzic) (i, c) (γ[rawzic] (i, c))
    by apply/is_alpha_iff_best_abstraction.
  by have [_ Hc] := proj1 (Conjunction.is_alpha_pair_iff itv cong_ajsl i c _) Ha.
Qed.

(** A constant divisor set: [is_singleton] on the interval plus
    non-emptiness pins γ of the whole pair to [{d}]. *)
Lemma const_divisor_set (a1 : ZIntervalCongruence.t) (d z : Z) :
  ZInterval.is_singleton (fst a1) = Some d ->
  z ∈ γ[collapsbot_rawzic] a1 ->
  forall y, y ∈ γ[collapsbot_rawzic] a1 <-> y = d.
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

(** The headline for this component: when the divisor is a nonzero
    constant dividing the dividend's modulus and the dividend has a
    definite sign, the congruence component is the *best* abstraction of
    the collecting quotient — the case [cong_quot] alone must answer ⊤ on. *)
Lemma quot_cong_unopt_best_const (a2 a1 : ZIntervalCongruence.t) (z2 z1 d b : Z) :
  z2 ∈ γ[collapsbot_rawzic] a2 -> z1 ∈ γ[collapsbot_rawzic] a1 ->
  IsAlpha (A:=cong_ad) (snd a2) (γ[collapsbot_rawzic] a2) ->
  ZInterval.is_singleton (fst a1) = Some d ->
  dividend_witness a2 = Some b ->
  d <> 0 -> snd (proj1_sig (snd a2)) mod d = 0 ->
  IsAlpha (A:=cong_ad) (quot_cong_unopt a2 a1)
    (collecting_quot (γ[collapsbot_rawzic] a2) (γ[collapsbot_rawzic] a1)).
Proof.
  move=> Hz2 Hz1 Ha2 Hsing Hwit Hd Hmod.
  have [Hbmem Hsign] := dividend_witness_spec a2 b z2 Hz2 Hwit.
  have HS1 := const_divisor_set a1 d z1 Hsing Hz1.
  have Hdm : (d | snd (proj1_sig (snd a2))) by apply/Z.mod_divide.
  (* move the residue onto the member [b] *)
  have Ha2' : IsAlpha (A:=cong_ad)
                (mk_cong b (snd (proj1_sig (snd a2))) (proj2_sig (snd a2)))
                (γ[collapsbot_rawzic] a2).
  { move: Ha2; case: a2 Hbmem Hsign {Hwit Hdm Hz2 Hmod}
      => [i [[r m] Hmge]] Hbmem Hsign /= Ha2.
    exact: cong_alpha_shift_rep r m b Hmge _ Ha2 Hbmem. }
  have Hm0 : (snd (proj1_sig (snd a2)) mod d =? 0) = true by apply/Z.eqb_eq.
  rewrite /quot_cong_unopt Hsing Hwit.
  case: (Z.eq_dec d 0) => [Hd0|Hd'].
  - by move: Hd; rewrite Hd0.
  - rewrite Hm0 /=.
    exact: cong_quot_const_sign_alpha_complete b (snd (proj1_sig (snd a2))) d
             (proj2_sig (snd a2)) Hd'
             (γ[collapsbot_rawzic] a2) (γ[collapsbot_rawzic] a1)
             Hdm Hbmem Hsign Ha2' HS1.
Qed.

Lemma quot_raw_best_const (a2 a1 : ZIntervalCongruence.t) (z2 z1 d b : Z) :
  z2 ∈ γ[collapsbot_rawzic] a2 -> z1 ∈ γ[collapsbot_rawzic] a1 ->
  IsAlpha (A:=itv) (fst a2) (γ[collapsbot_rawzic] a2) ->
  IsAlpha (A:=cong_ad) (snd a2) (γ[collapsbot_rawzic] a2) ->
  ZInterval.is_singleton (fst a1) = Some d ->
  dividend_witness a2 = Some b ->
  d <> 0 -> snd (proj1_sig (snd a2)) mod d = 0 ->
  IsAlpha (A:=collapsbot_rawzic) (quot_raw a2 a1)
    (collecting_quot (γ[collapsbot_rawzic] a2) (γ[collapsbot_rawzic] a1)).
Proof.
  move=> Hz2 Hz1 Hitv Hcng Hsing Hwit Hd Hmod.
  have HS1 := const_divisor_set a1 d z1 Hsing Hz1.
  have Hdmem : d ∈ γ[collapsbot_rawzic] a1 by apply/HS1.
  have Hne : exists w, w ∈ collecting_quot
                           (γ[collapsbot_rawzic] a2) (γ[collapsbot_rawzic] a1)
    by exists (Z.quot z2 d); exists z2, d.
  apply/(collapsbot_rawzic_is_alpha_split (quot_itv_envelope a2 a1) (quot_cong_unopt a2 a1) _ Hne).
  split.
  - exact: (quot_itv_envelope_alpha a2 a1 _ d (ex_intro _ z2 Hz2) Hitv Hdmem Hd).
  - exact: (quot_cong_unopt_best_const a2 a1 z2 z1 d b
              Hz2 Hz1 Hcng Hsing Hwit Hd Hmod).
Qed.

(** * The product transfer function [quot_final].

    Soundness only, for now. The interval component is *best*
    ([quot_itv_envelope_alpha]); the congruence component is not, and
    cannot be reused as such: [cong_quot] is best for [γ] of the two
    congruences, which is strictly larger than the interval ∩ congruence
    sets this product concretizes to. Closing that second component — or
    showing that [reduce] closes it — is what "[quot] is best on
    interval × congruence" needs on top of what is proved here. *)

(** Congruence projection of [γ], the companion of [gamma_fst_itv]. *)
Lemma gamma_snd_cong (a : collapsbot_rawzic) (c : Z) :
  c ∈ γ[collapsbot_rawzic] a -> c ∈ γ[cong_ad] (snd a).
Proof. case: a => [ia ca] [_ Hc]. exact: Hc. Qed.

(** γ of a [nbzic] is that of its raw carrier (holds by
    reduction once the element is exposed as an [exist]). Same lemma as
    [RemTheory.nb_gamma]; it is a domain-level fact and belongs in
    [ZIntervalCongruenceTheory.v]. *)
Lemma nb_gamma_car (a : nbzic) :
  γ[nbzic] a = γ[collapsbot_rawzic] (rd_car a).
Proof. by case: a => [a0 p]. Qed.

(** A [nbzic] element is maximally reduced, so its interval
    component is the best interval abstraction of the pair's
    concretization. This is the hypothesis [quot_itv_envelope_alpha] asks
    of the dividend, and it is free on this domain. *)
Lemma nb_itv_alpha (x : nbzic) :
  IsAlpha (A:=itv) (fst (rd_car x)) (γ[collapsbot_rawzic] (rd_car x)).
Proof.
  case: x => [[i c] m] /=.
  have Ha : IsAlpha (A:=rawzic) (i, c) (γ[rawzic] (i, c))
    by apply/is_alpha_iff_best_abstraction.
  by have [Hi _] := proj1 (Conjunction.is_alpha_pair_iff itv cong_ajsl i c _) Ha.
Qed.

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
    have Hitv := quot_itv_envelope_alpha (rd_car x) (rd_car y)
                   (γ[collapsbot_rawzic] (rd_car x)) c1 (ex_intro _ c2 Hc2)
                   (nb_itv_alpha x) Hc1 Hc1nz.
    exact: (is_alpha_overapproximates _ _ Hitv c Hc).
  - (* congruence: best where the constant-divisor rule fires, else
       [cong_quot], which is sound on the larger congruence-only sets *)
    have Hfallback : c ∈ γ[cong_ad] (quot_cong (snd (rd_car x)) (snd (rd_car y))).
    { have Hcong : c ∈ collecting_quot
                         (γ[cong_ad] (snd (rd_car x))) (γ[cong_ad] (snd (rd_car y))).
      { exists c2, c1; split; last split; last split => //;
          [exact: gamma_snd_cong Hc2 | exact: gamma_snd_cong Hc1]. }
      have Hbest := cong_quot_best (snd (rd_car x)) (snd (rd_car y)).
      have Hover := best_abstraction_overapproximates (A:=WithBottom.ad cong_ad)
                      _ _ (BestAbstraction:=Hbest).
      move: (Hover c Hcong); rewrite /quot_cong.
      by case: (cong_quot (snd (rd_car x)) (snd (rd_car y))). }
    case Hsing : (ZInterval.is_singleton (fst (rd_car y))) => [d|];
      last by rewrite /quot_cong_unopt Hsing.
    case Hwit : (dividend_witness (rd_car x)) => [b|];
      last by rewrite /quot_cong_unopt Hsing Hwit.
    rewrite /quot_cong_unopt Hsing Hwit.
    case: (Z.eq_dec d 0) => [Hd0|Hd].
    exact: Hfallback.
    case Hmod : (negb (snd (proj1_sig (snd (rd_car x))) mod d =? 0)).
    exact: Hfallback.
    have Hmod0 : snd (proj1_sig (snd (rd_car x))) mod d = 0.
    apply/Z.eqb_eq.
    move: Hmod; rewrite /negb;
      case: (snd (proj1_sig (snd (rd_car x))) mod d =? 0) => //.
    have [Hbmem Hsign] := dividend_witness_spec (rd_car x) b c2 Hc2 Hwit.
    have HS1 := const_divisor_set (rd_car y) d c1 Hsing Hc1.
    have Hdm : (d | snd (proj1_sig (snd (rd_car x)))) by apply/Z.mod_divide.
    have Ha2' : IsAlpha (A:=cong_ad)
                  (mk_cong b (snd (proj1_sig (snd (rd_car x))))
                             (proj2_sig (snd (rd_car x))))
                  (γ[collapsbot_rawzic] (rd_car x)).
      move: (nb_cong_alpha x); case: (rd_car x) Hbmem Hsign
        {Hwit Hdm Hc2 Hmod0} => [i [[r m] Hmge]] Hbmem Hsign /= Ha2.
      exact: cong_alpha_shift_rep r m b Hmge _ Ha2 Hbmem.
    have Halpha := cong_quot_const_sign_alpha_complete b
                     (snd (proj1_sig (snd (rd_car x)))) d
                     (proj2_sig (snd (rd_car x))) Hd
                     (γ[collapsbot_rawzic] (rd_car x))
                     (γ[collapsbot_rawzic] (rd_car y))
                     Hdm Hbmem Hsign Ha2' HS1.
    rewrite /Primitives.quot_non_zero.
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
    different domains ([collapsbot_rawzic] and [zic]) and the optimality has
    to hop between them. It does so through the shared raw carrier: an
    over-approximating [zic] element *is* an over-approximating
    [collapsbot_rawzic] element, [quot_raw]'s optimality applies there, and
    [sound_order] turns the resulting ⊑ into the γ-inclusion
    [reduce_zic_best] wants. *)

(** γ of a [zic] is that of its raw carrier, as [nb_gamma_car] for the
    non-bottom domain. *)
Lemma zic_gamma_car (a : zic) : γ[zic] a = γ[collapsbot_rawzic] (zic_car a).
Proof. by case: a => [[a0 p0] p]. Qed.

(** Non-emptiness comes free from maximal reduction. *)
Lemma nb_nonempty (x : nbzic) : exists z, z ∈ γ[collapsbot_rawzic] (rd_car x).
Proof. by case: x => [a0 m]; exact: (rawzic_maximally_reduced_nonempty a0 m). Qed.

Lemma quot_final_best_const (x y : nbzic) (d b : Z) :
  ZInterval.is_singleton (fst (rd_car y)) = Some d ->
  dividend_witness (rd_car x) = Some b ->
  d <> 0 -> snd (proj1_sig (snd (rd_car x))) mod d = 0 ->
  BestAbstraction (A:=zic) (quot_final x y)
    (collecting_quot (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> Hsing Hwit Hd Hmod.
  have [z2 Hz2] := nb_nonempty x.
  have [z1 Hz1] := nb_nonempty y.
  rewrite !nb_gamma_car /quot_final.
  have Hraw := quot_raw_best_const (rd_car x) (rd_car y) z2 z1 d b
                 Hz2 Hz1 (nb_itv_alpha x) (nb_cong_alpha x) Hsing Hwit Hd Hmod.
  have [Hover Hopt] := proj1 (best_abstraction_iff _ _)
                         (reduce_zic_best (quot_raw (rd_car x) (rd_car y))).
  apply/best_abstraction_iff; split.
  - move=> c Hc; apply: Hover; exact: (is_alpha_overapproximates _ _ Hraw c Hc).
  - move=> a' Ha'.
    have Hsub : collecting_quot (γ[collapsbot_rawzic] (rd_car x))
                                (γ[collapsbot_rawzic] (rd_car y))
                ⊆ γ[collapsbot_rawzic] (zic_car a').
    { move=> w Hw; rewrite -(zic_gamma_car a'); exact: Ha' w Hw. }
    have Hle := proj1 (Hraw (zic_car a')) Hsub.
    have Hγ : γ[collapsbot_rawzic] (quot_raw (rd_car x) (rd_car y))
              ⊆ γ[collapsbot_rawzic] (zic_car a') := sound_order _ _ Hle.
    apply: Hopt => c Hc; rewrite (zic_gamma_car a'); exact: Hγ c Hc.
Qed.
