(* ZIntervalCongruenceTheory.v - Reduced product of integer intervals and
   integer congruences.

   The carrier is [interval * (Z * Z)] (an interval paired with a
   congruence (r, m) standing for r + mZ), and γ is the componentwise
   intersection.

   Two layers of structure:

   - [Conjunction.ajsl] over [itv] and [cong_ajsl] gives the carrier,
     the componentwise γ, the componentwise [⊑], and the componentwise
     join. We use the *plain* interval [itv] (not the [CollapsedBottom]
     variant [itv_canon]): a single [CollapsedBottom] on top of the
     whole conjunction is enough to make γ-empty pairs ⊑-minimal, so a
     second collapse on the interval component would be redundant.

   - [CollapsedBottom] on top of the conjunction widens [⊑] so that
     any γ-empty pair is below every element. This is what makes
     our chosen [bottom] a [⊑]-minimum: the per-component order on
     the conjunction is *not* enough, because the cong component
     [(0, 0)] (singleton {0}) is not ⊑-minimum in [cong_ajsl].

   The "reduced" part is a [Reduction] (in the sense of
   [Abstraction.v]) that propagates information across the two
   components. This file's strategy is to prove

       forall p, BestAbstraction (A := collapsbot_rawzic)
                   (reduce p) (γ[collapsbot_rawzic] p)

   from which [Reduction] and [OptimalReduction] both follow via
   [best_abstraction_is_optimal_reduction] (the "α ∘ γ" recipe).

   STATUS: reduce: best abstraction — the maximal/optimal reduction,
   via the α∘γ recipe ([reduce_best_abstraction], [reduce_zic_best]).
   Domains [zic] / [nbzic]: sound + JoinIsLUB, members
   characterised by [zic_pred] (MR, hence γ-non-empty by
   [rawzic_maximally_reduced_nonempty], or [is_bottom]; emptiness decidable on [zic]
   by [zic_gamma_emptyP]). [is_singleton]: sound. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool.
Require ZInterval ZCongruence.
Require Import base Abstraction AbstractLattice
  AbstractionCombination ZTheory ZIntervalTheory ZCongruenceTheory
  ZIntervalCongruence Split SplitTheory.

Open Scope Z_scope.

(** Underlying unreduced join semilattice (componentwise everything),
    then with the order widened so γ-empty pairs are universal
    bottoms. *)
Definition rawzic : abstract_join_semilattice Z :=
  Conjunction.ajsl itv cong_ajsl.

Instance rawzic_join_is_lub: JoinIsLUB rawzic.
Proof.
  apply Conjunction.Conjunction_JoinIsLUB.
  apply _.
  apply _.
Qed.

Definition collapsbot_rawzic : abstract_domain Z :=
  CollapsedBottom.ad rawzic.


Lemma bottom_gamma_empty : γ[collapsbot_rawzic] bottom ⊆⊇ ∅.
Proof.
  split=> c Hc; last by [].
  have [Hi _] := Hc.
  have [Hge Hle] : 1 <= c /\ c <= 0 by exact: Hi.
  lia.
Qed.

(** Two γ-empty elements over-approximate each other exactly. Packages
    the recurring "[transitivity ∅]" step in [reduce_preserves_gamma].
    Stated on an arbitrary γ-empty left side rather than on [bottom]:
    [reduce] empties the *interval* and leaves the congruence component
    alone, so its output is [is_bottom] without being the canonical
    [bottom]. *)
Lemma gamma_empty_of_empty (q p : collapsbot_rawzic) :
  γ[collapsbot_rawzic] q ⊆⊇ ∅ ->
  γ[collapsbot_rawzic] p ⊆⊇ ∅ ->
  γ[collapsbot_rawzic] q ⊆⊇ γ[collapsbot_rawzic] p.
Proof. move=> Hq Hp. transitivity (∅ : propset Z) => //. by symmetry. Qed.

(** ** Bottom predicate.

    [is_bottom p] holds when the interval component's bounds are not
    well-ordered. This implies gamma-emptiness (empty interval forces
    the conjunction to be empty), but the converse only holds for
    elements satisfying [reduced_shape] (a non-empty interval paired
    with a disjoint congruence class can be gamma-empty without the
    interval being bottom). *)

Definition is_bottom (p : collapsbot_rawzic) : Prop :=
  let '(i, _) := p in ~ ZInterval.non_bottom i.


Lemma is_bottomP p : reflect (is_bottom p) (is_bottomb p).
Proof.
  case: p => i c.
  rewrite /is_bottom /is_bottomb /=.
  exact: negPP (non_bottombP i).
Qed.

Lemma is_bottom_bottom : is_bottom bottom.
Proof.
  rewrite /is_bottom /bottom /ZInterval.non_bottom /=. lia.
Qed.
  
Lemma is_bottom_gamma_empty p :
  is_bottom p -> γ[collapsbot_rawzic] p ⊆⊇ ∅.
Proof.
  case: p => i c.
  rewrite /is_bottom /= => Hnot_nb.
  split=> z Hz; last by [].
  have [Hzi _] := Hz.
  have /non_bottom_non_empty Hnb : exists w, w ∈ γ[itv] i by exists z.
  exact: Hnot_nb Hnb.
Qed.

(** ** Bound-reduction arithmetic.

    The reduced endpoints [low_bound_reduce_z] / [high_bound_reduce_z] are the nearest
    elements of the congruence class [r + m'ℤ] inside the interval: each
    is in range, on the class, and extremal among class elements in
    range. These are the per-component facts the γ-preservation proof
    and the [reduced_shape] membership lemmas both rest on. *)

Lemma low_bound_reduce_z_ge lz r m' (Hm : 0 < m') :
  lz <= low_bound_reduce_z lz r m' Hm.
Proof.
  rewrite /low_bound_reduce_z /Primitives.mod_positive.
  have Hb := Z.mod_pos_bound (r - lz) m' Hm.
  lia.
Qed.

Lemma high_bound_reduce_z_le hz r m' (Hm : 0 < m') :
  high_bound_reduce_z hz r m' Hm <= hz.
Proof.
  rewrite /high_bound_reduce_z /Primitives.mod_positive.
  have Hb := Z.mod_pos_bound (hz - r) m' Hm.
  lia.
Qed.

Lemma low_bound_reduce_z_cong lz r m' (Hm : 0 < m') :
  (m' | low_bound_reduce_z lz r m' Hm - r).
Proof.
  rewrite /low_bound_reduce_z /Primitives.mod_positive.
  have Heq := Z.mod_eq (r - lz) m' (not_eq_sym (Z.lt_neq _ _ Hm)).
  exists (- ((r - lz) / m')). lia.
Qed.

Lemma high_bound_reduce_z_cong hz r m' (Hm : 0 < m') :
  (m' | high_bound_reduce_z hz r m' Hm - r).
Proof.
  rewrite /high_bound_reduce_z /Primitives.mod_positive.
  have Heq := Z.mod_eq (hz - r) m' (not_eq_sym (Z.lt_neq _ _ Hm)).
  exists ((hz - r) / m'). lia.
Qed.

Lemma low_bound_reduce_z_smallest lz r m' z (Hm : 0 < m') :
  lz <= z -> (m' | z - r) -> low_bound_reduce_z lz r m' Hm <= z.
Proof.
  move=> Hge [k Hk].
  rewrite /low_bound_reduce_z /Primitives.mod_positive.
  have Hb := Z.mod_pos_bound (r - lz) m' Hm.
  have Heq := Z.mod_eq (r - lz) m' (not_eq_sym (Z.lt_neq _ _ Hm)).
  set q := (r - lz) / m' in Heq.
  set rmod := (r - lz) mod m' in Hb Heq.
  have Hzlz : z - lz = (q + k) * m' + rmod by lia.
  have Hqk_nn : 0 <= q + k by nia.
  nia.
Qed.

Lemma high_bound_reduce_z_largest hz r m' z (Hm : 0 < m') :
  z <= hz -> (m' | z - r) -> z <= high_bound_reduce_z hz r m' Hm.
Proof.
  move=> Hle [k Hk].
  rewrite /high_bound_reduce_z /Primitives.mod_positive.
  have Hb := Z.mod_pos_bound (hz - r) m' Hm.
  have Heq := Z.mod_eq (hz - r) m' (not_eq_sym (Z.lt_neq _ _ Hm)).
  set q := (hz - r) / m' in Heq.
  set rmod := (hz - r) mod m' in Hb Heq.
  have Hzhz : hz - z = (q - k) * m' + rmod by lia.
  have Hqk_nn : 0 <= q - k by nia.
  nia.
Qed.



(** * The domains of this file.

    All are built over [ZIntervalCongruence.t = interval × zcongruence];
    the [Subset] layers erase at extraction, so every carrier is that
    flat pair. They differ in which elements they admit and how they
    order them.

    | domain              | kind | members                                |
    |---------------------|------|----------------------------------------|
    | [rawzic]            | ajsl | every pair                             |
    | [collapsbot_rawzic] | ad   | every pair, γ-empties made ⊑-minimal   |
    | [nbzic]             | ajsl | the [MaximallyReduced] pairs           |
    | [canonbot_rawzic]   | ajsl | the γ-non-empty and [is_bottomb] pairs |
    | [zic]               | ajsl | [zic_pred]: MR, or [is_bottom]         |

    Two chains build on [rawzic], which has [JoinIsLUB]
    ([rawzic_join_is_lub]):

    - [rawzic → nbzic] — the maximally-reduced subset. Total transfer
      functions ([add], [lor], [land], [const]) take and return it.
    - [rawzic → canonbot_rawzic → zic] — canonical bottoms first, then
      the maximally-reduced subset. Partial transfer functions ([quot],
      [rem]) return it, so an empty result is the single sentinel
      [bottom] and [is_bottomb] decides emptiness in O(1)
      ([zic_gamma_emptyP]).

    [nb_car] / [zic_car] read the raw carrier out of either.

    [collapsbot_rawzic] is off to the side: it is the domain [reduce]'s
    theory runs on. It is an [ad] and not an [ajsl] because
    [CollapsedBottom] does not lift [JoinIsLUB], and [reduce] needs no
    joins. *)

(** * Reduce: best abstraction.

    Goal: prove that [reduce] is the maximal reduction by showing
    that, for every input [p], [reduce p] is a [BestAbstraction] of
    [γ[collapsbot_rawzic] p]. *)

(** ** Singleton output helpers. *)

Lemma singleton_le_itv (z : Z) (i : ZInterval.interval) :
  z ∈ γ[itv] i -> (WithTop.NotTop z, WithTop.NotTop z) ⊑[itv] i.
Proof.
  case: i => l h Hin.
  apply/is_includedP. move/itv_gammaP: Hin.
  by case: l; case: h.
Qed.

Lemma singleton_gamma_eq (z : Z) :
  γ[collapsbot_rawzic]
    ((WithTop.NotTop z, WithTop.NotTop z), ZCongruence.singleton z) ⊆⊇
  {[ x | x = z ]}.
Proof.
  apply propset_equiv_iff => x. split.
  - move=> [Hxi Hxc].
    move/gamma_singleton: Hxc => ->.
    by apply/propset_elem_of_iff.
  - move/propset_elem_of_iff => ->.
    split.
    + simpl. unfold_set. simpl. lia.
    + by apply/gamma_singleton.
Qed.

(** When [r ∈ γ_itv i] and [m = 0], the conjunction γ collapses to
    [{r}]: γ_cong (r, 0) = {r} and γ_itv ∩ {r} = {r}. *)
Lemma gamma_pair_singleton_hit (i : ZInterval.interval) (r : Z) :
  r ∈ γ[itv] i ->
  γ[collapsbot_rawzic] (i, ZCongruence.singleton r) ⊆⊇ {[ x | x = r ]}.
Proof.
  move=> Hin. apply propset_equiv_iff => x. split.
  - move=> [_ Hxc]. apply/propset_elem_of_iff. by apply/gamma_singleton.
  - move/propset_elem_of_iff => ->. split.
    + exact: Hin.
    + by apply/gamma_singleton.
Qed.

(** *** Singleton output is MaximallyReduced.

    For the singleton output [((WithTop.NotTop z, NotTop z), c)] with
    [γ c = {z}], the interval side is the unique tightest interval
    containing [z], and the cong side is the unique tightest cong
    representing [{z}]. Both components are [⊑]-minimum among
    over-approximations of [{z}].

    The congruence is taken as an arbitrary [c] with [is_singleton c =
    Some z] rather than [ZCongruence.singleton z]: [reduce] reuses its
    argument's congruence in this branch, and two carrier values with the
    same pair but different invariant witnesses are not the same term. *)
Lemma singleton_maximally_reduced (z : Z) (c : ZCongruence.zcongruence)
      (Hc : ZCongruence.is_singleton c = Some z) :
  MaximallyReduced (A := collapsbot_rawzic)
    ((WithTop.NotTop z, WithTop.NotTop z), c).
Proof.
  have Hgc := proj1 (is_singleton_spec c z) Hc.
  unfold MaximallyReduced. split.
  - by [].
  - move=> [ai ac] Ha.
    have Hz_in_a : z ∈ γ[collapsbot_rawzic]
                       ((WithTop.NotTop z, WithTop.NotTop z), c).
    { split.
      + simpl. unfold_set. simpl. lia.
      + by apply/Hgc. }
    have [Hzi Hzc] := Ha _ Hz_in_a.
    right. split.
    + (* itv side: ⊑[itv] directly (no inner collapse). *)
      apply: singleton_le_itv. exact: Hzi.
    + apply: (proj2 (cong_exact_order c ac)) => w Hw.
      by rewrite (proj1 (Hgc w) Hw).
Qed.

(** ** γ of the reduced output. *)

(** When [m = 0] and [r ∉ γ_itv i], the conjunction is γ-empty. *)
Lemma gamma_pair_empty_of_singleton_miss (i : ZInterval.interval) (r : Z) :
  ~ (r ∈ γ[itv] i) ->
  γ[collapsbot_rawzic] (i, ZCongruence.singleton r) ⊆⊇ ∅.
Proof.
  move=> Hmiss. split=> z Hz; last by [].
  have [Hzi Hzc] := Hz.
  apply: Hmiss.
  have Hzr : z = r by apply/gamma_singleton.
  by rewrite -Hzr.
Qed.

(** Per-component "bound reduction preserves γ on the cong-class slice". *)
Lemma gamma_glbtop_low_bound_reduce_iff (l : WithTop.with_top Z) (r m' x : Z)
  (Hm : 0 < m') :
  (m' | x - r) ->
  x ∈ γ[glbtop] (low_bound_reduce l r m' Hm) <-> x ∈ γ[glbtop] l.
Proof.
  move=> Hd. case: l => [|lz] //=.
  rewrite /low_bound_reduce. split=> Hge.
  - have Hlb := low_bound_reduce_z_ge lz r m' Hm.
    have Hge' : low_bound_reduce_z lz r m' Hm <= x by exact: Hge.
    apply propset_elem_of_iff. lia.
  - apply: low_bound_reduce_z_smallest => //.
Qed.

Lemma gamma_lubtop_high_bound_reduce_iff (h : WithTop.with_top Z) (r m' x : Z)
  (Hm : 0 < m') :
  (m' | x - r) ->
  x ∈ γ[lubtop] (high_bound_reduce h r m' Hm) <-> x ∈ γ[lubtop] h.
Proof.
  move=> Hd. case: h => [|hz] //=.
  rewrite /high_bound_reduce. split=> Hle.
  - have Hub := high_bound_reduce_z_le hz r m' Hm.
    have Hle' : x <= high_bound_reduce_z hz r m' Hm by exact: Hle.
    apply propset_elem_of_iff. lia.
  - apply: high_bound_reduce_z_largest => //.
Qed.

(** The reduced pair γ-equals γ p on the four non-bottom branches. *)
Lemma gamma_pair_bounds_reduced_eq
  (i : ZInterval.interval) (r m : Z) (Hm : 0 <= m) (Hm' : 0 < m)
  (l' h' : WithTop.with_top Z) :
  low_bound_reduce (fst i) r m Hm' = l' ->
  high_bound_reduce (snd i) r m Hm' = h' ->
  γ[collapsbot_rawzic] ((l', h'), ZCongruence.mk_cong r m Hm)
    ⊆⊇ γ[collapsbot_rawzic] (i, ZCongruence.mk_cong r m Hm).
Proof.
  move=> Esl Esh.
  apply propset_equiv_iff => x. split.
  - move=> [Hxi Hxc].
    have Hxc_m : (m | x - r) by exact Hxc.
    have [Hxg Hxlu] : x ∈ γ[glbtop] l' /\ x ∈ γ[lubtop] h'.
    { case: Hxi => ? ?. by split. }
    split; last exact Hxc_m.
    rewrite -Esl in Hxg. rewrite -Esh in Hxlu.
    move/(gamma_glbtop_low_bound_reduce_iff _ _ _ _ Hm' Hxc_m): Hxg => Hxg.
    move/(gamma_lubtop_high_bound_reduce_iff _ _ _ _ Hm' Hxc_m): Hxlu => Hxlu.
    case: i Esl Esh Hxg Hxlu {Hxi Hxc} => ll hh /=.
    by move=> _ _ ? ?; split.
  - move=> [Hxi Hxc].
    have Hxc_m : (m | x - r) by exact Hxc.
    have [Hxg_orig Hxlu_orig] : x ∈ γ[glbtop] (fst i) /\
                                x ∈ γ[lubtop] (snd i).
    { case: i Hxi {Esl Esh} => ll hh /= [? ?]. by split. }
    split; last exact Hxc_m.
    rewrite -Esl -Esh.
    move/(gamma_glbtop_low_bound_reduce_iff _ _ _ _ Hm' Hxc_m): Hxg_orig => Hxg_red.
    move/(gamma_lubtop_high_bound_reduce_iff _ _ _ _ Hm' Hxc_m): Hxlu_orig => Hxlu_red.
    by split.
Qed.

(** When [m ≠ 0] and the reduced bounds collapse to the same value
    [l'z], the conjunction γ collapses to [{l'z}]. *)
Lemma gamma_pair_reduce_collapse
  (i : ZInterval.interval) (r m : Z) (Hm : 0 <= m) (Hm' : 0 < m) (l'z : Z) :
  low_bound_reduce (fst i) r m Hm' = WithTop.NotTop l'z ->
  high_bound_reduce (snd i) r m Hm' = WithTop.NotTop l'z ->
  γ[collapsbot_rawzic] (i, ZCongruence.mk_cong r m Hm) ⊆⊇ {[ x | x = l'z ]}.
Proof.
  move=> Esl Esh.
  case: i Esl Esh => ll hh /= Esl Esh.
  case: ll Esl => [|lz] // Esl.
  case: hh Esh => [|hz] // Esh.
  rewrite /low_bound_reduce in Esl. case: Esl => Elz.
  rewrite /high_bound_reduce in Esh. case: Esh => Ehz.
  have Hge_lz : lz <= l'z by rewrite -Elz; apply: low_bound_reduce_z_ge.
  have Hle_hz : l'z <= hz by rewrite -Ehz; apply: high_bound_reduce_z_le.
  have Hdiv_l'z : (m | l'z - r) by rewrite -Elz; exact: low_bound_reduce_z_cong.
  apply propset_equiv_iff => x. split.
  - move=> [Hxi Hxc].
    have [Hge Hle] : lz <= x /\ x <= hz by exact: Hxi.
    have Hdiv : (m | x - r) by exact Hxc.
    have Hl := low_bound_reduce_z_smallest lz r m x Hm' Hge Hdiv.
    have Hh := high_bound_reduce_z_largest hz r m x Hm' Hle Hdiv.
    apply/propset_elem_of_iff. lia.
  - move/propset_elem_of_iff => ->. split.
    + simpl. unfold_set. simpl. lia.
    + simpl. by [].
Qed.

(** When [m ≠ 0] and the reduced bounds cross (h'z < l'z), no element
    of the original interval can be congruent to [r] modulo [|m|]. *)
Lemma gamma_pair_empty_of_reduce_disjoint
  (i : ZInterval.interval) (r m : Z) (Hm : 0 <= m) (Hm' : 0 < m) (l'z h'z : Z) :
  low_bound_reduce (fst i) r m Hm' = WithTop.NotTop l'z ->
  high_bound_reduce (snd i) r m Hm' = WithTop.NotTop h'z ->
  h'z < l'z ->
  γ[collapsbot_rawzic] (i, ZCongruence.mk_cong r m Hm) ⊆⊇ ∅.
Proof.
  move=> Esl Esh Hlt.
  case: i Esl Esh => ll hh /= Esl Esh.
  case: ll Esl => [|lz] // Esl.
  case: hh Esh => [|hz] // Esh.
  rewrite /low_bound_reduce in Esl. case: Esl => Elz.
  rewrite /high_bound_reduce in Esh. case: Esh => Ehz.
  split=> z Hz; last by [].
  exfalso.
  have [Hzi Hzc] := Hz. clear Hz.
  have [Hge Hle] : lz <= z /\ z <= hz by exact: Hzi.
  have Hdiv : (m | z - r) by exact Hzc.
  have Hl := low_bound_reduce_z_smallest lz r m z Hm' Hge Hdiv.
  have Hh := high_bound_reduce_z_largest hz r m z Hm' Hle Hdiv.
  lia.
Qed.

(** ** The itv → cong direction at a collapsed and at a crossed interval.

    Point evaluations, not [E] views: the guard is a [Z.eqb] on two
    variables and does not reduce on its own, so the proofs rewrite with
    these rather than unfolding [cong_reduce_from_itv]. *)

Lemma cong_reduce_from_itv_singleton (c : ZCongruence.zcongruence) (z : Z) :
  cong_reduce_from_itv c (ZInterval.singleton z) = ZCongruence.singleton z.
Proof. by rewrite /cong_reduce_from_itv /ZInterval.singleton Z.eqb_refl. Qed.

Lemma cong_reduce_from_itv_bottom (c : ZCongruence.zcongruence) :
  cong_reduce_from_itv c ZInterval.bottom = c.
Proof. by []. Qed.

(** ** Main proof, split into γ-preservation and MaximallyReduced. *)

(** *** γ-preservation. *)
Lemma reduce_preserves_gamma (p : collapsbot_rawzic) :
  γ[collapsbot_rawzic] (reduce p) ⊆⊇ γ[collapsbot_rawzic] p.
Proof.
  case: (p : ZIntervalCongruence.t) => [[l h] [[r m] Hm]].
  rewrite /reduce /itv_reduce_from_cong.
  case: (Sumbool.sumbool_of_bool (Z.eqb m 0)) => Hm0.
  - case_eq (ZInterval.itv_gammab (l, h) r) => Hmem.
    + (* B2: singleton {r} in [l,h]. *)
      move: Hm. move/Z.eqb_eq: Hm0 => -> Hm.
      have Hin : r ∈ γ[itv] (l, h) by apply/itv_gammaP; rewrite Hmem.
      clear Hmem.
      rewrite cong_reduce_from_itv_singleton.
      transitivity ({[ x | x = r ]} : propset Z).
      * exact: singleton_gamma_eq.
      * symmetry. exact: gamma_pair_singleton_hit.
    + (* B3: γ p = ∅, and the reduced interval is [ZInterval.bottom]. *)
      move: Hm. move/Z.eqb_eq: Hm0 => -> Hm.
      have Hmem' : ~ r ∈ γ[itv] (l, h) by apply/itv_gammaP; rewrite Hmem.
      clear Hmem.
      have Hgp : γ[collapsbot_rawzic] ((l, h), ZCongruence.singleton r) ⊆⊇ ∅
        by apply: gamma_pair_empty_of_singleton_miss.
      rewrite cong_reduce_from_itv_bottom.
      apply: gamma_empty_of_empty Hgp.
      apply: is_bottom_gamma_empty.
      by rewrite /is_bottom /ZInterval.bottom /ZInterval.non_bottom /=; lia.
  - (* The bound reduction carries its [0 < m] proof; name it before [Hm0] is
       consumed, so the [case_eq]es below have a term to match on. *)
    set Hpos := (ZIntervalCongruence.modulus_pos m Hm Hm0).
    clearbody Hpos.
    rewrite /cong_reduce_from_itv.
    case_eq (low_bound_reduce l r m Hpos) => [|l'z] El'.
    { (* B4d-1/2: [Top] lower bound; the reduced pair is returned directly. *)
      case_eq (high_bound_reduce h r m Hpos) => [|h'z] Eh';
        exact: gamma_pair_bounds_reduced_eq (l, h) r m Hm Hpos _ _ El' Eh'. }
    case_eq (high_bound_reduce h r m Hpos) => [|h'z] Eh'.
    { (* B4d-3: [Top] upper bound, likewise. *)
      exact: gamma_pair_bounds_reduced_eq (l, h) r m Hm Hpos _ _ El' Eh'. }
    (* Both bounds finite. Crossed bounds need no case of their own:
       [gamma_pair_bounds_reduced_eq] is unconditional, and both sides are
       then ∅. *)
    case_eq (Z.eqb l'z h'z) => Heq.
    + (* B4b: reduction collapses to {l'z}. *)
      move/Z.eqb_eq: Heq => ?; subst h'z.
      transitivity ({[ x | x = l'z ]} : propset Z).
      * exact: singleton_gamma_eq.
      * symmetry.
        exact: gamma_pair_reduce_collapse (l, h) r m Hm Hpos l'z El' Eh'.
    + (* B4c: reduced range, crossed or not *)
      exact: gamma_pair_bounds_reduced_eq (l, h) r m Hm Hpos _ _ El' Eh'.
Qed.

(** ** Structural shape of [reduce]'s output.

    We characterise the possible outputs of [reduce] with an inductive
    predicate [reduced_shape], and prove [MaximallyReduced] once for
    every value satisfying that predicate. The proof of
    [reduce_maximally_reduced] then splits cleanly into a structural
    part ([reduce_reduced_shape], pure case analysis on [reduce]'s
    definition) and an analytical part
    ([reduced_shape_maximally_reduced], the Galois-style content). *)

(** A bound is "ok" relative to a congruence [(r, m)] if it is either
    [Top] or it lies on the AP {r + k*m}. *)
Definition bound_reduced (r m : Z) (b : WithTop.with_top Z) : Prop :=
  match b with
  | WithTop.Top      => True
  | WithTop.NotTop z => (m | z - r)
  end.

(** ** [bound_reduced] is exactly the fixpoint of the cong → itv direction.

    Syntactic and decidable, with no precision notion involved. Stated as
    an iff: the forward direction is what lets a caller skip the two
    [mod]s, and the converse is what says a caller genuinely has to pay
    them. *)

Lemma low_bound_reduce_id (l : WithTop.with_top Z) (r m : Z) (Hm : 0 < m) :
  low_bound_reduce l r m Hm = l <-> bound_reduced r m l.
Proof.
  have Hm0 : m <> 0 by lia.
  case: l => [|lz]; first by split.
  rewrite /low_bound_reduce /bound_reduced /low_bound_reduce_z
          /Primitives.mod_positive. split.
  - move=> [] Hlz.
    have Hmod : (r - lz) mod m = 0 by lia.
    have [k Hk] := proj1 (Z.mod_divide (r - lz) m Hm0) Hmod.
    by exists (- k); lia.
  - move=> [k Hk].
    have Hd : (m | r - lz) by exists (- k); lia.
    by rewrite (proj2 (Z.mod_divide (r - lz) m Hm0) Hd) Z.add_0_r.
Qed.

Lemma high_bound_reduce_id (h : WithTop.with_top Z) (r m : Z) (Hm : 0 < m) :
  high_bound_reduce h r m Hm = h <-> bound_reduced r m h.
Proof.
  have Hm0 : m <> 0 by lia.
  case: h => [|hz]; first by split.
  rewrite /high_bound_reduce /bound_reduced /high_bound_reduce_z
          /Primitives.mod_positive. split.
  - move=> [] Hhz.
    have Hmod : (hz - r) mod m = 0 by lia.
    exact: (proj1 (Z.mod_divide (hz - r) m Hm0) Hmod).
  - move=> Hd.
    by rewrite (proj2 (Z.mod_divide (hz - r) m Hm0) Hd) Z.sub_0_r.
Qed.

(** [0 < m] is not decoration: at [m = 0] the congruence is the singleton
    [{r}], the direction returns [ZInterval.singleton r] whatever [i] was,
    and [(Top, NotTop r)] is [bound_reduced] on both bounds without being
    a fixpoint. *)
Lemma itv_reduce_from_cong_ne_id (i : ZInterval.interval) (r m : Z)
      (Hmge : 0 <= m) (Hm : 0 < m) :
  itv_reduce_from_cong_ne i (ZCongruence.mk_cong r m Hmge) = i
  <-> bound_reduced r m (fst i) /\ bound_reduced r m (snd i).
Proof.
  case: i => l h.
  rewrite /itv_reduce_from_cong_ne /ZCongruence.mk_cong /=.
  case: (Sumbool.sumbool_of_bool (Z.eqb m 0)) => Hm0.
  { by move/Z.eqb_eq: Hm0 => Hm0; lia. }
  split.
  - move=> [] Hl Hh. split.
    + exact: (proj1 (low_bound_reduce_id l r m _) Hl).
    + exact: (proj1 (high_bound_reduce_id h r m _) Hh).
  - move=> [Hl Hh].
    by rewrite (proj2 (low_bound_reduce_id l r m _) Hl)
               (proj2 (high_bound_reduce_id h r m _) Hh).
Qed.


(** Strict ordering on [with_top Z], with [Top] as +∞ on the right and
    -∞ on the left. Any pair involving a [Top] is "strict". *)
Definition lt_with_top (l h : WithTop.with_top Z) : Prop :=
  match l, h with
  | WithTop.NotTop lz, WithTop.NotTop hz => lz < hz
  | _, _ => True
  end.

Inductive reduced_shape : collapsbot_rawzic -> Prop :=
| RS_bottom : forall p, is_bottom p -> reduced_shape p
| RS_singleton : forall (r : Z) (c : ZCongruence.zcongruence),
    ZCongruence.is_singleton c = Some r ->
    reduced_shape ((WithTop.NotTop r, WithTop.NotTop r), c)
| RS_interval : forall (l h : WithTop.with_top Z) (r m : Z) (Hm : 0 <= m),
    0 < m ->
    bound_reduced r m l ->
    bound_reduced r m h ->
    lt_with_top l h ->
    reduced_shape ((l, h), ZCongruence.mk_cong r m Hm).

(** When the bounds of an interval are both cong-class elements with
    [l'z < h'z], they differ by at least [m]. *)
Lemma cong_gap_ge (r m l'z h'z : Z) :
  0 < m -> (m | l'z - r) -> (m | h'z - r) -> l'z < h'z ->
  l'z + m <= h'z.
Proof.
  move=> Hm [k1 Hk1] [k2 Hk2] Hlt.
  have Hd : h'z - l'z = (k2 - k1) * m by lia.
  have Hpos : 0 < (k2 - k1) * m by lia.
  have Hkk : 1 <= k2 - k1 by nia.
  nia.
Qed.

(** *** Bridges from γ-membership to ⊑ in the bound domains. *)

(** Two-points lemma: any cong [ac] containing two arithmetic-progression points
    differing by exactly [m'] (with [m' > 0]) covers the entire arithmetic
    progression at [(r, m')]. *)
Lemma cong_le_via_two_pts (r m' : Z) (Hm'ge : 0 <= m')
      (ac : ZCongruence.zcongruence) (x : Z) :
  0 < m' ->
  (m' | x - r) ->
  x ∈ γ[cong_ajsl] ac ->
  (x + m') ∈ γ[cong_ajsl] ac ->
  ZCongruence.mk_cong r m' Hm'ge ⊑[cong_ajsl] ac.
Proof.
  move=> Hm' Hxr Hx Hxm.
  apply: (proj2 (cong_exact_order _ _)).
  move=> z Hz.
  have Hzr : (m' | z - r) by exact: Hz.
  case: ac Hx Hxm => [[ra ma] Hma] /=. unfold_set => [[k1 Hk1]] [k2 Hk2].
  have Hma_m' : (ma | m').
  { exists (k2 - k1). lia. }
  have Hxma : (ma | x - ra) by exists k1; lia.
  have Hzma : (ma | z - x).
  { case: Hxr => [j1 Hj1]. case: Hzr => [j2 Hj2].
    case: Hma_m' => [u Hu]. exists ((j2 - j1) * u). nia. }
  have : (ma | z - ra).
  { replace (z - ra) with ((z - x) + (x - ra)) by lia.
    apply: Z.divide_add_r; assumption. }
  case=> j Hj. exists j; lia.
Qed.

(** ** [reduce] by halves.

    [reduce] is [Conjunction.reduce_by_halves] of its two directions, and
    is best as such: the cong → itv direction is a best Granger reduction,
    and the itv → cong one is best on what it is handed. *)

Lemma low_bound_reduce_reduced (l : WithTop.with_top Z) (r m : Z) (Hm : 0 < m) :
  bound_reduced r m (low_bound_reduce l r m Hm).
Proof. case: l => [|lz] //=. exact: low_bound_reduce_z_cong. Qed.

Lemma high_bound_reduce_reduced (h : WithTop.with_top Z) (r m : Z) (Hm : 0 < m) :
  bound_reduced r m (high_bound_reduce h r m Hm).
Proof. case: h => [|hz] //=. exact: high_bound_reduce_z_cong. Qed.

(** Between bounds on the class, the class points nearest to a member are
    members too. *)
#[local] Lemma class_bracket (l h : WithTop.with_top Z) (r m y : Z) (Hm : 0 < m) :
  bound_reduced r m l -> bound_reduced r m h -> y ∈ γ[itv] (l, h) ->
  high_bound_reduce_z y r m Hm ∈ γ[itv] (l, h) /\
  low_bound_reduce_z y r m Hm ∈ γ[itv] (l, h).
Proof.
  move=> Hl Hh /itv_gamma_halves [Hyl Hyh].
  have := high_bound_reduce_z_le y r m Hm. have := low_bound_reduce_z_ge y r m Hm.
  have Hlo : forall lz, l = WithTop.NotTop lz -> lz <= high_bound_reduce_z y r m Hm.
  { move=> lz El. subst l. apply: high_bound_reduce_z_largest Hl.
    exact: gamma_itv_low Hyl. }
  have Hhi : forall hz, h = WithTop.NotTop hz -> low_bound_reduce_z y r m Hm <= hz.
  { move=> hz Eh. subst h. apply: low_bound_reduce_z_smallest Hh.
    exact: gamma_itv_high Hyh. }
  move: Hyl Hyh Hlo Hhi {Hl Hh}.
  case: l h => [|lz] [|hz]; unfold_set; simpl => Hyl Hyh Hlo Hhi Hge Hle.
  all: try have := Hlo _ eq_refl; try have := Hhi _ eq_refl; intuition lia.
Qed.

(** The meet with the class is unchanged by the cong → itv direction... *)
Lemma itv_reduce_from_cong_sound (i : ZInterval.interval) (c : ZCongruence.zcongruence) z :
  z ∈ γ[itv] i -> z ∈ γ[cong_ad] c -> z ∈ γ[itv] (itv_reduce_from_cong i c).
Proof.
  case: i c => l h [[r m] Hm] Hz Hc. rewrite /itv_reduce_from_cong.
  case: (Sumbool.sumbool_of_bool (m =? 0)) => Hm0.
  - move/Z.eqb_eq: Hm0 => ?. subst m. have Ezr : z = r by case: Hc => k; lia.
    subst z. have -> : ZInterval.itv_gammab (l, h) r by apply/itv_gammaP.
    by unfold_set; simpl; lia.
  - set Hpos := modulus_pos m Hm Hm0. clearbody Hpos.
    have E := gamma_pair_bounds_reduced_eq (l, h) r m Hm Hpos _ _ eq_refl eq_refl.
    exact: (proj1 (proj2 (proj1 (propset_equiv_iff _ _) E z) (conj Hz Hc))).
Qed.

(** ... and every member of its result is bracketed by two members of the
    meet. *)
Lemma itv_reduce_from_cong_between (i : ZInterval.interval) (c : ZCongruence.zcongruence) y :
  y ∈ γ[itv] (itv_reduce_from_cong i c) ->
  exists lo hi, (lo ∈ γ[itv] i /\ lo ∈ γ[cong_ad] c) /\
                (hi ∈ γ[itv] i /\ hi ∈ γ[cong_ad] c) /\ lo <= y <= hi.
Proof.
  case: i c => l h [[r m] Hm]. rewrite /itv_reduce_from_cong.
  case: (Sumbool.sumbool_of_bool (m =? 0)) => Hm0.
  - move/Z.eqb_eq: Hm0 => ?. subst m.
    case Hin: (ZInterval.itv_gammab (l, h) r); last by unfold_set; simpl; lia.
    move=> Hy. have Ey : y = r by unfold_set in Hy; simpl in Hy; lia.
    subst y. have Hr : r ∈ γ[itv] (l, h) by apply/itv_gammaP.
    have Hrc : r ∈ γ[cong_ad] (exist _ (r, 0) Hm) by exists 0; lia.
    exists r, r. repeat split=> //; lia.
  - set Hpos := modulus_pos m Hm Hm0. clearbody Hpos.
    have E := gamma_pair_bounds_reduced_eq (l, h) r m Hm Hpos _ _ eq_refl eq_refl.
    move=> Hy.
    have [Hlo Hhi] := class_bracket _ _ r m y Hpos (low_bound_reduce_reduced l r m Hpos)
                        (high_bound_reduce_reduced h r m Hpos) Hy.
    have Hc : forall x, (m | x - r) -> x ∈ γ[cong_ad] (exist _ (r, m) Hm) by [].
    exists (high_bound_reduce_z y r m Hpos), (low_bound_reduce_z y r m Hpos).
    split; [|split].
    + apply: (proj1 (proj1 (propset_equiv_iff _ _) E _)). split=> //.
      apply: Hc. exact: high_bound_reduce_z_cong.
    + apply: (proj1 (proj1 (propset_equiv_iff _ _) E _)). split=> //.
      apply: Hc. exact: low_bound_reduce_z_cong.
    + split; [exact: high_bound_reduce_z_le | exact: low_bound_reduce_z_ge].
Qed.

(** The cong → itv direction is the best interval for the meet, flagging an
    empty one. *)
Global Instance itv_reduce_from_cong_best :
  Conjunction.BestGrangerReduction (X:=itv) (Y:=cong_ad) itv_reduce_from_cong.
Proof.
  move=> i c. rewrite /BestAbstractionOrBottom. case Hb: (bottomb _).
  - split; last by move=> ? [].
    move=> z [Hz Hc].
    exact: (proj1 (bottomb_empty _ Hb) z (itv_reduce_from_cong_sound i c z Hz Hc)).
  - apply: most_precise_maximally_reduced_best.
    + apply: non_bottom_MaximallyReduced. apply/non_bottombP. exact: negbFE Hb.
    + apply: (most_precise_itv_of_between _ (fun z => z ∈ γ[itv] i /\ z ∈ γ[cong_ad] c)).
      * move=> z [Hz Hc]. exact: itv_reduce_from_cong_sound.
      * exact: itv_reduce_from_cong_between.
Qed.

Global Instance itv_reduce_from_cong_granger :
  Conjunction.GrangerReduction (X:=itv) (Y:=cong_ad) itv_reduce_from_cong :=
  Conjunction.best_granger_reduction_granger _ itv_reduce_from_cong_best.

#[local] Lemma cong_singleton_best (z : Z) (S : ℘ Z) :
  z ∈ S -> (forall x, x ∈ S -> x = z) ->
  BestAbstraction (A:=cong_ad) (ZCongruence.singleton z) S.
Proof.
  move=> Hz Huniq. apply: most_precise_is_best_abstraction. split.
  - move=> x /Huniq ->. exact/gamma_singleton.
  - move=> b Hb x /gamma_singleton ->. exact: Hb.
Qed.

(** The itv → cong direction is best on what the cong → itv one hands it:
    a singleton is pinned, and otherwise the class has two consecutive
    points in the snapped interval. *)
Theorem cong_reduce_from_itv_best_after (i : ZInterval.interval) (c : ZCongruence.zcongruence) :
  bottomb (A:=itv) (itv_reduce_from_cong i c) = false ->
  BestAbstraction (A:=cong_ad) (cong_reduce_from_itv c (itv_reduce_from_cong i c))
                  (γ[cong_ad] c ∩ γ[itv] (itv_reduce_from_cong i c)).
Proof.
  case: i c => l h [[r m] Hm]. rewrite /itv_reduce_from_cong.
  case: (Sumbool.sumbool_of_bool (m =? 0)) => Hm0.
  - move/Z.eqb_eq: Hm0 => ?. subst m.
    case: (ZInterval.itv_gammab (l, h) r) => // _. rewrite cong_reduce_from_itv_singleton.
    apply: cong_singleton_best.
    + split; [by exists 0; lia | by unfold_set; simpl; lia].
    + by move=> x [_ Hx]; unfold_set in Hx; simpl in Hx; lia.
  - set Hpos := modulus_pos m Hm Hm0. clearbody Hpos.
    have Hl := low_bound_reduce_reduced l r m Hpos.
    have Hh := high_bound_reduce_reduced h r m Hpos.
    move: (low_bound_reduce l r m Hpos) (high_bound_reduce h r m Hpos) Hl Hh
      => l' h' Hl Hh Hb.
    have Hnb : ZInterval.non_bottom (l', h') by apply/non_bottombP; exact: negbFE Hb.
    clear Hb.
    have Hc : forall x, (m | x - r) -> x ∈ γ[cong_ad] (exist _ (r, m) Hm) by [].
    have Htwo : (exists y, y ∈ γ[itv] (l', h') /\ (y + 1) ∈ γ[itv] (l', h')) ->
        BestAbstraction (A:=cong_ad) (exist _ (r, m) Hm)
          (γ[cong_ad] (exist _ (r, m) Hm) ∩ γ[itv] (l', h')).
    { move=> [y [Hy Hy1]]. split; first by move=> x [].
      move=> a Ha. set x := high_bound_reduce_z y r m Hpos.
      have Hx := high_bound_reduce_z_cong y r m Hpos.
      have [Hxi _] := class_bracket _ _ r m y Hpos Hl Hh Hy.
      have Hxmi : (x + m) ∈ γ[itv] (l', h').
      { have Hxy := high_bound_reduce_z_le y r m Hpos. rewrite -/x in Hxy.
        move/itv_gamma_halves: Hxi => [Hxl _]. apply/itv_gamma_halves. split.
        - apply: (itv_gamma_low_ge _ _ x); [exact: Hxl | lia].
        - case Eh: h' Hh Hy1 => [|hz] Hh Hy1; first by unfold_set.
          have Hyh := gamma_itv_high _ _ _ Hy1.
          have := cong_gap_ge r m x hz Hpos Hx Hh ltac:(lia). unfold_set; simpl; lia. }
      have Hxmc : (m | x + m - r) by case: Hx => k Hk; exists (k + 1); lia.
      apply: (cong_le_via_two_pts r m Hm a x Hpos Hx); apply: Ha; split=> //;
        exact: Hc. }
    rewrite /cong_reduce_from_itv.
    case: l' h' Hl Hh Hnb Htwo => [|lz] [|hz] Hl Hh Hnb Htwo.
    + apply: Htwo. exists 0. by unfold_set.
    + apply: Htwo. exists (hz - 1). unfold_set; simpl; lia.
    + apply: Htwo. exists lz. unfold_set; simpl; lia.
    + have Hlh : lz <= hz := Hnb.
      case: (Z.eqb_spec lz hz) => Elh.
      * subst hz. apply: cong_singleton_best.
        -- split; [exact: Hc | unfold_set; simpl; lia].
        -- by move=> x [_ Hx]; unfold_set in Hx; simpl in Hx; lia.
      * apply: Htwo. exists lz. unfold_set; simpl; lia.
Qed.

(** Only "after": on its own, the itv → cong direction is not a Granger
    reduction, since it pins a singleton interval without checking it
    against the class. So γ is kept by [gamma_alpha_idempotent], not by
    [Conjunction.reduce_by_halves_gamma]. *)
Lemma cong_reduce_from_itv_not_granger :
  ~ Conjunction.GrangerReduction (X:=cong_ad) (Y:=itv) cong_reduce_from_itv.
Proof.
  move=> [Hpres _].
  have E := Hpres (ZCongruence.singleton 0) (ZInterval.singleton 1).
  rewrite cong_reduce_from_itv_singleton in E.
  have Hi : 1 ∈ γ[itv] (ZInterval.singleton 1) by unfold_set; simpl; lia.
  have [/gamma_singleton] := proj1 (proj1 (propset_equiv_iff _ _) E 1)
    (conj (proj2 (gamma_singleton 1 1) eq_refl) Hi).
  lia.
Qed.

#[local] Lemma reduce_by_halvesE (p : collapsbot_rawzic) :
  reduce p = Conjunction.reduce_by_halves itv cong_ad
               itv_reduce_from_cong cong_reduce_from_itv p.
Proof. by case: p. Qed.

Lemma reduce_best_abstraction_halves (p : collapsbot_rawzic) :
  BestAbstraction (A := collapsbot_rawzic) (reduce p) (γ[collapsbot_rawzic] p).
Proof.
  rewrite reduce_by_halvesE.
  exact: (Conjunction.reduce_by_halves_collapsed_best _ _ _ _
            itv_reduce_from_cong_best cong_reduce_from_itv_best_after).
Qed.

Lemma reduce_preserves_gamma_halves (p : collapsbot_rawzic) :
  γ[collapsbot_rawzic] (reduce p) ⊆⊇ γ[collapsbot_rawzic] p.
Proof.
  apply: gamma_alpha_idempotent. apply/is_alpha_iff_best_abstraction.
  exact: reduce_best_abstraction_halves.
Qed.

Lemma reduce_maximally_reduced_halves (p : collapsbot_rawzic) :
  MaximallyReduced (A := collapsbot_rawzic) (reduce p).
Proof.
  apply: best_abstraction_equiv; first exact: reduce_best_abstraction_halves.
  symmetry. exact: reduce_preserves_gamma_halves.
Qed.

(** A [reduce]d pair is γ-non-empty or [is_bottom]: the bottom test on the
    interval decides, and a non-bottom one brackets members of the meet. *)
Lemma reduce_nonempty_or_bottom (p : collapsbot_rawzic) :
  (exists c, c ∈ γ[rawzic] (reduce p)) \/ is_bottom (reduce p).
Proof.
  case: p => i c. case: (non_bottombP (itv_reduce_from_cong i c)) => Hnb; last by right.
  left. have [y Hy] := proj1 (non_bottom_non_empty _) Hnb.
  have [lo [_ [[Hlo Hloc] _]]] := itv_reduce_from_cong_between i c y Hy.
  exists lo. apply: (proj2 (proj1 (propset_equiv_iff _ _) (reduce_preserves_gamma_halves (i, c)) lo)).
  by split.
Qed.

(** An [RS_interval] pair is a fixpoint of [reduce]. *)
Lemma reduce_RS_interval_id l h r m (Hmge : 0 <= m) :
  0 < m -> bound_reduced r m l -> bound_reduced r m h -> lt_with_top l h ->
  reduce ((l, h), ZCongruence.mk_cong r m Hmge) = ((l, h), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hl Hh Hlh. rewrite /reduce /itv_reduce_from_cong /ZCongruence.mk_cong.
  case: (Sumbool.sumbool_of_bool (m =? 0)) => Hm0; first by move/Z.eqb_eq: Hm0; lia.
  rewrite (proj2 (low_bound_reduce_id l r m _) Hl) (proj2 (high_bound_reduce_id h r m _) Hh).
  rewrite /cong_reduce_from_itv.
  case: l h Hlh {Hl Hh} => [|lz] [|hz] //= Hlh. by rewrite (proj2 (Z.eqb_neq _ _)) //; lia.
Qed.

Lemma gamma_lubtop_le (c : Z) (b : WithTop.with_top Z) :
  c ∈ γ[lubtop] b -> WithTop.NotTop c ⊑[lubtop] b.
Proof. by case: b => [|hh] /=. Qed.

Lemma gamma_glbtop_le (c : Z) (b : WithTop.with_top Z) :
  c ∈ γ[glbtop] b -> WithTop.NotTop c ⊑[glbtop] b.
Proof. by case: b => [|lz] /=. Qed.

(** Membership lemmas: witnesses for the [MaximallyReduced]
    proof of an [RS_interval] value. *)

Lemma RS_interval_l'z_in (h : WithTop.with_top Z) (r m : Z) (Hmge : 0 <= m)
      (l'z : Z) :
  0 < m ->
  bound_reduced r m h ->
  lt_with_top (WithTop.NotTop l'z) h ->
  (m | l'z - r) ->
  l'z ∈ γ[collapsbot_rawzic]
          ((WithTop.NotTop l'z, h), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hh Hlh Hcong. case: h Hh Hlh => [|hz] Hh Hlh.
  - split.
    + simpl. unfold_set. simpl. lia.
    + simpl. unfold_set. by case: Hcong => k Hk; exists k; lia.
  - split.
    + simpl. unfold_set. simpl. simpl in Hlh. lia.
    + simpl. unfold_set. by case: Hcong => k Hk; exists k; lia.
Qed.

Lemma RS_interval_l'zm_in (h : WithTop.with_top Z) (r m : Z) (Hmge : 0 <= m)
      (l'z : Z) :
  0 < m ->
  bound_reduced r m h ->
  lt_with_top (WithTop.NotTop l'z) h ->
  (m | l'z - r) ->
  (l'z + m) ∈ γ[collapsbot_rawzic]
                ((WithTop.NotTop l'z, h), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hh Hlh Hcong. case: h Hh Hlh => [|hz] Hh Hlh.
  - split.
    + simpl. unfold_set. simpl. lia.
    + simpl. unfold_set. case: Hcong => k Hk. exists (k + 1); lia.
  - split.
    + simpl. unfold_set. simpl.
      simpl in Hh, Hlh.
      have Hge := cong_gap_ge r m l'z hz Hm Hcong Hh Hlh. lia.
    + simpl. unfold_set. case: Hcong => k Hk. exists (k + 1); lia.
Qed.

Lemma RS_interval_h'z_in (l : WithTop.with_top Z) (r m : Z) (Hmge : 0 <= m)
      (h'z : Z) :
  0 < m ->
  bound_reduced r m l ->
  lt_with_top l (WithTop.NotTop h'z) ->
  (m | h'z - r) ->
  h'z ∈ γ[collapsbot_rawzic]
          ((l, WithTop.NotTop h'z), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hl Hlh Hcong. case: l Hl Hlh => [|lz] Hl Hlh.
  - split.
    + simpl. unfold_set. simpl. lia.
    + simpl. unfold_set. by case: Hcong => k Hk; exists k; lia.
  - split.
    + simpl. unfold_set. simpl. simpl in Hlh. lia.
    + simpl. unfold_set. by case: Hcong => k Hk; exists k; lia.
Qed.

Lemma RS_interval_h'zm_in (l : WithTop.with_top Z) (r m : Z) (Hmge : 0 <= m)
      (h'z : Z) :
  0 < m ->
  bound_reduced r m l ->
  lt_with_top l (WithTop.NotTop h'z) ->
  (m | h'z - r) ->
  (h'z - m) ∈ γ[collapsbot_rawzic]
                ((l, WithTop.NotTop h'z), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hl Hlh Hcong. case: l Hl Hlh => [|lz] Hl Hlh.
  - split.
    + simpl. unfold_set. simpl. lia.
    + simpl. unfold_set. case: Hcong => k Hk. exists (k - 1); lia.
  - split.
    + simpl. unfold_set. simpl.
      simpl in Hl, Hlh.
      have Hge := cong_gap_ge r m lz h'z Hm Hl Hcong Hlh. lia.
    + simpl. unfold_set. case: Hcong => k Hk. exists (k - 1); lia.
Qed.

(** *** Witness pair for the cong side: we always find two AP-consecutive
    points in [γ a]. This is the reusable lemma the [(r, m)] best-cong
    proof needs. *)
Lemma RS_interval_witness l h r m (Hmge : 0 <= m) :
  0 < m ->
  bound_reduced r m l ->
  bound_reduced r m h ->
  lt_with_top l h ->
  exists x : Z, (m | x - r) /\
    x ∈ γ[collapsbot_rawzic] ((l, h), ZCongruence.mk_cong r m Hmge) /\
    (x + m) ∈ γ[collapsbot_rawzic] ((l, h), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hl Hh Hlh.
  case: l Hl Hlh => [|l'z] Hl Hlh; last first.
  { simpl in Hl.
    exists l'z; split; first exact Hl.
    case: h Hh Hlh => [|h'z] Hh Hlh.
    - split.
      + exact: (RS_interval_l'z_in WithTop.Top r m Hmge l'z Hm I I Hl).
      + exact: (RS_interval_l'zm_in WithTop.Top r m Hmge l'z Hm I I Hl).
    - simpl in Hh, Hlh. split.
      + exact: (RS_interval_l'z_in (WithTop.NotTop h'z) r m Hmge l'z
                  Hm Hh Hlh Hl).
      + exact: (RS_interval_l'zm_in (WithTop.NotTop h'z) r m Hmge l'z
                  Hm Hh Hlh Hl). }
  case: h Hh Hlh => [|h'z] Hh Hlh.
  - (* Top, Top: x = r *)
    exists r; split; first by exists 0; lia.
    split; split.
    + simpl. unfold_set. by [].
    + simpl. unfold_set. by exists 0; lia.
    + simpl. unfold_set. by [].
    + simpl. unfold_set. by exists 1; lia.
  - (* Top, NotTop h'z: x = h'z - m *)
    simpl in Hh.
    exists (h'z - m). split.
    { case: Hh => k Hk. exists (k - 1); lia. }
    split.
    + exact: (RS_interval_h'zm_in WithTop.Top r m Hmge h'z Hm I I Hh).
    + have ->: h'z - m + m = h'z by lia.
      exact: (RS_interval_h'z_in WithTop.Top r m Hmge h'z Hm I I Hh).
Qed.

(** *** Forcing lemmas for the itv side. Centralise the case analysis
    on whether each bound is [Top] or finite. *)

Lemma RS_interval_glbtop_le l h r m (Hmge : 0 <= m) ai ac :
  0 < m -> bound_reduced r m l -> bound_reduced r m h -> lt_with_top l h ->
  Overapproximates (A := collapsbot_rawzic) (ai, ac)
    (γ[collapsbot_rawzic] ((l, h), ZCongruence.mk_cong r m Hmge)) ->
  l ⊑[glbtop] (fst ai).
Proof.
  move=> Hm Hl Hh Hlh Ha. have Hm0 : m <> 0 by lia.
  case: l Hl Hlh Ha => [|l'z] Hl Hlh Ha; last first.
  { simpl in Hl.
    have Hl'z_in : l'z ∈ γ[collapsbot_rawzic]
      ((WithTop.NotTop l'z, h), ZCongruence.mk_cong r m Hmge)
      := RS_interval_l'z_in h r m Hmge l'z Hm Hh Hlh Hl.
    have [Hl'zi _] := Ha _ Hl'z_in.
    case Eai : ai => [la ha].
    rewrite Eai /= in Hl'zi.
    case: Hl'zi => Hge _. by apply: gamma_glbtop_le. }
  (* l = Top: force fst ai = Top *)
  case Eai : ai => [la ha] /=.
  case: la Eai => // za Eai. exfalso.
  have [z [Hz_in Hzlt]] :
    exists z, z ∈ γ[collapsbot_rawzic]
                ((WithTop.Top, h), ZCongruence.mk_cong r m Hmge) /\ z < za.
  { case: h Hh Hlh Ha => [|hz] Hh Hlh Ha.
    - have [z [Hz Hlt]] := cong_unbounded_below r m (za - 1) Hmge Hm0.
      exists z. split; last by lia.
      split; first by simpl; unfold_set.
      exact Hz.
    - simpl in Hh.
      have [z [Hz Hlt]] := cong_unbounded_below r m (Z.min za (hz - 1) - 1) Hmge Hm0.
      exists z. split; last by lia.
      split; last exact Hz.
      simpl. unfold_set. simpl. lia. }
  have [Hzi _] := Ha _ Hz_in.
  rewrite Eai in Hzi. case: Hzi => Hge _.
  have Hge_z : za <= z by exact Hge. lia.
Qed.

Lemma RS_interval_lubtop_le l h r m (Hmge : 0 <= m) ai ac :
  0 < m -> bound_reduced r m l -> bound_reduced r m h -> lt_with_top l h ->
  Overapproximates (A := collapsbot_rawzic) (ai, ac)
    (γ[collapsbot_rawzic] ((l, h), ZCongruence.mk_cong r m Hmge)) ->
  h ⊑[lubtop] (snd ai).
Proof.
  move=> Hm Hl Hh Hlh Ha. have Hm0 : m <> 0 by lia.
  case: h Hh Hlh Ha => [|h'z] Hh Hlh Ha; last first.
  { simpl in Hh.
    have Hh'z_in : h'z ∈ γ[collapsbot_rawzic]
      ((l, WithTop.NotTop h'z), ZCongruence.mk_cong r m Hmge)
      := RS_interval_h'z_in l r m Hmge h'z Hm Hl Hlh Hh.
    have [Hh'zi _] := Ha _ Hh'z_in.
    case Eai : ai => [la ha].
    rewrite Eai /= in Hh'zi.
    case: Hh'zi => _ Hle. by apply: gamma_lubtop_le. }
  (* h = Top: force snd ai = Top *)
  case Eai : ai => [la ha] /=.
  case: ha Eai => // za Eai. exfalso.
  have [z [Hz_in Hzgt]] :
    exists z, z ∈ γ[collapsbot_rawzic]
                ((l, WithTop.Top), ZCongruence.mk_cong r m Hmge) /\ za < z.
  { case: l Hl Hlh Ha => [|lz] Hl Hlh Ha.
    - have [z [Hz Hgt]] := cong_unbounded_above r m (za + 1) Hmge Hm0.
      exists z. split; last by lia.
      split; first by simpl; unfold_set.
      exact Hz.
    - simpl in Hl.
      have [z [Hz Hgt]] := cong_unbounded_above r m (Z.max za (lz + 1) + 1) Hmge Hm0.
      exists z. split; last by lia.
      split; last exact Hz.
      simpl. unfold_set. simpl. lia. }
  have [Hzi _] := Ha _ Hz_in.
  rewrite Eai in Hzi. case: Hzi => _ Hle.
  have Hle_z : z <= za by exact Hle. lia.
Qed.

(** *** RS_interval values are MaximallyReduced. *)
Lemma RS_interval_maximally_reduced l h r m (Hmge : 0 <= m) :
  0 < m -> bound_reduced r m l -> bound_reduced r m h -> lt_with_top l h ->
  MaximallyReduced (A := collapsbot_rawzic)
    ((l, h), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hl Hh Hlh.
  unfold MaximallyReduced. split; first by [].
  move=> [ai ac] Ha.
  have Hl_le := RS_interval_glbtop_le l h r m Hmge ai ac Hm Hl Hh Hlh Ha.
  have Hh_le := RS_interval_lubtop_le l h r m Hmge ai ac Hm Hl Hh Hlh Ha.
  have [x [Hxr [HxS HxmS]]] := RS_interval_witness l h r m Hmge Hm Hl Hh Hlh.
  have [_ Hxc] := Ha _ HxS.
  have [_ Hxmc] := Ha _ HxmS.
  have Hcong_le : ZCongruence.mk_cong r m Hmge ⊑[cong_ajsl] ac
    := cong_le_via_two_pts r m Hmge ac x Hm Hxr Hxc Hxmc.
  right. split; last exact Hcong_le.
  (* itv side: ⊑[itv] directly (no inner collapse). *)
  case Eai : ai => [la ha].
  rewrite Eai /= in Hl_le Hh_le.
  by split.
Qed.

(** *** [reduce p] always satisfies [reduced_shape]. *)
Lemma reduce_reduced_shape (p : collapsbot_rawzic) :
  reduced_shape (reduce p).
Proof.
  case: (p : ZIntervalCongruence.t) => [[l h] [[r m] Hm]].
  cbn [snd] in Hm.
  rewrite /reduce /itv_reduce_from_cong.
  case: (Sumbool.sumbool_of_bool (Z.eqb m 0)) => Hm0.
  - case_eq (ZInterval.itv_gammab (l, h) r) => Hmem.
    + rewrite cong_reduce_from_itv_singleton.
      apply: RS_singleton. by rewrite /ZCongruence.is_singleton /=.
    + (* The interval is [ZInterval.bottom]; the congruence component is
         left alone, so this is not the canonical [bottom]. [is_bottom]
         reads the interval only. *)
      apply: RS_bottom.
      by rewrite /is_bottom /ZInterval.bottom /ZInterval.non_bottom /=; lia.
  - set Hm' := (ZIntervalCongruence.modulus_pos m Hm Hm0).
    clearbody Hm'.
    rewrite /cong_reduce_from_itv.
    case_eq (low_bound_reduce l r m Hm') => [|l'z] El';
    case_eq (high_bound_reduce h r m Hm') => [|h'z] Eh'.
    + apply: RS_interval; [exact Hm' | by [] | by [] | by []].
    + have Hh'z_cong : (m | h'z - r).
      { move: Eh'. rewrite /high_bound_reduce. case: h => [|hz] //=.
        case=> <-. exact: high_bound_reduce_z_cong. }
      apply: RS_interval; [exact Hm' | by [] | exact Hh'z_cong | by []].
    + have Hl'z_cong : (m | l'z - r).
      { move: El'. rewrite /low_bound_reduce. case: l => [|lz] //=.
        case=> <-. exact: low_bound_reduce_z_cong. }
      apply: RS_interval; [exact Hm' | exact Hl'z_cong | by [] | by []].
    + case_eq (Z.eqb l'z h'z) => Heq.
      * move/Z.eqb_eq: Heq => ?; subst h'z.
        apply: RS_singleton. by rewrite /ZCongruence.is_singleton /=.
      * case_eq (Z.ltb h'z l'z) => Hlt.
        -- (* Crossed bounds are not collapsed to the [bottom] sentinel,
              but the pair returned is itself [is_bottom] — a predicate on
              the interval alone. *)
           move/Z.ltb_lt: Hlt => Hlt'.
           apply: RS_bottom. rewrite /is_bottom /ZInterval.non_bottom /=. lia.
        -- move/Z.ltb_ge: Hlt => Hge.
           move/Z.eqb_neq: Heq => Hneq.
           have Hltz : l'z < h'z by lia.
           have Hl'z_cong : (m | l'z - r).
           { move: El'. rewrite /low_bound_reduce. case: l => [|lz] //=.
             case=> <-. exact: low_bound_reduce_z_cong. }
           have Hh'z_cong : (m | h'z - r).
           { move: Eh'. rewrite /high_bound_reduce. case: h => [|hz] //=.
             case=> <-. exact: high_bound_reduce_z_cong. }
           apply: RS_interval;
             [exact Hm' | exact Hl'z_cong | exact Hh'z_cong | exact Hltz].
Qed.

(** *** MaximallyReduced of [reduce p]. *)
Lemma reduced_shape_maximally_reduced (a : collapsbot_rawzic) :
  reduced_shape a -> MaximallyReduced a.
Proof.
  case=> {a}.
  - move=> p Hbot.
    have Hempty : γ[collapsbot_rawzic] p ⊆⊇ ∅ := is_bottom_gamma_empty p Hbot.
    apply: (CollapsedBottom.is_empty_maximally_reduced rawzic).
    exact: Hempty.
  - move=> r c Hc. exact: singleton_maximally_reduced r c Hc.
  - move=> l h r m Hmge Hm Hl Hh Hlh.
    exact: RS_interval_maximally_reduced.
Qed.

(** *** [MaximallyReduced] of [reduce p]. *)
Lemma reduce_maximally_reduced (p : collapsbot_rawzic) :
  MaximallyReduced (A := collapsbot_rawzic) (reduce p).
Proof.
  apply: reduced_shape_maximally_reduced. exact: reduce_reduced_shape.
Qed.

(** Every [reduced_shape] value is either γ-non-empty or [is_bottom]:
    [RS_bottom] is the latter; [RS_singleton]/[RS_interval] exhibit a witness
    via [RS_interval_witness]. This means that cases where the intersection
    between interval and congruence are empty (without the interval being empty)
    are ruled out. *)
Lemma reduced_shape_nonempty_or_bottom (p : collapsbot_rawzic) :
  reduced_shape p -> (exists c, c ∈ γ[rawzic] p) \/ is_bottom p.
Proof.
  case=> {p}.
  - move=> p Hbot. by right.
  - move=> r c Hc. left. exists r. split.
    + apply/itv_gammaP.
      rewrite /ZInterval.itv_gammab /=. apply/andP; split; apply/Z.leb_spec0; lia.
    + by apply/(proj1 (is_singleton_spec c r) Hc).
  - move=> l h r m Hmge Hm Hl Hh Hlh. left.
    have [x [_ [Hx _]]] := RS_interval_witness l h r m Hmge Hm Hl Hh Hlh.
    by exists x.
Qed.

(** *** [BestAbstraction] of [reduce p] via the two halves above. *)
Lemma reduce_best_abstraction (p : collapsbot_rawzic) :
  BestAbstraction (A := collapsbot_rawzic) (reduce p) (γ[collapsbot_rawzic] p).
Proof.
  apply: best_abstraction_equiv.
  - exact: reduce_maximally_reduced.
  - exact: reduce_preserves_gamma.
Qed.

(** ** Splitting [IsAlpha] over the reduced product.

    [IsAlpha] on the reduced product splits into its two components, the
    plain [Conjunction] of [itv] and [cong_ad]. *)
Lemma rawzic_is_alpha_split (i : ZInterval.interval)
      (c : ZCongruence.zcongruence) (S : ℘ Z) :
  IsAlpha (A:=rawzic) (i, c) S <->
  IsAlpha (A:=itv) i S /\ IsAlpha (A:=cong_ad) c S.
Proof. exact: (Conjunction.is_alpha_pair_iff itv cong_ajsl i c S). Qed.

(** γ of the product, on a *variable* pair. [Conjunction.gammaE] says the
    same thing, but only of an explicit [(i, c)]: the product γ is a
    destructuring [let], so it stays stuck until the operand is cased — and
    casing is what a caller usually cannot do, the operand being fixed in the
    goal and in the other hypotheses. *)
Lemma rawzic_gammaE (a : rawzic) (c : Z) :
  c ∈ γ[rawzic] a <-> c ∈ γ[itv] (fst a) /\ c ∈ γ[cong_ad] (snd a).
Proof. case: a => ia ca. exact: (Conjunction.gammaE itv cong_ajsl c ia ca). Qed.

Lemma gamma_fst_itv (a : rawzic) (c : Z) :
  c ∈ γ[rawzic] a -> c ∈ γ[itv] (fst a).
Proof. by move/rawzic_gammaE => [Hi _]. Qed.

Lemma gamma_snd_cong (a : rawzic) (c : Z) :
  c ∈ γ[rawzic] a -> c ∈ γ[cong_ad] (snd a).
Proof. by move/rawzic_gammaE => [_ Hc]. Qed.

(* The [Z.add] transfer function (add / add_sound / add_alpha_complete)
   lives in Transfer_function/ZIntervalCongruence/ComponentwiseTheory.v. *)

(** * The subset layers. See the domain table at the top of this file.

    All of them sit over *plain* [itv], which already has full
    [JoinIsLUB] ([itv_join_is_lub]), so γ-empty elements are not
    collapsed until the bottom layers.

    The two bottom treatments are kept apart deliberately (see
    [AbstractionCombination]): [CollapsedBottom] widens the order without
    restricting the carrier and is used only by [reduce];
    [CanonicalBottom] restricts the carrier to the [is_bottomb]
    representatives and gives a bottom-absorbing join, which is what
    [zic] needs to keep [JoinIsLUB]. *)

(** ** [nbzic]: the maximally-reduced subset of [rawzic].

    Non-emptiness is not a layer of its own: maximal reduction already
    forces a non-empty γ ([rawzic_maximally_reduced_nonempty]), so [nbzic]
    is a subset of [rawzic] directly. [nonempty_pred] survives as the
    γ-witness several proofs below need. *)

(* nonempty_pred a := exists c, c ∈ γ[rawzic] a. *)
Definition nonempty_pred := (NonEmpty.pred rawzic).

Lemma nonempty_join_closed (a1 a2 : rawzic) :
  nonempty_pred a1 -> nonempty_pred a2 ->
  nonempty_pred (a1 ⊔[rawzic] a2).
Proof.
  move=> H1 _.
  exact: NonEmpty.nonempty_join_sound rawzic a1 a2 H1.
Qed.

Definition nbzic : abstract_join_semilattice Z :=
  MaximallyReducedSubset.ajsl rawzic.

(** ** [zic]: the bottom-carrying reduced domain.

    Its members are exactly [zic_pred]: either maximally reduced (which
    forces a γ-non-empty concretization, [rawzic_maximally_reduced_nonempty]), or
    [is_bottom] (an empty interval — the canonical sentinel). It is
    built (below) as [MaximallyReducedSubset.ajsl] over [canonbot_rawzic], the
    canonical-bottom product whose only accepted γ-empty
    representatives are the [is_bottom] ones, with a bottom-absorbing
    join (so [JoinIsLUB] holds) and a widened order making every
    [is_bottom] element a [⊑]-minimum. This is the extraction-facing
    layer: a flat carrier [interval × cong] (the nested subset proofs
    are erased) with [bottom = ((1,0),(0,0))] as sentinel and O(1)
    [is_bottomb] testing.

    [zic_pred] is the membership predicate of [zic] (read on the raw
    [rawzic] carrier): [zic_of_pred] turns any of its witnesses into
    a [zic] element. The [reduce] machinery above is left intact. *)

(** [nonempty_pred] on the product is decided by [reduce]'s own output
    shape: [is_bottom (reduce a)] decides it. [reduced_shape_nonempty_or_bottom]
    gives the forward direction (a non-bottom reduced value is γ-non-empty),
    and [is_bottom_gamma_empty] the backward one. *)
Lemma nonempty_predP (a : rawzic) :
  reflect (nonempty_pred a) (negb (is_bottomb (reduce a))).
Proof.
  apply: (iffP (negPP (is_bottomP (reduce a)))).
  - move=> Hnb.
    have [Hne | Hbot] := reduced_shape_nonempty_or_bottom (reduce a)
                           (reduce_reduced_shape a).
    + case: Hne => [c Hc]. exists c.
      exact: (proj1 (reduce_preserves_gamma a) c Hc).
    + exfalso. exact: Hnb Hbot.
  - move=> [c Hc] Hb.
    have Hin : c ∈ γ[collapsbot_rawzic] (reduce a)
      := proj2 (reduce_preserves_gamma a) c Hc.
    exact: (proj1 (is_bottom_gamma_empty (reduce a) Hb) c Hin).
Qed.

(** [nonempty_pred] is ¬¬-stable, since [nonempty_predP] decides it. *)
Global Instance nonempty_pred_stable (a : rawzic) : Stable (nonempty_pred a) :=
  dec_stable (decP (nonempty_predP a)).

(** The product's stability, assembled from the component leaves
    ([itv_le_stable] / [itv_gamma_stable], [cong_le_stable] /
    [cong_gamma_stable]). [Conjunction]'s order and γ are destructuring
    [let]s, so the pairs have to be split before resolution sees the
    conjunction. *)
Global Instance rawzic_le_stable (a b : rawzic) : Stable (a ⊑[rawzic] b).
Proof. case: a => i1 c1; case: b => i2 c2. exact _. Qed.

Global Instance rawzic_gamma_stable (z : Z) (a : rawzic) :
  Stable (z ∈ γ[rawzic] a).
Proof. exact: (stable_of_iff _ _ (rawzic_gammaE a z)). Qed.

Global Instance is_alpha_rawzic_stable (a : rawzic) (S : ℘ Z) :
  Stable (IsAlpha (A:=rawzic) a S).
Proof. rewrite /IsAlpha. exact _. Qed.

(** Maximally-Reduced on the plain product forces a non-empty γ: the itv
    component is α of the pair's concretization
    ([Conjunction.is_alpha_pair_iff]), and ∅ has no interval abstraction
    ([itv_is_alpha_nonempty_witness]). This implies that
    [nbzic] elements can rely only on being maximally-reduced
    to be non-empty. *)
Lemma rawzic_maximally_reduced_nonempty (a : rawzic) :
  MaximallyReduced (A:=rawzic) a -> nonempty_pred a.
Proof.
  case: a => i c Hmr.
  have Ha : IsAlpha (A:=rawzic) (i, c) (γ[rawzic] (i, c))
    by apply/is_alpha_iff_best_abstraction.
  have [Hitv _] := proj1 (Conjunction.is_alpha_pair_iff itv cong_ajsl i c _) Ha.
  apply: (itv_is_alpha_nonempty_witness i (γ[rawzic] (i, c)) Hitv).
  by [].
Qed.

(** ** A reduced pair's finite bounds are members of its γ.

    This is thanks to best-abstractions being non-empty.

    ¬¬-stable in the conclusion for [itv_attained_low_witness] and
    [count_min_witness_member] is; membership is decidable at every use. *)
Lemma maximally_reduced_low_member {G : Prop} `{Stable G}
      (a : rawzic) (lz : Z) :
  MaximallyReduced (A:=rawzic) a -> fst (fst a) = WithTop.NotTop lz ->
  (lz ∈ γ[rawzic] a -> G) -> G.
Proof.
  case: a => [[l h] c] Hmr /= Hl Hk.
  have Ha : IsAlpha (A:=rawzic) ((l, h), c) (γ[rawzic] ((l, h), c))
    by apply/is_alpha_iff_best_abstraction.
  have [Hi _] := proj1 (rawzic_is_alpha_split (l, h) c _) Ha.
  have Hne := rawzic_maximally_reduced_nonempty ((l, h), c) Hmr.
  apply: (BoundAbstraction.itv_attained_low_witness l h _ Hi Hne) => Hat.
  apply: Hk. move: Hat. by rewrite /BoundAbstraction.attained Hl.
Qed.

Lemma maximally_reduced_high_member {G : Prop} `{Stable G}
      (a : rawzic) (hz : Z) :
  MaximallyReduced (A:=rawzic) a -> snd (fst a) = WithTop.NotTop hz ->
  (hz ∈ γ[rawzic] a -> G) -> G.
Proof.
  case: a => [[l h] c] Hmr /= Hh Hk.
  have Ha : IsAlpha (A:=rawzic) ((l, h), c) (γ[rawzic] ((l, h), c))
    by apply/is_alpha_iff_best_abstraction.
  have [Hi _] := proj1 (rawzic_is_alpha_split (l, h) c _) Ha.
  have Hne := rawzic_maximally_reduced_nonempty ((l, h), c) Hmr.
  apply: (BoundAbstraction.itv_attained_high_witness l h _ Hi Hne) => Hat.
  apply: Hk. move: Hat. by rewrite /BoundAbstraction.attained Hh.
Qed.

(** Membership predicate of [zic], read on the raw [rawzic] carrier.
    [MaximallyReduced] here is w.r.t. [rawzic], *not* [collapsbot_rawzic]:
    on the collapsed order every γ-empty element is maximally reduced
    ([CollapsedBottom.is_empty_maximally_reduced]), so that reading
    would admit every γ-empty pair and stop being the invariant that
    makes [is_bottomb] a complete emptiness test
    ([zic_gamma_emptyP]). The disjuncts are exclusive:
    [is_bottom] is γ-empty and maximal reduction forces non-empty
    ([rawzic_maximally_reduced_nonempty]). *)
Definition zic_pred (a : rawzic) : Prop :=
  MaximallyReduced (A:=rawzic) a \/ is_bottom a.

(** *** [canonbot_rawzic]: canonical bottoms, bottom-absorbing join.

    [canonbot_rawzic] is the generalised [CanonicalBottom] over [rawzic]
    whose accepted γ-empty representatives are exactly the [is_bottom]
    ones. It widens the order so every [is_bottom] element is a
    [⊑]-minimum and absorbs them in the join, so [JoinIsLUB] lifts from
    [rawzic]. *)

Lemma is_bottomb_gamma_empty (a : rawzic) :
  is_bottomb a -> γ[rawzic] a ⊆⊇ ∅.
Proof. move=> Hb. exact: (is_bottom_gamma_empty a (elimT (is_bottomP a) Hb)). Qed.

Global Instance rawzic_bottom_test : BottomTest rawzic :=
  Build_BottomTest _ rawzic is_bottomb is_bottomb_gamma_empty.

(* TODO: Rename. *)
Lemma nonempty_join_canonbot (a1 a2 : rawzic) :
  NonEmpty.pred rawzic a1 -> NonEmpty.pred rawzic a2 ->
  CanonicalBottom.pred rawzic is_bottomb (a1 ⊔[rawzic] a2).
Proof. move=> H1 H2. left. exact: nonempty_join_closed a1 a2 H1 H2. Qed.

Definition canonbot_rawzic : abstract_join_semilattice Z :=
  CanonicalBottom.ajsl rawzic is_bottomb is_bottomb_gamma_empty
    nonempty_join_canonbot.

Instance canonbot_rawzic_join_is_lub : JoinIsLUB canonbot_rawzic.
Proof. exact: CanonicalBottom.CanonicalBottom_JoinIsLUB. Qed.

(** *** [zic]: the possibly-bottom reduced domain.

    [zic] is the "possibly-bottom ZIntervalCongruence": the subset of
    [itv × cong] of elements that are *maximally reduced, or have an
    [is_bottom] (empty) interval*. Concretely it is the maximally-reduced
    elements of [canonbot_rawzic] (the canonical-bottom product), so [JoinIsLUB]
    holds and every [is_bottom] element is the ⊑-minimum. Members are
    exactly [zic_pred]: a maximally-reduced product (γ-non-empty by
    [rawzic_maximally_reduced_nonempty]), or an [is_bottom] sentinel. The carrier
    extracts to a *flat* [interval × cong] (the [Subset] proofs are
    erased), with the single sentinel [bottom = ((1,0),(0,0))] and O(1)
    [is_bottomb]. The non-bottom counterpart is [nbzic]
    (above); both expose the same raw carrier, through [zic_car] / [nb_car]. *)
Definition zic : abstract_join_semilattice Z :=
  MaximallyReducedSubset.ajsl canonbot_rawzic.

Instance zic_join_is_lub : JoinIsLUB zic.
Proof. exact: MaximallyReducedSubset.MaximallyReducedSubset_JoinIsLUB. Qed.

(** Any [is_bottomb] element of [canonbot_rawzic] is a [⊑]-minimum, hence
    maximally reduced. *)
Lemma canonbot_rawzic_is_bottomb_maximally_reduced (x : canonbot_rawzic) :
  is_bottomb (`x) -> MaximallyReduced (A:=canonbot_rawzic) x.
Proof. move=> Hb. split; first by []. move=> a' _. by left. Qed.

(** *** [zic_pred] → [zic] bridge.

    A [zic_pred] witness for [a] builds the nested [zic] element
    [a]: the [pred] of [canonbot_rawzic] holds (non-empty, supplied by
    [rawzic_maximally_reduced_nonempty], or [is_bottomb]), and [a] is maximally reduced
    in [canonbot_rawzic] (for a maximally-reduced [a] this is transported
    from [rawzic]; for an [is_bottom] [a] it is
    [canonbot_rawzic_is_bottomb_maximally_reduced]). This is the single
    landing point used by
    every transfer function. *)
Lemma zic_pred_cbot (a : rawzic) :
  zic_pred a -> CanonicalBottom.pred rawzic is_bottomb a.
Proof.
  case=> [Hmr | Hbot]; [by left; exact: rawzic_maximally_reduced_nonempty a Hmr
                       | by right; exact/is_bottomP].
Qed.

Lemma zic_pred_maximally_reduced (a : rawzic) (H : zic_pred a) :
  MaximallyReduced (A:=canonbot_rawzic) (exist _ a (zic_pred_cbot a H)).
Proof.
  case: H (zic_pred_cbot a H) => [Hmr | Hbot] Hp.
  - have [Hover Hopt] := proj1 (best_abstraction_iff _ _) Hmr.
    apply/best_abstraction_iff. split; first exact: Hover.
    move=> [a'0 Hp'] Ha'.
    rewrite /(_ ⊑[canonbot_rawzic] _) /= /CanonicalBottom.is_included /=.
    right. exact: (Hopt a'0 Ha').
  - apply: canonbot_rawzic_is_bottomb_maximally_reduced. exact/is_bottomP.
Qed.

Definition zic_of_pred (a : rawzic) (H : zic_pred a) : zic :=
  exist _ (exist _ a (zic_pred_cbot a H)) (zic_pred_maximally_reduced a H).

Definition bottom_zic : zic :=
  zic_of_pred bottom (or_intror is_bottom_bottom).

(** ** The raw carrier under [nbzic] and [zic].

    Both domains share the same raw [rawzic] carrier (all [Subset]
    layers erase at extraction); these accessors are what reaches it, and the
    lemmas below are what a caller converting between the two needs. The
    conversions themselves are built at their use sites: a wrapper typed on
    [nbzic] / [zic] cannot be referenced from code that is extracted, since
    those are domain *records* coerced to their carrier field. *)

(** Raw [rawzic] carrier of a [zic] / [nbzic] element. *)
Definition zic_car (z : zic) : rawzic := proj1_sig (proj1_sig z).
Definition nb_car (x : nbzic) : rawzic := proj1_sig x.

(** γ passes through the [Subset] layers unchanged: the concretization of a
    [zic] / [nbzic] is that of its raw carrier. (Holds by reduction once the
    element is exposed as an [exist].) *)
Lemma zic_gamma_car (a : zic) : γ[zic] a = γ[rawzic] (zic_car a).
Proof. by case: a => [[a0 p0] p]. Qed.

Lemma nb_gamma_car (a : nbzic) : γ[nbzic] a = γ[rawzic] (nb_car a).
Proof. by case: a => [a0 p]. Qed.

(** Non-emptiness comes free from maximal reduction. *)
Lemma nb_nonempty (x : nbzic) : exists z, z ∈ γ[rawzic] (nb_car x).
Proof. by case: x => [a0 m]; exact: (rawzic_maximally_reduced_nonempty a0 m). Qed.

(** The carrier proof, read back: a [nbzic] is maximally reduced *as a raw
    pair*, which is what the transfer functions that read a bound off the
    interval ask of their operand. *)
Lemma nb_maximally_reduced (x : nbzic) : MaximallyReduced (A:=rawzic) (nb_car x).
Proof. by case: x => [a0 m]. Qed.

(** ** The join, as a plain function.

    [ZIntervalCongruence.join] is [rawzic]'s [ajsl_join] field spelled out;
    [join_E] is the agreement, and [join_maximally_reduced] transports
    [MaximallyReducedSubset.join_closed] across it, which is what lets the
    export layer build an [nbzic] without naming the field — extraction keeps
    a record projection as one. *)
Lemma join_E (a2 a1 : rawzic) :
  ZIntervalCongruence.join a2 a1 = a2 ⊔[rawzic] a1.
Proof. by case: a2 => i2 c2; case: a1 => i1 c1. Qed.

Lemma join_maximally_reduced (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  MaximallyReduced (A:=rawzic) (ZIntervalCongruence.join a2 a1).
Proof.
  move=> H2 H1. rewrite join_E.
  exact: (MaximallyReducedSubset.join_closed rawzic a2 a1 H2 H1).
Qed.

(** [is_bottomb] decides emptiness on [zic]: sound by
    [is_bottomb_gamma_empty], complete by [CanonicalBottom.pred_empty_is_bot]
    — the carrier admits no γ-empty element other than the [is_bottomb]
    ones. *)
Lemma zic_gamma_emptyP (z : zic) :
  reflect (γ[zic] z ⊆⊇ ∅) (is_bottomb (zic_car z)).
Proof.
  case: z => [[a Hp] Hmr]. apply: (iffP idP).
  - exact: is_bottomb_gamma_empty a.
  - exact: (CanonicalBottom.pred_empty_is_bot rawzic is_bottomb a Hp).
Qed.

(** Any [rawzic] competitor over-approximating a non-empty γ is itself
    non-empty, hence a [canonbot_rawzic] element — so [cbot]-maximal-reduction
    transports back to [rawzic]-maximal-reduction. *)
Lemma canonbot_rawzic_maximally_reduced_nonempty (x : canonbot_rawzic) :
  (exists c, c ∈ γ[rawzic] (`x)) ->
  MaximallyReduced (A:=canonbot_rawzic) x ->
  MaximallyReduced (A:=rawzic) (`x).
Proof.
  case: x => a Hp /= Hne Hmr.
  have [_ Hopt] := proj1 (best_abstraction_iff _ _) Hmr.
  apply/best_abstraction_iff. split; first by [].
  move=> a'0 Ha'0.
  have Hp'0 : CanonicalBottom.pred rawzic is_bottomb a'0.
  { left. have [c Hc] := Hne. by exists c; apply: Ha'0. }
  have Hle := Hopt (exist _ a'0 Hp'0) Ha'0.
  move: Hle. rewrite /(_ ⊑[canonbot_rawzic] _) /= /CanonicalBottom.is_included /=.
  move=> -[Hb | Hle']; last exact: Hle'.
  exfalso. have [c Hc] := Hne.
  have [He _] := is_bottomb_gamma_empty a Hb. exact: (He c Hc).
Qed.

(** Non-emptiness of a [zic] element that fails the bottom test: the
    obligation for recovering it as an [nbzic]. The recovery itself is built
    where it is used ([ZIntervalCongruenceAPI.to_non_empty]) — a wrapper typed
    on [nbzic] cannot be referenced from code that is extracted. *)
Lemma zic_project_nonempty (z : zic) (Hnb : ~~ is_bottomb (zic_car z)) :
  nonempty_pred (zic_car z).
Proof.
  apply: (CanonicalBottom.pred_not_bot_nonempty rawzic is_bottomb
            (zic_car z) (proj2_sig (proj1_sig z))).
  by move/negbTE: Hnb => ->.
Qed.

(** ** Landing a raw result into [zic] via [reduce].

    [reduce_zic] is the canonical way for a transfer function to land
    a freshly-computed raw element into the maximally-reduced
    collapsed-bottom domain [zic]: it post-composes with [reduce],
    whose output is already maximally reduced (or [is_bottom]). This is
    the bottom-carrying counterpart of how [add_reduced] lands in the
    non-bottom [nbzic]; it is reused by every transfer function
    whose result can be empty (e.g. [rem]). *)

(** For a γ-non-empty element the [CollapsedBottom] order does not change
    maximal reduction: the collapse only re-orders γ-empty elements. *)
Lemma collapsbot_rawzic_maximally_reduced_nonempty (p : rawzic) :
  (exists c, c ∈ γ[rawzic] p) ->
  MaximallyReduced (A:=collapsbot_rawzic) p <-> MaximallyReduced (A:=rawzic) p.
Proof.
  move=> Hne.
  rewrite /MaximallyReduced -2!is_alpha_iff_best_abstraction.
  exact: (CollapsedBottom.collapsedbottom_is_alpha rawzic p (γ[rawzic] p) Hne).
Qed.

(** ** Deciding maximal reduction.

    [reduced_shape], read as a boolean. Without crossed bounds it is
    exactly maximal reduction on [rawzic]: the shape implies it
    ([reduced_shape_maximally_reduced]), and conversely a maximally reduced
    pair has its finite bounds in its class ([maximally_reduced_low_member])
    and is a singleton only on a singleton class. *)

Lemma bound_reducedbP (r m : Z) (Hm : m <> 0) (b : WithTop.with_top Z) :
  reflect (bound_reduced r m b) (bound_reducedb r m Hm b).
Proof.
  case: b => [|z] /=; first by constructor.
  rewrite /Primitives.divisible. apply: (iffP (Z.eqb_spec _ _)).
  - exact: (proj1 (Z.mod_divide _ _ Hm)).
  - exact: (proj2 (Z.mod_divide _ _ Hm)).
Qed.

Lemma lt_with_topbP (l h : WithTop.with_top Z) :
  reflect (lt_with_top l h) (lt_with_topb l h).
Proof. case: l h => [|lz] [|hz] /=; try by constructor. exact: Z.ltb_spec0. Qed.

Lemma reduced_shapeP (a : collapsbot_rawzic) :
  reflect (reduced_shape a) (reduced_shapeb a).
Proof.
  apply: (iffP idP).
  - case: a => [[l h] [[r m] Hm]]. rewrite /reduced_shapeb.
    case/orP => [/is_bottomP Hb | ]; first exact: RS_bottom.
    cbn beta iota zeta.
    case: (Sumbool.sumbool_of_bool (m =? 0)) => Hm0.
    + move/Z.eqb_spec: Hm0 => ?; subst m.
      case: l h => [|lz] [|hz] //= /andP [/Z.eqb_spec -> /Z.eqb_spec ->].
      apply: RS_singleton. by rewrite /ZCongruence.is_singleton /=.
    + move=> /andP [/andP [Hl Hh] Hlt].
      have Hmpos : 0 < m by have := proj1 (Z.eqb_neq m 0) Hm0; cbn [snd] in Hm; lia.
      apply: (RS_interval l h r m Hm Hmpos).
      * exact: (elimT (bound_reducedbP _ _ _ _) Hl).
      * exact: (elimT (bound_reducedbP _ _ _ _) Hh).
      * exact/lt_with_topbP.
  - case=> {a}.
    + move=> p /is_bottomP Hb. by rewrite /reduced_shapeb Hb.
    + move=> r [[r0 m0] H] /=. rewrite /ZCongruence.is_singleton /=.
      case E: (m0 =? 0) => //= -[<-]. rewrite /reduced_shapeb. apply/orP; right.
      cbn beta iota zeta.
      case: (Sumbool.sumbool_of_bool (m0 =? 0)) => Hm0; last by exfalso; move: E; rewrite Hm0.
      by rewrite !Z.eqb_refl.
    + move=> l h r m Hm Hmpos Hl Hh Hlt. rewrite /reduced_shapeb. apply/orP; right.
      rewrite /ZCongruence.mk_cong. cbn beta iota zeta.
      case: (Sumbool.sumbool_of_bool (m =? 0)) => Hm0.
      * exfalso. move/Z.eqb_spec: Hm0. lia.
      * apply/andP; split; first (apply/andP; split).
        -- exact/bound_reducedbP.
        -- exact/bound_reducedbP.
        -- exact/lt_with_topbP.
Qed.

(** In a maximally reduced pair, a positive-modulus class holds the finite
    bounds: they are members. *)
Lemma maximally_reduced_bound_reduced (l h : WithTop.with_top Z) (r m : Z)
      (Hm : 0 <= m) :
  MaximallyReduced (A:=rawzic) ((l, h), exist _ (r, m) Hm) -> 0 < m ->
  bound_reduced r m l /\ bound_reduced r m h.
Proof.
  move=> Hmr Hmpos. have Hm0 : m <> 0 by lia.
  have Hst : forall x, Stable (m | x).
  { move=> x Hnn. case: (Z.eq_dec (x mod m) 0) => E.
    - exact: (proj1 (Z.mod_divide _ _ Hm0) E).
    - exfalso. apply: Hnn => Hd. apply: E. exact: (proj2 (Z.mod_divide _ _ Hm0) Hd). }
  split.
  - case: l Hmr => [|lz] Hmr //=.
    apply: (maximally_reduced_low_member _ lz Hmr eq_refl) => -[_ Hc]. exact: Hc.
  - case: h Hmr => [|hz] Hmr //=.
    apply: (maximally_reduced_high_member _ hz Hmr eq_refl) => -[_ Hc]. exact: Hc.
Qed.

(** In a maximally reduced pair, a singleton in one component forces the
    same singleton in the other. *)
Lemma maximally_reduced_singleton_cong (z : Z) (c : ZCongruence.zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop z, WithTop.NotTop z), c) ->
  ZCongruence.is_singleton c = Some z.
Proof.
  move=> Hmr. have [x [Hxi Hxc]] := rawzic_maximally_reduced_nonempty _ Hmr.
  have Hxz : x = z.
  { have := gamma_itv_low _ _ _ Hxi. have := gamma_itv_high _ _ _ Hxi. lia. }
  subst x. have [_ Hopt] := Hmr.
  have Hle : ((WithTop.NotTop z, WithTop.NotTop z), c) ⊑[rawzic]
             ((WithTop.NotTop z, WithTop.NotTop z), ZCongruence.singleton z).
  { apply: Hopt => y [Hyi _]. split; first exact: Hyi. apply/gamma_singleton.
    have := gamma_itv_low _ _ _ Hyi. have := gamma_itv_high _ _ _ Hyi. lia. }
  case: Hle => _ Hc.
  have Hsub : γ[cong_ad] c ⊆ γ[cong_ad] (ZCongruence.singleton z)
    by apply: (sound_order (A:=cong_ad) _ _ Hc).
  apply/ZCongruenceTheory.is_singleton_spec => y.
  split=> [/Hsub /gamma_singleton // | ->]. exact: Hxc.
Qed.

Lemma maximally_reduced_singleton_itv (i : ZInterval.interval)
      (c : ZCongruence.zcongruence) (r : Z) :
  MaximallyReduced (A:=rawzic) (i, c) -> ZCongruence.is_singleton c = Some r ->
  i = (WithTop.NotTop r, WithTop.NotTop r).
Proof.
  move=> Hmr Hc. have Hg := proj1 (ZCongruenceTheory.is_singleton_spec c r) Hc.
  have [x [Hxi Hxc]] := rawzic_maximally_reduced_nonempty _ Hmr.
  have Hxr : x = r := proj1 (Hg x) Hxc. subst x.
  have [_ Hopt] := Hmr.
  have Hle : (i, c) ⊑[rawzic] ((WithTop.NotTop r, WithTop.NotTop r), c).
  { apply: Hopt => y [_ Hyc]. split; last exact: Hyc.
    rewrite (proj1 (Hg y) Hyc). by unfold_set; split; simpl; lia. }
  case: Hle => /is_includedP Hi _. clear Hmr Hopt.
  case: i Hxi Hi => [[|lz] [|hz]] Hxi;
    rewrite /ZInterval.is_included /ZInterval.glbtop_is_includedb
            /ZInterval.lubtop_is_includedb /= ?andbF //.
  have H1 := gamma_itv_low _ _ _ Hxi. have H2 := gamma_itv_high _ _ _ Hxi.
  case/andP => /Z.leb_spec0 H3 /Z.leb_spec0 H4.
  have -> : lz = r by lia. by have -> : hz = r by lia.
Qed.

(** The converse of [reduced_shape_maximally_reduced]. *)
Lemma maximally_reduced_reduced_shapeb (a : rawzic) :
  MaximallyReduced (A:=rawzic) a -> reduced_shapeb a.
Proof.
  move=> Hmr. apply/reduced_shapeP.
  case: a Hmr => [[l h] [[r m] Hm]] Hmr.
  case: (Z.eq_dec m 0) => Hm0.
  - subst m.
    have Hc : ZCongruence.is_singleton (exist _ (r, 0) Hm) = Some r by [].
    case: (maximally_reduced_singleton_itv _ _ _ Hmr Hc) => -> ->.
    exact: RS_singleton.
  - have Hmpos : 0 < m by cbn [snd] in Hm; lia.
    have [Hbl Hbh] := maximally_reduced_bound_reduced _ _ _ _ _ Hmr Hmpos.
    apply: (RS_interval l h r m Hm Hmpos Hbl Hbh).
    case: l h Hmr {Hbl Hbh} => [|lz] [|hz] Hmr //=.
    have [z [Hzi _]] := rawzic_maximally_reduced_nonempty _ Hmr.
    have H1 := gamma_itv_low _ _ _ Hzi. have H2 := gamma_itv_high _ _ _ Hzi.
    suff : lz <> hz by lia. move=> E. subst hz.
    have := maximally_reduced_singleton_cong _ _ Hmr.
    by rewrite /ZCongruence.is_singleton /= (proj2 (Z.eqb_neq m 0) Hm0).
Qed.

Lemma rawzic_maximally_reducedP (a : rawzic) :
  reflect (MaximallyReduced (A:=rawzic) a) (rawzic_maximally_reducedb a).
Proof.
  apply: (iffP andP).
  - move=> [Hnb /reduced_shapeP Hs].
    case: (reduced_shape_nonempty_or_bottom a Hs) => [Hne | /is_bottomP Hb].
    + exact: (proj1 (collapsbot_rawzic_maximally_reduced_nonempty a Hne)
                    (reduced_shape_maximally_reduced a Hs)).
    + by rewrite Hb in Hnb.
  - move=> Hmr. split; last exact: maximally_reduced_reduced_shapeb.
    apply/negP => /is_bottomP Hb.
    have [z Hz] := rawzic_maximally_reduced_nonempty a Hmr.
    exact: (proj1 (is_bottom_gamma_empty a Hb) z Hz).
Qed.

Global Instance rawzic_decide_maximally_reduced : DecideMaximallyReduced rawzic :=
  @Build_DecideMaximallyReduced Z rawzic rawzic_maximally_reducedb
    rawzic_maximally_reducedP.

Lemma collapsbot_rawzic_maximally_reducedP (a : collapsbot_rawzic) :
  reflect (MaximallyReduced (A:=collapsbot_rawzic) a)
          (collapsbot_rawzic_maximally_reducedb a).
Proof.
  rewrite /collapsbot_rawzic_maximally_reducedb.
  case Hb : (is_bottomb (reduce a)) => /=.
  - constructor. apply: CollapsedBottom.is_empty_maximally_reduced.
    have Hne : ~ nonempty_pred a by move/nonempty_predP; rewrite Hb.
    split=> c Hc; last by []. exfalso. apply: Hne. by exists c.
  - have Hne : nonempty_pred a by apply/nonempty_predP; rewrite Hb.
    apply: (iffP (rawzic_maximally_reducedP a)) => H.
    + exact: (proj2 (collapsbot_rawzic_maximally_reduced_nonempty a Hne) H).
    + exact: (proj1 (collapsbot_rawzic_maximally_reduced_nonempty a Hne) H).
Qed.

Global Instance collapsbot_rawzic_decide_maximally_reduced :
  DecideMaximallyReduced collapsbot_rawzic :=
  @Build_DecideMaximallyReduced Z collapsbot_rawzic
    collapsbot_rawzic_maximally_reducedb collapsbot_rawzic_maximally_reducedP.

Lemma canonbot_rawzic_maximally_reducedP (x : canonbot_rawzic) :
  reflect (MaximallyReduced (A:=canonbot_rawzic) x)
          (canonbot_rawzic_maximally_reducedb (`x)).
Proof.
  have -> : canonbot_rawzic_maximally_reducedb (`x)
            = is_bottomb (`x) || rawzic_maximally_reducedb (`x).
  { rewrite /canonbot_rawzic_maximally_reducedb /rawzic_maximally_reducedb.
    case E: (is_bottomb (`x)) => //=. by rewrite /reduced_shapeb E. }
  case Hb : (is_bottomb (`x)) => /=.
  - constructor. exact: canonbot_rawzic_is_bottomb_maximally_reduced.
  - have Hne : exists c, c ∈ γ[rawzic] (`x).
    { case: x Hb => a [Hne | Hb'] /= Hb; first exact: Hne. by rewrite Hb in Hb'. }
    apply: (iffP (rawzic_maximally_reducedP (`x))); last first.
    { exact: canonbot_rawzic_maximally_reduced_nonempty x Hne. }
    case: x {Hb Hne} => a Hp /= Hmr.
    have [_ Hopt] := proj1 (best_abstraction_iff _ _) Hmr.
    apply/best_abstraction_iff. split; first by [].
    move=> [a' Hp'] Ha'.
    rewrite /(_ ⊑[canonbot_rawzic] _) /= /CanonicalBottom.is_included /=.
    right. exact: (Hopt a' Ha').
Qed.

Global Instance canonbot_rawzic_decide_maximally_reduced :
  DecideMaximallyReduced canonbot_rawzic :=
  @Build_DecideMaximallyReduced Z canonbot_rawzic
    (fun x => canonbot_rawzic_maximally_reducedb (`x)) canonbot_rawzic_maximally_reducedP.

(** [reduce p] satisfies [zic_pred]: it is [is_bottom], or maximally
    reduced (the latter transported from [collapsbot_rawzic] to [rawzic]
    by [collapsbot_rawzic_maximally_reduced_nonempty], which needs the
    γ-witness that
    [reduced_shape_nonempty_or_bottom] supplies). *)
Lemma reduce_zic_pred (p : collapsbot_rawzic) : zic_pred (reduce p).
Proof.
  case: (reduced_shape_nonempty_or_bottom (reduce p) (reduce_reduced_shape p))
    => [Hne | Hbot].
  - left. apply/(collapsbot_rawzic_maximally_reduced_nonempty (reduce p) Hne).
    exact: reduce_maximally_reduced p.
  - by right.
Qed.

Definition reduce_zic (p : collapsbot_rawzic) : zic :=
  zic_of_pred (reduce p) (reduce_zic_pred p).

(** [reduce_zic] preserves γ (it only sharpens, by [reduce]). γ passes
    through both [Subset] layers unchanged. *)
Lemma reduce_zic_gamma (p : collapsbot_rawzic) :
  γ[zic] (reduce_zic p) ⊆⊇ γ[collapsbot_rawzic] p.
Proof. exact: reduce_preserves_gamma p. Qed.

(** [reduce_zic p] is the best abstraction of [γ p] on [zic]. The
    optimum from [reduce_best_abstraction] (on [collapsbot_rawzic]) lifts
    through the two [Subset] layers: γ is unchanged, and the only order
    difference is [is_empty] vs [is_bottomb] in the minimal disjunct —
    reconciled because a γ-empty [reduce p] is [is_bottom]. *)
Lemma reduce_zic_best (p : collapsbot_rawzic) :
  BestAbstraction (A:=zic) (reduce_zic p) (γ[collapsbot_rawzic] p).
Proof.
  have [Hover Hopt] := proj1 (best_abstraction_iff _ _) (reduce_best_abstraction p).
  apply/best_abstraction_iff. split.
  - exact: Hover.
  - move=> [[a'0 Hp'] Hmr'] Ha'.
    rewrite /(_ ⊑[zic] _) /= /CanonicalBottom.is_included /=.
    case: (Hopt a'0 Ha') => [Hemp | Hle']; last by right.
    left. apply/is_bottomP.
    case: (reduced_shape_nonempty_or_bottom (reduce p) (reduce_reduced_shape p))
      => [Hne | //].
    exfalso. case: Hne => c Hc. exact: (proj1 Hemp c Hc).
Qed.


(** ** [reduce_ne] agrees with [reduce] on a non-empty argument.

    The [m ≠ 0] branch is shared verbatim, so it is a definitional
    identity; only [m = 0] needs an argument, and there non-emptiness is
    exactly the [ZInterval.itv_gammab] test that [reduce] performs and [reduce_ne]
    skips. This is the bridge that lets the non-bottom landing below use
    [reduce_ne] while reusing [reduce]'s theory unchanged. *)

Lemma reduce_ne_eq_reduce (p : collapsbot_rawzic) :
  nonempty_pred p -> reduce_ne p = reduce p.
Proof.
  case: (p : ZIntervalCongruence.t) => [[l h] [[r m] Hm]] [c [Hci Hcc]].
  rewrite /reduce_ne /reduce /itv_reduce_from_cong_ne /itv_reduce_from_cong.
  case: (Sumbool.sumbool_of_bool (Z.eqb m 0)) => Hm0 //.
  (* The congruence pins [c] to [r], so [r] is the witness in [l, h]. *)
  have Hcr : c = r.
  { apply/(proj1 (is_singleton_spec
                    (exist (fun q : Z * Z => 0 <= snd q) (r, m) Hm) r) _ c).
    - by rewrite /ZCongruence.is_singleton /= Hm0.
    - exact: Hcc. }
  subst c.
  by rewrite (introT (itv_gammaP (l, h) r) Hci).
Qed.

(** ** Landing a non-empty raw result in [nbzic] via [reduce_ne].

    The non-bottom counterpart of [reduce_zic], and it uses the non-bottom
    reduction: [reduce_ne] performs neither of [reduce]'s emptiness tests,
    both being dead on a γ-non-empty argument. Its theory is [reduce]'s,
    transported by [reduce_ne_eq_reduce]. The output is maximally reduced,
    which is exactly the [Subset] predicate of [nbzic].

    This is the landing every *total* transfer function needs. [add] does
    not use it, and that route does not generalise: [add_raw] happens to be
    maximally reduced already ([add_raw_preserves_maximally_reduced]), whereas [lor_raw] is
    provably not ([BitwiseTheory.lor_raw_not_best_odd]). The operand half of
    the argument — a total function on non-empty sets has a non-empty image
    — is [NonEmpty.nonempty_lift_binary_sound]. *)

Lemma reduce_ne_preserves_gamma (p : collapsbot_rawzic) (H : nonempty_pred p) :
  γ[collapsbot_rawzic] (reduce_ne p) ⊆⊇ γ[collapsbot_rawzic] p.
Proof. rewrite (reduce_ne_eq_reduce p H). exact: reduce_preserves_gamma p. Qed.

(** The γ-witness the transport needs comes from [H] through
    [reduce_ne_preserves_gamma]. *)
Lemma reduce_nonempty_maximally_reduced
  (p : collapsbot_rawzic) (H : nonempty_pred p) :
  MaximallyReduced (A:=rawzic) (reduce_ne p).
Proof.
  have Hne : nonempty_pred (reduce_ne p).
  { case: (H) => [c Hc]. exists c.
    exact: (proj2 (reduce_ne_preserves_gamma p H) c Hc). }
  apply/(collapsbot_rawzic_maximally_reduced_nonempty (reduce_ne p) Hne).
  rewrite (reduce_ne_eq_reduce p H). exact: reduce_maximally_reduced p.
Qed.

Definition reduce_nb (p : collapsbot_rawzic) (H : nonempty_pred p) : nbzic :=
  exist _ (reduce_ne p) (reduce_nonempty_maximally_reduced p H).

(** [reduce_ne_cong_only] agrees with [reduce_ne] exactly when the expensive
    direction was going to do nothing, which is the condition it exists to
    exploit. *)
Lemma reduce_ne_cong_only_eq (p : collapsbot_rawzic) :
  itv_reduce_from_cong_ne (fst (p : ZIntervalCongruence.t))
                          (snd (p : ZIntervalCongruence.t))
  = fst (p : ZIntervalCongruence.t) ->
  reduce_ne_cong_only p = reduce_ne p.
Proof.
  case: (p : ZIntervalCongruence.t) => i c /= H.
  by rewrite /reduce_ne_cong_only /reduce_ne /= H.
Qed.

Lemma reduce_ne_cong_only_maximally_reduced (p : collapsbot_rawzic)
      (Heq : reduce_ne_cong_only p = reduce_ne p) (H : nonempty_pred p) :
  MaximallyReduced (A:=rawzic) (reduce_ne_cong_only p).
Proof. rewrite Heq. exact: reduce_nonempty_maximally_reduced. Qed.

(** The cheap landing. Same value as [reduce_nb], so its whole theory
    transports along [Heq]; the saving is at run time, not in the
    statements. *)
Definition reduce_nb_cong_only (p : collapsbot_rawzic)
    (Heq : reduce_ne_cong_only p = reduce_ne p) (H : nonempty_pred p) : nbzic :=
  exist _ (reduce_ne_cong_only p) (reduce_ne_cong_only_maximally_reduced p Heq H).

(** [reduce_nb p H] is the best abstraction of [γ p] on [nbzic].
    Stated on [γ[collapsbot_rawzic] p] rather than on an arbitrary set: a caller
    holding an [IsAlpha] for the raw result composes with
    [best_abstraction_equiv], which is the cheaper direction. *)
Lemma reduce_nb_best (p : collapsbot_rawzic) (H : nonempty_pred p) :
  BestAbstraction (A:=nbzic) (reduce_nb p H) (γ[collapsbot_rawzic] p).
Proof.
  have Hprod : BestAbstraction (A:=rawzic) (reduce_ne p) (γ[collapsbot_rawzic] p)
    by apply: best_abstraction_equiv;
       [exact: reduce_nonempty_maximally_reduced p H
       | exact: reduce_ne_preserves_gamma p H].
  have [Hover Hopt] := proj1 (best_abstraction_iff _ _) Hprod.
  apply/best_abstraction_iff. split; first exact: Hover.
  move=> [a' m'] Ha'. exact: (Hopt a' Ha').
Qed.

(** Every [nbzic] element is maximally reduced *as an [nbzic] element*, not
    merely as the raw pair its carrier proof is about. [Subset] only removes
    competitors, so [Subset.Transport.best] is the whole proof. *)
Lemma nbzic_maximally_reduced (a : nbzic) :
  MaximallyReduced (A:=nbzic) a.
Proof. case: a => a Hma. exact: (Subset.Transport.best _ (exist _ a Hma) _ Hma). Qed.

(** Each component of a [nbzic] element is the best abstraction of the
    pair's concretization: maximal reduction on the raw carrier, split by
    [rawzic_is_alpha_split]. This is the hypothesis the interval and
    congruence transfer lemmas ask of an operand, and it is free here. *)
Lemma nb_itv_alpha (x : nbzic) :
  IsAlpha (A:=itv) (fst (nb_car x)) (γ[rawzic] (nb_car x)).
Proof.
  case: x => [[i c] m] /=.
  have Ha : IsAlpha (A:=rawzic) (i, c) (γ[rawzic] (i, c))
    by apply/is_alpha_iff_best_abstraction.
  by have [Hi _] := proj1 (rawzic_is_alpha_split i c _) Ha.
Qed.

Lemma nb_cong_alpha (x : nbzic) :
  IsAlpha (A:=cong_ad) (snd (nb_car x)) (γ[rawzic] (nb_car x)).
Proof.
  case: x => [[i c] m] /=.
  have Ha : IsAlpha (A:=rawzic) (i, c) (γ[rawzic] (i, c))
    by apply/is_alpha_iff_best_abstraction.
  by have [_ Hc] := proj1 (rawzic_is_alpha_split i c _) Ha.
Qed.

(** γ on the subset carrier, on a *variable* element. [Subset.gamma] is a
    destructuring [let], so it stays stuck until the operand is cased, and
    casing is what a caller with a fixed operand cannot do — the same reason
    [rawzic_gammaE] exists. *)
Lemma nbzic_gammaE (a : nbzic) (z : Z) :
  z ∈ γ[nbzic] a <-> z ∈ γ[rawzic] (`a).
Proof. by case: a. Qed.

(** ** The point element [{k}], on [nbzic].

    Built directly rather than as [reduce_nb (singleton k) _]: [reduce] on a
    singleton congruence would recompute the membership test that
    [singleton_maximally_reduced] already settles. *)

Lemma singleton_nonempty (k : Z) : nonempty_pred (ZIntervalCongruence.singleton k).
Proof.
  exists k. split.
  - simpl. unfold_set. simpl. lia.
  - by apply/gamma_singleton.
Qed.

Lemma singleton_nonempty_maximally_reduced (k : Z) :
  MaximallyReduced (A:=rawzic) (ZIntervalCongruence.singleton k).
Proof.
  apply/(collapsbot_rawzic_maximally_reduced_nonempty _ (singleton_nonempty k)).
  apply: singleton_maximally_reduced.
  by rewrite /ZCongruence.is_singleton.
Qed.

Definition singleton_nb (k : Z) : nbzic :=
  exist _ (ZIntervalCongruence.singleton k)
          (singleton_nonempty_maximally_reduced k).

Lemma singleton_nb_gamma (k : Z) :
  γ[nbzic] (singleton_nb k) ⊆⊇ {[ x | x = k ]}.
Proof. exact: singleton_gamma_eq k. Qed.

(** ∅ has no best abstraction on [nbzic] — the fact the rest of this
    section turns on. Every element over-approximates ∅ vacuously, so a
    best abstraction of ∅ would have to be a ⊑-minimum of the domain, and
    [nbzic] has no ⊑-minimum: given any [a], pick [z ∈ γ a]
    ([rawzic_maximally_reduced_nonempty]); then [a] is not below
    [singleton_nb (z + 1)], whose γ is [{z + 1}], because [a ⊑ b] forces
    [γ a ⊆ γ b].

    It is [singleton_nb] that does the work here, not
    [rawzic_maximally_reduced_nonempty]: a domain whose elements are all
    γ-non-empty can still have a ⊑-minimum — in a one-element domain, that
    element is the minimum.

    Stated as a refutation, like [cong_ad]'s [alpha_non_empty]: the
    hypothesis yields a contradiction, never an element of [S]. *)
Lemma nbzic_alpha_non_empty (a : nbzic) (S : ℘ Z) :
  IsAlpha (A:=nbzic) a S -> (forall z, ~ (z ∈ S)) -> False.
Proof.
  move=> Ha Hnex.
  case: a Ha => a Hma Ha.
  have [z Hz] : nonempty_pred a := rawzic_maximally_reduced_nonempty a Hma.
  have Hle : exist _ a Hma ⊑[nbzic] singleton_nb (z + 1).
  { apply: (proj1 (Ha (singleton_nb (z + 1)))) => y Hy.
    exfalso. exact: Hnex y Hy. }
  have Hz' : z ∈ γ[nbzic] (exist _ a Hma) := Hz.
  have Hin : z ∈ γ[nbzic] (singleton_nb (z + 1))
    by apply: (sound_order (A:=nbzic) _ _ Hle).
  have Heq := proj1 (singleton_nb_gamma (z + 1)) z Hin.
  move: Heq => /propset_elem_of_iff. lia.
Qed.

(** [IsAlpha] on [nbzic] and on the raw product agree: neither domain
    admits a best abstraction of the empty set, and on a non-empty set they
    admit the same ones. No raw witness is left out — α of any set is
    maximally reduced ([is_alpha_maximally_reduced]), hence already in
    [nbzic]. *)
Lemma is_alpha_nbzic_iff_is_alpha_rawzic (a : nbzic) (S : ℘ Z) :
  IsAlpha (A:=nbzic) a S <-> IsAlpha (A:=rawzic) (`a) S.
Proof.
  split; last exact: Subset.Transport.is_alpha.
  move=> Ha.
  (* [⊑] and [γ] on [nbzic] are destructuring [let]s: they reduce only on an
     explicit pair, so the operand is split once here and stays split. *)
  case: a Ha => a Hma Ha b. split.
  - move=> Hsub.
    case: (nonempty_predP b) => [Hne|Hemp]; last first.
    { exfalso. apply: (nbzic_alpha_non_empty (exist _ a Hma) S Ha) => z Hz.
      exact: Hemp (ex_intro _ z (Hsub z Hz)). }
    have Hbest : BestAbstraction (A:=rawzic) (reduce_ne b) (γ[rawzic] b)
      by apply: best_abstraction_equiv;
         [ exact: reduce_nonempty_maximally_reduced b Hne
         | exact: reduce_ne_preserves_gamma b Hne ].
    have Hstep : a ⊑[rawzic] reduce_ne b.
    { apply: (proj1 (Ha (reduce_nb b Hne))) => y Hy.
      exact: (proj2 (reduce_ne_preserves_gamma b Hne) y (Hsub y Hy)). }
    apply: transitivity Hstep _.
    exact: (best_abstraction_is_optimal (BestAbstraction:=Hbest) b (fun _ H => H)).
  - move=> Hle y Hy.
    have HSa : S ⊆ γ[rawzic] a
      by apply: (proj2 (Ha (exist _ a Hma))); reflexivity.
    exact: (ad_γ_order_preserving (A:=rawzic) _ _ Hle y (HSa y Hy)).
Qed.

(** ** Singleton detection.

    [is_singleton a = Some n] when the interval component of [a] is the
    point interval [[n,n]], which forces [γ a ⊆ {n}] — every concrete
    value is [n]. (It does *not* assert [n ∈ γ a]: the congruence
    component may still rule [n] out, leaving [γ a] empty. Soundness as a
    "γ refines to at most {n}" certificate is all that is needed.) The
    test only inspects the interval, so it is computable and cheap; it is
    the building block for "constant operand" transfer-function cases
    (e.g. a constant divisor in [Z.rem]). *)
Lemma is_singleton_sound (a : rawzic) (n : Z) :
  ZInterval.is_singleton (fst a) = Some n -> forall c, c ∈ γ[rawzic] a -> c = n.
Proof.
  case: a => [[l h] cm]. rewrite /ZInterval.is_singleton /=.
  move=> Hs c [Hci _].
  exact: (proj1 (proj1 (ZIntervalTheory.is_singleton_spec l h n) Hs c) Hci).
Qed.

(** ** Building maximally-reduced elements from explicit bounds.

    Helpers to construct a genuine [nbzic] element denoting an
    interval [[l,h]] intersected with a congruence class [r + mℤ]. Reused by
    transfer-function counterexamples that need concrete operands. *)

(** The interval × congruence pair [([l,h], (r,m))] has a non-empty
    concretization as soon as [l <= h] and its lower endpoint lies on the
    congruence class (i.e. [m | l - r]): the point [l] is then in both
    components, hence in [γ]. *)
Lemma interval_cong_nonempty (l h r m : Z) (Hmge : 0 <= m) :
  (m | l - r) -> l <= h ->
  nonempty_pred ((WithTop.NotTop l, WithTop.NotTop h),
                 ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hl Hlh. exists l. split.
  - simpl. unfold_set. simpl. lia.
  - simpl. unfold_set. exact: Hl.
Qed.

(** The interval × congruence pair [([l,h], (r,m))] is maximally reduced
    whenever [0 < m], [l < h], and both endpoints lie on the congruence
    class [r + mℤ] (i.e. [m | l - r] and [m | h - r]). Such a pair is
    exactly an [RS_interval] shape, so it is maximally reduced on
    [collapsbot_rawzic] ([RS_interval_maximally_reduced]); being non-empty,
    this transports down to [rawzic]
    ([collapsbot_rawzic_maximally_reduced_nonempty]). *)
Lemma interval_cong_maximally_reduced (l h r m : Z) (Hmge : 0 <= m) :
  0 < m -> (m | l - r) -> (m | h - r) -> l < h ->
  MaximallyReduced (A:=rawzic)
    ((WithTop.NotTop l, WithTop.NotTop h), ZCongruence.mk_cong r m Hmge).
Proof.
  move=> Hm Hl Hh Hlh.
  apply (proj1 (collapsbot_rawzic_maximally_reduced_nonempty
                  ((WithTop.NotTop l, WithTop.NotTop h),
                   ZCongruence.mk_cong r m Hmge)
                  (interval_cong_nonempty l h r m Hmge Hl
                     (Z.lt_le_incl _ _ Hlh)))).
  exact: (RS_interval_maximally_reduced
            (WithTop.NotTop l) (WithTop.NotTop h) r m Hmge Hm Hl Hh Hlh).
Qed.

(** Build the [nbzic] element denoting the interval [[l,h]]
    intersected with the congruence class [r + mℤ], for the well-formed
    case [0 < m], [l < h], and both endpoints on [r + mℤ]. Its
    concretization is exactly the set of class points in range,
    [{l, l+m, …, h}]. *)
Definition interval_cong_elt (l h r m : Z) (Hmge : 0 <= m)
  (Hm : 0 < m) (Hl : (m | l - r)) (Hh : (m | h - r)) (Hlh : l < h)
  : nbzic :=
  exist _ ((WithTop.NotTop l, WithTop.NotTop h), ZCongruence.mk_cong r m Hmge)
          (interval_cong_maximally_reduced l h r m Hmge Hm Hl Hh Hlh).

(** Membership in [interval_cong_elt l h r m] is just being in range and on
    the congruence class — the two components, read off directly. *)
Lemma interval_cong_elt_gammaE (l h r m : Z) (Hmge : 0 <= m)
  (Hm : 0 < m) (Hl : (m | l - r)) (Hh : (m | h - r)) (Hlh : l < h) (z : Z) :
  z ∈ γ[nbzic] (interval_cong_elt l h r m Hmge Hm Hl Hh Hlh)
  <-> l <= z <= h /\ (m | z - r).
Proof.
  split.
  - move=> [Hi Hc]. have [? ?] : l <= z /\ z <= h by exact: Hi.
    by split; [lia | exact: Hc].
  - move=> [Hb Hc]. split; last exact: Hc.
    simpl. unfold_set. simpl. lia.
Qed.


(** * The meet is exact, and decides emptiness.

    Two facts, and the second is the point: after [reduce] the result is
    [is_bottomb] exactly when the intersection is empty, which is what a
    comparison against equality needs and what neither component can see
    alone. *)

Lemma meet_gamma (a2 a1 : rawzic) :
  γ[rawzic] (meet a2 a1) ⊆⊇ γ[rawzic] a2 ∩ γ[rawzic] a1.
Proof.
  move: a2 a1 => [i2 c2] [i1 c1]. rewrite /meet.
  (* The two [bottom] branches are one argument: the result is γ-empty, and a
     common element contradicts whichever test produced it. *)
  have Hbot : (forall z, z ∈ γ[rawzic] (i2, c2) -> z ∈ γ[rawzic] (i1, c1) -> False) ->
      γ[rawzic] bottom ⊆⊇ γ[rawzic] (i2, c2) ∩ γ[rawzic] (i1, c1).
  { move=> Hno. apply/propset_equiv_iff => z. split.
    - move=> Hz. exfalso. exact: (proj1 bottom_gamma_empty z Hz).
    - by move=> [H2 H1]; exfalso; apply: (Hno z). }
  case Hnb: (ZInterval.non_bottomb (ZInterval.meet i2 i1)); last first.
  { apply: Hbot => z /rawzic_gammaE [Hi2 _] /rawzic_gammaE [Hi1 _].
    have Hne : ZInterval.non_bottomb (ZInterval.meet i2 i1)
      by apply/ZIntervalTheory.non_bottombP; apply/non_bottom_non_empty;
         exists z; apply/itv_meetE.
    by rewrite Hnb in Hne. }
  have Hc := ZCongruenceTheory.cong_meet_gammaE c2 c1.
  case Hcm: (ZCongruence.cong_meet c2 c1) Hc => [|c] Hc.
  { apply: Hbot => z /rawzic_gammaE [_ Hz2] /rawzic_gammaE [_ Hz1].
    exact: (proj2 Hc z (conj Hz2 Hz1)). }
  rewrite (reduce_preserves_gamma (ZInterval.meet i2 i1, c)).
  apply/propset_equiv_iff => z. rewrite !rawzic_gammaE /=. split.
  - move=> [/itv_meetE [Hi2 Hi1] Hz].
    have [Hz2 Hz1] := proj1 Hc z Hz. by split; split.
  - move=> [[Hi2 Hz2] [Hi1 Hz1]]. split; first by apply/itv_meetE.
    exact: (proj2 Hc z (conj Hz2 Hz1)).
Qed.

(** [meet]'s output is a [reduce] or the canonical [bottom], so it is already
    in the shape [zic] asks for. Everything below reads the meet through this
    one case split rather than re-running [reduce_reduced_shape]. *)
Lemma meet_zic_pred (a2 a1 : rawzic) : zic_pred (meet a2 a1).
Proof.
  move: a2 a1 => [i2 c2] [i1 c1]. rewrite /meet.
  case: (ZInterval.non_bottomb _); last by right; exact: is_bottom_bottom.
  case: (ZCongruence.cong_meet c2 c1) => [|c].
  - right. exact: is_bottom_bottom.
  - exact: reduce_zic_pred.
Qed.

(** A non-[is_bottomb] result is maximally reduced, and maximal reduction
    forces a witness ([rawzic_maximally_reduced_nonempty]). *)
Lemma meet_non_bottom_witness (a2 a1 : rawzic) :
  is_bottomb (meet a2 a1) = false -> exists z, z ∈ γ[rawzic] (meet a2 a1).
Proof.
  move=> Hnb. case: (meet_zic_pred a2 a1) => [Hmr | Hbot].
  - exact: rawzic_maximally_reduced_nonempty.
  - by move/is_bottomP: Hbot; rewrite Hnb.
Qed.

(** ...and the converse: [is_bottomb] is γ-emptiness, so the two together
    make [is_bottomb (meet a2 a1)] the decision procedure for "no common
    element". *)
Lemma meet_bottom_empty (a2 a1 : rawzic) (z : Z) :
  is_bottomb (meet a2 a1) = true -> ~ (z ∈ γ[rawzic] a2 /\ z ∈ γ[rawzic] a1).
Proof.
  move=> Hb Hz.
  have Hin : z ∈ γ[rawzic] (meet a2 a1) := proj2 (meet_gamma a2 a1) z Hz.
  have Hbot : is_bottom (meet a2 a1) by apply/is_bottomP; rewrite Hb.
  exact: (proj1 (is_bottom_gamma_empty _ Hbot) z Hin).
Qed.

(** [disjointb] is [meet]'s bottom test, computed without the meet. One
    algorithm, so the two optimality results below are stated once and read
    through this equation; the interval-first test is sound because reducing a
    γ-empty interval leaves it γ-empty, which [reduced_shape_nonempty_or_bottom]
    already says. *)
Lemma disjointb_E (a2 a1 : rawzic) :
  is_bottomb (meet a2 a1) = disjointb a2 a1.
Proof.
  move: a2 a1 => [i2 c2] [i1 c1]. rewrite /meet /disjointb.
  case: (ZInterval.non_bottomb (ZInterval.meet i2 i1)) => //.
  by case: (ZCongruence.cong_meet c2 c1).
Qed.


(** ...and the same two facts read through [disjointb], which is what the
    comparisons actually call. *)
Lemma disjointb_empty (a2 a1 : rawzic) (z : Z) :
  disjointb a2 a1 = true -> ~ (z ∈ γ[rawzic] a2 /\ z ∈ γ[rawzic] a1).
Proof. rewrite -disjointb_E. exact: meet_bottom_empty. Qed.

Lemma disjointb_witness (a2 a1 : rawzic) :
  disjointb a2 a1 = false ->
  exists z, z ∈ γ[rawzic] a2 /\ z ∈ γ[rawzic] a1.
Proof.
  rewrite -disjointb_E => Hb.
  have [z Hz] := meet_non_bottom_witness a2 a1 Hb.
  exists z. exact: (proj1 (meet_gamma a2 a1) z Hz).
Qed.


(** * Split according to the sign, based on congruence information.

    This is [Split.split_at] at the [(-1, 0)] cut, and the arithmetic already
    exists: [high_bound_reduce_z hz r m] is the greatest class member at or
    below [hz] — the cut point at [hz := -1], and [reduce]'s cong → itv
    direction at the operand's own bound. *)

(** The singleton class [m = 0] is [{r}]: it has a member on a side exactly
    when [r] is on that side, so the test is on [r] and the snap is [r]. A
    positive modulus always has one on each side, hence no test. *)
Definition zic_snap_strictly_negative (l h r m : Z) (Hm : 0 <= m)
  : WithBottom.with_bottom Z :=
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ => if r <? 0 then snap_strictly_negative l h r else WithBottom.Bot
  | right Hnz =>
      snap_strictly_negative l h
        (high_bound_reduce_z (-1) r m (modulus_pos m Hm Hnz))
  end.

Definition zic_snap_positive_or_zero (l h r m : Z) (Hm : 0 <= m)
  : WithBottom.with_bottom Z :=
  match Sumbool.sumbool_of_bool (Z.eqb m 0) with
  | left _ => if 0 <=? r then snap_positive_or_zero l h r else WithBottom.Bot
  | right Hnz =>
      snap_positive_or_zero l h
        (low_bound_reduce_z 0 r m (modulus_pos m Hm Hnz))
  end.

Definition zic_split (l h r m : Z) (Hm : 0 <= m) : sign_split (Z * Z) (Z * Z) :=
  split_at l h (zic_snap_strictly_negative l h r m Hm)
               (zic_snap_positive_or_zero l h r m Hm).

(** A piece is the class cut to the piece's bounds, because γ of the product
    is the intersection of the components' and the split moves bounds only. *)
Definition zic_piece_gamma (c : ZCongruence.zcongruence) (p : Z * Z) : ℘ Z :=
  γ[rawzic] ((WithTop.NotTop (fst p), WithTop.NotTop (snd p)), c).

Lemma zic_piece_gamma_E (c : ZCongruence.zcongruence) (p : Z * Z) :
  zic_piece_gamma c p ⊆⊇ restrict_to_bounds (γ[cong_ad] c) p.
Proof.
  case: p => a b. apply/propset_equiv_iff => z. split.
  - move/rawzic_gammaE => [Hi Hc]. apply/restrict_to_bounds_E.
    split; first exact: Hc.
    split; [exact: (gamma_itv_low a _ z Hi) | exact: (gamma_itv_high _ b z Hi)].
  - move/restrict_to_bounds_E => [Hc [Hzl Hzh]].
    apply/rawzic_gammaE. split; last exact: Hc.
    by split; unfold_set; simpl; lia.
Qed.

(** [bound_reduced] enters only here, and only as "this bound is a class
    member" — one bound per side, which is all [Split]'s clamp asks. *)
Lemma zic_snap_strictly_negative_spec (l h r m : Z) (Hm : 0 <= m) :
  bound_reduced r m (WithTop.NotTop h) -> l <= h ->
  is_snap_low (restrict_to_bounds (γ[cong_ad] (ZCongruence.mk_cong r m Hm)) (l, h))
              (-1) (zic_snap_strictly_negative l h r m Hm).
Proof.
  rewrite /bound_reduced => Hh0 Hlh.
  have HhM : h ∈ γ[cong_ad] (ZCongruence.mk_cong r m Hm)
    by apply/ZCongruenceTheory.cong_gammaE.
  rewrite /zic_snap_strictly_negative.
  case: (Sumbool.sumbool_of_bool (Z.eqb m 0)) => [Hm0 | Hnz].
  - move: Hm0 => /Z.eqb_eq Hm0. subst m.
    have Hpin : forall c, c ∈ γ[cong_ad] (ZCongruence.mk_cong r 0 Hm) -> c = r
      by move=> c /ZCongruenceTheory.cong_gammaE [k Hk]; lia.
    case: (Z.ltb_spec r 0) => Hr.
    + apply: (snap_strictly_negative_spec _ l h _ Hlh HhM).
      split; first by apply/ZCongruenceTheory.cong_gammaE; exists 0; lia.
      split; first lia.
      by move=> c /Hpin -> _; lia.
    + by apply: snap_low_absent => c /Hpin ->; lia.
  - apply: (snap_strictly_negative_spec _ l h _ Hlh HhM).
    split; first by apply/ZCongruenceTheory.cong_gammaE;
                    exact: high_bound_reduce_z_cong.
    split; first exact: (high_bound_reduce_z_le (-1) r m (modulus_pos m Hm Hnz)).
    move=> c /ZCongruenceTheory.cong_gammaE Hc Hcb.
    exact: (high_bound_reduce_z_largest (-1) r m c (modulus_pos m Hm Hnz) Hcb Hc).
Qed.

Lemma zic_snap_positive_or_zero_spec (l h r m : Z) (Hm : 0 <= m) :
  bound_reduced r m (WithTop.NotTop l) -> l <= h ->
  is_snap_high (restrict_to_bounds (γ[cong_ad] (ZCongruence.mk_cong r m Hm)) (l, h))
               0 (zic_snap_positive_or_zero l h r m Hm).
Proof.
  rewrite /bound_reduced => Hl0 Hlh.
  have HlM : l ∈ γ[cong_ad] (ZCongruence.mk_cong r m Hm)
    by apply/ZCongruenceTheory.cong_gammaE.
  rewrite /zic_snap_positive_or_zero.
  case: (Sumbool.sumbool_of_bool (Z.eqb m 0)) => [Hm0 | Hnz].
  - move: Hm0 => /Z.eqb_eq Hm0. subst m.
    have Hpin : forall c, c ∈ γ[cong_ad] (ZCongruence.mk_cong r 0 Hm) -> c = r
      by move=> c /ZCongruenceTheory.cong_gammaE [k Hk]; lia.
    case: (Z.leb_spec 0 r) => Hr.
    + apply: (snap_positive_or_zero_spec _ l h _ Hlh HlM).
      split; first by apply/ZCongruenceTheory.cong_gammaE; exists 0; lia.
      split; first lia.
      by move=> c /Hpin -> _; lia.
    + by apply: snap_high_absent => c /Hpin ->; lia.
  - apply: (snap_positive_or_zero_spec _ l h _ Hlh HlM).
    split; first by apply/ZCongruenceTheory.cong_gammaE;
                    exact: low_bound_reduce_z_cong.
    split; first exact: (low_bound_reduce_z_ge 0 r m (modulus_pos m Hm Hnz)).
    move=> c /ZCongruenceTheory.cong_gammaE Hc Hcb.
    exact: (low_bound_reduce_z_smallest 0 r m c (modulus_pos m Hm Hnz) Hcb Hc).
Qed.

Lemma zic_split_exact (l h r m : Z) (Hm : 0 <= m) :
  bound_reduced r m (WithTop.NotTop l) -> bound_reduced r m (WithTop.NotTop h) ->
  l <= h ->
  γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), ZCongruence.mk_cong r m Hm)
  ⊆⊇ split_gamma (zic_piece_gamma (ZCongruence.mk_cong r m Hm))
                 (zic_piece_gamma (ZCongruence.mk_cong r m Hm))
                 (zic_split l h r m Hm).
Proof.
  move=> Hl0 Hh0 Hlh.
  set c := ZCongruence.mk_cong r m Hm.
  have HE := split_at_zero_exact (γ[cong_ad] c) l h _ _
               (zic_snap_strictly_negative_spec l h r m Hm Hh0 Hlh)
               (zic_snap_positive_or_zero_spec l h r m Hm Hl0 Hlh).
  rewrite /zic_split.
  transitivity (restrict_to_bounds (γ[cong_ad] c) (l, h));
    first exact: (zic_piece_gamma_E c (l, h)).
  transitivity (split_gamma (restrict_to_bounds (γ[cong_ad] c))
                            (restrict_to_bounds (γ[cong_ad] c))
                            (split_at l h
                               (zic_snap_strictly_negative l h r m Hm)
                               (zic_snap_positive_or_zero l h r m Hm)));
    first exact: HE.
  by apply: split_gamma_ext => q; symmetry; exact: (zic_piece_gamma_E c q).
Qed.

(** The low bound is a class member, so the split has a piece. *)
Lemma zic_split_not_none (l h r m : Z) (Hm : 0 <= m) :
  bound_reduced r m (WithTop.NotTop l) -> bound_reduced r m (WithTop.NotTop h) ->
  l <= h ->
  zic_split l h r m Hm <> SplitNone.
Proof.
  move=> Hl0 Hh0 Hlh.
  have HlM : l ∈ γ[cong_ad] (ZCongruence.mk_cong r m Hm)
    by apply/ZCongruenceTheory.cong_gammaE.
  apply: (split_at_zero_not_none (γ[cong_ad] (ZCongruence.mk_cong r m Hm)) l h l);
    [by apply/restrict_to_bounds_E; split=> //; split; lia
    | exact: (zic_snap_strictly_negative_spec l h r m Hm Hh0 Hlh)
    | exact: (zic_snap_positive_or_zero_spec l h r m Hm Hl0 Hlh)].
Qed.

Lemma zic_split_bounds (l h r m : Z) (Hm : 0 <= m) :
  bound_reduced r m (WithTop.NotTop l) -> bound_reduced r m (WithTop.NotTop h) ->
  l <= h ->
  split_all
    (fun n => l <= fst n /\ fst n <= snd n /\ snd n <= h /\ snd n < 0
              /\ (m | fst n - r))
    (fun p => l <= fst p /\ fst p <= snd p /\ snd p <= h /\ 0 <= fst p
              /\ (m | fst p - r))
    (zic_split l h r m Hm).
Proof.
  move=> Hl0 Hh0 Hlh.
  have Hd := zic_snap_strictly_negative_spec l h r m Hm Hh0 Hlh.
  have Hu := zic_snap_positive_or_zero_spec l h r m Hm Hl0 Hlh.
  have HlM : l ∈ γ[cong_ad] (ZCongruence.mk_cong r m Hm)
    by apply/ZCongruenceTheory.cong_gammaE.
  have HhM : h ∈ γ[cong_ad] (ZCongruence.mk_cong r m Hm)
    by apply/ZCongruenceTheory.cong_gammaE.
  have HB := split_at_zero_bounds _ l h _ _ Hd Hu.
  have HM := split_at_zero_members _ l h _ _ HlM HhM Hd Hu.
  apply: (split_all_mono _ _ _ _ _ _ _ (split_all_and _ _ _ _ _ HB HM));
    move=> q [[A [B [C D]]] [Hf _]]; repeat split => //; try lia;
    exact: (proj1 (ZCongruenceTheory.cong_gammaE r m Hm (fst q)) Hf).
Qed.
