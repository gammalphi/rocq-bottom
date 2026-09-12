(* ZIntervalKnownBitsTheory.v - Reduced product of integer intervals and
   known bits.

   The carrier is [interval * must0_must1] (an interval paired with a mask
   pair), and γ is the componentwise intersection. One layer of structure,
   where [ZIntervalCongruenceTheory.v] has three:

   - [Conjunction.ajsl] over [itv] and [kb_al] gives the carrier, the
     componentwise γ, the componentwise [⊑] and the componentwise join.
   - [MaximallyReducedSubset] on top of it is [nbzikb].

   | domain    | kind | members                      |
   |-----------|------|------------------------------|
   | [rawzikb] | ajsl | every pair                   |
   | [nbzikb]  | ajsl | the [MaximallyReduced] pairs |

   No bottom layer of either kind. [CollapsedBottom] is what [reduce]'s theory
   runs on and there is no [reduce] here; [CanonicalBottom] is what a partial
   operation lands in and there is no partial operation. Maximal reduction
   already excludes every γ-empty pair
   ([rawzikb_maximally_reduced_nonempty_nn]), the γ-empty *mask* pairs
   included, so [nbzikb] carries no [kb_non_bottom] layer either.

   STATUS: [nbzikb]: sound + JoinIsLUB. Members are γ-non-empty, have both
   components α of the pair's γ ([rawzikb_is_alpha_split]), and have their
   finite bounds attained ([maximally_reduced_low_member] / [_high_member]).
   The optimality statements for the forward digit DP are in
   [Transfer_function/ZIntervalKnownBits/]. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool.
Require Import base Abstraction AbstractLattice AbstractionCombination
  BoundAbstraction Quadrivalent QuadrivalentTheory
  ZInterval ZIntervalTheory KnownBits KnownBitsTheory
  ZIntervalKnownBits.

Open Scope Z_scope.

(** * The unreduced product. *)

Definition rawzikb : abstract_join_semilattice Z := Conjunction.ajsl itv kb_al.

Instance rawzikb_join_is_lub : JoinIsLUB rawzikb.
Proof. apply Conjunction.Conjunction_JoinIsLUB; apply _. Qed.

Lemma rawzikb_is_alpha_split (i : interval) (kb : must0_must1) (S : ℘ Z) :
  IsAlpha (A:=rawzikb) (i, kb) S <->
  IsAlpha (A:=itv) i S /\ IsAlpha (A:=kb_ad) kb S.
Proof. exact: (Conjunction.is_alpha_pair_iff itv kb_al i kb S). Qed.

(** γ of the product, on a pair. [Conjunction.gammaE] says the same
    thing, but only of an explicit [(i, kb)]: the product γ is a destructuring
    [let], so it stays stuck until the operand is cased — and casing is what a
    caller usually cannot do, the operand being fixed in the goal and in the
    other hypotheses. *)
Lemma rawzikb_gammaE (a : rawzikb) (c : Z) :
  c ∈ γ[rawzikb] a <-> c ∈ γ[itv] (fst a) /\ c ∈ γ[kb_ad] (snd a).
Proof. case: a => ia ka. exact: (Conjunction.gammaE itv kb_al c ia ka). Qed.

Lemma gamma_fst_itv (a : rawzikb) (c : Z) :
  c ∈ γ[rawzikb] a -> c ∈ γ[itv] (fst a).
Proof. by move/rawzikb_gammaE => [Hi _]. Qed.

Lemma gamma_snd_kb (a : rawzikb) (c : Z) :
  c ∈ γ[rawzikb] a -> c ∈ γ[kb_ad] (snd a).
Proof. by move/rawzikb_gammaE => [_ Hk]. Qed.

(** ** Stability, assembled from the component leaves. [Conjunction]'s order
    and γ are destructuring [let]s, so the pairs have to be split before
    resolution sees the conjunction. *)

Global Instance rawzikb_le_stable (a b : rawzikb) : Stable (a ⊑[rawzikb] b).
Proof. case: a => i1 k1; case: b => i2 k2. exact _. Qed.

Global Instance rawzikb_gamma_stable (z : Z) (a : rawzikb) :
  Stable (z ∈ γ[rawzikb] a).
Proof. exact: (stable_of_iff _ _ (rawzikb_gammaE a z)). Qed.

Global Instance is_alpha_rawzikb_stable (a : rawzikb) (S : ℘ Z) :
  Stable (IsAlpha (A:=rawzikb) a S).
Proof. rewrite /IsAlpha. exact _. Qed.

(** * Maximal reduction forces a non-empty γ.

    The interval component of a maximally-reduced pair is α of the pair's
    concretization ([rawzikb_is_alpha_split]), and ∅ has no interval
    abstraction ([itv_is_alpha_nonempty_nn]). So non-emptiness is not a layer
    of its own, exactly as for [nbzic] — and here it also disposes of the
    known-bits bottoms, which are γ-empty for the same reason.

    In [¬¬] form, with a witness-continuation wrapper: [nbzic]'s counterpart
    concludes a plain [nonempty_pred] because [reduce] decides it there
    ([ZIntervalCongruenceTheory.nonempty_predP]), and this product has no
    [reduce] to decide it with. *)
Lemma rawzikb_maximally_reduced_nonempty_nn (a : rawzikb) :
  MaximallyReduced (A:=rawzikb) a -> ~ ~ (exists c, c ∈ γ[rawzikb] a).
Proof.
  case: a => i kb Hmr.
  have Ha : IsAlpha (A:=rawzikb) (i, kb) (γ[rawzikb] (i, kb))
    by apply/is_alpha_iff_best_abstraction.
  have [Hitv _] := proj1 (rawzikb_is_alpha_split i kb _) Ha.
  exact: (itv_is_alpha_nonempty_nn i _ Hitv).
Qed.

Lemma rawzikb_maximally_reduced_nonempty_witness {G : Prop} `{Stable G}
      (a : rawzikb) :
  MaximallyReduced (A:=rawzikb) a -> ((exists c, c ∈ γ[rawzikb] a) -> G) -> G.
Proof.
  move=> Hmr Hk. apply: stable => Hng.
  apply: (rawzikb_maximally_reduced_nonempty_nn a Hmr) => Hex.
  exact: (Hng (Hk Hex)).
Qed.

(** ** A reduced pair's finite bounds are members of its γ.

    ¬¬-stable in the conclusion, for [itv_attained_low_witness] and
    [rawzikb_maximally_reduced_nonempty_witness]; membership is decidable at
    every use. *)
Lemma maximally_reduced_low_member {G : Prop} `{Stable G}
      (a : rawzikb) (lz : Z) :
  MaximallyReduced (A:=rawzikb) a -> fst (fst a) = WithTop.NotTop lz ->
  (lz ∈ γ[rawzikb] a -> G) -> G.
Proof.
  case: a => [[l h] kb] Hmr /= Hl Hk.
  have Ha : IsAlpha (A:=rawzikb) ((l, h), kb) (γ[rawzikb] ((l, h), kb))
    by apply/is_alpha_iff_best_abstraction.
  have [Hi _] := proj1 (rawzikb_is_alpha_split (l, h) kb _) Ha.
  apply: (rawzikb_maximally_reduced_nonempty_witness ((l, h), kb) Hmr) => Hne.
  apply: (BoundAbstraction.itv_attained_low_witness l h _ Hi Hne) => Hat.
  apply: Hk. move: Hat. by rewrite /BoundAbstraction.attained Hl.
Qed.

Lemma maximally_reduced_high_member {G : Prop} `{Stable G}
      (a : rawzikb) (hz : Z) :
  MaximallyReduced (A:=rawzikb) a -> snd (fst a) = WithTop.NotTop hz ->
  (hz ∈ γ[rawzikb] a -> G) -> G.
Proof.
  case: a => [[l h] kb] Hmr /= Hh Hk.
  have Ha : IsAlpha (A:=rawzikb) ((l, h), kb) (γ[rawzikb] ((l, h), kb))
    by apply/is_alpha_iff_best_abstraction.
  have [Hi _] := proj1 (rawzikb_is_alpha_split (l, h) kb _) Ha.
  apply: (rawzikb_maximally_reduced_nonempty_witness ((l, h), kb) Hmr) => Hne.
  apply: (BoundAbstraction.itv_attained_high_witness l h _ Hi Hne) => Hat.
  apply: Hk. move: Hat. by rewrite /BoundAbstraction.attained Hh.
Qed.

(** * [nbzikb]: the maximally-reduced subset of [rawzikb]. *)

Definition nbzikb : abstract_join_semilattice Z :=
  MaximallyReducedSubset.ajsl rawzikb.

Instance nbzikb_join_is_lub : JoinIsLUB nbzikb.
Proof. exact: MaximallyReducedSubset.MaximallyReducedSubset_JoinIsLUB. Qed.

(** Raw carrier of an [nbzikb] element. The [Subset] layer erases, so this is
    the identity on the flat pair. *)
Definition nb_car (x : nbzikb) : rawzikb := proj1_sig x.

Lemma nb_gamma_car (a : nbzikb) : γ[nbzikb] a = γ[rawzikb] (nb_car a).
Proof. by case: a => [a0 p]. Qed.

(** The carrier proof, read back: an [nbzikb] is maximally reduced *as a raw
    pair*, which is what the transfer functions that read a bound off the
    interval ask of their operand. *)
Lemma nb_maximally_reduced (x : nbzikb) :
  MaximallyReduced (A:=rawzikb) (nb_car x).
Proof. by case: x => [a0 m]. Qed.

Lemma nb_nonempty_witness {G : Prop} `{Stable G} (x : nbzikb) :
  ((exists c, c ∈ γ[rawzikb] (nb_car x)) -> G) -> G.
Proof.
  case: x => [a0 m] Hk.
  exact: (rawzikb_maximally_reduced_nonempty_witness a0 m Hk).
Qed.

(** ** The join, as a plain function.

    [ZIntervalKnownBits.join] is [rawzikb]'s [ajsl_join] field spelled out;
    [join_E] is the agreement, and [join_maximally_reduced] transports
    [MaximallyReducedSubset.join_closed] across it, which is what lets the
    export layer build an [nbzikb] without naming the field — extraction
    keeps a record projection as one. *)
Lemma join_E (a2 a1 : rawzikb) :
  ZIntervalKnownBits.join a2 a1 = a2 ⊔[rawzikb] a1.
Proof. by case: a2 => i2 k2; case: a1 => i1 k1. Qed.

Lemma join_maximally_reduced (a2 a1 : rawzikb) :
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (ZIntervalKnownBits.join a2 a1).
Proof.
  move=> H2 H1. rewrite join_E.
  exact: (MaximallyReducedSubset.join_closed rawzikb a2 a1 H2 H1).
Qed.

(** * The point element [{k}].

    [KnownBits.singleton] pins γ to [{k}] on its own and the interval component adds
    nothing; the pair is α of [{k}] because each component is
    ([itv_singleton_is_alpha], [kb_singleton_is_alpha]). *)

Lemma singleton_gamma_eq (k : Z) :
  γ[rawzikb] (ZIntervalKnownBits.singleton k) ⊆⊇ {[ x | x = k ]}.
Proof.
  apply propset_equiv_iff => v. split.
  - move/rawzikb_gammaE => [_ /= Hkb].
    exact: (proj1 (kb_singleton_gamma k) v Hkb).
  - move/propset_elem_of_iff => ->. apply/rawzikb_gammaE. split.
    + by apply/itv_singleton_memE.
    + apply: (proj2 (kb_singleton_gamma k)). by apply/propset_elem_of_iff.
Qed.

Lemma singleton_maximally_reduced (k : Z) :
  MaximallyReduced (A:=rawzikb) (ZIntervalKnownBits.singleton k).
Proof.
  apply: (is_alpha_maximally_reduced _ {[ x | x = k ]}).
  apply/rawzikb_is_alpha_split. split.
  - exact: itv_singleton_is_alpha.
  - exact: kb_singleton_is_alpha.
Qed.

Definition singleton_nb (k : Z) : nbzikb :=
  exist _ (ZIntervalKnownBits.singleton k) (singleton_maximally_reduced k).

Lemma singleton_nb_gamma (k : Z) :
  γ[nbzikb] (singleton_nb k) ⊆⊇ {[ x | x = k ]}.
Proof. exact: singleton_gamma_eq k. Qed.
