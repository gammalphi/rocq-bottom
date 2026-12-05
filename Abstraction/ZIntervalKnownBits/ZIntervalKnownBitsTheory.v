(* ZIntervalKnownBitsTheory.v - Reduced product of integer intervals and
   known bits.

   The carrier is [interval * must0_must1] (an interval paired with a mask
   pair), and γ is the componentwise intersection. One layer of structure,
   where [ZIntervalCongruenceTheory.v] has three:

   - [Conjunction.ajsl] over [itv] and [knownbits] gives the carrier, the
     componentwise γ, the componentwise [⊑] and the componentwise join.
   - [MaximallyReducedSubset] on top of it is [nbzikb].

   | domain    | kind | members                      |
   |-----------|------|------------------------------|
   | [rawzikb] | ajsl | every pair                   |
   | [nbzikb]  | ajsl | the [MaximallyReduced] pairs |

   No named bottom layer. [reduce]'s bestness is stated on
   [CollapsedBottom.ad rawzikb] directly; [CanonicalBottom] is what a partial
   operation lands in and there is no partial operation. Maximal reduction
   already excludes every γ-empty pair
   ([rawzikb_maximally_reduced_nonempty_nn]), the γ-empty *mask* pairs
   included, so [nbzikb] carries no [kb_non_bottom] layer either.

   STATUS: [nbzikb]: sound + JoinIsLUB. Members are γ-non-empty, have both
   components α of the pair's γ ([rawzikb_is_alpha_split]), and have their
   finite bounds attained ([maximally_reduced_low_member] / [_high_member]).
   [reduce] is best ([reduce_best]), and [reduce_nb] lands a γ-non-empty
   pair in [nbzikb]. The optimality statements for the forward digit DP are
   in [Transfer_function/ZIntervalKnownBits/]. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool.
Require Import base Abstraction AbstractLattice AbstractionCombination
  BoundAbstraction Quadrivalent QuadrivalentTheory
  ZInterval ZIntervalTheory KnownBits KnownBitsTheory ZTheory
  ZIntervalKnownBits Split SplitTheory Primitives.

Open Scope Z_scope.

(** * The unreduced product. *)

Definition rawzikb : abstract_join_semilattice Z :=
  Conjunction.ajsl itv knownbits.

Instance rawzikb_join_is_lub : JoinIsLUB rawzikb.
Proof. apply Conjunction.Conjunction_JoinIsLUB; apply _. Qed.

(** Bottom when either component is. *)
Definition rawzikb_bottomb (p : interval * must0_must1) : bool :=
  itv_bottomb (fst p) || kb_bottomb (snd p).

Global Instance rawzikb_bottom_test : BottomTest rawzikb rawzikb_bottomb.
Proof.
  move=> [i kb] /orP [H|H]; split=> c Hc; try by case: Hc.
  - case: Hc => Hi _. exact: (proj1 (bottomb_empty (A:=itv) i H) c Hi).
  - case: Hc => _ Hk. exact: (proj1 (bottomb_empty (A:=knownbits) kb H) c Hk).
Qed.

Lemma rawzikb_is_alpha_split (i : interval) (kb : must0_must1) (S : ℘ Z) :
  IsAlpha (A:=rawzikb) (i, kb) S <->
  IsAlpha (A:=itv) i S /\ IsAlpha (A:=knownbits) kb S.
Proof. exact: (Conjunction.is_alpha_pair_iff itv knownbits i kb S). Qed.

(** γ of the product, on a pair. [Conjunction.gammaE] says the same
    thing, but only of an explicit [(i, kb)]: the product γ is a destructuring
    [let], so it stays stuck until the operand is cased — and casing is what a
    caller usually cannot do, the operand being fixed in the goal and in the
    other hypotheses. *)
Lemma rawzikb_gammaE (a : rawzikb) (c : Z) :
  c ∈ γ[rawzikb] a <-> c ∈ γ[itv] (fst a) /\ c ∈ γ[knownbits] (snd a).
Proof. case: a => ia ka. exact: (Conjunction.gammaE itv knownbits c ia ka). Qed.

Lemma gamma_fst_itv (a : rawzikb) (c : Z) :
  c ∈ γ[rawzikb] a -> c ∈ γ[itv] (fst a).
Proof. by move/rawzikb_gammaE => [Hi _]. Qed.

Lemma gamma_snd_kb (a : rawzikb) (c : Z) :
  c ∈ γ[rawzikb] a -> c ∈ γ[knownbits] (snd a).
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

(** The mask component of a reduced pair is non-bottom. What the known-bits
    transfer functions ask of an operand, and it is the [¬¬]-witness again:
    [kb_non_bottom] is a [∀] of negations, hence stable, so the existential
    never has to be produced. *)
Lemma nb_kb_non_bottom (a : rawzikb) :
  MaximallyReduced (A:=rawzikb) a -> kb_non_bottom (snd a).
Proof.
  move=> Hmr.
  apply: (rawzikb_maximally_reduced_nonempty_witness a Hmr) => -[c Hc].
  apply/kb_non_bottom_non_empty. exists c. exact: gamma_snd_kb Hc.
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

(** A piece is the mask cut to the piece's bounds — [Split.restrict_to_bounds]
    at [M := γ[knownbits] kb] — because γ of the product is the intersection
    of the components' and the split moves bounds only. This is what carries the
    generic lemmas onto [rawzikb]. *)
Definition zikb_piece_gamma (kb : must0_must1) (p : Z * Z) : ℘ Z :=
  γ[rawzikb] ((WithTop.NotTop (fst p), WithTop.NotTop (snd p)), kb).

Lemma zikb_piece_gamma_E (kb : must0_must1) (p : Z * Z) :
  zikb_piece_gamma kb p ⊆⊇ restrict_to_bounds (γ[knownbits] kb) p.
Proof.
  case: p => a b. apply/propset_equiv_iff => c. split.
  - move/rawzikb_gammaE => [Hi Hk]. apply/restrict_to_bounds_E.
    split; first exact: Hk.
    split; [exact: (gamma_itv_low a _ c Hi) | exact: (gamma_itv_high _ b c Hi)].
  - move/restrict_to_bounds_E => [Hk [Hcl Hch]].
    apply/rawzikb_gammaE. split; last exact: Hk.
    by split; unfold_set; simpl; lia.
Qed.

(** Both bounds of a maximally-reduced pair are members. That is the whole
    content of reducedness here: it is what puts a mask field inside the
    interval, and so what makes the field read below *best* rather than merely
    legal. Each [¬¬]-witness is spent inside its own [have], whose conclusion
    is decidable. *)
Lemma zikb_bounds_members (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  kb_non_bottom kb /\ l <= h /\ l ∈ γ[knownbits] kb /\ h ∈ γ[knownbits] kb.
Proof.
  move=> Hmr.
  have Hnb := nb_kb_non_bottom _ Hmr.
  have Hl0 : fst (fst ((WithTop.NotTop l, WithTop.NotTop h), kb))
             = WithTop.NotTop l by [].
  have Hh0 : snd (fst ((WithTop.NotTop l, WithTop.NotTop h), kb))
             = WithTop.NotTop h by [].
  have Hlh : l <= h.
  { apply: (maximally_reduced_low_member _ l Hmr Hl0) => Hlm.
    exact: (gamma_itv_high _ h l (gamma_fst_itv _ l Hlm)). }
  have Hlk : l ∈ γ[knownbits] kb.
  { apply: (maximally_reduced_low_member _ l Hmr Hl0) => Hlm.
    exact: (gamma_snd_kb _ l Hlm). }
  have Hhk : h ∈ γ[knownbits] kb.
  { apply: (maximally_reduced_high_member _ h Hmr Hh0) => Hhm.
    exact: (gamma_snd_kb _ h Hhm). }
  by repeat split.
Qed.

(** ** The two snaps meet [Split]'s contract.

    Both bounds are members — that is what [MaximallyReduced] buys — so a
    sign-uniform operand's own bound is extremal on its side, and a crossing
    one has both mask fields inside its range. Each [¬¬]-witness is spent
    inside its own [have], whose conclusion is decidable. *)
Lemma zikb_snap_strictly_negative_spec (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  is_snap_low (restrict_to_bounds (γ[knownbits] kb) (l, h)) (-1)
              (zikb_snap_strictly_negative l h kb).
Proof.
  move=> Hmr. have [Hnb [Hlh [Hlk Hhk]]] := zikb_bounds_members l h kb Hmr.
  rewrite /zikb_snap_strictly_negative. case: (Z.ltb_spec kb.(must0) 0) => Hm0.
  - apply: (snap_strictly_negative_spec _ l h _ Hlh Hhk).
    split; first exact: kb_must0_member.
    split; first lia.
    by move=> c Hc Hcb; apply: kb_must0_greatest => //; lia.
  - apply: snap_low_absent => c Hc. case: (Z.ltb_spec c 0) => Hcn; last lia.
    have := kb_must0_neg kb c Hc Hcn. lia.
Qed.

Lemma zikb_snap_positive_or_zero_spec (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  is_snap_high (restrict_to_bounds (γ[knownbits] kb) (l, h)) 0
               (zikb_snap_positive_or_zero l h kb).
Proof.
  move=> Hmr. have [Hnb [Hlh [Hlk Hhk]]] := zikb_bounds_members l h kb Hmr.
  rewrite /zikb_snap_positive_or_zero. case: (Z.leb_spec 0 kb.(must1)) => Hm1.
  - apply: (snap_positive_or_zero_spec _ l h _ Hlh Hlk).
    split; first exact: kb_must1_member.
    split; first lia.
    by move=> c Hc Hcb; apply: kb_must1_least => //; lia.
  - apply: snap_high_absent => c Hc. case: (Z.leb_spec 0 c) => Hcn; last lia.
    have := kb_must1_nonneg kb c Hc Hcn. lia.
Qed.

(** ** The split, packaged for a caller that does not want the case analysis.

    [zikb_split_exact] says the pieces' γ's are exactly the original's, and
    [zikb_split_bounds] gives each piece the properties a scan needs of it.
    Both are the generic lemmas transported along [zikb_piece_gamma_E]; the
    mask-membership of the ends is the one part that is not generic. *)
Lemma zikb_split_exact (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  γ[rawzikb] ((WithTop.NotTop l, WithTop.NotTop h), kb)
  ⊆⊇ split_gamma (zikb_piece_gamma kb) (zikb_piece_gamma kb) (zikb_split l h kb).
Proof.
  move=> Hmr.
  have HE := split_at_zero_exact (γ[knownbits] kb) l h _ _
               (zikb_snap_strictly_negative_spec l h kb Hmr) (zikb_snap_positive_or_zero_spec l h kb Hmr).
  rewrite /zikb_split.
  transitivity (restrict_to_bounds (γ[knownbits] kb) (l, h));
    first exact: (zikb_piece_gamma_E kb (l, h)).
  transitivity (split_gamma (restrict_to_bounds (γ[knownbits] kb))
                            (restrict_to_bounds (γ[knownbits] kb))
                            (split_at l h
                               (zikb_snap_strictly_negative l h kb)
                               (zikb_snap_positive_or_zero l h kb)));
    first exact: HE.
  by apply: split_gamma_ext => q; symmetry; exact: (zikb_piece_gamma_E kb q).
Qed.

(** The low bound is a member, so the split has a piece. *)
Lemma zikb_split_not_none (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  zikb_split l h kb <> SplitNone.
Proof.
  move=> Hmr. have [_ [Hlh [Hlk _]]] := zikb_bounds_members l h kb Hmr.
  apply: (split_at_zero_not_none (γ[knownbits] kb) l h l);
    [by apply/restrict_to_bounds_E; split=> //; split; lia
    | exact: (zikb_snap_strictly_negative_spec l h kb Hmr)
    | exact: (zikb_snap_positive_or_zero_spec l h kb Hmr)].
Qed.

Lemma zikb_split_bounds (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  split_all
    (fun n => l <= fst n /\ fst n <= snd n /\ snd n <= h /\ snd n < 0
              /\ fst n ∈ γ[knownbits] kb /\ snd n ∈ γ[knownbits] kb)
    (fun p => l <= fst p /\ fst p <= snd p /\ snd p <= h /\ 0 <= fst p
              /\ fst p ∈ γ[knownbits] kb /\ snd p ∈ γ[knownbits] kb)
    (zikb_split l h kb).
Proof.
  move=> Hmr. have [_ [_ [Hlk Hhk]]] := zikb_bounds_members l h kb Hmr.
  have Hd := zikb_snap_strictly_negative_spec l h kb Hmr.
  have Hu := zikb_snap_positive_or_zero_spec l h kb Hmr.
  have HB := split_at_zero_bounds _ l h _ _ Hd Hu.
  have HM := split_at_zero_members _ l h _ _ Hlk Hhk Hd Hu.
  apply: (split_all_mono _ _ _ _ _ _ _ (split_all_and _ _ _ _ _ HB HM));
    by move=> q [[A [B [C D]]] [Hf Hs]]; repeat split => //; lia.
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

(** * The greatest element.

    [⊤] is maximally reduced: its γ is all of [Z], and the only pair whose γ
    contains all of [Z] is [⊤] itself, so there is no competitor to be beaten
    by. That makes it a member of [nbzikb], and it is what a transfer function
    widens to where it has nothing better — membership here is "best
    abstraction of my own γ", so a merely sound pair is not a legal answer
    until [reduce_ne] makes it one, as [zikb_bitop_dp] does on a [Top]
    bound. *)

Definition zikb_top : rawzikb := ZIntervalKnownBits.top.

Lemma zikb_top_gamma : γ[rawzikb] zikb_top ⊆⊇ full_set.
Proof.
  apply propset_equiv_iff => v. split => _; last first.
  - apply/rawzikb_gammaE. split; [by split | exact: kb_top_full].
  - by apply/propset_elem_of_iff.
Qed.

Lemma zikb_top_is_alpha : IsAlpha (A:=rawzikb) zikb_top full_set.
Proof.
  move=> a'. split; last first.
  - move=> Hle v _. apply: (sound_order (A:=rawzikb) _ _ Hle).
    apply: (proj2 zikb_top_gamma). by apply/propset_elem_of_iff.
  - move=> Hsub.
    have Hin : forall v : Z, v ∈ γ[rawzikb] a'
      by move=> v; apply: Hsub; apply/propset_elem_of_iff.
    case: a' Hsub Hin => [[bl bh] kb'] Hsub Hin. split.
    (* A finite bound is refuted by the value just outside it. *)
    + case: bl Hsub Hin => [|l] Hsub Hin; case: bh Hsub Hin => [|h] Hsub Hin;
        split => //.
      all: try (exfalso;
                have := gamma_itv_high _ h (h+1) (gamma_fst_itv _ _ (Hin (h+1))); lia).
      all: try (exfalso;
                have := gamma_itv_low l _ (l-1) (gamma_fst_itv _ _ (Hin (l-1))); lia).
    (* A forced bit is refuted by the two values that differ only there. *)
    + move=> i.
      have HT := proj1 (kb_gammaE kb' _)
                   (gamma_snd_kb _ _ (Hin (setbit_to 0 i true))) i.
      have HF := proj1 (kb_gammaE kb' _)
                   (gamma_snd_kb _ _ (Hin (setbit_to 0 i false))) i.
      rewrite testbit_over_setbit_same in HT.
      rewrite testbit_over_setbit_same in HF.
      have -> : kb_testbit kb_top i = QTop
        by rewrite /kb_testbit /kb_top /testbit_nat /= Z.bits_0 Z.bits_m1 //; lia.
      by case: (kb_testbit kb' i) HT HF; unfold_set.
Qed.

Lemma zikb_top_maximally_reduced : MaximallyReduced (A:=rawzikb) zikb_top.
Proof. exact: (is_alpha_maximally_reduced _ full_set zikb_top_is_alpha). Qed.

Definition top_nb : nbzikb := exist _ zikb_top zikb_top_maximally_reduced.

Lemma top_nb_gamma : γ[nbzikb] top_nb ⊆⊇ full_set.
Proof. exact: zikb_top_gamma. Qed.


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

(** * [span_width]. *)

Lemma lxor_lt_span (l h : Z) (H : 0 <= Z.lxor l h) :
  Z.lxor l h < 2 ^ Z.of_nat (span_width l h H).
Proof.
  rewrite /span_width. case: (Z_lt_le_dec 0 (Z.lxor l h)) => [Hd | Hd].
  - have Hnneg : 0 <= Z.log2 (Z.lxor l h) := Z.log2_nonneg _.
    have HE : Z.of_nat (S (log2_nat_positive (Z.lxor l h) Hd))
              = Z.succ (Z.log2 (Z.lxor l h)).
    { rewrite /log2_nat_positive Nat2Z.inj_succ (Z2Nat.id _ Hnneg). lia. }
    rewrite HE. have := Z.log2_spec (Z.lxor l h) Hd. lia.
  - have Hz : Z.lxor l h = 0 by lia. rewrite Hz /=. lia.
Qed.

(** [span_width]'s proof argument does not reach the answer, so a bound can be
   rewritten under it through this rather than by [rewrite], which would
   meet the dependent argument. *)
Lemma span_width_ext (l h l' h' : Z) (H : 0 <= Z.lxor l h) (H' : 0 <= Z.lxor l' h') :
  l = l' -> h = h' -> span_width l h H = span_width l' h' H'.
Proof. move=> El Eh. subst l' h'. by rewrite /span_width. Qed.

(** * Known bits from the interval. *)

(** Floor division is monotone, so a bound pair that agrees on every bit
    from [p] up pins bit [p] of everything between them. This is the whole
    content of the interval half of the mask. *)
Lemma testbit_of_shiftr_eq (l h d : Z) (p : nat) :
  l <= d -> d <= h ->
  Z.shiftr l (Z.of_nat p) = Z.shiftr h (Z.of_nat p) ->
  testbit_nat d p = testbit_nat l p.
Proof.
  move=> Hld Hdh Heq.
  have Hpos : 0 < 2 ^ Z.of_nat p by apply: Z.pow_pos_nonneg; lia.
  have Hd : Z.shiftr d (Z.of_nat p) = Z.shiftr l (Z.of_nat p).
  { rewrite !Z.shiftr_div_pow2 // in Heq *; try lia.
    have H1 := Z.div_le_mono _ _ _ Hpos Hld.
    have H2 := Z.div_le_mono _ _ _ Hpos Hdh.
    lia. }
  have := f_equal (fun w => Z.testbit w 0) Hd.
  by rewrite !Z.shiftr_spec // /testbit_nat Z.add_0_l; lia.
Qed.

(** Every member of [i] is in γ of [kb_of_itv i]: soundness of the itv → kb
    direction. *)
Lemma kb_of_itv_sound (i : interval) (z : Z) :
  z ∈ γ[itv] i -> z ∈ γ[knownbits] (kb_of_itv i).
Proof.
  case: i => [[|l] [|h]] Hz; rewrite /kb_of_itv; try exact: kb_top_full.
  case: (Z_le_dec 0 (Z.lxor l h)) => [H|_]; last exact: kb_top_full.
  have Hl := gamma_itv_low l (WithTop.NotTop h) z Hz.
  have Hh := gamma_itv_high (WithTop.NotTop l) h z Hz.
  have Hlt := lxor_lt_span l h H.
  set n := span_width l h H in Hlt *.
  have Hagree : Z.shiftr l (Z.of_nat n) = Z.shiftr h (Z.of_nat n).
  { apply: Z.bits_inj' => q Hq.
    rewrite !Z.shiftr_spec; try lia.
    have Hxq : Z.testbit (Z.lxor l h) (q + Z.of_nat n) = false.
    { case: (Z.eq_dec (Z.lxor l h) 0) => [->|Hne]; first by rewrite Z.bits_0.
      apply: Z.bits_above_log2; first lia.
      have := Z.log2_lt_pow2 (Z.lxor l h) (Z.of_nat n). lia. }
    move: Hxq; rewrite Z.lxor_spec.
    by case: (Z.testbit l (q + Z.of_nat n)); case: (Z.testbit h (q + Z.of_nat n)). }
  apply/kb_gammaE => j. apply/kb_testbit_gamma_iff. cbn [must0 must1].
  rewrite /testbit_nat Z.lor_spec Z.ldiff_spec ones_nat_ones.
  case: (Nat.lt_ge_cases j n) => Hj.
  - have -> : Z.testbit (Z.ones (Z.of_nat n)) (Z.of_nat j) = true
      by apply: Z.ones_spec_low; lia.
    rewrite Bool.orb_true_r Bool.andb_false_r. by split.
  - have -> : Z.testbit (Z.ones (Z.of_nat n)) (Z.of_nat j) = false
      by apply: Z.ones_spec_high; lia.
    rewrite Bool.orb_false_r Bool.andb_true_r.
    have Hagj : Z.shiftr l (Z.of_nat j) = Z.shiftr h (Z.of_nat j).
    { have -> : Z.of_nat j = Z.of_nat n + Z.of_nat (j - n) by lia.
      rewrite -!Z.shiftr_shiftr; try lia. by rewrite Hagree. }
    have := testbit_of_shiftr_eq l h z j Hl Hh Hagj.
    rewrite /testbit_nat => ->. by split.
Qed.

(** * [kb_of_itv] is best. *)

(** The bit below [span_width] is where the bounds part. *)
Lemma span_width_top_bit (l h : Z) (H : 0 <= Z.lxor l h) (p : nat) :
  span_width l h H = S p -> testbit_nat l p <> testbit_nat h p.
Proof.
  rewrite /span_width. case: (Z_lt_le_dec 0 (Z.lxor l h)) => [Hd|_] // [Ep].
  have Hlog : Z.of_nat p = Z.log2 (Z.lxor l h).
  { rewrite -Ep /log2_nat_positive Z2Nat.id //. exact: Z.log2_nonneg. }
  have := Z.bit_log2 _ Hd. rewrite -Hlog Z.lxor_spec /testbit_nat.
  by case: (Z.testbit l _); case: (Z.testbit h _).
Qed.

(** A bit [kb_of_itv] leaves unknown is below [span_width]. *)
Lemma span_width_unknown_lt (l h : Z) (H : 0 <= Z.lxor l h) (j : nat) :
  kb_testbit {| must0 := Z.lor l (ones_nat (span_width l h H));
                must1 := Z.ldiff l (ones_nat (span_width l h H)) |} j = QTop ->
  (j < span_width l h H)%nat.
Proof.
  set n := span_width l h H => Htop.
  case: (Nat.lt_ge_cases j n) => // Hj. move: Htop.
  rewrite /kb_testbit /= /testbit_nat Z.lor_spec Z.ldiff_spec ones_nat_ones.
  rewrite (Z.ones_spec_high (Z.of_nat n)); first lia.
  by rewrite Bool.orb_false_r Bool.andb_true_r; case: (Z.testbit l _).
Qed.

(** At the top differing bit [p], [l] and [h] part: their quotients by
    [2^p] differ, and in order. *)
Lemma span_width_div (l h : Z) (H : 0 <= Z.lxor l h) (p : nat) :
  l <= h -> span_width l h H = S p ->
  l / 2 ^ Z.of_nat p < h / 2 ^ Z.of_nat p.
Proof.
  move=> Hle Hnp. have Hlh := span_width_top_bit l h H p Hnp.
  have Hp : 0 < 2 ^ Z.of_nat p by apply: Z.pow_pos_nonneg; lia.
  have := Z.div_le_mono _ _ _ Hp Hle.
  suff : l / 2 ^ Z.of_nat p <> h / 2 ^ Z.of_nat p by lia.
  move=> Heq. apply: Hlh. rewrite /testbit_nat.
  have := f_equal (fun w => Z.testbit w 0) Heq.
  by rewrite -!Z.shiftr_div_pow2 ?Z.shiftr_spec //; lia.
Qed.

(** [K·2^j] has bit [j] equal to [K]'s parity. *)
Lemma testbit_mul_pow2_odd (K : Z) (j : nat) :
  testbit_nat (K * 2 ^ Z.of_nat j) j = Z.odd K.
Proof. rewrite /testbit_nat Z.mul_pow2_bits; first lia. by rewrite Z.sub_diag Z.bit0_odd. Qed.

(** Above any bound, and below any, every bit takes both values. *)
Lemma bit_witness_ge (K : Z) (j : nat) (b : bool) :
  exists v, K <= v /\ testbit_nat v j = b.
Proof.
  exists ((Z.b2z b + 2 * Z.abs K) * 2 ^ Z.of_nat j).
  rewrite testbit_mul_pow2_odd Z.odd_add_mul_2. split; last by case: b.
  have Hp : 0 < 2 ^ Z.of_nat j by apply: Z.pow_pos_nonneg; lia.
  have Hb : 0 <= Z.b2z b <= 1 by case: b; cbn [Z.b2z]; lia.
  have : (Z.b2z b + 2 * Z.abs K) * 1 <= (Z.b2z b + 2 * Z.abs K) * 2 ^ Z.of_nat j
    by apply: Z.mul_le_mono_nonneg_l; lia.
  lia.
Qed.

Lemma bit_witness_le (K : Z) (j : nat) (b : bool) :
  exists v, v <= K /\ testbit_nat v j = b.
Proof.
  exists ((Z.b2z b + 2 * (- Z.abs K - 1)) * 2 ^ Z.of_nat j).
  rewrite testbit_mul_pow2_odd Z.odd_add_mul_2. split; last by case: b.
  have Hp : 0 < 2 ^ Z.of_nat j by apply: Z.pow_pos_nonneg; lia.
  have Hb : 0 <= Z.b2z b <= 1 by case: b; cbn [Z.b2z]; lia.
  have : (Z.b2z b + 2 * (- Z.abs K - 1)) * 2 ^ Z.of_nat j
         <= (Z.b2z b + 2 * (- Z.abs K - 1)) * 1
    by apply: Z.mul_le_mono_nonpos_l; lia.
  lia.
Qed.

(** On a non-empty interval, [kb_of_itv] is the best known-bits abstraction:
    each bit it leaves unknown takes both values among the members — below
    [span_width] at [prefix·0·1…1] and [prefix·1·0…0], across zero at [-1]
    and [0], under a [Top] bound arbitrarily far out. The member is needed:
    on [l > h] the answer is not [kb_bottom]. *)
Theorem kb_of_itv_best (i : interval) (z : Z) :
  z ∈ γ[itv] i -> BestAbstraction (A := knownbits) (kb_of_itv i) (γ[itv] i).
Proof.
  move=> Hz. apply/is_alpha_iff_best_abstraction.
  apply: (kb_is_alpha_of_free_bits _ _ z Hz); first exact: kb_of_itv_sound.
  move=> j.
  case: i Hz => [[|l] [|h]] Hz; rewrite /kb_of_itv => Htop.
  { exists 0, (-1). rewrite testbit_0 testbit_m1. by split; [unfold_set|split; [|split; [unfold_set|]]]. }
  { have [v0 [Hv0 Hb0]] := bit_witness_le h j false.
    have [v1 [Hv1 Hb1]] := bit_witness_le h j true.
    exists v0, v1. by split; [unfold_set; simpl; lia | split; [|split; [unfold_set; simpl; lia|]]]. }
  { have [v0 [Hv0 Hb0]] := bit_witness_ge l j false.
    have [v1 [Hv1 Hb1]] := bit_witness_ge l j true.
    exists v0, v1. by split; [unfold_set; simpl; lia | split; [|split; [unfold_set; simpl; lia|]]]. }
  have Hl := gamma_itv_low l (WithTop.NotTop h) z Hz.
  have Hh := gamma_itv_high (WithTop.NotTop l) h z Hz.
  have Hmem : forall v, l <= v <= h -> v ∈ γ[itv] (WithTop.NotTop l, WithTop.NotTop h)
    by move=> v Hv; unfold_set; simpl; lia.
  case: (Z_le_dec 0 (Z.lxor l h)) Htop => [H|Hn] Htop; last first.
  { have Hs : l < 0 <= h.
    { have := Z.lxor_nonneg l h. lia. }
    exists 0, (-1). rewrite testbit_0 testbit_m1.
    by split; [apply: Hmem; lia | split; [|split; [apply: Hmem; lia|]]]. }
  have Hjn := span_width_unknown_lt l h H j Htop.
  move: Htop Hjn. set n := span_width l h H => Htop Hjn.
  have [p Hnp] : exists p, n = S p by case: n Hjn {Htop} => [|p]; [lia | exists p].
  have Hlh := span_width_top_bit l h H p Hnp.
  have Hlh_mem : l ∈ γ[itv] (WithTop.NotTop l, WithTop.NotTop h) /\
                 h ∈ γ[itv] (WithTop.NotTop l, WithTop.NotTop h)
    by split; apply: Hmem; lia.
  case: (Nat.lt_ge_cases j p) => Hjp; last first.
  { have -> : j = p by lia.
    case: Hlh_mem => Hlm Hhm. exact: bit_takes_both_differ Hlm Hhm Hlh. }
  have Hp : 0 < 2 ^ Z.of_nat p by apply: Z.pow_pos_nonneg; lia.
  have Hdiv := span_width_div l h H p (Z.le_trans _ _ _ Hl Hh) Hnp.
  set m := h / 2 ^ Z.of_nat p * 2 ^ Z.of_nat p.
  have Hmh : m <= h by have := Z.mul_div_le h _ Hp; rewrite /m; lia.
  have Hlm : l < m.
  { have := Z.mul_succ_div_gt l _ Hp. rewrite /m. nia. }
  exists m, (m - 1). split; first by apply: Hmem; lia.
  split; first by rewrite /testbit_nat /m Z.mul_pow2_bits_low //; lia.
  split; first by apply: Hmem; lia.
  rewrite /testbit_nat -(Z.mod_pow2_bits_low _ (Z.of_nat p)); first lia.
  have <- : Z.ones (Z.of_nat p) = (m - 1) mod 2 ^ Z.of_nat p.
  { rewrite Z.ones_equiv. apply: (Z.mod_unique _ _ (h / 2 ^ Z.of_nat p - 1)).
    - left. lia.
    - rewrite /m. lia. }
  apply: Z.ones_spec_low. lia.
Qed.

(** * Snapping a bound to the mask. *)

(** The least member of [γ kb] at or above [l], or the absence of any. *)
Definition kb_least_above (kb : must0_must1) (l : Z) (o : WithBottom.with_bottom Z) : Prop :=
  match o with
  | WithBottom.Bot => forall c, c ∈ γ[knownbits] kb -> c < l
  | WithBottom.NotBot v =>
      v ∈ γ[knownbits] kb /\ l <= v /\ forall c, c ∈ γ[knownbits] kb -> l <= c -> v <= c
  end.

Section SnapUp.
Variables (kb : must0_must1) (l : Z).

Lemma kb_snap_escape_spec :
  kb_non_bottom kb ->
  (forall c, c ∈ γ[knownbits] kb -> l <= c -> 0 <= c /\ l < 0) ->
  kb_least_above kb l (kb_snap_escape kb l).
Proof.
  move=> Hnb H. rewrite /kb_snap_escape.
  case: (Z.ltb_spec l 0) => Hl; case: (Z.leb_spec 0 kb.(must1)) => Hm /=.
  - split; first exact: kb_must1_member. split; first lia.
    move=> c Hc Hlc. apply: kb_must1_least => //. by case: (H c Hc Hlc).
  - move=> c Hc. apply/Z.nle_gt => Hlc. have [Hc0 _] := H c Hc Hlc.
    have := kb_must1_nonneg kb c Hc Hc0. lia.
  - move=> c Hc. apply/Z.nle_gt => Hlc. have [_ ?] := H c Hc Hlc. lia.
  - move=> c Hc. apply/Z.nle_gt => Hlc. have [_ ?] := H c Hc Hlc. lia.
Qed.

(** A member at or above [l], of [l]'s sign, that turns none of [l]'s [0] bits
    at or above [t] into a [1] agrees with [l] at [t]: so [t] is not where [l]
    breaks the mask. *)
Lemma snap_up_violation (t : nat) (c : Z) :
  c ∈ γ[knownbits] kb -> l <= c -> (c < 0 <-> l < 0) ->
  testbit_nat (kb_violations kb l) t = true ->
  (forall q, (t <= q)%nat -> testbit_nat c q = true -> testbit_nat l q = false -> False) ->
  False.
Proof.
  move=> Hc Hlc Hsg Hv Hq.
  set X := Z.shiftr c (Z.of_nat t). set Y := Z.shiftr l (Z.of_nat t).
  have Hsub : Z.land X Y = X.
  { apply: Z.bits_inj' => n Hn. rewrite /X /Y Z.land_spec !Z.shiftr_spec //.
    case Ec: (Z.testbit c (n + Z.of_nat t)) => //=.
    case El: (Z.testbit l (n + Z.of_nat t)) => //. exfalso.
    have E : Z.of_nat (Z.to_nat n + t) = n + Z.of_nat t by lia.
    apply: (Hq (Z.to_nat n + t)%nat); first lia; by rewrite /testbit_nat E. }
  have HXY : X <= Y.
  { apply: land_subset_le => //.
    case: (Z.ltb_spec c 0) => Hc0; [left; exact/Z.shiftr_neg | right].
    apply/Z.shiftr_nonneg. lia. }
  have HYX : Y <= X.
  { rewrite /X /Y !Z.shiftr_div_pow2; try lia.
    apply: Z.div_le_mono => //. apply: Z.pow_pos_nonneg; lia. }
  have := f_equal (fun w => Z.testbit w 0) (Z.le_antisymm _ _ HXY HYX).
  rewrite /X /Y !Z.shiftr_spec //= => Ect.
  have [H0 H1] := proj1 (kb_gamma_impl kb c) Hc t.
  move: Hv H0 H1. rewrite /testbit_nat /kb_violations Z.lor_spec !Z.ldiff_spec Ect.
  by case: (Z.testbit l _); case: (Z.testbit kb.(must0) _);
     case: (Z.testbit kb.(must1) _) => //= _; intuition.
Qed.

Theorem kb_snap_upP : kb_least_above kb l (kb_snap_up kb l).
Proof.
  rewrite /kb_snap_up. case: (kb_non_bottomP kb) => Hnb /=; last first.
  { move=> c Hc. exfalso. apply: Hnb. apply/kb_non_bottom_non_empty. by exists c. }
  rewrite /kb_snap_up_ne. set viol := kb_violations kb l.
  case: (Z_lt_le_dec 0 viol) => Hv; last first.
  { case: (Z.eqb_spec viol 0) => Hv0.
    - split; last by split; [lia | done].
      apply/kb_gamma_impl => i.
      have := f_equal (fun w => Z.testbit w (Z.of_nat i)) Hv0.
      rewrite Z.bits_0 /viol /kb_violations Z.lor_spec !Z.ldiff_spec /testbit_nat.
      by case: (Z.testbit l _); case: (Z.testbit kb.(must0) _);
         case: (Z.testbit kb.(must1) _).
    - apply: kb_snap_escape_spec => // c Hc Hlc.
      have : viol < 0 by lia.
      rewrite /viol /kb_violations. move/Z.lor_neg => [/ldiff_neg [Hl Hm0] | /ldiff_neg [Hm1 Hl]].
      + split=> //. case: (Z.leb_spec 0 c) => // Hc0.
        have := kb_must0_neg kb c Hc Hc0. lia.
      + have := kb_must1_nonneg kb c Hc ltac:(lia). lia. }
  set t := log2_nat_positive viol Hv.
  have Ht : testbit_nat viol t = true.
  { rewrite /testbit_nat /t /log2_nat_positive Z2Nat.id; first exact: Z.log2_nonneg.
    exact: Z.bit_log2. }
  have Habove : forall q, (t < q)%nat -> testbit_nat viol q = false.
  { move=> q Hq. apply: Z.bits_above_log2; first lia.
    move: Hq. rewrite /t /log2_nat_positive. have := Z.log2_nonneg viol. lia. }
  set cand := Z.ldiff (Z.ldiff kb.(must0) l) (ones_nat t).
  have Hcand : forall q, testbit_nat cand q = true ->
      testbit_nat kb.(must0) q = true /\ testbit_nat l q = false /\ (t <= q)%nat.
  { move=> q. rewrite /cand /testbit_nat !Z.ldiff_spec ones_nat_ones Z.testbit_ones; first lia.
    have -> : (0 <=? Z.of_nat q) = true by apply/Z.leb_le; lia. rewrite andTb.
    case: (Z.testbit kb.(must0) _); case: (Z.testbit l _) => //=.
    case: (Z.ltb_spec (Z.of_nat q) (Z.of_nat t)) => Hq; rewrite ?andbT ?andbF //= => _.
    split=> //. split=> //. lia. }
  have Hcand_in : forall q, testbit_nat kb.(must0) q = true -> testbit_nat l q = false ->
      (t <= q)%nat -> testbit_nat cand q = true.
  { move=> q H0 Hl Hq. move: H0 Hl.
    rewrite /cand /testbit_nat !Z.ldiff_spec ones_nat_ones Z.testbit_ones; first lia.
    have -> : (0 <=? Z.of_nat q) = true by apply/Z.leb_le; lia. rewrite andTb.
    move=> -> ->. case: (Z.ltb_spec (Z.of_nat q) (Z.of_nat t)) => ? /=; first lia.
    done. }
  (* A member that turns a [0] bit of [l] at [q] into a [1] makes [q] a candidate. *)
  have Hmem_cand : forall c q, c ∈ γ[knownbits] kb -> (t <= q)%nat ->
      testbit_nat c q = true -> testbit_nat l q = false -> testbit_nat cand q = true.
  { move=> c q Hc Hq Hcq Hlq. apply: Hcand_in => //.
    case E0: (testbit_nat kb.(must0) q) => //. by rewrite (kb_gamma_must0 kb c q Hc E0) in Hcq. }
  case: (Z.eq_dec cand 0) => Hc0.
  { apply: kb_snap_escape_spec => // c Hc Hlc.
    case: (Z.ltb_spec l 0) => Hl0; case: (Z.ltb_spec c 0) => Hcneg; try (split; lia).
    - exfalso. apply: (snap_up_violation t c Hc Hlc _ Ht); first by split; lia.
      move=> q Hq Hcq Hlq. have := Hmem_cand c q Hc Hq Hcq Hlq.
      by rewrite Hc0 /testbit_nat Z.bits_0.
    - exfalso. apply: (snap_up_violation t c Hc Hlc _ Ht); first by split; lia.
      move=> q Hq Hcq Hlq. have := Hmem_cand c q Hc Hq Hcq Hlq.
      by rewrite Hc0 /testbit_nat Z.bits_0. }
  set p := trailing_zeros_nonzero cand Hc0.
  have [Hm0p [Hlp Htp]] := Hcand p (trailing_zeros_nonzero_bit cand Hc0).
  have Hbelow : forall q, (q < p)%nat -> testbit_nat cand q = false
    by move=> q Hq; exact: trailing_zeros_nonzero_bits_low.
  rewrite /kb_raise_at.
  set P := pow2_nat p. set M := Z.land kb.(must1) (ones_nat p).
  set A := Z.ldiff l (ones_nat p).
  have HP : 0 < P by exact: pow2_nat_pos.
  have HpZ : P = 2 ^ Z.of_nat p by [].
  have EA : A = l / P * P.
  { rewrite /A ones_nat_ones Z.ldiff_ones_r; first lia.
    by rewrite Z.shiftl_mul_pow2 ?Z.shiftr_div_pow2 -?HpZ; lia. }
  have EM : M = kb.(must1) mod P.
  { by rewrite /M ones_nat_ones Z.land_ones -?HpZ; first lia. }
  have HAbit : forall i, Z.testbit A (Z.of_nat i) = Nat.leb p i && testbit_nat l i.
  { move=> i. rewrite /A Z.ldiff_spec ones_nat_ones Z.testbit_ones; first lia.
    have -> : (0 <=? Z.of_nat i) = true by apply/Z.leb_le; lia.
    rewrite /testbit_nat andTb.
    case: (Z.ltb_spec (Z.of_nat i) (Z.of_nat p)) => Hi /=.
    - have -> : Nat.leb p i = false by apply/Nat.leb_gt; lia. by rewrite andbF.
    - have -> : Nat.leb p i = true by apply/Nat.leb_le; lia. by rewrite andbT. }
  have HPbit : forall i, Z.testbit P (Z.of_nat i) = Nat.eqb i p.
  { move=> i. rewrite HpZ Z.pow2_bits_eqb; first lia.
    case: (Nat.eqb_spec i p) => Hi; [apply/Z.eqb_eq | apply/Z.eqb_neq]; lia. }
  have HMbit : forall i, Z.testbit M (Z.of_nat i) = Nat.ltb i p && testbit_nat kb.(must1) i.
  { move=> i. rewrite /M Z.land_spec ones_nat_ones Z.testbit_ones; first lia.
    have -> : (0 <=? Z.of_nat i) = true by apply/Z.leb_le; lia.
    rewrite /testbit_nat andTb.
    case: (Z.ltb_spec (Z.of_nat i) (Z.of_nat p)) => Hi /=.
    - have -> : Nat.ltb i p = true by apply/Nat.ltb_lt; lia. by rewrite andbT.
    - have -> : Nat.ltb i p = false by apply/Nat.ltb_ge; lia. by rewrite andbF. }
  have bits_disjoint : forall x y,
      (forall i, Z.testbit x (Z.of_nat i) && Z.testbit y (Z.of_nat i) = false) ->
      Z.lor x y = x + y.
  { move=> x y Hxy. rewrite -Z.lxor_lor ?Z.add_nocarry_lxor //;
      apply: Z.bits_inj' => n Hn; rewrite Z.land_spec Z.bits_0;
      have := Hxy (Z.to_nat n); by rewrite Z2Nat.id. }
  have EPM : Z.lor P M = P + M.
  { apply: bits_disjoint => i. rewrite HPbit HMbit.
    case: (Nat.eqb_spec i p) => Hi //=. subst i. by rewrite Nat.ltb_irrefl. }
  have Ev : Z.lor A (Z.lor P M) = A + (P + M).
  { rewrite EPM -EPM. apply: bits_disjoint => i. rewrite HAbit Z.lor_spec HPbit HMbit.
    case: (Nat.eqb_spec i p) => Hi.
    - subst i. by rewrite Hlp andbF.
    - case: (Nat.leb_spec p i) => Hpi /=; last by [].
      have -> : Nat.ltb i p = false by apply/Nat.ltb_ge; lia. by rewrite andbF. }
  have Hl := Z.div_mod l P ltac:(lia).
  have Hlm := Z.mod_pos_bound l P HP.
  have Hmm := Z.mod_pos_bound kb.(must1) P HP.
  rewrite Ev. split; last split.
  - (* membership, bit by bit *)
    rewrite -Ev. apply/kb_gamma_impl => i.
    rewrite /testbit_nat Z.lor_spec Z.lor_spec HAbit HPbit HMbit.
    case: (Nat.eqb_spec i p) => Hi /=.
    + subst i. have H0p : Z.testbit kb.(must0) (Z.of_nat p) = true := Hm0p.
      rewrite H0p. split=> // _. by rewrite !orbT.
    + case: (Nat.ltb_spec i p) => Hip /=.
      * have -> : Nat.leb p i = false by apply/Nat.leb_gt; lia.
        cbn [andb orb]. split=> // H0.
        have := non_bottom_must1_must0 kb i Hnb. move: H0. rewrite /testbit_nat.
        by case: (Z.testbit kb.(must0) _); case: (Z.testbit kb.(must1) _); intuition.
      * have -> : Nat.leb p i = true by apply/Nat.leb_le; lia.
        cbn [andb orb]. rewrite ?orbF.
        have := Habove i ltac:(lia).
        rewrite /viol /kb_violations /testbit_nat Z.lor_spec !Z.ldiff_spec.
        by case: (Z.testbit l _); case: (Z.testbit kb.(must0) _);
           case: (Z.testbit kb.(must1) _).
  - rewrite EA EM. lia.
  - move=> c Hc Hlc.
    have Hc' := Z.div_mod c P ltac:(lia).
    have Hcm := Z.mod_pos_bound c P HP.
    have Hq : l / P <= c / P by apply: Z.div_le_mono.
    case: (Z.eq_dec (c / P) (l / P)) => Hqe.
    + exfalso.
      have Hsh : Z.shiftr c (Z.of_nat p) = Z.shiftr l (Z.of_nat p)
        by rewrite !Z.shiftr_div_pow2 -?HpZ; lia.
      apply: (snap_up_violation t c Hc Hlc _ Ht).
      { rewrite -(Z.shiftr_neg c (Z.of_nat p)) -(Z.shiftr_neg l (Z.of_nat p)) Hsh. done. }
      move=> q Htq Hcq Hlq. case: (Nat.lt_ge_cases q p) => Hqp.
      * have := Hbelow q Hqp. by rewrite (Hmem_cand c q Hc Htq Hcq Hlq).
      * have E : Z.testbit c (Z.of_nat q) = Z.testbit l (Z.of_nat q).
        { have := f_equal (fun w => Z.testbit w (Z.of_nat (q - p))) Hsh. cbv beta.
          have Eq : Z.of_nat q = Z.of_nat (q - p) + Z.of_nat p by lia.
          rewrite Eq -!Z.shiftr_spec //; lia. }
        move: Hcq Hlq. rewrite /testbit_nat E => ->. done.
    + set QL := l / P. set QC := c / P.
      case: (Z.eq_dec QC (QL + 1)) => Hq1.
      * have Hlow : kb.(must1) mod P <= c mod P.
        { rewrite -!(Z.land_ones _ (Z.of_nat p)) -?HpZ; try lia.
          apply: land_subset_le; last by right; apply/Z.land_nonneg; right; rewrite Z.ones_equiv; have := Z.pow_pos_nonneg 2 (Z.of_nat p) ltac:(lia) ltac:(lia); lia.
          apply: Z.bits_inj' => n Hn. rewrite !Z.land_spec.
          have Hor := kb_lor_must1 kb c Hc.
          have := f_equal (fun w => Z.testbit w n) Hor. rewrite Z.lor_spec.
          by case: (Z.testbit c n); case: (Z.testbit kb.(must1) n);
             case: (Z.testbit (Z.ones _) n). }
        have E1 : P * QC = P * QL + P by rewrite Hq1; ring.
        rewrite EA EM. have -> : QL * P = P * QL by ring. lia.
      * have H2 : P * (QL + 2) <= P * QC by apply: Z.mul_le_mono_nonneg_l; lia.
        rewrite EA EM. have -> : QL * P = P * QL by ring. lia.
Qed.

Lemma kb_snap_up_neP :
  kb_non_bottom kb -> kb_least_above kb l (kb_snap_up_ne kb l).
Proof.
  move=> Hnb. have := kb_snap_upP. by rewrite /kb_snap_up (introT (kb_non_bottomP kb) Hnb).
Qed.
End SnapUp.

Definition kb_greatest_below (kb : must0_must1) (h : Z) (o : WithBottom.with_bottom Z) : Prop :=
  match o with
  | WithBottom.Bot => forall c, c ∈ γ[knownbits] kb -> h < c
  | WithBottom.NotBot v =>
      v ∈ γ[knownbits] kb /\ v <= h /\ forall c, c ∈ γ[knownbits] kb -> c <= h -> c <= v
  end.

Lemma kb_lnot_gamma (kb : must0_must1) (z : Z) :
  Z.lnot z ∈ γ[knownbits] (kb_lnot kb) <-> z ∈ γ[knownbits] kb.
Proof.
  rewrite !kb_gamma_impl. split=> H i; have [H0 H1] := H i; move: H0 H1;
    rewrite /kb_lnot /testbit_nat /= !Z.lnot_spec; try lia;
    by case: (Z.testbit z _); case: (Z.testbit kb.(must0) _);
       case: (Z.testbit kb.(must1) _); intuition.
Qed.

Lemma kb_lnot_non_bottom (kb : must0_must1) :
  kb_non_bottom kb -> kb_non_bottom (kb_lnot kb).
Proof.
  move=> Hnb. apply/kb_non_bottom_non_empty. exists (Z.lnot kb.(must1)).
  apply/kb_lnot_gamma. exact: kb_must1_member.
Qed.

Theorem kb_snap_downP (kb : must0_must1) (h : Z) :
  kb_greatest_below kb h (kb_snap_down kb h).
Proof.
  have Hn : forall z, Z.lnot z = - z - 1 by move=> z; rewrite /Z.lnot; lia.
  have Hg : forall z, z ∈ γ[knownbits] kb <-> Z.lnot z ∈ γ[knownbits] (kb_lnot kb)
    by move=> z; rewrite kb_lnot_gamma.
  rewrite /kb_snap_down. case: (kb_non_bottomP kb) => Hnb /=; last first.
  { move=> c Hc. exfalso. apply: Hnb. apply/kb_non_bottom_non_empty. by exists c. }
  rewrite /kb_snap_down_ne.
  have := kb_snap_up_neP (kb_lnot kb) (Z.lnot h) (kb_lnot_non_bottom kb Hnb).
  case: (kb_snap_up_ne _ _) => [|v] /=.
  - move=> H c Hc. have := H _ (proj1 (Hg c) Hc). rewrite !Hn. lia.
  - move=> [Hv [Hle Hleast]]. split; last split.
    + apply/Hg. by rewrite Z.lnot_involutive.
    + move: Hle. rewrite !Hn. lia.
    + move=> c Hc Hch. have := Hleast _ (proj1 (Hg c) Hc). rewrite !Hn.
      move=> H. have := H ltac:(lia). lia.
Qed.

Lemma kb_snap_down_neP (kb : must0_must1) (h : Z) :
  kb_non_bottom kb -> kb_greatest_below kb h (kb_snap_down_ne kb h).
Proof.
  move=> Hnb. have := kb_snap_downP kb h.
  by rewrite /kb_snap_down (introT (kb_non_bottomP kb) Hnb).
Qed.

(** * The kb → itv half of the reduction. *)

(** Without both signs, [must1] and [must0] are the least and greatest
    members. *)
Lemma kb_must1_le_member (kb : must0_must1) (v : Z) :
  v ∈ γ[knownbits] kb -> kb_both_signsb kb = false -> kb.(must1) <= v.
Proof.
  move=> Hv Hs. apply: kb_must1_le => //.
  case: (Z.leb_spec 0 v) => Hv0; [by right | left].
  have := kb_must0_neg kb v Hv Hv0. move: Hs. rewrite /kb_both_signsb.
  case: (Z.ltb_spec kb.(must0) 0); case: (Z.leb_spec 0 kb.(must1)) => //; lia.
Qed.

Lemma kb_member_le_must0 (kb : must0_must1) (v : Z) :
  v ∈ γ[knownbits] kb -> kb_both_signsb kb = false -> v <= kb.(must0).
Proof.
  move=> Hv Hs. apply: kb_le_must0 => //.
  case: (Z.ltb_spec v 0) => Hv0; [by left | right].
  have := kb_must1_nonneg kb v Hv Hv0. move: Hs. rewrite /kb_both_signsb.
  case: (Z.ltb_spec kb.(must0) 0); case: (Z.leb_spec 0 kb.(must1)) => //; lia.
Qed.

(** With both signs, members go arbitrarily low: [must1 - 2^n] for [n] past
    every bit [must1] sets and every bit [must0] clears. *)
Lemma kb_both_signs_below (kb : must0_must1) (M : Z) :
  kb_non_bottom kb -> kb_both_signsb kb = true ->
  exists z, z ∈ γ[knownbits] kb /\ z < M.
Proof.
  move=> Hnb. rewrite /kb_both_signsb => /andP [/Z.ltb_lt Hm0 /Z.leb_le Hm1].
  set N := Z.lnot kb.(must0) + kb.(must1) + Z.abs M + 1.
  have Hl : 0 <= Z.lnot kb.(must0) by rewrite /Z.lnot; lia.
  have HN : 0 < N by rewrite /N; lia.
  set n := Z.succ (Z.log2 N).
  have Hn : 0 <= n by have := Z.log2_nonneg N; rewrite /n; lia.
  have [_ Hp] := Z.log2_spec N HN. rewrite -/n in Hp.
  have Hdiv : (kb.(must1) - 2 ^ n) / 2 ^ n = -1
    by symmetry; apply: (Z.div_unique_pos _ _ _ kb.(must1)); lia.
  have Hmod : (kb.(must1) - 2 ^ n) mod 2 ^ n = kb.(must1).
  { rewrite (_ : kb.(must1) - 2 ^ n = kb.(must1) + (-1) * 2 ^ n); first lia.
    rewrite Z_mod_plus_full. apply: Z.mod_small. lia. }
  exists (kb.(must1) - 2 ^ n). split; last by move: Hp Hl; rewrite /N; lia.
  have Hm1g := proj1 (kb_gamma_impl kb _) (kb_must1_member kb Hnb).
  apply/kb_gamma_impl => i. rewrite /testbit_nat.
  have Hi := Nat2Z.is_nonneg i.
  case: (Z.lt_ge_cases (Z.of_nat i) n) => Hin.
  - rewrite -(Z.mod_pow2_bits_low (kb.(must1) - 2 ^ n) n) // Hmod. exact: Hm1g.
  - have -> : Z.testbit (kb.(must1) - 2 ^ n) (Z.of_nat i) = true.
    { rewrite (_ : Z.of_nat i = (Z.of_nat i - n) + n); first lia.
      rewrite -Z.div_pow2_bits; try lia. by rewrite Hdiv Z.bits_m1; lia. }
    have : Z.testbit (Z.lnot kb.(must0)) (Z.of_nat i) = false.
    { rewrite -(Z.mod_small (Z.lnot kb.(must0)) (2 ^ n)); first lia.
      exact: Z.mod_pow2_bits_high. }
    rewrite Z.lnot_spec //. by case: (Z.testbit kb.(must0) _).
Qed.

Lemma kb_both_signs_above (kb : must0_must1) (M : Z) :
  kb_non_bottom kb -> kb_both_signsb kb = true ->
  exists z, z ∈ γ[knownbits] kb /\ M < z.
Proof.
  move=> Hnb Hs.
  have Hn : forall z, Z.lnot z = - z - 1 by move=> z; rewrite /Z.lnot; lia.
  have Hnb' := kb_lnot_non_bottom kb Hnb.
  have Hs' : kb_both_signsb (kb_lnot kb) = true.
  { move: Hs. rewrite /kb_both_signsb /kb_lnot /= !Hn.
    case: (Z.ltb_spec kb.(must0) 0); case: (Z.leb_spec 0 kb.(must1));
      case: (Z.ltb_spec (- kb.(must1) - 1) 0); case: (Z.leb_spec 0 (- kb.(must0) - 1));
      lia. }
  have [z [Hz Hlt]] := kb_both_signs_below (kb_lnot kb) (Z.lnot M) Hnb' Hs'.
  exists (Z.lnot z). split; last by move: Hlt; rewrite !Hn; lia.
  apply/kb_lnot_gamma. by rewrite Z.lnot_involutive.
Qed.

(** What a lower bound owes the meet with [γ kb]: it keeps every member
    ([Bot]: there is none), it lies within [l], and it is tight — each point
    within it has a member at or below it, within [l]. *)
Lemma kb_reduce_low_neP (kb : must0_must1) (l : WithTop.with_top Z) :
  kb_non_bottom kb ->
  match kb_reduce_low_ne kb l with
  | WithBottom.Bot =>
      forall c, c ∈ γ[knownbits] kb -> c ∈ γ[itv] (l, WithTop.Top) -> False
  | WithBottom.NotBot l' =>
      (forall c, c ∈ γ[knownbits] kb -> c ∈ γ[itv] (l, WithTop.Top) ->
                 c ∈ γ[itv] (l', WithTop.Top)) /\
      (forall c, c ∈ γ[itv] (l', WithTop.Top) -> c ∈ γ[itv] (l, WithTop.Top)) /\
      (forall c, c ∈ γ[itv] (l', WithTop.Top) ->
         exists lo, lo ∈ γ[knownbits] kb /\ lo ∈ γ[itv] (l, WithTop.Top) /\ lo <= c)
  end.
Proof.
  move=> Hnb. case: l => [|l] /=.
  - case Hs: (kb_both_signsb kb).
    + split; first by move=> *; unfold_set.
      split=> // c _. have [z [Hz Hlt]] := kb_both_signs_below kb (c + 1) Hnb Hs.
      exists z. split=> //. split; [by unfold_set | lia].
    + split; first by move=> c Hc _; unfold_set; simpl; split=> //; exact: kb_must1_le_member.
      split; first by move=> *; unfold_set.
      move=> c Hc. exists kb.(must1). split; first exact: kb_must1_member.
      split; first by unfold_set. by unfold_set in Hc; simpl in Hc; lia.
  - have := kb_snap_up_neP kb l Hnb. case: (kb_snap_up_ne kb l) => [|v] /=.
    + move=> H c Hc Hl. have := H c Hc. unfold_set in Hl; simpl in Hl. lia.
    + move=> [Hv [Hlv Hleast]]. split.
      { move=> c Hc Hl. unfold_set in Hl; simpl in Hl. unfold_set; simpl.
        split=> //. apply: Hleast; tauto. }
      split.
      { move=> c Hc. unfold_set in Hc; simpl in Hc. unfold_set; simpl. lia. }
      move=> c Hc. exists v. split=> //. unfold_set in Hc; simpl in Hc.
      split; [unfold_set; simpl; lia | lia].
Qed.

Lemma kb_reduce_high_neP (kb : must0_must1) (h : WithTop.with_top Z) :
  kb_non_bottom kb ->
  match kb_reduce_high_ne kb h with
  | WithBottom.Bot =>
      forall c, c ∈ γ[knownbits] kb -> c ∈ γ[itv] (WithTop.Top, h) -> False
  | WithBottom.NotBot h' =>
      (forall c, c ∈ γ[knownbits] kb -> c ∈ γ[itv] (WithTop.Top, h) ->
                 c ∈ γ[itv] (WithTop.Top, h')) /\
      (forall c, c ∈ γ[itv] (WithTop.Top, h') -> c ∈ γ[itv] (WithTop.Top, h)) /\
      (forall c, c ∈ γ[itv] (WithTop.Top, h') ->
         exists hi, hi ∈ γ[knownbits] kb /\ hi ∈ γ[itv] (WithTop.Top, h) /\ c <= hi)
  end.
Proof.
  move=> Hnb. case: h => [|h] /=.
  - case Hs: (kb_both_signsb kb).
    + split; first by move=> *; unfold_set.
      split=> // c _. have [z [Hz Hlt]] := kb_both_signs_above kb (c - 1) Hnb Hs.
      exists z. split=> //. split; [by unfold_set | lia].
    + split; first by move=> c Hc _; unfold_set; simpl; split=> //; exact: kb_member_le_must0.
      split; first by move=> *; unfold_set.
      move=> c Hc. exists kb.(must0). split; first exact: kb_must0_member.
      split; first by unfold_set. by unfold_set in Hc; simpl in Hc; lia.
  - have := kb_snap_down_neP kb h Hnb. case: (kb_snap_down_ne kb h) => [|v] /=.
    + move=> H c Hc Hh. have := H c Hc. unfold_set in Hh; simpl in Hh. lia.
    + move=> [Hv [Hvh Hgreatest]]. split.
      { move=> c Hc Hh. unfold_set in Hh; simpl in Hh. unfold_set; simpl.
        split=> //. apply: Hgreatest; tauto. }
      split.
      { move=> c Hc. unfold_set in Hc; simpl in Hc. unfold_set; simpl. lia. }
      move=> c Hc. exists v. split=> //. unfold_set in Hc; simpl in Hc.
      split; [unfold_set; simpl; lia | lia].
Qed.

(** [itv_reduce_from_kb] is the best interval for the meet, flagging an empty
    one: each bound is tight against the meet by itself, so the pair is
    [MostPrecise], and the two sides' witnesses never need to agree. *)
Global Instance itv_reduce_from_kb_best :
  Conjunction.BestGrangerReduction (X:=itv) (Y:=knownbits) itv_bottomb itv_reduce_from_kb.
Proof.
  move=> [l h] kb. rewrite /itv_reduce_from_kb.
  case: (kb_non_bottomP kb) => Hnb /=; last first.
  { split; last by move=> ? [].
    move=> c [_ Hc]. apply: Hnb. apply/kb_non_bottom_non_empty. by exists c. }
  rewrite /itv_reduce_from_kb_ne.
  have HL := kb_reduce_low_neP kb l Hnb. have HH := kb_reduce_high_neP kb h Hnb.
  case: (kb_reduce_low_ne kb l) HL => [|l'] HL;
    [| case: (kb_reduce_high_ne kb h) HH => [|h'] HH].
  - split; last by move=> ? [].
    move=> c [/itv_gamma_halves [Hl _] Hk]. exact: HL c Hk Hl.
  - split; last by move=> ? [].
    move=> c [/itv_gamma_halves [_ Hh] Hk]. exact: HH c Hk Hh.
  - case: HL => [HLs [HLr HLt]]. case: HH => [HHs [HHr HHt]].
    have Hsound : forall c, c ∈ γ[itv] (l, h) -> c ∈ γ[knownbits] kb ->
                            c ∈ γ[itv] (l', h').
    { move=> c /itv_gamma_halves [Hl Hh] Hk.
      apply/itv_gamma_halves. split; [exact: HLs | exact: HHs]. }
    have Hmp : MostPrecise (A:=itv) (l', h') (γ[itv] (l, h) ∩ γ[knownbits] kb).
    { apply: (most_precise_itv_of_between _
                (fun z => z ∈ γ[itv] (l, h) /\ z ∈ γ[knownbits] kb)).
      - move=> z [Hz Hk]. exact: Hsound.
      - move=> c /itv_gamma_halves [Hl Hh].
        have [lo [Hlo [Hlol Hloc]]] := HLt c Hl.
        have [hi [Hhi [Hhih Hchi]]] := HHt c Hh.
        exists lo, hi. split.
        { split=> //. apply/itv_gamma_halves. split=> //.
          exact: (itv_gamma_high_le _ _ c (HHr c Hh)). }
        split; last lia.
        split=> //. apply/itv_gamma_halves. split=> //.
        exact: (itv_gamma_low_ge _ _ c (HLr c Hl)). }
    rewrite /BestAbstractionOrBottom. case Hb: (itv_bottomb _).
    + split; last by move=> ? [].
      move=> c [Hc Hk]. exact: (proj1 (bottomb_empty (A:=itv) _ Hb) c (Hsound c Hc Hk)).
    + apply: most_precise_maximally_reduced_best Hmp.
      apply: non_bottom_MaximallyReduced. apply/non_bottombP. exact: negbFE Hb.
Qed.

Lemma itv_reduce_from_kb_neE (i : interval) (kb : must0_must1) :
  kb_non_bottom kb -> itv_reduce_from_kb i kb = itv_reduce_from_kb_ne i kb.
Proof. move=> Hnb. by rewrite /itv_reduce_from_kb (introT (kb_non_bottomP kb) Hnb). Qed.

Global Instance itv_reduce_from_kb_ne_best :
  Conjunction.NonEmptyBestGrangerReduction (X:=itv) (Y:=knownbits) itv_reduce_from_kb_ne.
Proof.
  move=> i kb Hne. have [c [_ Hc]] := Hne.
  rewrite -itv_reduce_from_kb_neE; first by apply/kb_non_bottom_non_empty; exists c.
  exact: (Conjunction.best_granger_reduction_nonempty _ itv_reduce_from_kb_best i kb Hne).
Qed.

Global Instance itv_reduce_from_kb_granger :
  Conjunction.GrangerReduction (X:=itv) (Y:=knownbits) itv_reduce_from_kb :=
  Conjunction.best_granger_reduction_granger _ itv_reduce_from_kb_best.

(** * The itv → kb half of the reduction. *)

(** Across zero, [must1] and [must0] are inside, and differ at every free
    bit. *)
#[local] Lemma kb_cross_zero_bit_takes_both (kb : must0_must1) (l h : Z) (j : nat) :
  kb_testbit kb j = QTop -> l ∈ γ[knownbits] kb -> h ∈ γ[knownbits] kb ->
  l < 0 <= h ->
  bit_takes_both
    (γ[knownbits] kb ∩ γ[itv] (WithTop.NotTop l, WithTop.NotTop h)) j.
Proof.
  move=> Hj Hl Hh [Hl0 Hh0].
  have Hnb : kb_non_bottom kb by apply/kb_non_bottom_non_empty; exists l.
  have := kb_must1_nonneg kb h Hh Hh0. have := kb_must1_least kb h Hh Hh0.
  have := kb_must0_neg kb l Hl Hl0. have := kb_must0_greatest kb l Hl Hl0.
  move=> ? ? ? ?. apply: (bit_takes_both_differ _ _ kb.(must1) kb.(must0)).
  - split; [exact: kb_must1_member | unfold_set; simpl; lia].
  - split; [exact: kb_must0_member | unfold_set; simpl; lia].
  - move: Hj. rewrite /kb_testbit.
    by case: (testbit_nat kb.(must0) j); case: (testbit_nat kb.(must1) j).
Qed.

(** Bounds of one sign, [j] below [span_width]: [l] and [h] themselves when
    they differ at [j]; otherwise [j] is below their top differing bit [p],
    and flipping [j] in [h] (both [1]) or [l] (both [0]) moves by [2^j]
    without crossing the other bound, whose quotient by [2^p] differs. *)
#[local] Lemma kb_span_bit_takes_both (kb : must0_must1) (l h : Z) (H : 0 <= Z.lxor l h)
    (j : nat) :
  kb_testbit kb j = QTop -> l ∈ γ[knownbits] kb -> h ∈ γ[knownbits] kb ->
  l <= h ->
  (j < span_width l h H)%nat ->
  bit_takes_both
    (γ[knownbits] kb ∩ γ[itv] (WithTop.NotTop l, WithTop.NotTop h)) j.
Proof.
  move=> Hkj Hl Hh Hlh. set n := span_width l h H => Hjn.
  have [p Hnp] : exists p, n = S p by case: n Hjn => [|p]; [lia | exists p].
  have Hdiv := span_width_div l h H p Hlh Hnp.
  have Htopb := span_width_top_bit l h H p Hnp.
  have Hpp : 0 < 2 ^ Z.of_nat p by apply: Z.pow_pos_nonneg; lia.
  have Hpj : 0 < 2 ^ Z.of_nat j by apply: Z.pow_pos_nonneg; lia.
  have Hmem : forall v, l <= v <= h -> v ∈ γ[itv] (WithTop.NotTop l, WithTop.NotTop h)
    by move=> v Hv; unfold_set; simpl; lia.
  have Hval := lxor_pow2_value.
  have Hjp : testbit_nat l j = testbit_nat h j -> (j < p)%nat.
  { move=> E. case: (Nat.lt_ge_cases j p) => // Hj. have Ej : j = p by lia.
    by move: Htopb; rewrite -Ej E. }
  case: (Bool.bool_dec (testbit_nat l j) (testbit_nat h j)) => E; last first.
  { by apply: (bit_takes_both_differ _ _ l h _ _ E); split=> //; apply: Hmem; lia. }
  have {}Hjp := Hjp E. case Eh: (testbit_nat h j) E => El.
  - apply: (kb_flip_bit_takes_both _ _ h) => //; first by apply: Hmem; lia.
    have Hd := lxor_pow2_div_high h j p Hjp. apply: Hmem. split.
    + case: (Z.le_gt_cases (Z.lxor h (2 ^ Z.of_nat j)) l) => Hle; last lia.
      have := Z.div_le_mono _ _ _ Hpp Hle. lia.
    + rewrite Hval Eh. lia.
  - apply: (kb_flip_bit_takes_both _ _ l) => //; first by apply: Hmem; lia.
    have Hd := lxor_pow2_div_high l j p Hjp. apply: Hmem. split.
    + rewrite Hval El. lia.
    + case: (Z.le_gt_cases h (Z.lxor l (2 ^ Z.of_nat j))) => Hle; last lia.
      have := Z.div_le_mono _ _ _ Hpp Hle. lia.
Qed.

(** On an interval whose finite bounds are members of [γ kb], and whose
    infinite ones have members arbitrarily far out, the meet with
    [kb_of_itv] is the best mask for the meet: each bit both leave free
    takes both values inside. *)
Theorem kb_reduce_from_itv_best (kb : must0_must1) (l h : WithTop.with_top Z) :
  (forall v, l = WithTop.NotTop v -> v ∈ γ[knownbits] kb) ->
  (forall v, h = WithTop.NotTop v -> v ∈ γ[knownbits] kb) ->
  (l = WithTop.Top -> forall c, exists z, z ∈ γ[knownbits] kb /\ z <= c) ->
  (h = WithTop.Top -> forall c, exists z, z ∈ γ[knownbits] kb /\ c <= z) ->
  non_bottom (l, h) ->
  BestAbstraction (A:=knownbits) (kb_reduce_from_itv kb (l, h))
                  (γ[knownbits] kb ∩ γ[itv] (l, h)).
Proof.
  move=> Hl Hh Hlt Hht Hnb.
  have [z0 Hz0] : exists z, z ∈ γ[knownbits] kb ∩ γ[itv] (l, h).
  { case: l h Hl Hh Hlt Hht Hnb => [|l] [|h] Hl Hh Hlt Hht Hnb.
    - have [z [Hz _]] := Hlt eq_refl 0. by exists z.
    - exists h. split; first exact: Hh. unfold_set; simpl; lia.
    - exists l. split; first exact: Hl. unfold_set; simpl; lia.
    - exists l. split; first exact: Hl. move: Hnb => /= Hnb. unfold_set; simpl; lia. }
  apply/is_alpha_iff_best_abstraction.
  apply: (kb_is_alpha_of_free_bits _ _ z0 Hz0).
  { move=> v [Hk Hi]. apply/kb_meet_gammaE. split=> //. exact: kb_of_itv_sound. }
  move=> j Htop.
  have [Hkj Hij] : kb_testbit kb j = QTop /\ kb_testbit (kb_of_itv (l, h)) j = QTop.
  { move: Htop. rewrite /kb_reduce_from_itv kb_testbit_meet.
    by case: (kb_testbit kb j); case: (kb_testbit (kb_of_itv _) j). }
  clear Htop. change (bit_takes_both (γ[knownbits] kb ∩ γ[itv] (l, h)) j).
  have Hpj : 0 < 2 ^ Z.of_nat j by apply: Z.pow_pos_nonneg; lia.
  have Hval := lxor_pow2_value.
  case: l h Hl Hh Hlt Hht Hnb Hz0 Hij => [|l] [|h] Hl Hh Hlt Hht Hnb Hz0 Hij.
  - case: Hz0 => Hk _. apply: (kb_flip_bit_takes_both _ _ z0) => //; by unfold_set.
  - have [z [Hz Hzc]] := Hlt eq_refl (h - 2 ^ Z.of_nat j).
    apply: (kb_flip_bit_takes_both _ _ z) => //; first by unfold_set; simpl; lia.
    unfold_set; simpl. rewrite Hval. case: (testbit_nat z j); lia.
  - have [z [Hz Hzc]] := Hht eq_refl (l + 2 ^ Z.of_nat j).
    apply: (kb_flip_bit_takes_both _ _ z) => //; first by unfold_set; simpl; lia.
    unfold_set; simpl. rewrite Hval. case: (testbit_nat z j); lia.
  - have Hlh : l <= h by move: Hnb => /=.
    move: Hij. rewrite /kb_of_itv.
    case: (Z_le_dec 0 (Z.lxor l h)) => [H|Hn] Hij.
    + apply: kb_span_bit_takes_both => //; [exact: Hl | exact: Hh |].
      exact: span_width_unknown_lt Hij.
    + apply: kb_cross_zero_bit_takes_both => //; [exact: Hl | exact: Hh |].
      have := Z.lxor_nonneg l h. lia.
Qed.

(** r₂ is best on what r₁ hands it: a non-bottom r₁ result has its finite
    bounds attained ([kb_reduce_low_neP]'s tightness at the bound itself) and
    members beyond any infinite one. *)
Theorem kb_reduce_from_itv_best_after (i : interval) (kb : must0_must1) :
  itv_bottomb (itv_reduce_from_kb i kb) = false ->
  BestAbstraction (A:=knownbits) (kb_reduce_from_itv kb (itv_reduce_from_kb i kb))
                  (γ[knownbits] kb ∩ γ[itv] (itv_reduce_from_kb i kb)).
Proof.
  rewrite /itv_reduce_from_kb. case: (kb_non_bottomP kb) => Hnb //=.
  rewrite /itv_reduce_from_kb_ne. case: i => l h.
  have HL := kb_reduce_low_neP kb l Hnb. have HH := kb_reduce_high_neP kb h Hnb.
  case: (kb_reduce_low_ne kb l) HL => [|l'] HL //.
  case: (kb_reduce_high_ne kb h) HH => [|h'] HH // Hb.
  case: HL => [HLs [_ HLt]]. case: HH => [HHs [_ HHt]].
  apply: kb_reduce_from_itv_best.
  - move=> v Ev. subst l'.
    have [lo [Hlo [Hlol Hlov]]] := HLt v ltac:(unfold_set; simpl; lia).
    have := HLs lo Hlo Hlol. unfold_set; simpl => -[Hvlo _].
    by have -> : v = lo by lia.
  - move=> v Ev. subst h'.
    have [hi [Hhi [Hhih Hvhi]]] := HHt v ltac:(unfold_set; simpl; lia).
    have := HHs hi Hhi Hhih. unfold_set; simpl => -[_ Hhiv].
    by have -> : v = hi by lia.
  - move=> El c. subst l'.
    have [lo [Hlo [_ Hloc]]] := HLt c ltac:(by unfold_set). by exists lo.
  - move=> Eh c. subst h'.
    have [hi [Hhi [_ Hchi]]] := HHt c ltac:(by unfold_set). by exists hi.
  - apply/non_bottombP. exact: negbFE Hb.
Qed.

(** * The reduction: the two halves, one pass each ([Conjunction.Halves]). *)

Global Instance kb_reduce_from_itv_granger :
  Conjunction.GrangerReduction (X:=knownbits) (Y:=itv) kb_reduce_from_itv.
Proof.
  split=> kb i; last by left; exact: kb_meet_le_l.
  apply/propset_equiv_iff => c. rewrite /kb_reduce_from_itv.
  split=> [[/kb_meet_gammaE [Hk _] Hi] | [Hk Hi]]; first by split.
  split=> //. apply/kb_meet_gammaE. split=> //. exact: kb_of_itv_sound.
Qed.

Lemma reduce_halvesE (p : rawzikb) :
  reduce p = Conjunction.reduce_by_halves itv knownbits
               itv_reduce_from_kb kb_reduce_from_itv p.
Proof. by case: p. Qed.

Lemma reduce_preserves_gamma (p : rawzikb) :
  γ[rawzikb] (reduce p) ⊆⊇ γ[rawzikb] p.
Proof. rewrite reduce_halvesE. exact: Conjunction.reduce_by_halves_gamma. Qed.

Theorem reduce_best (p : rawzikb) :
  BestAbstraction (A:=CollapsedBottom.ad rawzikb) (reduce p) (γ[rawzikb] p).
Proof.
  rewrite reduce_halvesE.
  exact: (Conjunction.reduce_by_halves_collapsed_best _ _ _ _
            itv_reduce_from_kb_best kb_reduce_from_itv_best_after).
Qed.

Lemma reduce_ne_eq_reduce (p : rawzikb) :
  NonEmpty.pred rawzikb p -> reduce_ne p = reduce p.
Proof.
  case: p => i kb [c [_ Hc]].
  have Hnb : kb_non_bottom kb by apply/kb_non_bottom_non_empty; exists c.
  by rewrite /reduce_ne /reduce (itv_reduce_from_kb_neE i kb Hnb).
Qed.

Lemma reduce_ne_preserves_gamma (p : rawzikb) :
  NonEmpty.pred rawzikb p -> γ[rawzikb] (reduce_ne p) ⊆⊇ γ[rawzikb] p.
Proof. move=> Hne. rewrite reduce_ne_eq_reduce //. exact: reduce_preserves_gamma. Qed.

Lemma reduce_ne_maximally_reduced (p : rawzikb) :
  NonEmpty.pred rawzikb p -> MaximallyReduced (A:=rawzikb) (reduce_ne p).
Proof.
  move=> Hne. rewrite reduce_ne_eq_reduce // reduce_halvesE.
  exact: (Conjunction.reduce_by_halves_maximally_reduced _ _ _ _
            itv_reduce_from_kb_best kb_reduce_from_itv_best_after p Hne).
Qed.

(** Landing a γ-non-empty pair in [nbzikb]: what a total operation's result
    needs. *)
Definition reduce_nb (p : rawzikb) (H : NonEmpty.pred rawzikb p) : nbzikb :=
  exist _ (reduce_ne p) (reduce_ne_maximally_reduced p H).
