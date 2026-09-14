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
  ZInterval ZIntervalTheory KnownBits KnownBitsTheory ZTheory
  ZIntervalKnownBits Split SplitTheory.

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

(** * The sign split, cut on members.

    Several algorithms (digit DP, interval quot) require splitting around
    zero. Naive splitting cuts at bounds [-1] and [0], which need not be members
    of γ; the two mask fields [must0,must1] are the exact cut points instead,
    and are members of the set ([KnownBitsTheory]'s [kb_must0_greatest] /
    [kb_must1_least]). This means, in particular, that an expensive scan of the
    best known-bit bound is not needed here. *)
Definition zikb_snap_low (l h : Z) (kb : must0_must1)
  : WithBottom.with_bottom Z :=
  if 0 <=? l then WithBottom.Bot
  else if h <? 0 then WithBottom.NotBot h
  else WithBottom.NotBot (must0 kb).

Definition zikb_snap_high (l h : Z) (kb : must0_must1)
  : WithBottom.with_bottom Z :=
  if h <? 0 then WithBottom.Bot
  else if 0 <=? l then WithBottom.NotBot l
  else WithBottom.NotBot (must1 kb).

Definition zikb_split (l h : Z) (kb : must0_must1) : sign_split (Z * Z) (Z * Z) :=
  split_at l h (zikb_snap_low l h kb) (zikb_snap_high l h kb).

(** A piece is the mask cut to the piece's bounds — [Split.restrict_to_bounds]
    at [M := γ[kb_ad] kb] — because γ of the product is the intersection of the
    components' and the split moves bounds only. This is what carries the
    generic lemmas onto [rawzikb]. *)
Definition zikb_piece_gamma (kb : must0_must1) (p : Z * Z) : ℘ Z :=
  γ[rawzikb] ((WithTop.NotTop (fst p), WithTop.NotTop (snd p)), kb).

Lemma zikb_piece_gamma_E (kb : must0_must1) (p : Z * Z) :
  zikb_piece_gamma kb p ⊆⊇ restrict_to_bounds (γ[kb_ad] kb) p.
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
  kb_non_bottom kb /\ l <= h /\ l ∈ γ[kb_ad] kb /\ h ∈ γ[kb_ad] kb.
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
  have Hlk : l ∈ γ[kb_ad] kb.
  { apply: (maximally_reduced_low_member _ l Hmr Hl0) => Hlm.
    exact: (gamma_snd_kb _ l Hlm). }
  have Hhk : h ∈ γ[kb_ad] kb.
  { apply: (maximally_reduced_high_member _ h Hmr Hh0) => Hhm.
    exact: (gamma_snd_kb _ h Hhm). }
  by repeat split.
Qed.

(** ** The two snaps meet [Split]'s contract.

    Both bounds are members — that is what [MaximallyReduced] buys — so a
    sign-uniform operand's own bound is extremal on its side, and a crossing
    one has both mask fields inside its range. Each [¬¬]-witness is spent
    inside its own [have], whose conclusion is decidable. *)
Lemma zikb_snap_low_spec (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  is_snap_low (restrict_to_bounds (γ[kb_ad] kb) (l, h)) (-1)
              (zikb_snap_low l h kb).
Proof.
  move=> Hmr.
  have [Hnb [Hlh [Hlk Hhk]]] := zikb_bounds_members l h kb Hmr.
  rewrite /zikb_snap_low. case: (Z.leb_spec 0 l) => Hl /=.
  - move=> c /restrict_to_bounds_E [_ [Hcl _]]. lia.
  - case: (Z.ltb_spec h 0) => Hh /=.
    + split; [by apply/restrict_to_bounds_E; split=> //; split; lia |].
      split; first lia.
      by move=> c /restrict_to_bounds_E [_ [_ Hch]] _.
    + have Hm0n : must0 kb < 0 by exact: (kb_must0_neg kb l Hlk Hl).
      have Hm0l : l <= must0 kb by exact: kb_must0_greatest.
      have Hm0k : must0 kb ∈ γ[kb_ad] kb by exact: kb_must0_member.
      split; [by apply/restrict_to_bounds_E; split=> //; split; lia |].
      split; first lia.
      move=> c /restrict_to_bounds_E [Hck _] Hcb.
      by apply: kb_must0_greatest => //; lia.
Qed.

Lemma zikb_snap_high_spec (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  is_snap_high (restrict_to_bounds (γ[kb_ad] kb) (l, h)) 0
               (zikb_snap_high l h kb).
Proof.
  move=> Hmr.
  have [Hnb [Hlh [Hlk Hhk]]] := zikb_bounds_members l h kb Hmr.
  rewrite /zikb_snap_high. case: (Z.ltb_spec h 0) => Hh /=.
  - move=> c /restrict_to_bounds_E [_ [_ Hch]]. lia.
  - case: (Z.leb_spec 0 l) => Hl /=.
    + split; [by apply/restrict_to_bounds_E; split=> //; split; lia |].
      split; first lia.
      by move=> c /restrict_to_bounds_E [_ [Hcl _]] _.
    + have Hm1n : 0 <= must1 kb by exact: (kb_must1_nonneg kb h Hhk Hh).
      have Hm1h : must1 kb <= h by exact: kb_must1_least.
      have Hm1k : must1 kb ∈ γ[kb_ad] kb by exact: kb_must1_member.
      split; [by apply/restrict_to_bounds_E; split=> //; split; lia |].
      split; first lia.
      move=> c /restrict_to_bounds_E [Hck _] Hcb.
      by apply: kb_must1_least => //; lia.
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
  have HE := split_at_exact (γ[kb_ad] kb) l h (-1) 0
               (zikb_snap_low l h kb) (zikb_snap_high l h kb)
               ltac:(move=> c _; lia)
               (zikb_snap_low_spec l h kb Hmr) (zikb_snap_high_spec l h kb Hmr).
  rewrite /zikb_split.
  transitivity (restrict_to_bounds (γ[kb_ad] kb) (l, h));
    first exact: (zikb_piece_gamma_E kb (l, h)).
  transitivity (split_gamma (restrict_to_bounds (γ[kb_ad] kb))
                            (restrict_to_bounds (γ[kb_ad] kb))
                            (split_at l h (zikb_snap_low l h kb)
                                          (zikb_snap_high l h kb)));
    first exact: HE.
  by apply: split_gamma_ext => q; symmetry; exact: (zikb_piece_gamma_E kb q).
Qed.

Lemma zikb_split_bounds (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  split_all
    (fun n => l <= fst n /\ fst n <= snd n /\ snd n <= h /\ snd n < 0
              /\ fst n ∈ γ[kb_ad] kb /\ snd n ∈ γ[kb_ad] kb)
    (fun p => l <= fst p /\ fst p <= snd p /\ snd p <= h /\ 0 <= fst p
              /\ fst p ∈ γ[kb_ad] kb /\ snd p ∈ γ[kb_ad] kb)
    (zikb_split l h kb).
Proof.
  move=> Hmr.
  have Hd := zikb_snap_low_spec l h kb Hmr.
  have Hu := zikb_snap_high_spec l h kb Hmr.
  have Hb := split_at_bounds (γ[kb_ad] kb) l h (-1) 0 _ _ Hd Hu.
  have [_ [_ [Hlk Hhk]]] := zikb_bounds_members l h kb Hmr.
  move: Hd Hu Hb. rewrite /zikb_split /zikb_snap_low /zikb_snap_high.
  case: (Z.leb_spec 0 l) => Hl; case: (Z.ltb_spec h 0) => Hh;
    rewrite /split_at /split_all; cbn [fst snd] => Hd Hu Hb //=.
  - move: Hb => [_ [Hab [Hbh _]]]. repeat split => //; lia.
  - move: Hb => [_ [Hab [Hbh _]]]. repeat split => //; lia.
  - move: Hd Hu => [/restrict_to_bounds_E [Hm0k _] [Hm0b _]]
                   [/restrict_to_bounds_E [Hm1k _] [Hm1b _]].
    move: Hb => [[_ [Hab [Hbh _]]] [_ [Hcd [Hdh _]]]].
    repeat split => //; lia.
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
    abstraction of my own γ", so a merely sound pair is not a legal answer and
    there is no [reduce] to make one legal. *)

Definition zikb_top : rawzikb := (ZInterval.itv_top, kb_top).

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
        by rewrite /kb_testbit /kb_top /testbit /= Z.bits_0 Z.bits_m1 //; lia.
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
