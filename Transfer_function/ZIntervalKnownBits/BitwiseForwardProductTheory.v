(** * BitwiseForwardProductTheory.v - the forward digit DP as a transfer
    function on [nbzikb], and its unconditional bestness.

    [UnsignedBitwiseForwardTheory.v] proves the DP best of the collecting set over the
    *window's* two operand sets, and says in place that it can say no more:
    at the time there was no interval × known-bits carrier to phrase a domain
    statement in. [Abstraction/ZIntervalKnownBits/] is now that carrier, and
    this file is the upgrade — operands are pairs, the answer is a pair, and
    the result is [MaximallyReduced], i.e. an [nbzikb].

    **What this buys over [BitopSplitTheory.zic_bitop_split_best].** That theorem
    holds only on the power-of-two fragment of a congruence, the boxes seeing
    a class through its known low bits only. Here the
    mask *is* the component, so exactness is not a hypothesis but the theorem
    [zikb_window_gamma], and maximal reduction is what pays for it.

    Not extracted: the transfer function is defined here rather than in an
    [Ops] file, as [interval_lor_dp] is in [BitwiseForwardTheory.v]. *)

(* STATUS: lor, land, lxor on [nbzikb]: total, sound everywhere
     ([{lor,land,lxor}_nbzikb_sound]) and best — unconditionally on the pair,
     no exactness hypothesis — on four finite bounds
     ([{lor,land,lxor}_nbzikb_best], and [zikb_{lor,land,lxor}_best] on
     [rawzikb]). A [Top] bound falls back to the reduced closed-form pair.
     Not α-complete, and provably so:
     [zikb_{lor,land,lxor}_no_alpha_complete] at the end. *)

From Stdlib Require Import ZArith Lia Bool.
Require Import ssreflect ssrbool.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice AbstractionCombination BoundAbstraction
  ZTheory Split SplitTheory
  ZInterval ZIntervalTheory
  Quadrivalent QuadrivalentTheory KnownBits KnownBitsTheory
  ZIntervalKnownBits ZIntervalKnownBitsTheory
  Transfer_function.KnownBits.KnownBitsOps
  Transfer_function.KnownBits.BitwiseTheory
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZInterval.BitwiseTheory
  Transfer_function.ZInterval.BitAutomatonOps
  Transfer_function.ZInterval.BitAutomatonTheory
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardTheory
  Transfer_function.ZIntervalKnownBits.BitwiseForwardTheory
  Transfer_function.ZIntervalKnownBits.BitwiseForwardProductOps.

Import BitwiseForwardProductOps.Private.

Open Scope Z_scope.

(** * The mask component, read as the DP's digit filter.

    [digit_ok]'s [may] is [must0]'s word and its [mst] is [must1]'s, with no
    complement taken: the [may] reading is the position-mask one ("may be 1"),
    the [must0] name is the value one, and on this field the two coincide.
    [UnsignedBitwiseForwardOps.FWin] records the convention; this is the equation that
    makes it a theorem rather than a convention. *)
Lemma digit_ok_gammaE (kb : must0_must1) (c : Z) (k : InBits.t) :
  digit_ok kb.(must0).[k] kb.(must1).[k]
           (c.[k]) = true
  <-> c.[k] ∈ γ[qv] (kb_testbit kb k).
Proof.
  rewrite /digit_ok /kb_testbit.
  by case: (ZInBits.testbit kb.(must0) _); case: (ZInBits.testbit kb.(must1) _);
     case: (ZInBits.testbit c _); unfold_set.
Qed.

Lemma kb_val_of_gamma (W : InBits.t) (kb : must0_must1) (c : Z) :
  c ∈ γ[knownbits] kb -> kb_val W kb.(must0) kb.(must1) c.
Proof.
  move/kb_gammaE => Hc k _. apply/digit_ok_gammaE. exact: Hc.
Qed.

(** * The window's operand set *is* the pair's γ.

    Stated at the set level, with the bits kept inside the proof: "below [W]"
    has no γ-level spelling, so what pays for the missing half is the two
    bounds being *members* of the mask and nothing bit-shaped appears in the
    statement.

    [⊇] is [kb_val W] reading no bit at or above [W]. [⊆] is the content. A
    value between the two bounds agrees with one of them at every bit from
    [W - 1] up — with the low bound if it is negative, with the high one
    otherwise ([sign_bits_high], both bounds fitting the window) — and that
    bound is a member, so the mask has already accepted the value's bit there.

    The members are the hypothesis rather than [MaximallyReduced] because the
    scan is run on the *pieces* of a sign split, which are not reduced pairs:
    reduction is what makes the original's two bounds members
    ([maximally_reduced_low_member] / [_high_member]), and the split carries
    that property to each piece ([zikb_split_bounds]). *)
Lemma zikb_window_gamma (h : InBits.t) (lo hi : Z) (kb : must0_must1) :
  lo ∈ γ[knownbits] kb -> hi ∈ γ[knownbits] kb ->
  - ZInBits.pow2 h <= lo -> hi < ZInBits.pow2 h ->
  {[ c | lo <= c <= hi /\ kb_val (InBits.succ h) kb.(must0) kb.(must1) c ]}
  ⊆⊇ γ[rawzikb] ((WithTop.NotTop lo, WithTop.NotTop hi), kb).
Proof.
  move=> Hlm Hhm Hlf Hhf. apply propset_equiv_iff => c. split; last first.
  - move=> Hc. apply/propset_elem_of_iff. split.
    + split; [exact: (gamma_itv_low lo _ c (gamma_fst_itv _ c Hc))
             | exact: (gamma_itv_high _ hi c (gamma_fst_itv _ c Hc))].
    + exact: (kb_val_of_gamma _ kb c (gamma_snd_kb _ c Hc)).
  - move/propset_elem_of_iff => [[Hcl Hch] Hkv].
    apply/rawzikb_gammaE. split; first by split; unfold_set; simpl; lia.
    apply/kb_gammaE => i. simpl. case: (InBits.ltP i (InBits.succ h)) => Hi.
    + apply/digit_ok_gammaE. exact: Hkv.
    + have Hn : InBits.le h i by lia.
      have Hcf : - ZInBits.pow2 h <= c < ZInBits.pow2 h by lia.
      have Hlfit : - ZInBits.pow2 h <= lo < ZInBits.pow2 h by lia.
      have Hhfit : - ZInBits.pow2 h <= hi < ZInBits.pow2 h by lia.
      have Ec := testbit_sign_high h c i Hcf Hn.
      have El := testbit_sign_high h lo i Hlfit Hn.
      have Eh := testbit_sign_high h hi i Hhfit Hn.
      case: (Z.ltb_spec c 0) => Hs.
      * have := proj1 (kb_gammaE kb lo) Hlm i.
        rewrite El Ec.
        have -> : (lo <? 0) = true by apply/Z.ltb_lt; lia.
        by have -> : (c <? 0) = true by apply/Z.ltb_lt; lia.
      * have := proj1 (kb_gammaE kb hi) Hhm i.
        rewrite Eh Ec.
        have -> : (hi <? 0) = false by apply/Z.ltb_ge; lia.
        by have -> : (c <? 0) = false by apply/Z.ltb_ge; lia.
Qed.

(** A reduced pair with two finite bounds has them in the right order: the low
    one is a member and every member is below the high one. [trunc_facts]
    wants [non_bottom], and this is it. *)
Lemma mr_bounds_le (l h : Z) (kb : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l, WithTop.NotTop h), kb) ->
  l <= h.
Proof.
  move=> Hmr.
  have Hl0 : fst (fst ((WithTop.NotTop l, WithTop.NotTop h), kb))
             = WithTop.NotTop l by [].
  apply: (maximally_reduced_low_member _ l Hmr Hl0) => Hlm.
  exact: (gamma_itv_high _ h l (gamma_fst_itv _ l Hlm)).
Qed.

(** The two components of a reduced pair are each α of the pair's γ. *)
Lemma mr_is_alpha_split (a : rawzikb) :
  MaximallyReduced (A:=rawzikb) a ->
  IsAlpha (A:=itv) (fst a) (γ[rawzikb] a)
  /\ IsAlpha (A:=knownbits) (snd a) (γ[rawzikb] a).
Proof.
  case: a => i kb Hmr.
  have Ha : IsAlpha (A:=rawzikb) (i, kb) (γ[rawzikb] (i, kb))
    by apply/is_alpha_iff_best_abstraction.
  exact: (proj1 (rawzikb_is_alpha_split i kb _) Ha).
Qed.

(** A [∀] of decidable digit tests, so a [¬¬]-witness can be spent on it. *)
Global Instance kb_val_stable (W : InBits.t) (may mst x : Z) :
  Stable (kb_val W may mst x).
Proof.
  rewrite /kb_val. apply: stable_forall => k. apply: stable_impl.
  exact: dec_stable (Bool.bool_dec _ true).
Qed.

(** * One cell.

    Everything the scan asks of a piece, in one predicate: it fits the window,
    it is non-empty, both its ends are members of the mask, and it does not
    cross zero. [zikb_split_bounds] produces all four. *)
Definition zikb_piece_ok (h : InBits.t) (kb : must0_must1) (p : Z * Z) : Prop :=
  - ZInBits.pow2 h <= fst p /\ fst p <= snd p /\ snd p < ZInBits.pow2 h
  /\ fst p ∈ γ[knownbits] kb /\ snd p ∈ γ[knownbits] kb
  /\ (0 <= fst p \/ snd p < 0).

Lemma zikb_cell_is_alpha
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (h : InBits.t)
  (kb2 kb1 : must0_must1) (p2 p1 : Z * Z) :
  bitop_agree opZ op -> op false false = false ->
  zikb_piece_ok h kb2 p2 -> zikb_piece_ok h kb1 p1 ->
  IsAlpha (A:=itv) (zikb_cell opZ op (InBits.succ h) kb2 kb1 p2 p1)
    (collecting_binary_forward opZ
       (zikb_piece_gamma kb2 p2) (zikb_piece_gamma kb1 p1)).
Proof.
  move=> Hag Hff Hok2 Hok1.
  move: (Hok2) => [A2 [B2 [C2 [D2 [E2 F2]]]]].
  move: (Hok1) => [A1 [B1 [C1 [D1 [E1 F1]]]]].
  rewrite /zikb_cell.
  have Hsf : fwin_sfits h (fwin_of_zikb (fst p2) (snd p2) kb2
                                        (fst p1) (snd p1) kb1)
    by rewrite /fwin_sfits /fwin_of_zikb /=; repeat split; lia.
  have Hq : fwin_quadrant (fwin_of_zikb (fst p2) (snd p2) kb2
                                        (fst p1) (snd p1) kb1)
    by rewrite /fwin_quadrant /fwin_of_zikb /=; split.
  rewrite /UnsignedBitwiseForwardOps.bitop_forward_fin_early
          (bitop_forward_fin_earlyE opZ op h _ Hag Hff Hsf Hq
             (kb_val_of_gamma _ kb2 _ D2) (kb_val_of_gamma _ kb1 _ D1)).
  have Ew2 : fwin_operand2 (InBits.succ h) (fwin_of_zikb (fst p2) (snd p2) kb2
                                           (fst p1) (snd p1) kb1)
             ⊆⊇ zikb_piece_gamma kb2 p2
    by apply: (zikb_window_gamma h (fst p2) (snd p2) kb2 D2 E2); lia.
  have Ew1 : fwin_operand1 (InBits.succ h) (fwin_of_zikb (fst p2) (snd p2) kb2
                                           (fst p1) (snd p1) kb1)
             ⊆⊇ zikb_piece_gamma kb1 p1
    by apply: (zikb_window_gamma h (fst p1) (snd p1) kb1 D1 E1); lia.
  have Hoc := bitop_forward_fin_ocovers opZ op h _ Hag Hff Hsf.
  have Hoc' := ocovers_equiv _ _ _
    (collecting_binary_forward_proper opZ _ _ Ew2 _ _ Ew1) Hoc.
  move: Hoc'.
  case Ed: (UnsignedBitwiseForwardOps.Private.bitop_forward_fin op
              (InBits.succ h)
              (fwin_of_zikb (fst p2) (snd p2) kb2 (fst p1) (snd p1) kb1))
    => [[lo hi] |] /= Hcov; first exact: covers_is_alpha Hcov.
  exfalso. apply: (Hcov (opZ (fst p2) (fst p1))). unfold_set.
  exists (fst p2), (fst p1). repeat split; try lia.
  - exact: (proj1 (kb_gammaE kb2 _) D2).
  - exact: (proj1 (kb_gammaE kb1 _) D1).
Qed.

(** * The inner join.

    One piece of the left operand against the whole right one: the right
    operand's own split, joined. Stated apart because it is what the left
    split's per-piece obligation asks for. *)
Lemma zikb_quadrants_is_alpha
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (h : InBits.t)
  (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) (p2 : Z * Z) :
  bitop_agree opZ op -> op false false = false ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  zikb_piece_ok h kb2 p2 ->
  split_all (zikb_piece_ok h kb1) (zikb_piece_ok h kb1) (zikb_split l1 h1 kb1) ->
  IsAlpha (A:=itv)
    (split_join ZInterval.join
       (zikb_cell opZ op (InBits.succ h) kb2 kb1 p2)
       (zikb_cell opZ op (InBits.succ h) kb2 kb1 p2)
       ZInterval.bottom (zikb_split l1 h1 kb1))
    (collecting_binary_forward opZ (zikb_piece_gamma kb2 p2)
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  move=> Hag Hff Hmr1 Hp2 Hok1.
  apply: (split_join_is_alpha _ _ _
    (fun p1 => collecting_binary_forward opZ (zikb_piece_gamma kb2 p2)
                 (zikb_piece_gamma kb1 p1))
    (fun p1 => collecting_binary_forward opZ (zikb_piece_gamma kb2 p2)
                 (zikb_piece_gamma kb1 p1))).
  - exact: (split_collecting_r opZ (zikb_piece_gamma kb1) _ _ _ _
              (zikb_split_exact _ _ _ Hmr1)).
  - apply: (split_all_mono _ _ _ _ _ _ _ Hok1); move=> p1 Hp1;
      exact: (zikb_cell_is_alpha opZ op h kb2 kb1 p2 p1 Hag Hff Hp2 Hp1).
  - exact: (zikb_split_not_none l1 h1 kb1 Hmr1).
Qed.

(** * The theorem.

    Unconditional on the pair: no exactness hypothesis on either operand, and
    the answer is the whole product element rather than one projection. The
    two halves are proved apart and recombined by
    [Conjunction.is_alpha_pair_iff] ([rawzikb_is_alpha_split]) — the mask half
    by [kb_bitwise_alpha_complete] on the operands as they stand, the interval
    half by the DP on each quadrant of the sign split, joined.

    The split is on the interval half only. The mask half sees no quadrants:
    [kbop kb2 kb1] is already α of the image of the *whole* γ's, and cutting
    it would gain nothing and cost a second α-completeness argument.


    [kbop] enters as its α-completeness, not as a name: the three operations
    instantiate it below and nothing in the proof looks at the truth table. *)
Theorem zikb_bitop_dp_is_alpha
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (itvop : interval -> interval -> interval)
  (kbop : must0_must1 -> must0_must1 -> must0_must1)
  (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  bitop_agree opZ op -> op false false = false ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=knownbits) k2 S2 -> IsAlpha (A:=knownbits) k1 S1 ->
     IsAlpha (A:=knownbits) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  IsAlpha (A:=rawzikb)
    (zikb_bitop_dp opZ op itvop kbop ((WithTop.NotTop l2, WithTop.NotTop h2), kb2)
                               ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))
    (collecting_binary_forward opZ
       (γ[rawzikb] ((WithTop.NotTop l2, WithTop.NotTop h2), kb2))
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  move=> Hag Hff Hkba Hmr2 Hmr1.
  (* [cbn] with an explicit list, never [/=]: [simpl] would unfold the product
     γ in the conclusion and none of the lemmas below would match again. *)
  rewrite /zikb_bitop_dp. cbn [fst snd].
  have Hnb2 : non_bottom (WithTop.NotTop l2, WithTop.NotTop h2)
    := mr_bounds_le _ _ _ Hmr2.
  have Hnb1 : non_bottom (WithTop.NotTop l1, WithTop.NotTop h1)
    := mr_bounds_le _ _ _ Hmr1.
  have Hf2 := bitw_exp_fit_l (WithTop.NotTop l2, WithTop.NotTop h2)
                             (WithTop.NotTop l1, WithTop.NotTop h1).
  have Hf1 := bitw_exp_fit_r (WithTop.NotTop l2, WithTop.NotTop h2)
                             (WithTop.NotTop l1, WithTop.NotTop h1).
  have [[Ha2l Hab2] Hb2] := trunc_facts _ _ Hnb2 Hf2.
  have [[Hc1l Hcd1] Hd1] := trunc_facts _ _ Hnb1 Hf1.
  move: Ha2l Hab2 Hb2 Hc1l Hcd1 Hd1.
  cbn [BitwiseOps.trunc_lo BitwiseOps.trunc_hi
       BitwiseOps.Private.trunc_lo BitwiseOps.Private.trunc_hi fst snd]
    => Ha2l Hab2 Hb2 Hc1l Hcd1 Hd1.
  set h := InBits.succ (BitwiseOps.bitw_exp (WithTop.NotTop l2, WithTop.NotTop h2)
                                 (WithTop.NotTop l1, WithTop.NotTop h1))
    in Ha2l Hab2 Hb2 Hc1l Hcd1 Hd1 |- *.
  have Hw : zikb_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                          (WithTop.NotTop l1, WithTop.NotTop h1) = InBits.succ h
    by rewrite /h /zikb_dp_width; lia.
  rewrite Hw.
  (* Every piece of either split satisfies [zikb_piece_ok]: the bounds come
     from [zikb_split_bounds], the window fit from the original bounds' by
     transitivity. *)
  have Hok2 : split_all (zikb_piece_ok h kb2) (zikb_piece_ok h kb2)
                        (zikb_split l2 h2 kb2).
  { apply: (split_all_mono _ _ _ _ _ _ _ (zikb_split_bounds l2 h2 kb2 Hmr2));
      move=> p [G1 [G2 [G3 [G4 [G5 G6]]]]];
      rewrite /zikb_piece_ok; repeat split => //; lia. }
  have Hok1 : split_all (zikb_piece_ok h kb1) (zikb_piece_ok h kb1)
                        (zikb_split l1 h1 kb1).
  { apply: (split_all_mono _ _ _ _ _ _ _ (zikb_split_bounds l1 h1 kb1 Hmr1));
      move=> p [G1 [G2 [G3 [G4 [G5 G6]]]]];
      rewrite /zikb_piece_ok; repeat split => //; lia. }
  apply/rawzikb_is_alpha_split. split; last first.
  - apply: (Hkba kb2 kb1).
    + exact: (nb_kb_non_bottom _ Hmr2).
    + exact: (nb_kb_non_bottom _ Hmr1).
    + exact: (proj2 (mr_is_alpha_split _ Hmr2)).
    + exact: (proj2 (mr_is_alpha_split _ Hmr1)).
  - apply: split_join_is_alpha.
    + exact: (split_collecting_l opZ (zikb_piece_gamma kb2) _ _ _ _
                (zikb_split_exact _ _ _ Hmr2)).
    + apply: (split_all_mono _ _ _ _ _ _ _ Hok2); move=> p2 Hp2;
        exact: (zikb_quadrants_is_alpha opZ op h kb2 l1 h1 kb1 p2
                  Hag Hff Hmr1 Hp2 Hok1).
    + exact: (zikb_split_not_none l2 h2 kb2 Hmr2).
Qed.

Corollary zikb_bitop_dp_best
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (itvop : interval -> interval -> interval)
  (kbop : must0_must1 -> must0_must1 -> must0_must1)
  (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  bitop_agree opZ op -> op false false = false ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=knownbits) k2 S2 -> IsAlpha (A:=knownbits) k1 S1 ->
     IsAlpha (A:=knownbits) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=rawzikb)
    (zikb_bitop_dp opZ op itvop kbop ((WithTop.NotTop l2, WithTop.NotTop h2), kb2)
                               ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))
    (collecting_binary_forward opZ
       (γ[rawzikb] ((WithTop.NotTop l2, WithTop.NotTop h2), kb2))
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  move=> Hag Hff Hkba Hmr2 Hmr1. apply: is_alpha_is_best_abstraction.
  exact: (zikb_bitop_dp_is_alpha opZ op itvop kbop _ _ _ _ _ _ Hag Hff Hkba Hmr2 Hmr1).
Qed.

(** * Off the DP: the closed-form pair, reduced.

    Both halves are sound for the image of the operands' γ, so the pair is,
    and that image is non-empty — what [reduce_ne] assumes. The mask half
    enters through the α-completeness hypothesis of [zikb_bitop_dp_is_alpha],
    so the generic statements take one hypothesis on [kbop], not two. *)
Lemma zikb_bitop_pair_sound
  (opZ : Z -> Z -> Z) (itvop : interval -> interval -> interval)
  (kbop : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzikb) :
  binary_overapproximation itv itv itv itvop (collecting_binary_forward opZ) ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=knownbits) k2 S2 -> IsAlpha (A:=knownbits) k1 S1 ->
     IsAlpha (A:=knownbits) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  Overapproximates (A:=rawzikb) (itvop (fst a2) (fst a1), kbop (snd a2) (snd a1))
    (collecting_binary_forward opZ (γ[rawzikb] a2) (γ[rawzikb] a1)).
Proof.
  move=> Hitv Hkba Hmr2 Hmr1 c Hc.
  apply/rawzikb_gammaE. split.
  - apply: (Hitv (fst a2) (fst a1)).
    case: Hc => c2 [c1 [Hc2 [Hc1 Hc0]]].
    exists c2, c1. split; [exact: gamma_fst_itv Hc2 | split => //].
    exact: gamma_fst_itv Hc1.
  - apply: (is_alpha_overapproximates _ _
      (Hkba (snd a2) (snd a1) _ _
         (nb_kb_non_bottom _ Hmr2) (nb_kb_non_bottom _ Hmr1)
         (proj2 (mr_is_alpha_split _ Hmr2)) (proj2 (mr_is_alpha_split _ Hmr1)))).
    exact: Hc.
Qed.

Lemma zikb_bitop_fallback_sound
  (opZ : Z -> Z -> Z) (itvop : interval -> interval -> interval)
  (kbop : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzikb) :
  binary_overapproximation itv itv itv itvop (collecting_binary_forward opZ) ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=knownbits) k2 S2 -> IsAlpha (A:=knownbits) k1 S1 ->
     IsAlpha (A:=knownbits) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  Overapproximates (A:=rawzikb)
    (ZIntervalKnownBits.reduce_ne (itvop (fst a2) (fst a1), kbop (snd a2) (snd a1)))
    (collecting_binary_forward opZ (γ[rawzikb] a2) (γ[rawzikb] a1)).
Proof.
  move=> Hitv Hkba Hmr2 Hmr1 c Hc.
  have Hp := zikb_bitop_pair_sound opZ itvop kbop a2 a1 Hitv Hkba Hmr2 Hmr1 c Hc.
  have Hne : NonEmpty.pred rawzikb
               (itvop (fst a2) (fst a1), kbop (snd a2) (snd a1)) by exists c.
  have E := reduce_ne_preserves_gamma _ Hne.
  exact: (proj2 (proj1 (propset_equiv_iff _ _) E c) Hp).
Qed.

Lemma zikb_bitop_fallback_maximally_reduced
  (opZ : Z -> Z -> Z) (itvop : interval -> interval -> interval)
  (kbop : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzikb) :
  binary_overapproximation itv itv itv itvop (collecting_binary_forward opZ) ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=knownbits) k2 S2 -> IsAlpha (A:=knownbits) k1 S1 ->
     IsAlpha (A:=knownbits) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb)
    (ZIntervalKnownBits.reduce_ne (itvop (fst a2) (fst a1), kbop (snd a2) (snd a1))).
Proof.
  move=> Hitv Hkba Hmr2 Hmr1.
  (* The operand witnesses are [¬¬]; spend them on the stable [IsAlpha] form. *)
  apply/is_alpha_iff_best_abstraction.
  apply: (rawzikb_maximally_reduced_nonempty_witness a2 Hmr2) => -[c2 Hc2].
  apply: (rawzikb_maximally_reduced_nonempty_witness a1 Hmr1) => -[c1 Hc1].
  apply/is_alpha_iff_best_abstraction. apply: reduce_ne_maximally_reduced.
  exists (opZ c2 c1).
  apply: (zikb_bitop_pair_sound opZ itvop kbop a2 a1 Hitv Hkba Hmr2 Hmr1).
  by exists c2, c1.
Qed.

(** Membership in [nbzikb], everywhere. On four finite bounds it falls out of
    the optimality proof ([is_alpha_maximally_reduced] reads it off the
    α-witness — a transfer function owes membership, not reduction); on the
    declining branches [reduce_ne] supplies it. *)
Corollary zikb_bitop_dp_maximally_reduced
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (itvop : interval -> interval -> interval)
  (kbop : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzikb) :
  bitop_agree opZ op -> op false false = false ->
  binary_overapproximation itv itv itv itvop (collecting_binary_forward opZ) ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=knownbits) k2 S2 -> IsAlpha (A:=knownbits) k1 S1 ->
     IsAlpha (A:=knownbits) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_bitop_dp opZ op itvop kbop a2 a1).
Proof.
  move=> Hag Hff Hitv Hkba.
  case: a2 => [[b2l b2h] kb2]; case: a1 => [[b1l b1h] kb1].
  case: b2l => [|l2]; case: b2h => [|h2]; case: b1l => [|l1]; case: b1h => [|h1];
    move=> Hmr2 Hmr1;
    try exact: (zikb_bitop_fallback_maximally_reduced opZ itvop kbop _ _
                  Hitv Hkba Hmr2 Hmr1).
  apply: (is_alpha_maximally_reduced _ _
    (zikb_bitop_dp_is_alpha opZ op itvop kbop _ _ _ _ _ _ Hag Hff Hkba Hmr2 Hmr1)).
Qed.

(** Soundness, everywhere. *)
Corollary zikb_bitop_dp_sound
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (itvop : interval -> interval -> interval)
  (kbop : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzikb) :
  bitop_agree opZ op -> op false false = false ->
  binary_overapproximation itv itv itv itvop (collecting_binary_forward opZ) ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=knownbits) k2 S2 -> IsAlpha (A:=knownbits) k1 S1 ->
     IsAlpha (A:=knownbits) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  Overapproximates (A:=rawzikb) (zikb_bitop_dp opZ op itvop kbop a2 a1)
    (collecting_binary_forward opZ (γ[rawzikb] a2) (γ[rawzikb] a1)).
Proof.
  move=> Hag Hff Hitv Hkba.
  case: a2 => [[b2l b2h] kb2]; case: a1 => [[b1l b1h] kb1].
  case: b2l => [|l2]; case: b2h => [|h2]; case: b1l => [|l1]; case: b1h => [|h1];
    move=> Hmr2 Hmr1;
    try exact: (zikb_bitop_fallback_sound opZ itvop kbop _ _ Hitv Hkba Hmr2 Hmr1).
  have HB := zikb_bitop_dp_best opZ op itvop kbop _ _ _ _ _ _ Hag Hff Hkba Hmr2 Hmr1.
  exact: (best_abstraction_overapproximates (A:=rawzikb)).
Qed.

(** * The three operations.

    **[_best], not [_alpha_complete].** The mask half is α-complete — the
    hypothesis [zikb_bitop_dp_is_alpha] takes is stated for arbitrary [S2],
    [S1], and [kb_lor_alpha_complete] discharges it in that generality. The
    interval half is not: the DP's two extremes are attained by elements of
    the operands' γ, and an arbitrary [S ⊆ γ] need not contain them. The gap is
    not hypothetical — [zikb_lor_no_alpha_complete] and its [land] / [lxor]
    counterparts at the end of this file exhibit witness sets, so the pair
    publishes [_best] and cannot do better. *)

Corollary zikb_lor_maximally_reduced (a2 a1 : rawzikb) :
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_lor a2 a1).
Proof.
  exact: (zikb_bitop_dp_maximally_reduced _ _ _ _ _ _
            orb_agree orb_ff interval_lor_sound kb_lor_alpha_complete).
Qed.

Corollary zikb_land_maximally_reduced (a2 a1 : rawzikb) :
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_land a2 a1).
Proof.
  exact: (zikb_bitop_dp_maximally_reduced _ _ _ _ _ _
            andb_agree andb_ff interval_land_sound kb_land_alpha_complete).
Qed.

Corollary zikb_lxor_maximally_reduced (a2 a1 : rawzikb) :
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_lxor a2 a1).
Proof.
  exact: (zikb_bitop_dp_maximally_reduced _ _ _ _ _ _
            xorb_agree xorb_ff interval_lxor_sound kb_lxor_alpha_complete).
Qed.

Corollary zikb_lor_best (l2 h2 : Z) (kb2 : must0_must1)
                        (l1 h1 : Z) (kb1 : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=rawzikb)
    (zikb_lor ((WithTop.NotTop l2, WithTop.NotTop h2), kb2)
              ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))
    (collecting_binary_forward Z.lor
       (γ[rawzikb] ((WithTop.NotTop l2, WithTop.NotTop h2), kb2))
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  exact: (zikb_bitop_dp_best _ _ _ _ _ _ _ _ _ _
            orb_agree orb_ff kb_lor_alpha_complete).
Qed.

Corollary zikb_land_best (l2 h2 : Z) (kb2 : must0_must1)
                         (l1 h1 : Z) (kb1 : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=rawzikb)
    (zikb_land ((WithTop.NotTop l2, WithTop.NotTop h2), kb2)
               ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))
    (collecting_binary_forward Z.land
       (γ[rawzikb] ((WithTop.NotTop l2, WithTop.NotTop h2), kb2))
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  exact: (zikb_bitop_dp_best _ _ _ _ _ _ _ _ _ _
            andb_agree andb_ff kb_land_alpha_complete).
Qed.

Corollary zikb_lxor_best (l2 h2 : Z) (kb2 : must0_must1)
                         (l1 h1 : Z) (kb1 : must0_must1) :
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=rawzikb)
    (zikb_lxor ((WithTop.NotTop l2, WithTop.NotTop h2), kb2)
               ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))
    (collecting_binary_forward Z.lxor
       (γ[rawzikb] ((WithTop.NotTop l2, WithTop.NotTop h2), kb2))
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  exact: (zikb_bitop_dp_best _ _ _ _ _ _ _ _ _ _
            xorb_agree xorb_ff kb_lxor_alpha_complete).
Qed.

(** * On [nbzikb].

    Total, as the concrete operations are. The carrier proof is the one the
    optimality argument already produced, so nothing is discharged here. *)

Definition lor_nbzikb (x2 x1 : nbzikb) : nbzikb :=
  exist _ (zikb_lor (nb_car x2) (nb_car x1))
    (zikb_lor_maximally_reduced _ _
       (nb_maximally_reduced x2) (nb_maximally_reduced x1)).

Definition land_nbzikb (x2 x1 : nbzikb) : nbzikb :=
  exist _ (zikb_land (nb_car x2) (nb_car x1))
    (zikb_land_maximally_reduced _ _
       (nb_maximally_reduced x2) (nb_maximally_reduced x1)).

Definition lxor_nbzikb (x2 x1 : nbzikb) : nbzikb :=
  exist _ (zikb_lxor (nb_car x2) (nb_car x1))
    (zikb_lxor_maximally_reduced _ _
       (nb_maximally_reduced x2) (nb_maximally_reduced x1)).

(** Soundness, unconditionally. *)
Theorem lor_nbzikb_sound (x2 x1 : nbzikb) :
  Overapproximates (A:=nbzikb) (lor_nbzikb x2 x1)
    (collecting_binary_forward Z.lor (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  apply: Induced.Transport.over. rewrite !nb_gamma_car.
  exact: (zikb_bitop_dp_sound _ _ _ _ _ _ orb_agree orb_ff
            interval_lor_sound kb_lor_alpha_complete
            (nb_maximally_reduced x2) (nb_maximally_reduced x1)).
Qed.

Theorem land_nbzikb_sound (x2 x1 : nbzikb) :
  Overapproximates (A:=nbzikb) (land_nbzikb x2 x1)
    (collecting_binary_forward Z.land (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  apply: Induced.Transport.over. rewrite !nb_gamma_car.
  exact: (zikb_bitop_dp_sound _ _ _ _ _ _ andb_agree andb_ff
            interval_land_sound kb_land_alpha_complete
            (nb_maximally_reduced x2) (nb_maximally_reduced x1)).
Qed.

Theorem lxor_nbzikb_sound (x2 x1 : nbzikb) :
  Overapproximates (A:=nbzikb) (lxor_nbzikb x2 x1)
    (collecting_binary_forward Z.lxor (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  apply: Induced.Transport.over. rewrite !nb_gamma_car.
  exact: (zikb_bitop_dp_sound _ _ _ _ _ _ xorb_agree xorb_ff
            interval_lxor_sound kb_lxor_alpha_complete
            (nb_maximally_reduced x2) (nb_maximally_reduced x1)).
Qed.

(** Bestness, on four finite bounds — the operand shape is a hypothesis rather
    than a carrier restriction, since [nbzikb] admits [Top] bounds and the
    operation is total on all of it. [Subset] only removes competitors, so
    [Induced.Transport.best] carries the [rawzikb] statement onto [nbzikb] for
    free; it is that direction that is free, the converse being exactly what
    the excluded competitors would test. *)
Theorem lor_nbzikb_best (x2 x1 : nbzikb)
        (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  nb_car x2 = ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  nb_car x1 = ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=nbzikb) (lor_nbzikb x2 x1)
    (collecting_binary_forward Z.lor (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  move=> Hx2 Hx1. apply: Induced.Transport.best. rewrite !nb_gamma_car /= Hx2 Hx1.
  apply: zikb_lor_best; [move: (nb_maximally_reduced x2) | move: (nb_maximally_reduced x1)];
    by rewrite ?Hx2 ?Hx1.
Qed.

Theorem land_nbzikb_best (x2 x1 : nbzikb)
        (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  nb_car x2 = ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  nb_car x1 = ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=nbzikb) (land_nbzikb x2 x1)
    (collecting_binary_forward Z.land (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  move=> Hx2 Hx1. apply: Induced.Transport.best. rewrite !nb_gamma_car /= Hx2 Hx1.
  apply: zikb_land_best; [move: (nb_maximally_reduced x2) | move: (nb_maximally_reduced x1)];
    by rewrite ?Hx2 ?Hx1.
Qed.

Theorem lxor_nbzikb_best (x2 x1 : nbzikb)
        (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  nb_car x2 = ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  nb_car x1 = ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=nbzikb) (lxor_nbzikb x2 x1)
    (collecting_binary_forward Z.lxor (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  move=> Hx2 Hx1. apply: Induced.Transport.best. rewrite !nb_gamma_car /= Hx2 Hx1.
  apply: zikb_lxor_best; [move: (nb_maximally_reduced x2) | move: (nb_maximally_reduced x1)];
    by rewrite ?Hx2 ?Hx1.
Qed.

(** * The three operations are not α-complete.

    [_best], not [_alpha_complete]. [zikb_lor] is the witness, and the same
    shape refutes [zikb_land] and [zikb_lxor]. Since each is [BestAbstraction]
    of the product γ's ([zikb_lor_best] and friends), no function of the
    operands' abstract values can be α-complete either: the best one already is
    not, and by uniqueness any competitor is equivalent to it.

    The mask half is α-complete in isolation ([kb_lor_alpha_complete] takes
    arbitrary [S2], [S1]); the interval half is not
    ([interval_lor_no_alpha_complete_transfer]). Note that the pair's failure is
    not a corollary of the interval's: [IsAlpha] for the pair ranges only over
    sets the pair abstracts, a smaller class than the interval's.

    Concretely, take both operands to be [a = ([1,4], "bits 0-2 free")], so
    that [γ a = {1,2,3,4}] and the DP abstracts [γ a | γ a]. The three-element
    [T = {1,2,4}] has the same abstraction — hull [1,4], and bit [i] sees both
    polarities for [i < 3] — but [T | T] has hull [1,6], while [γ a | γ a] has
    hull [1,7] because [3, 4 ∈ γ a] and [3 | 4 = 7]. So
    [zikb_lor a a = ([1,7], mask)] cannot be α of [T | T]: optimality at the
    sound over-approximation [[1,6]] would force [zikb_lor a a ⊑ [1,6]], yet
    [7 ∈ γ (zikb_lor a a)].

    This is the [ZInterval/QuotTheory.quot_across_no_alpha_complete] pattern:
    two concrete sets with the same abstraction and different images, so no
    abstract transfer function can be best for both. *)

Section Bitop_no_alpha_complete.

(** [lw_mask] is "three free low bits": bits 0-2 unconstrained, every bit from
    3 up forced to 0, so [γ[knownbits] lw_mask = [0,8) ∩ ℤ]. It is the component
    that lets a small witness set share the pair's abstraction. *)
Local Definition lw_mask : must0_must1 := {| must0 := 7; must1 := 0 |}.

(** [lw_mask] abstracts any [T] inside the window that realises both
    polarities at each of its three free bits. *)
Local Lemma lw_mask_is_alpha (T : ℘ Z)
    (H8 : forall v, v ∈ T -> 0 <= v < 8)
    (Hpol : forall i, InBits.lt i (InBits.succ InBits.two) -> bit_takes_both T i) :
  IsAlpha (A:=knownbits) lw_mask T.
Proof.
  have [v0 [_ [Hv0 _]]] := Hpol InBits.zero ltac:(lia).
  apply: (kb_is_alpha_of_free_bits _ _ v0 Hv0) => [v /H8 Hv | j Hj].
  - apply: kb_gamma_of_land_lor; last exact: Z.lor_0_r.
    rewrite /lw_mask /= (_ : 7 = Z.ones 3) // Z.land_ones; first lia.
    exact: Z.mod_small.
  - apply: Hpol. exact: (kb_free_bit_lt lw_mask (InBits.succ InBits.two)).
Qed.

(** * [Z.lor].

    The witness set [lorT = {1,2,4}]: same mask as [γ ([1,4], lw_mask)],
    same hull [1,4], but its OR-image hull is [1,6] while the γ-pair's is
    [1,7]. *)

Local Definition lorT : ℘ Z := {[ z | z = 1 \/ z = 2 \/ z = 4 ]}.

Local Lemma lorT_alpha_mask : IsAlpha (A:=knownbits) lw_mask lorT.
Proof.
  apply: lw_mask_is_alpha.
  - move=> v Hv. rewrite /lorT in Hv. move: Hv; rewrite propset_elem_of_iff.
    move=> [->|[->|->]]; lia.
  - move=> i Hi. have Hi' : i = InBits.zero \/ i = InBits.one \/ i = InBits.two by lia.
    move: Hi' => [->|[->|->]]; [apply: (bit_takes_both_differ _ _ 1 2)
      | apply: (bit_takes_both_differ _ _ 1 2) | apply: (bit_takes_both_differ _ _ 1 4)];
      first [by vm_compute | rewrite /lorT; unfold_set; tauto].
Qed.

Local Lemma lorT_is_alpha : IsAlpha (A:=rawzikb)
    ((WithTop.NotTop 1, WithTop.NotTop 4), lw_mask) lorT.
Proof.
  apply/rawzikb_is_alpha_split. split; last exact: lorT_alpha_mask.
  apply: is_alpha_itv_attained; rewrite /lorT; unfold_set; lia.
Qed.

Local Lemma image_lorT_sub :
  collecting_binary_forward Z.lor lorT lorT ⊆
  γ[itv] (WithTop.NotTop 1, WithTop.NotTop 6).
Proof.
  move=> c [c2 [c1 [H2 [H1 <-]]]].
  have E2 : c2 = 1 \/ c2 = 2 \/ c2 = 4
    by rewrite /lorT in H2; move: H2; rewrite propset_elem_of_iff.
  have E1 : c1 = 1 \/ c1 = 2 \/ c1 = 4
    by rewrite /lorT in H1; move: H1; rewrite propset_elem_of_iff.
  unfold_set.
  case: E2 => [-> | [-> | ->]]; case: E1 => [-> | [-> | ->]];
    vm_compute; done.
Qed.

Example zikb_lor_no_alpha_complete :
  ~ (forall (a2 a1 : rawzikb) (S2 S1 : ℘ Z),
       IsAlpha (A:=rawzikb) a2 S2 -> IsAlpha (A:=rawzikb) a1 S1 ->
       IsAlpha (A:=rawzikb) (zikb_lor a2 a1)
         (collecting_binary_forward Z.lor S2 S1)).
Proof.
  move=> Hac.
  have H := Hac ((WithTop.NotTop 1, WithTop.NotTop 4), lw_mask) _
               lorT lorT lorT_is_alpha lorT_is_alpha.
  have E : zikb_lor ((WithTop.NotTop 1, WithTop.NotTop 4), lw_mask)
                    ((WithTop.NotTop 1, WithTop.NotTop 4), lw_mask)
         = ((WithTop.NotTop 1, WithTop.NotTop 7), lw_mask) by vm_compute.
  rewrite E in H.
  have [Hitv _] := proj1 (rawzikb_is_alpha_split _ _ _) H.
  have Hle := proj1 (Hitv ((WithTop.NotTop 1, WithTop.NotTop 6)))
                 image_lorT_sub.
  have Hsub : γ[itv] (WithTop.NotTop 1, WithTop.NotTop 7) ⊆
              γ[itv] (WithTop.NotTop 1, WithTop.NotTop 6).
  { apply: (ad_γ_order_preserving (A:=itv)). exact Hle. }
  have := Hsub 7 ltac:(unfold_set; simpl; lia).
  unfold_set. simpl. lia.
Qed.

(** * [Z.land].

    The witness set [landT = {3,5,6}] has hull [3,6] and the same mask; its
    AND-image hull is [1,6] — [0] is the missing value — while the DP answers
    [0,6]. *)

Local Definition landT : ℘ Z := {[ z | z = 3 \/ z = 5 \/ z = 6 ]}.

Local Lemma landT_alpha_mask : IsAlpha (A:=knownbits) lw_mask landT.
Proof.
  apply: lw_mask_is_alpha.
  - move=> v Hv. rewrite /landT in Hv. move: Hv; rewrite propset_elem_of_iff.
    move=> [->|[->|->]]; lia.
  - move=> i Hi. have Hi' : i = InBits.zero \/ i = InBits.one \/ i = InBits.two by lia.
    move: Hi' => [->|[->|->]]; [apply: (bit_takes_both_differ _ _ 3 6)
      | apply: (bit_takes_both_differ _ _ 3 5) | apply: (bit_takes_both_differ _ _ 3 5)];
      first [by vm_compute | rewrite /landT; unfold_set; tauto].
Qed.

Local Lemma landT_is_alpha : IsAlpha (A:=rawzikb)
    ((WithTop.NotTop 3, WithTop.NotTop 6), lw_mask) landT.
Proof.
  apply/rawzikb_is_alpha_split. split; last exact: landT_alpha_mask.
  apply: is_alpha_itv_attained; rewrite /landT; unfold_set; lia.
Qed.

Local Lemma image_landT_sub :
  collecting_binary_forward Z.land landT landT ⊆
  γ[itv] (WithTop.NotTop 1, WithTop.NotTop 6).
Proof.
  move=> c [c2 [c1 [H2 [H1 <-]]]].
  have E2 : c2 = 3 \/ c2 = 5 \/ c2 = 6
    by rewrite /landT in H2; move: H2; rewrite propset_elem_of_iff.
  have E1 : c1 = 3 \/ c1 = 5 \/ c1 = 6
    by rewrite /landT in H1; move: H1; rewrite propset_elem_of_iff.
  unfold_set.
  case: E2 => [-> | [-> | ->]]; case: E1 => [-> | [-> | ->]];
    vm_compute; done.
Qed.

Example zikb_land_no_alpha_complete :
  ~ (forall (a2 a1 : rawzikb) (S2 S1 : ℘ Z),
       IsAlpha (A:=rawzikb) a2 S2 -> IsAlpha (A:=rawzikb) a1 S1 ->
       IsAlpha (A:=rawzikb) (zikb_land a2 a1)
         (collecting_binary_forward Z.land S2 S1)).
Proof.
  move=> Hac.
  have H := Hac ((WithTop.NotTop 3, WithTop.NotTop 6), lw_mask) _
               landT landT landT_is_alpha landT_is_alpha.
  have E : zikb_land ((WithTop.NotTop 3, WithTop.NotTop 6), lw_mask)
                     ((WithTop.NotTop 3, WithTop.NotTop 6), lw_mask)
         = ((WithTop.NotTop 0, WithTop.NotTop 6), lw_mask) by vm_compute.
  rewrite E in H.
  have [Hitv _] := proj1 (rawzikb_is_alpha_split _ _ _) H.
  have Hle := proj1 (Hitv ((WithTop.NotTop 1, WithTop.NotTop 6)))
                 image_landT_sub.
  have Hsub : γ[itv] (WithTop.NotTop 0, WithTop.NotTop 6) ⊆
              γ[itv] (WithTop.NotTop 1, WithTop.NotTop 6).
  { apply: (ad_γ_order_preserving (A:=itv)). exact Hle. }
  have := Hsub 0 ltac:(unfold_set; simpl; lia).
  unfold_set. simpl. lia.
Qed.

(** * [Z.lxor].

    Reuses [lorT]: its XOR-image hull is [0,6] ({0,3,5,6}), while the DP
    answers [0,7]. *)

Local Lemma image_lxorT_sub :
  collecting_binary_forward Z.lxor lorT lorT ⊆
  γ[itv] (WithTop.NotTop 0, WithTop.NotTop 6).
Proof.
  move=> c [c2 [c1 [H2 [H1 <-]]]].
  have E2 : c2 = 1 \/ c2 = 2 \/ c2 = 4
    by rewrite /lorT in H2; move: H2; rewrite propset_elem_of_iff.
  have E1 : c1 = 1 \/ c1 = 2 \/ c1 = 4
    by rewrite /lorT in H1; move: H1; rewrite propset_elem_of_iff.
  unfold_set.
  case: E2 => [-> | [-> | ->]]; case: E1 => [-> | [-> | ->]];
    vm_compute; done.
Qed.

Example zikb_lxor_no_alpha_complete :
  ~ (forall (a2 a1 : rawzikb) (S2 S1 : ℘ Z),
       IsAlpha (A:=rawzikb) a2 S2 -> IsAlpha (A:=rawzikb) a1 S1 ->
       IsAlpha (A:=rawzikb) (zikb_lxor a2 a1)
         (collecting_binary_forward Z.lxor S2 S1)).
Proof.
  move=> Hac.
  have H := Hac ((WithTop.NotTop 1, WithTop.NotTop 4), lw_mask) _
               lorT lorT lorT_is_alpha lorT_is_alpha.
  have E : zikb_lxor ((WithTop.NotTop 1, WithTop.NotTop 4), lw_mask)
                     ((WithTop.NotTop 1, WithTop.NotTop 4), lw_mask)
         = ((WithTop.NotTop 0, WithTop.NotTop 7), lw_mask) by vm_compute.
  rewrite E in H.
  have [Hitv _] := proj1 (rawzikb_is_alpha_split _ _ _) H.
  have Hle := proj1 (Hitv ((WithTop.NotTop 0, WithTop.NotTop 6)))
                 image_lxorT_sub.
  have Hsub : γ[itv] (WithTop.NotTop 0, WithTop.NotTop 7) ⊆
              γ[itv] (WithTop.NotTop 0, WithTop.NotTop 6).
  { apply: (ad_γ_order_preserving (A:=itv)). exact Hle. }
  have := Hsub 7 ltac:(unfold_set; simpl; lia).
  unfold_set. simpl. lia.
Qed.

End Bitop_no_alpha_complete.
