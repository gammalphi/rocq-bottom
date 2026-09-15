(** * BitwiseForwardProductTheory.v - the forward digit DP as a transfer
    function on [nbzikb], and its unconditional bestness.

    [UnsignedBitwiseForwardTheory.v] proves the DP best of the collecting set over the
    *window's* two operand sets, and says in place that it can say no more:
    at the time there was no interval × known-bits carrier to phrase a domain
    statement in. [Abstraction/ZIntervalKnownBits/] is now that carrier, and
    this file is the upgrade — operands are pairs, the answer is a pair, and
    the result is [MaximallyReduced], i.e. an [nbzikb].

    **What this buys over [BitopDpTheory.zic_bitop_dp_best].** That theorem
    pays [operand_mask_exact] on both operands, and it holds only on the
    power-of-two fragment of a congruence, a mask being blind to an odd
    modulus ([ZCongruenceKnownBitsTheory.cong_kb_not_exact_odd]). Here the
    mask *is* the component, so exactness is not a hypothesis but the theorem
    [zikb_window_gamma], and maximal reduction is what pays for it.

    Not extracted: the transfer function is defined here rather than in an
    [Ops] file, as [interval_lor_dp] is in [BitwiseForwardTheory.v]. *)

(* STATUS: lor, land, lxor on [nbzikb]: total, sound everywhere
     ([{lor,land,lxor}_nbzikb_sound]) and best — unconditionally on the pair,
     no exactness hypothesis — on four finite bounds
     ([{lor,land,lxor}_nbzikb_best], and [zikb_{lor,land,lxor}_best] on
     [rawzikb]). A [Top] bound widens to [⊤]. Not α-complete: see the note at
     the three operations. *)

From Stdlib Require Import ZArith Lia Bool.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice AbstractionCombination BoundAbstraction
  Primitives ZTheory Split SplitTheory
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
  Transfer_function.ZIntervalKnownBits.BitwiseForwardTheory.

Open Scope Z_scope.

(** * The mask component, read as the DP's digit filter.

    [digit_ok]'s [may] is [must0]'s word and its [mst] is [must1]'s, with no
    complement taken: the [may] reading is the position-mask one ("may be 1"),
    the [must0] name is the value one, and on this field the two coincide.
    [UnsignedBitwiseForwardOps.FWin] records the convention; this is the equation that
    makes it a theorem rather than a convention. *)
Lemma digit_ok_gammaE (kb : must0_must1) (c : Z) (k : nat) :
  digit_ok (testbit_nat (must0 kb) k) (testbit_nat (must1 kb) k)
           (testbit_nat c k) = true
  <-> testbit c k ∈ γ[qv_abs] (kb_testbit kb k).
Proof.
  rewrite /digit_ok /kb_testbit /testbit_nat /testbit.
  by case: (Z.testbit (must0 kb) _); case: (Z.testbit (must1 kb) _);
     case: (Z.testbit c _); unfold_set.
Qed.

Lemma kb_val_of_gamma (W : nat) (kb : must0_must1) (c : Z) :
  c ∈ γ[kb_ad] kb -> kb_val W (must0 kb) (must1 kb) c.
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
    This is what [operand_mask_exact] stands in for on the congruence side,
    where it is a hypothesis and false off the power-of-two fragment.

    The members are the hypothesis rather than [MaximallyReduced] because the
    scan is run on the *pieces* of a sign split, which are not reduced pairs:
    reduction is what makes the original's two bounds members
    ([maximally_reduced_low_member] / [_high_member]), and the split carries
    that property to each piece ([zikb_split_bounds]). *)
Lemma zikb_window_gamma (W : nat) (lo hi : Z) (kb : must0_must1) :
  lo ∈ γ[kb_ad] kb -> hi ∈ γ[kb_ad] kb ->
  - pow2_nat (W - 1) <= lo -> hi < pow2_nat (W - 1) ->
  {[ c | lo <= c <= hi /\ kb_val W (must0 kb) (must1 kb) c ]}
  ⊆⊇ γ[rawzikb] ((WithTop.NotTop lo, WithTop.NotTop hi), kb).
Proof.
  move=> Hlm Hhm Hlf Hhf. apply propset_equiv_iff => c. split; last first.
  - move=> Hc. apply/propset_elem_of_iff. split.
    + split; [exact: (gamma_itv_low lo _ c (gamma_fst_itv _ c Hc))
             | exact: (gamma_itv_high _ hi c (gamma_fst_itv _ c Hc))].
    + exact: (kb_val_of_gamma W kb c (gamma_snd_kb _ c Hc)).
  - move/propset_elem_of_iff => [[Hcl Hch] Hkv].
    apply/rawzikb_gammaE. split; first by split; unfold_set; simpl; lia.
    apply/kb_gammaE => i. simpl. case: (Nat.ltb_spec i W) => Hi.
    + apply/digit_ok_gammaE. exact: Hkv.
    + have Hk0 : 0 <= Z.of_nat (W - 1) by lia.
      have Hn : Z.of_nat (W - 1) <= Z.of_nat i by lia.
      have Hcf : - 2 ^ Z.of_nat (W - 1) <= c < 2 ^ Z.of_nat (W - 1)
        by rewrite /pow2_nat in Hlf Hhf; lia.
      have Hlfit : - 2 ^ Z.of_nat (W - 1) <= lo < 2 ^ Z.of_nat (W - 1)
        by rewrite /pow2_nat in Hlf Hhf; lia.
      have Hhfit : - 2 ^ Z.of_nat (W - 1) <= hi < 2 ^ Z.of_nat (W - 1)
        by rewrite /pow2_nat in Hlf Hhf; lia.
      have Ec := sign_bits_high (Z.of_nat (W - 1)) c (Z.of_nat i) Hcf Hk0 Hn.
      have El := sign_bits_high (Z.of_nat (W - 1)) lo (Z.of_nat i) Hlfit Hk0 Hn.
      have Eh := sign_bits_high (Z.of_nat (W - 1)) hi (Z.of_nat i) Hhfit Hk0 Hn.
      case: (Z.ltb_spec c 0) => Hs.
      * have := proj1 (kb_gammaE kb lo) Hlm i.
        rewrite /testbit El Ec.
        have -> : (lo <? 0) = true by apply/Z.ltb_lt; lia.
        by have -> : (c <? 0) = true by apply/Z.ltb_lt; lia.
      * have := proj1 (kb_gammaE kb hi) Hhm i.
        rewrite /testbit Eh Ec.
        have -> : (hi <? 0) = false by apply/Z.ltb_ge; lia.
        by have -> : (c <? 0) = false by apply/Z.ltb_ge; lia.
Qed.

(** * The transfer function.

    No derivation step between the pair and the window: [digit_ok]'s [may] is
    [must0]'s word and its [mst] is [must1]'s ([digit_ok_gammaE]), so the two
    fields are copied. That is where the congruence route spends
    [DerivedMasksOps.operand_may] and the exactness hypothesis that goes with
    it.

    **Total, widening to [⊤] where the DP has nothing to say.** [Z.lor] and
    friends are total, so the abstract operation is; there is no [option]. A
    [Top] bound declines — truncating [Top] under a mask needs a cofinality
    argument that is not proved, the same guard [BitopDpOps.zic_bitop_dp]
    carries — and a decline widens to [⊤] rather than reporting failure.
    [⊤] and not something tighter because an [nbzikb] member must be the best
    abstraction of its own γ ([zikb_top_maximally_reduced] is what makes [⊤]
    legal), and there is no [reduce] here to make a merely sound pair legal.
    On four finite bounds the [None] branch is unreachable, which is why
    [zikb_bitop_dp_is_alpha] needs no side condition about it. *)
Definition fwin_of_zikb (l2 h2 : Z) (kb2 : must0_must1)
                        (l1 h1 : Z) (kb1 : must0_must1) : FWin :=
  {| fw_lo2 := l2; fw_hi2 := h2; fw_may2 := must0 kb2; fw_mst2 := must1 kb2;
     fw_lo1 := l1; fw_hi1 := h1; fw_may1 := must0 kb1; fw_mst1 := must1 kb1 |}.

(** [BitwiseOps.bitw_exp]'s choice, one bit for the sign and one for the
    quadrant encoding — [BitopDpOps.zic_dp_width]'s formula, restated rather
    than imported so that nothing here depends on the congruence product. *)
Definition zikb_dp_width (i2 i1 : interval) : nat := (bitw_exp i2 i1 + 2)%nat.

(** One cell of the quadrant grid: the DP over one piece of each operand.

    The early scan and not the plain one, unconditionally — there is no guard
    and no dispatch, because a piece is sign-uniform and its low bound is a
    member, which is exactly what the early start owes
    ([bitop_forward_fin_earlyE]). That is the whole point of splitting
    on the mask fields rather than at [-1] / [0]: the manufactured bounds need
    not be members, and a guard on the window used to keep them off this
    branch.

    [None] cannot happen on a piece of a reduced pair — the piece's low bound
    is in its γ — and the [⊤] fallback is there only for totality. *)
Definition zikb_cell (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
    (kb2 kb1 : must0_must1) (p2 p1 : Z * Z) : interval :=
  match bitop_forward_fin_early opZ op W
          (fwin_of_zikb (fst p2) (snd p2) kb2 (fst p1) (snd p1) kb1) with
  | Some (lo, hi) => (WithTop.NotTop lo, WithTop.NotTop hi)
  | None => ZInterval.itv_top
  end.

(* [Split.split_join], nested twice, is the join over the (at most four)
   sign-uniform quadrants of the operand pair. *)
Definition zikb_bitop_dp (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
    (kbop : must0_must1 -> must0_must1 -> must0_must1)
    (a2 a1 : ZIntervalKnownBits.t) : ZIntervalKnownBits.t :=
  let (i2, kb2) := a2 in
  let (i1, kb1) := a1 in
  match fst i2, snd i2, fst i1, snd i1 with
  | WithTop.NotTop l2, WithTop.NotTop h2, WithTop.NotTop l1, WithTop.NotTop h1 =>
      (let cell p2 := zikb_cell opZ op (zikb_dp_width i2 i1) kb2 kb1 p2 in
       let quadrants p2 :=
         split_join ZInterval.join (cell p2) (cell p2)
           ZInterval.bottom (zikb_split l1 h1 kb1) in
       split_join ZInterval.join quadrants quadrants
         ZInterval.bottom (zikb_split l2 h2 kb2),
       kbop kb2 kb1)
  | _, _, _, _ => zikb_top
  end.

Definition zikb_lor  := zikb_bitop_dp Z.lor  orb  kb_lor.
Definition zikb_land := zikb_bitop_dp Z.land andb kb_land.
Definition zikb_lxor := zikb_bitop_dp Z.lxor xorb kb_lxor.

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
  /\ IsAlpha (A:=kb_ad) (snd a) (γ[rawzikb] a).
Proof.
  case: a => i kb Hmr.
  have Ha : IsAlpha (A:=rawzikb) (i, kb) (γ[rawzikb] (i, kb))
    by apply/is_alpha_iff_best_abstraction.
  exact: (proj1 (rawzikb_is_alpha_split i kb _) Ha).
Qed.

(** A [∀] of decidable digit tests, so a [¬¬]-witness can be spent on it. *)
Global Instance kb_val_stable (W : nat) (may mst x : Z) :
  Stable (kb_val W may mst x).
Proof.
  rewrite /kb_val. apply: stable_forall => k. apply: stable_impl.
  exact: dec_stable (Bool.bool_dec _ true).
Qed.

(** * One cell.

    Everything the scan asks of a piece, in one predicate: it fits the window,
    it is non-empty, both its ends are members of the mask, and it does not
    cross zero. [zikb_split_bounds] produces all four. *)
Definition zikb_piece_ok (W : nat) (kb : must0_must1) (p : Z * Z) : Prop :=
  - pow2_nat (W - 1) <= fst p /\ fst p <= snd p /\ snd p < pow2_nat (W - 1)
  /\ fst p ∈ γ[kb_ad] kb /\ snd p ∈ γ[kb_ad] kb
  /\ (0 <= fst p \/ snd p < 0).

Lemma zikb_cell_is_alpha
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (kb2 kb1 : must0_must1) (p2 p1 : Z * Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  zikb_piece_ok W kb2 p2 -> zikb_piece_ok W kb1 p1 ->
  IsAlpha (A:=itv) (zikb_cell opZ op W kb2 kb1 p2 p1)
    (collecting_binary_forward opZ
       (zikb_piece_gamma kb2 p2) (zikb_piece_gamma kb1 p1)).
Proof.
  move=> Hag Hff HW Hok2 Hok1.
  move: (Hok2) => [A2 [B2 [C2 [D2 [E2 F2]]]]].
  move: (Hok1) => [A1 [B1 [C1 [D1 [E1 F1]]]]].
  rewrite /zikb_cell.
  have Hsf : fwin_sfits W (fwin_of_zikb (fst p2) (snd p2) kb2
                                        (fst p1) (snd p1) kb1)
    by rewrite /fwin_sfits /fwin_of_zikb /=; repeat split; lia.
  have Hq : fwin_quadrant (fwin_of_zikb (fst p2) (snd p2) kb2
                                        (fst p1) (snd p1) kb1)
    by rewrite /fwin_quadrant /fwin_of_zikb /=; split.
  rewrite (bitop_forward_fin_earlyE opZ op W _ Hag Hff HW Hsf Hq
             (kb_val_of_gamma W kb2 _ D2) (kb_val_of_gamma W kb1 _ D1)).
  have Ew2 : fwin_operand2 W (fwin_of_zikb (fst p2) (snd p2) kb2
                                           (fst p1) (snd p1) kb1)
             ⊆⊇ zikb_piece_gamma kb2 p2
    by apply: (zikb_window_gamma W (fst p2) (snd p2) kb2 D2 E2); lia.
  have Ew1 : fwin_operand1 W (fwin_of_zikb (fst p2) (snd p2) kb2
                                           (fst p1) (snd p1) kb1)
             ⊆⊇ zikb_piece_gamma kb1 p1
    by apply: (zikb_window_gamma W (fst p1) (snd p1) kb1 D1 E1); lia.
  have Hoc := bitop_forward_fin_ocovers opZ op W _ Hag Hff HW Hsf.
  have Hoc' := ocovers_equiv _ _ _
    (collecting_binary_forward_proper opZ _ _ Ew2 _ _ Ew1) Hoc.
  move: Hoc'.
  case Ed: (bitop_forward_fin op W (fwin_of_zikb (fst p2) (snd p2) kb2
                                                 (fst p1) (snd p1) kb1))
    => [[lo hi] |] /= Hcov; first exact: covers_alpha Hcov.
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
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) (p2 : Z * Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  zikb_piece_ok W kb2 p2 ->
  split_all (zikb_piece_ok W kb1) (zikb_piece_ok W kb1) (zikb_split l1 h1 kb1) ->
  IsAlpha (A:=itv)
    (split_join ZInterval.join
       (zikb_cell opZ op W kb2 kb1 p2) (zikb_cell opZ op W kb2 kb1 p2)
       ZInterval.bottom (zikb_split l1 h1 kb1))
    (collecting_binary_forward opZ (zikb_piece_gamma kb2 p2)
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  move=> Hag Hff HW Hmr1 Hp2 Hok1.
  apply: (split_join_is_alpha _ _ _ _
    (fun p1 => collecting_binary_forward opZ (zikb_piece_gamma kb2 p2)
                 (zikb_piece_gamma kb1 p1))
    (fun p1 => collecting_binary_forward opZ (zikb_piece_gamma kb2 p2)
                 (zikb_piece_gamma kb1 p1))).
  - exact: itv_join_eq_al_join.
  - exact: (split_collecting_r opZ (zikb_piece_gamma kb1) _ _ _ _
              (zikb_split_exact _ _ _ Hmr1)).
  - apply: (split_all_mono _ _ _ _ _ _ _ Hok1); move=> p1 Hp1;
      exact: (zikb_cell_is_alpha opZ op W kb2 kb1 p2 p1 Hag Hff HW Hp2 Hp1).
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
  (kbop : must0_must1 -> must0_must1 -> must0_must1)
  (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  bitop_agree opZ op -> op false false = false ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=kb_ad) k2 S2 -> IsAlpha (A:=kb_ad) k1 S1 ->
     IsAlpha (A:=kb_ad) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  IsAlpha (A:=rawzikb)
    (zikb_bitop_dp opZ op kbop ((WithTop.NotTop l2, WithTop.NotTop h2), kb2)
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
  cbn [trunc_lo trunc_hi fst snd] => Ha2l Hab2 Hb2 Hc1l Hcd1 Hd1.
  set W := zikb_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                         (WithTop.NotTop l1, WithTop.NotTop h1).
  have Hw : (W - 1 = bitw_exp (WithTop.NotTop l2, WithTop.NotTop h2)
                              (WithTop.NotTop l1, WithTop.NotTop h1) + 1)%nat
    by rewrite /W /zikb_dp_width; lia.
  have HW : (0 < W)%nat by rewrite /W /zikb_dp_width; lia.
  (* Every piece of either split satisfies [zikb_piece_ok]: the bounds come
     from [zikb_split_bounds], the window fit from the original bounds' by
     transitivity. *)
  have Hok2 : split_all (zikb_piece_ok W kb2) (zikb_piece_ok W kb2)
                        (zikb_split l2 h2 kb2).
  { apply: (split_all_mono _ _ _ _ _ _ _ (zikb_split_bounds l2 h2 kb2 Hmr2));
      move=> p [G1 [G2 [G3 [G4 [G5 G6]]]]];
      rewrite /zikb_piece_ok Hw; repeat split => //; lia. }
  have Hok1 : split_all (zikb_piece_ok W kb1) (zikb_piece_ok W kb1)
                        (zikb_split l1 h1 kb1).
  { apply: (split_all_mono _ _ _ _ _ _ _ (zikb_split_bounds l1 h1 kb1 Hmr1));
      move=> p [G1 [G2 [G3 [G4 [G5 G6]]]]];
      rewrite /zikb_piece_ok Hw; repeat split => //; lia. }
  apply/rawzikb_is_alpha_split. split; last first.
  - apply: (Hkba kb2 kb1).
    + exact: (nb_kb_non_bottom _ Hmr2).
    + exact: (nb_kb_non_bottom _ Hmr1).
    + exact: (proj2 (mr_is_alpha_split _ Hmr2)).
    + exact: (proj2 (mr_is_alpha_split _ Hmr1)).
  - apply: split_join_is_alpha.
    + exact: itv_join_eq_al_join.
    + exact: (split_collecting_l opZ (zikb_piece_gamma kb2) _ _ _ _
                (zikb_split_exact _ _ _ Hmr2)).
    + apply: (split_all_mono _ _ _ _ _ _ _ Hok2); move=> p2 Hp2;
        exact: (zikb_quadrants_is_alpha opZ op W kb2 l1 h1 kb1 p2
                  Hag Hff HW Hmr1 Hp2 Hok1).
    + exact: (zikb_split_not_none l2 h2 kb2 Hmr2).
Qed.

Corollary zikb_bitop_dp_best
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (kbop : must0_must1 -> must0_must1 -> must0_must1)
  (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  bitop_agree opZ op -> op false false = false ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=kb_ad) k2 S2 -> IsAlpha (A:=kb_ad) k1 S1 ->
     IsAlpha (A:=kb_ad) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  MaximallyReduced (A:=rawzikb) ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=rawzikb)
    (zikb_bitop_dp opZ op kbop ((WithTop.NotTop l2, WithTop.NotTop h2), kb2)
                               ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))
    (collecting_binary_forward opZ
       (γ[rawzikb] ((WithTop.NotTop l2, WithTop.NotTop h2), kb2))
       (γ[rawzikb] ((WithTop.NotTop l1, WithTop.NotTop h1), kb1))).
Proof.
  move=> Hag Hff Hkba Hmr2 Hmr1. apply: is_alpha_is_best_abstraction.
  exact: (zikb_bitop_dp_is_alpha opZ op kbop _ _ _ _ _ _ Hag Hff Hkba Hmr2 Hmr1).
Qed.

(** Membership in [nbzikb], everywhere. On four finite bounds it falls out of
    the optimality proof ([is_alpha_maximally_reduced] reads it off the
    α-witness — a transfer function owes membership, not reduction); on the
    declining branches the answer is [⊤], which is maximally reduced outright.
    No reduction step is performed, and none is defined. *)
Corollary zikb_bitop_dp_maximally_reduced
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (kbop : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzikb) :
  bitop_agree opZ op -> op false false = false ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=kb_ad) k2 S2 -> IsAlpha (A:=kb_ad) k1 S1 ->
     IsAlpha (A:=kb_ad) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_bitop_dp opZ op kbop a2 a1).
Proof.
  move=> Hag Hff Hkba.
  case: a2 => [[b2l b2h] kb2]; case: a1 => [[b1l b1h] kb1].
  case: b2l => [|l2]; case: b2h => [|h2]; case: b1l => [|l1]; case: b1h => [|h1];
    move=> Hmr2 Hmr1; try exact: zikb_top_maximally_reduced.
  apply: (is_alpha_maximally_reduced _ _
    (zikb_bitop_dp_is_alpha opZ op kbop _ _ _ _ _ _ Hag Hff Hkba Hmr2 Hmr1)).
Qed.

(** Soundness, everywhere. The declining branches concretize to all of [Z]. *)
Corollary zikb_bitop_dp_sound
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (kbop : must0_must1 -> must0_must1 -> must0_must1) (a2 a1 : rawzikb) :
  bitop_agree opZ op -> op false false = false ->
  (forall (k2 k1 : must0_must1) (S2 S1 : ℘ Z),
     kb_non_bottom k2 -> kb_non_bottom k1 ->
     IsAlpha (A:=kb_ad) k2 S2 -> IsAlpha (A:=kb_ad) k1 S1 ->
     IsAlpha (A:=kb_ad) (kbop k2 k1) (collecting_binary_forward opZ S2 S1)) ->
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  Overapproximates (A:=rawzikb) (zikb_bitop_dp opZ op kbop a2 a1)
    (collecting_binary_forward opZ (γ[rawzikb] a2) (γ[rawzikb] a1)).
Proof.
  move=> Hag Hff Hkba.
  case: a2 => [[b2l b2h] kb2]; case: a1 => [[b1l b1h] kb1].
  case: b2l => [|l2]; case: b2h => [|h2]; case: b1l => [|l1]; case: b1h => [|h1];
    move=> Hmr2 Hmr1;
    try by move=> c _; apply: (proj2 zikb_top_gamma); apply/propset_elem_of_iff.
  have HB := zikb_bitop_dp_best opZ op kbop _ _ _ _ _ _ Hag Hff Hkba Hmr2 Hmr1.
  exact: (best_abstraction_overapproximates (A:=rawzikb)).
Qed.

(** * The three operations.

    **[_best], not [_alpha_complete].** The mask half is α-complete — the
    hypothesis [zikb_bitop_dp_is_alpha] takes is stated for arbitrary [S2],
    [S1], and [kb_lor_alpha_complete] discharges it in that generality. The
    interval half is not known to be: the DP's two extremes are attained by
    elements of the operands' γ, and an arbitrary [S ⊆ γ] need not contain
    them. Whether it actually fails is open;
    [ZInterval/QuotTheory.quot_across_no_alpha_complete] is the precedent for
    how such a gap gets settled. So the pair publishes [_best]. *)

Corollary zikb_lor_maximally_reduced (a2 a1 : rawzikb) :
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_lor a2 a1).
Proof.
  exact: (zikb_bitop_dp_maximally_reduced _ _ _ _ _
            orb_agree orb_ff kb_lor_alpha_complete).
Qed.

Corollary zikb_land_maximally_reduced (a2 a1 : rawzikb) :
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_land a2 a1).
Proof.
  exact: (zikb_bitop_dp_maximally_reduced _ _ _ _ _
            andb_agree andb_ff kb_land_alpha_complete).
Qed.

Corollary zikb_lxor_maximally_reduced (a2 a1 : rawzikb) :
  MaximallyReduced (A:=rawzikb) a2 -> MaximallyReduced (A:=rawzikb) a1 ->
  MaximallyReduced (A:=rawzikb) (zikb_lxor a2 a1).
Proof.
  exact: (zikb_bitop_dp_maximally_reduced _ _ _ _ _
            xorb_agree xorb_ff kb_lxor_alpha_complete).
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
  exact: (zikb_bitop_dp_best _ _ _ _ _ _ _ _ _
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
  exact: (zikb_bitop_dp_best _ _ _ _ _ _ _ _ _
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
  exact: (zikb_bitop_dp_best _ _ _ _ _ _ _ _ _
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
  apply: Subset.Transport.over. rewrite !nb_gamma_car.
  exact: (zikb_bitop_dp_sound _ _ _ _ _ orb_agree orb_ff kb_lor_alpha_complete
            (nb_maximally_reduced x2) (nb_maximally_reduced x1)).
Qed.

Theorem land_nbzikb_sound (x2 x1 : nbzikb) :
  Overapproximates (A:=nbzikb) (land_nbzikb x2 x1)
    (collecting_binary_forward Z.land (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  apply: Subset.Transport.over. rewrite !nb_gamma_car.
  exact: (zikb_bitop_dp_sound _ _ _ _ _ andb_agree andb_ff kb_land_alpha_complete
            (nb_maximally_reduced x2) (nb_maximally_reduced x1)).
Qed.

Theorem lxor_nbzikb_sound (x2 x1 : nbzikb) :
  Overapproximates (A:=nbzikb) (lxor_nbzikb x2 x1)
    (collecting_binary_forward Z.lxor (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  apply: Subset.Transport.over. rewrite !nb_gamma_car.
  exact: (zikb_bitop_dp_sound _ _ _ _ _ xorb_agree xorb_ff kb_lxor_alpha_complete
            (nb_maximally_reduced x2) (nb_maximally_reduced x1)).
Qed.

(** Bestness, on four finite bounds — the operand shape is a hypothesis rather
    than a carrier restriction, since [nbzikb] admits [Top] bounds and the
    operation is total on all of it. [Subset] only removes competitors, so
    [Subset.Transport.best] carries the [rawzikb] statement onto [nbzikb] for
    free; it is that direction that is free, the converse being exactly what
    the excluded competitors would test. *)
Theorem lor_nbzikb_best (x2 x1 : nbzikb)
        (l2 h2 : Z) (kb2 : must0_must1) (l1 h1 : Z) (kb1 : must0_must1) :
  nb_car x2 = ((WithTop.NotTop l2, WithTop.NotTop h2), kb2) ->
  nb_car x1 = ((WithTop.NotTop l1, WithTop.NotTop h1), kb1) ->
  BestAbstraction (A:=nbzikb) (lor_nbzikb x2 x1)
    (collecting_binary_forward Z.lor (γ[nbzikb] x2) (γ[nbzikb] x1)).
Proof.
  move=> Hx2 Hx1. apply: Subset.Transport.best. rewrite !nb_gamma_car /= Hx2 Hx1.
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
  move=> Hx2 Hx1. apply: Subset.Transport.best. rewrite !nb_gamma_car /= Hx2 Hx1.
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
  move=> Hx2 Hx1. apply: Subset.Transport.best. rewrite !nb_gamma_car /= Hx2 Hx1.
  apply: zikb_lxor_best; [move: (nb_maximally_reduced x2) | move: (nb_maximally_reduced x1)];
    by rewrite ?Hx2 ?Hx1.
Qed.
