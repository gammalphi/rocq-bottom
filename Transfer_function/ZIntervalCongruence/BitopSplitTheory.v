(** * BitopSplitTheory.v - forward [lor] / [land] / [lxor]'s interval on
    interval x congruence: sound, and best on the power-of-two fragment.

    The split ([ZIntervalCongruence.zic_split]) turns the operation on two
    operands into a join over pairs of sign-uniform pieces, and
    [SplitTheory]'s [split_join_over] / [split_join_is_alpha] carry each
    pair's statement to the join. A pair is [raw]'s where the valuations
    agree ([raw_best_unneeded]), the boxes' where they differ
    ([BitopBoxTheory.zic_cut_cell_is_alpha]).

    The boxes are best for the pieces relaxed to their known low bits, so
    bestness holds where the relaxation moves nothing: moduli [0] and powers
    of two. Soundness goes through that bestness too, hence its
    [raw_best_unneeded] hypothesis. *)

From Stdlib Require Import ZArith Lia Bool.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice AbstractionCombination BoundAbstraction
  Split SplitTheory
  Primitives ZTheory
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZInterval.BitwiseTheory
  Transfer_function.ZInterval.BitAutomatonOps
  Transfer_function.ZInterval.BitAutomatonTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.BitopSplitOps
  Transfer_function.ZIntervalCongruence.BitopBoxTheory
  Transfer_function.ZIntervalCongruence.BitopCongTheory.
Require Import NatBits.
Require KnownBits KnownBitsTheory Transfer_function.KnownBits.BitwiseTheory.
(* Not imported: its names would shadow [ZInterval.BitwiseTheory]'s. *)
Require Transfer_function.ZIntervalCongruence.BitwiseTheory.
Module ZicBitwise := Transfer_function.ZIntervalCongruence.BitwiseTheory.

Open Scope Z_scope.

(** * One cell.

    Everything a cell asks of a piece: it is inhabited and its bounds are on
    the class. [ZIntervalCongruenceTheory.zic_split_bounds] produces both. *)
Definition zic_piece_ok (r m : Z) (p : Z * Z) : Prop :=
  fst p <= snd p /\ (m | fst p - r) /\ (m | snd p - r).

(** The piece's own class has the same members on the piece. *)
Lemma zic_piece_cong_gamma (r m : Z) (Hm : 0 <= m) (p : Z * Z) :
  (m | fst p - r) ->
  zic_piece_gamma (zic_piece_cong (mk_cong r m Hm) p) p
  ⊆⊇ zic_piece_gamma (mk_cong r m Hm) p.
Proof.
  move=> Hd. rewrite /zic_piece_cong. case: Z.eqb_spec => E; last reflexivity.
  apply/propset_equiv_iff => z.
  rewrite /zic_piece_gamma /ZCongruence.singleton !rawzic_gamma_finE.
  split=> -[Hb _]; split=> //; have -> : z = fst p by lia.
  - exact: Hd.
  - rewrite Z.sub_diag. exact: Z.divide_0_r.
Qed.

Lemma zic_piece_cong_shape (r m : Z) (Hm : 0 <= m) (p : Z * Z) :
  (m | fst p - r) -> (m | snd p - r) ->
  exists r' m' (Hm' : 0 <= m'),
    zic_piece_cong (mk_cong r m Hm) p = mk_cong r' m' Hm'
    /\ (m' | fst p - r') /\ (m' | snd p - r')
    /\ (pow2_fragment (mk_cong r m Hm) -> pow2_fragment (mk_cong r' m' Hm')).
Proof.
  move=> Hl Hh. rewrite /zic_piece_cong. case: Z.eqb_spec => E.
  - exists (fst p), 0, (Z.le_refl 0). rewrite -E Z.sub_diag.
    split=> //. split; first exact: Z.divide_0_r.
    split; first exact: Z.divide_0_r. by move=> _; left.
  - by exists r, m, Hm.
Qed.

(** A piece lies in its relaxation to its known low bits. *)
#[local] Lemma zic_relaxed_sub (l h r m : Z) (Hm : 0 <= m) :
  (m | l - r) ->
  zic_piece_gamma (mk_cong r m Hm) (l, h) ⊆ zic_relaxed (zic_val (mk_cong r m Hm)) (l, h).
Proof.
  move=> Hl z. rewrite /zic_piece_gamma rawzic_gamma_finE => -[Hb Hz].
  rewrite /zic_relaxed. unfold_set. cbn [fst snd]. split=> //.
  apply: (Z.divide_trans _ m); first exact: zic_val_dvd.
  have -> : z - l = (z - r) - (l - r) by lia. exact: Z.divide_sub_r.
Qed.

(** On a power-of-two modulus the relaxation moves nothing. *)
#[local] Lemma zic_relaxed_pow2 (l h r m : Z) (Hm : 0 <= m) (n : InBits.t) :
  m = ZInBits.pow2 n -> (m | l - r) ->
  zic_relaxed (zic_val (mk_cong r m Hm)) (l, h) ⊆⊇ zic_piece_gamma (mk_cong r m Hm) (l, h).
Proof.
  move=> En Hl.
  have Ev : ZInBits.pow2 (zic_val (mk_cong r m Hm)) = m.
  { rewrite /zic_val. cbn [proj1_sig snd mk_cong].
    case: Sumbool.sumbool_of_bool => H.
    - exfalso. move/Z.eqb_eq: H. have := ZInBits.pow2_pos n. lia.
    - by rewrite pow2_as_nat trailing_zeros_nonzero_E En !pow2_as_nat low_mask_pow2_id. }
  apply/propset_equiv_iff => z.
  rewrite /zic_piece_gamma rawzic_gamma_finE /zic_relaxed. unfold_set. cbn [fst snd].
  rewrite -pow2_as_nat Ev. split=> -[Hb Hz]; split=> //.
  - have -> : z - r = (z - l) + (l - r) by lia. exact: Z.divide_add_r.
  - have -> : z - l = (z - r) - (l - r) by lia. exact: Z.divide_sub_r.
Qed.

Lemma zic_cell_over
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1) (p2 p1 : Z * Z) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  zic_piece_ok r2 m2 p2 -> zic_piece_ok r1 m1 p1 ->
  Overapproximates (A:=itv) (zic_cell raw (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2 p1)
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (zic_piece_gamma (mk_cong r1 m1 Hm1) p1)).
Proof.
  case: p2 => [l2 h2]; case: p1 => [l1 h1].
  move=> Hraw Hun Hag Hff [B2 [D2 E2]] [B1 [D1 E1]].
  have Heq := collecting_binary_forward_proper opZ _ _
                (zic_piece_cong_gamma r2 m2 Hm2 (l2, h2) D2) _ _
                (zic_piece_cong_gamma r1 m1 Hm1 (l1, h1) D1).
  move/propset_equiv_iff: Heq => Heq z Hz. move: {Hz} z (proj2 (Heq z) Hz).
  have [r2' [m2' [Hm2' [Ec2 [L2 [H2 _]]]]]] :=
    zic_piece_cong_shape r2 m2 Hm2 (l2, h2) D2 E2.
  have [r1' [m1' [Hm1' [Ec1 [L1 [H1 _]]]]]] :=
    zic_piece_cong_shape r1 m1 Hm1 (l1, h1) D1 E1.
  rewrite /zic_cell; cbv zeta. rewrite Ec2 Ec1. case: ifP => _.
  - move=> z Hz.
    have HA := zic_cut_cell_is_alpha raw opZ op l2 h2 r2' m2' Hm2' l1 h1 r1' m1' Hm1'
                 Hag Hff Hun B2 L2 H2 B1 L1 H1.
    apply: (is_alpha_overapproximates _ _ HA).
    move: Hz. unfold_set => -[e2 [e1 [He2 [He1 Hz]]]]. exists e2, e1.
    split; first exact: (zic_relaxed_sub l2 h2 r2' m2' Hm2' L2).
    split; first exact: (zic_relaxed_sub l1 h1 r1' m1' Hm1' L1).
    exact: Hz.
  - move=> z Hz.
    have := Hraw ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2' m2' Hm2')
                 ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1' m1' Hm1') z Hz.
    by case: (raw _ _) => i c [Hi _].
Qed.

Lemma zic_cell_is_alpha
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1) (p2 p1 : Z * Z) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  zic_piece_ok r2 m2 p2 -> zic_piece_ok r1 m1 p1 ->
  IsAlpha (A:=itv) (zic_cell raw (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2 p1)
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (zic_piece_gamma (mk_cong r1 m1 Hm1) p1)).
Proof.
  case: p2 => [l2 h2]; case: p1 => [l1 h1].
  move=> Hun Hag Hff Hf2 Hf1 [B2 [D2 E2]] [B1 [D1 E1]].
  rewrite -(zic_piece_cong_gamma r2 m2 Hm2 (l2, h2) D2)
          -(zic_piece_cong_gamma r1 m1 Hm1 (l1, h1) D1).
  have [r2' [m2' [Hm2' [Ec2 [L2 [H2 F2]]]]]] :=
    zic_piece_cong_shape r2 m2 Hm2 (l2, h2) D2 E2.
  have [r1' [m1' [Hm1' [Ec1 [L1 [H1 F1]]]]]] :=
    zic_piece_cong_shape r1 m1 Hm1 (l1, h1) D1 E1.
  move: {F2 F1} (F2 Hf2) (F1 Hf1) => F2 F1.
  rewrite /zic_cell; cbv zeta. rewrite Ec2 Ec1. case: ifP => Hv; last first.
  { apply/is_alpha_iff_best_abstraction.
    exact: (Hun l2 h2 r2' m2' Hm2' l1 h1 r1' m1' Hm1'
              B2 L2 H2 B1 L1 H1 F2 F1 Hv). }
  have Hn : forall r m (Hm : 0 <= m), pow2_fragment (mk_cong r m Hm) -> m <> 0 ->
              exists n, m = ZInBits.pow2 n
    by move=> r m Hm [-> | [n ->]] // _; exists (InBits.of_nat n); rewrite pow2_of_nat.
  have [n2 En2] : exists n, m2' = ZInBits.pow2 n.
  { apply: (Hn _ _ _ F2) => E. move: Hv. rewrite zic_valuations_differ_zero //. by left. }
  have [n1 En1] : exists n, m1' = ZInBits.pow2 n.
  { apply: (Hn _ _ _ F1) => E. move: Hv. rewrite zic_valuations_differ_zero //. by right. }
  rewrite -(zic_relaxed_pow2 l2 h2 r2' m2' Hm2' n2 En2 L2)
          -(zic_relaxed_pow2 l1 h1 r1' m1' Hm1' n1 En1 L1).
  exact: (zic_cut_cell_is_alpha raw opZ op l2 h2 r2' m2' Hm2' l1 h1 r1' m1' Hm1'
            Hag Hff Hun B2 L2 H2 B1 L1 H1).
Qed.

(** * The pieces of a split are cells. *)
Lemma zic_split_pieces_ok (l h r m : Z) (Hm : 0 <= m) :
  bound_reduced r m (WithTop.NotTop l) -> bound_reduced r m (WithTop.NotTop h) ->
  l <= h ->
  split_all (zic_piece_ok r m) (zic_piece_ok r m) (zic_split l h r m Hm).
Proof.
  move=> Hl0 Hh0 Hlh.
  apply: (split_all_mono _ _ _ _ _ _ _
            (zic_split_bounds l h r m Hm Hl0 Hh0 Hlh));
    move=> p [G1 [G2 [G3 [G4 [G5 G6]]]]]; rewrite /zic_piece_ok;
    repeat split => //; lia.
Qed.

(** * The inner join.

    One piece of the left operand against the whole right one: the right
    operand's own split, joined. Stated apart because both transfer statements
    nest it under the left split, once each. *)
Lemma zic_quadrants_over
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) (r2 m2 : Z) (Hm2 : 0 <= m2) (p2 : Z * Z) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  l1 <= h1 ->
  zic_piece_ok r2 m2 p2 ->
  Overapproximates (A:=itv)
    (split_join ZInterval.join
       (zic_cell raw (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       (zic_cell raw (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       ZInterval.bottom (zic_split l1 h1 r1 m1 Hm1))
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hraw Hun Hag Hff Hr1l Hr1h Hlh1 Hp2.
  apply: (split_join_over _ _ _
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))).
  - exact: (split_collecting_r opZ _ _ _ _ _
              (zic_split_exact l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1)).
  - apply: (split_all_mono _ _ _ _ _ _ _
              (zic_split_pieces_ok l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1));
      move=> p1 Hp1;
      exact: (zic_cell_over raw opZ op r2 m2 Hm2 r1 m1 Hm1 p2 p1
                Hraw Hun Hag Hff Hp2 Hp1).
Qed.

Lemma zic_quadrants_is_alpha
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) (r2 m2 : Z) (Hm2 : 0 <= m2) (p2 : Z * Z) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  l1 <= h1 ->
  zic_piece_ok r2 m2 p2 ->
  IsAlpha (A:=itv)
    (split_join ZInterval.join
       (zic_cell raw (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       (zic_cell raw (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       ZInterval.bottom (zic_split l1 h1 r1 m1 Hm1))
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hun Hag Hff Hf2 Hf1 Hr1l Hr1h Hlh1 Hp2.
  apply: (split_join_is_alpha _ _ _
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))).
  - exact: (split_collecting_r opZ _ _ _ _ _
              (zic_split_exact l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1)).
  - apply: (split_all_mono _ _ _ _ _ _ _
              (zic_split_pieces_ok l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1));
      move=> p1 Hp1;
      exact: (zic_cell_is_alpha raw opZ op r2 m2 Hm2 r1 m1 Hm1 p2 p1
                Hun Hag Hff Hf2 Hf1 Hp2 Hp1).
  - exact: (zic_split_not_none l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1).
Qed.

(** * Where the boxes are not needed.

    There [raw]'s interval is already best: [lor_raw_itv_best_gen] makes it
    best for the operands relaxed to [2^(lor_shift m2 m1)], and on the
    fragment that relaxation moves neither operand. *)

(** A modulus [0] (on a reduced operand, a singleton) or equal to the power
    of two relaxes to it without moving γ. *)
#[local] Lemma relax_gamma (l h r m : Z) (Hm : 0 <= m) (k : InBits.t) :
  l <= h -> (m | l - r) -> (m | h - r) -> m = 0 \/ m = ZInBits.pow2 k ->
  γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), mk_cong r (ZInBits.pow2 k) (ZInBits.pow2_nonneg k))
  ⊆⊇ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), mk_cong r m Hm).
Proof.
  move=> Hlh Hl Hh Hm'. apply/propset_equiv_iff => z. rewrite !rawzic_gamma_finE.
  case: Hm' => E.
  - subst m. have El : l - r = 0 by apply: Z.divide_0_l.
    have Eh : h - r = 0 by apply: Z.divide_0_l.
    split => -[Hb _]; split => //; have -> : z - r = 0 by lia.
    all: exact: Z.divide_0_r.
  - by rewrite -E.
Qed.

(** On the fragment, unneeded boxes mean each modulus is [0] or the shift's
    power of two. *)
Lemma zic_boxes_unneeded_shift (r2 m2 r1 m1 : Z) (Hm2 : 0 <= m2) (Hm1 : 0 <= m1) :
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  zic_valuations_differ (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) = false ->
  (m2 = 0 \/ m2 = ZInBits.pow2 (lor_shift m2 m1))
  /\ (m1 = 0 \/ m1 = ZInBits.pow2 (lor_shift m2 m1)).
Proof.
  rewrite /zic_valuations_differ /pow2_fragment. cbn [proj1_sig snd mk_cong].
  have Hc m : (m = 0 \/ exists n : nat, m = pow2_nat n) -> m = 0 \/ exists n, m = ZInBits.pow2 n
    by case=> [-> | [n ->]]; [left | right; exists (InBits.of_nat n); rewrite pow2_of_nat].
  move=> /Hc Hf2 /Hc Hf1 Hg.
  have Hshift : forall n, Z.gcd m2 m1 = ZInBits.pow2 n -> ZInBits.pow2 (lor_shift m2 m1) = ZInBits.pow2 n.
  { move=> n Hgn.
    have Hpos : 0 < Z.gcd m2 m1 by rewrite Hgn; exact: ZInBits.pow2_pos.
    rewrite (ZicBitwise.lor_shift_E _ _ Hpos) Hgn !pow2_as_nat. exact: low_mask_pow2_id. }
  case: Hf2 => [E2 | [n2 E2]]; case: Hf1 => [E1 | [n1 E1]].
  - by split; left.
  - have Hgn : Z.gcd m2 m1 = ZInBits.pow2 n1.
    { rewrite E2 E1 Z.gcd_0_l. apply: Z.abs_eq. exact: ZInBits.pow2_nonneg. }
    split; first by left.
    right. rewrite (Hshift n1 Hgn). exact: E1.
  - have Hgn : Z.gcd m2 m1 = ZInBits.pow2 n2.
    { rewrite E2 E1 Z.gcd_0_r. apply: Z.abs_eq. exact: ZInBits.pow2_nonneg. }
    split; last by left.
    right. rewrite (Hshift n2 Hgn). exact: E2.
  - have Hn2 : (m2 =? 0) = false
      by apply/Z.eqb_neq; rewrite E2; have := ZInBits.pow2_pos n2; lia.
    have Hn1 : (m1 =? 0) = false
      by apply/Z.eqb_neq; rewrite E1; have := ZInBits.pow2_pos n1; lia.
    rewrite Hn2 Hn1 /= in Hg.
    have Em : m2 = m1.
    { move: Hg. rewrite E2 E1 !pow2_as_nat !low_mask_pow2_id.
      by case: Z.eqb_spec. }
    have Hgn : Z.gcd m2 m1 = ZInBits.pow2 n2.
    { rewrite -Em Z.gcd_diag E2. apply: Z.abs_eq. exact: ZInBits.pow2_nonneg. }
    split; right; rewrite (Hshift n2 Hgn); [exact: E2 | rewrite -Em; exact: E2].
Qed.

(** [raw]'s interval is best where the boxes are not needed, given its bestness
    for the relaxed operands — the shape of [lor_raw_itv_best_gen]. *)
Lemma raw_itv_best_unneeded (opZ : Z -> Z -> Z)
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (Hgen : forall (i2 i1 : interval) (r2 r1 m2 m1 : Z) (H2ge : 0 <= m2) (H1ge : 0 <= m1),
     non_bottom i2 -> non_bottom i1 ->
     bound_reduced r2 m2 (fst i2) -> bound_reduced r2 m2 (snd i2) ->
     bound_reduced r1 m1 (fst i1) -> bound_reduced r1 m1 (snd i1) ->
     BestAbstraction (A:=itv)
       (fst (raw (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge)))
       (collecting_binary_forward opZ
          (γ[rawzic] (i2, mk_cong r2 (ZInBits.pow2 (lor_shift m2 m1))
                            (ZInBits.pow2_nonneg (lor_shift m2 m1))))
          (γ[rawzic] (i1, mk_cong r1 (ZInBits.pow2 (lor_shift m2 m1))
                            (ZInBits.pow2_nonneg (lor_shift m2 m1)))))) :
  raw_best_unneeded opZ raw.
Proof.
  move=> l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 Hlh2 Hl2 Hh2 Hlh1 Hl1 Hh1 Hf2 Hf1 Hg.
  have [E2 E1] := zic_boxes_unneeded_shift _ _ _ _ Hm2 Hm1 Hf2 Hf1 Hg.
  have Hb := Hgen (WithTop.NotTop l2, WithTop.NotTop h2) (WithTop.NotTop l1, WithTop.NotTop h1)
               r2 r1 m2 m1 Hm2 Hm1 Hlh2 Hlh1 Hl2 Hh2 Hl1 Hh1.
  apply: (best_abstraction_equiv _ _ _ Hb).
  rewrite (relax_gamma l2 h2 r2 m2 Hm2 _ Hlh2 Hl2 Hh2 E2)
          (relax_gamma l1 h1 r1 m1 Hm1 _ Hlh1 Hl1 Hh1 E1).
  reflexivity.
Qed.

#[local] Lemma fst_zic_lnot (p : ZIntervalCongruence.t) :
  fst (zic_lnot p) = interval_lnot (fst p).
Proof. by case: p. Qed.

(** [land_raw]'s, by De Morgan from [lor_raw]'s: the guard reads only the
    moduli, which [zic_lnot] keeps. *)
Lemma land_raw_itv_best_unneeded : raw_best_unneeded Z.land land_raw.
Proof.
  move=> l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 Hlh2 Hl2 Hh2 Hlh1 Hl1 Hh1 Hf2 Hf1 Hg.
  have Hneg : forall m x y, (m | x - y) -> (m | Z.lnot x - Z.lnot y).
  { move=> m x y Hd. rewrite !Zlnot_alt.
    have -> : - x - 1 - (- y - 1) = - (x - y) by lia.
    by apply/Z.divide_opp_r. }
  have Hlor := raw_itv_best_unneeded Z.lor lor_raw ZicBitwise.lor_raw_itv_best_gen
                 (Z.lnot h2) (Z.lnot l2) (Z.lnot r2) m2 Hm2
                 (Z.lnot h1) (Z.lnot l1) (Z.lnot r1) m1 Hm1
                 (Zlnot_antitone _ _ Hlh2) (Hneg _ _ _ Hh2) (Hneg _ _ _ Hl2)
                 (Zlnot_antitone _ _ Hlh1) (Hneg _ _ _ Hh1) (Hneg _ _ _ Hl1)
                 Hf2 Hf1 Hg.
  rewrite /land_raw fst_zic_lnot.
  apply: (best_abstraction_equiv _ _ _ (best_abstraction_lnot _ _ Hlor)).
  apply/propset_equiv_iff => z. split.
  - move=> [x2 [x1 [Hx2 [Hx1 Ez]]]].
    move/rawzic_gamma_finE: Hx2 => [Hb2 Hd2]. move/rawzic_gamma_finE: Hx1 => [Hb1 Hd1].
    exists (Z.lnot x2), (Z.lnot x1). split; [|split].
    + apply/rawzic_gamma_finE. split; first by rewrite Zlnot_alt; rewrite !Zlnot_alt in Hb2; lia.
      have := Hneg _ _ _ Hd2. by rewrite !Zlnot_involutive.
    + apply/rawzic_gamma_finE. split; first by rewrite Zlnot_alt; rewrite !Zlnot_alt in Hb1; lia.
      have := Hneg _ _ _ Hd1. by rewrite !Zlnot_involutive.
    + by rewrite -lnot_lor Ez Zlnot_involutive.
  - move=> [y2 [y1 [Hy2 [Hy1 Ez]]]].
    move/rawzic_gamma_finE: Hy2 => [Hb2 Hd2]. move/rawzic_gamma_finE: Hy1 => [Hb1 Hd1].
    exists (Z.lnot y2), (Z.lnot y1). split; [|split].
    + apply/rawzic_gamma_finE. split; first by rewrite !Zlnot_alt; lia.
      exact: Hneg.
    + apply/rawzic_gamma_finE. split; first by rewrite !Zlnot_alt; lia.
      exact: Hneg.
    + by rewrite -lnot_land Ez.
Qed.

(** * The transfer statements. *)

Theorem zic_bitop_split_sound
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_bitop_split raw ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
                   ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)
    = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hraw Hun Hag Hff Hnb2 Hnb1 Hr2l Hr2h Hr1l Hr1h Hres.
  have Hlh2 : l2 <= h2 := Hnb2. have Hlh1 : l1 <= h1 := Hnb1.
  move: Hres. rewrite /zic_bitop_split /mk_cong.
  cbn [fst snd proj1_sig proj2_sig]. move=> [<-].
  apply: split_join_over.
  - exact: (split_collecting_l opZ _ _ _ _ _
              (zic_split_exact l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2)).
  - apply: (split_all_mono _ _ _ _ _ _ _
              (zic_split_pieces_ok l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2));
      move=> p2 Hp2;
      exact: (zic_quadrants_over raw opZ op l1 h1 r1 m1 Hm1 r2 m2 Hm2 p2
                Hraw Hun Hag Hff Hr1l Hr1h Hlh1 Hp2).
Qed.

Corollary zic_lor_split_sound
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_lor_split ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
             ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1) = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward Z.lor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  exact: (zic_bitop_split_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
            ZicBitwise.lor_raw_sound (raw_itv_best_unneeded _ _ ZicBitwise.lor_raw_itv_best_gen) orb_agree orb_ff).
Qed.

Corollary zic_land_split_sound
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_land_split ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
              ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1) = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward Z.land
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  exact: (zic_bitop_split_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
            ZicBitwise.land_raw_sound land_raw_itv_best_unneeded andb_agree andb_ff).
Qed.

Corollary zic_lxor_split_sound
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_lxor_split ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
              ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1) = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward Z.lxor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  exact: (zic_bitop_split_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
            ZicBitwise.lxor_raw_sound (raw_itv_best_unneeded _ _ ZicBitwise.lxor_raw_itv_best_gen) xorb_agree xorb_ff).
Qed.

(** * Bestness, on the fragment.

    The boxes are best for the pieces relaxed to their known low bits, and on
    the power-of-two fragment the relaxation moves nothing
    ([zic_cell_is_alpha]).

    No [lo <= hi] side condition, unlike the pre-split statement: the answer is
    a joined interval rather than one scan's output, and each cell's
    non-emptiness follows from its low bound being on the class. *)
Theorem zic_bitop_split_best
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_bitop_split raw ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
                   ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)
    = Some j ->
  BestAbstraction (A:=itv) j
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hun Hag Hff Hf2 Hf1 Hnb2 Hnb1 Hr2l Hr2h Hr1l Hr1h Hres.
  have Hlh2 : l2 <= h2 := Hnb2. have Hlh1 : l1 <= h1 := Hnb1.
  move: Hres. rewrite /zic_bitop_split /mk_cong.
  cbn [fst snd proj1_sig proj2_sig]. move=> [<-].
  apply: is_alpha_is_best_abstraction.
  apply: split_join_is_alpha.
  - exact: (split_collecting_l opZ _ _ _ _ _
              (zic_split_exact l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2)).
  - apply: (split_all_mono _ _ _ _ _ _ _
              (zic_split_pieces_ok l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2));
      move=> p2 Hp2;
      exact: (zic_quadrants_is_alpha raw opZ op l1 h1 r1 m1 Hm1 r2 m2 Hm2 p2
                Hun Hag Hff Hf2 Hf1 Hr1l Hr1h Hlh1 Hp2).
  - exact: (zic_split_not_none l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2).
Qed.

(** * On maximally reduced operands.

    What the API carriers hold. Every hypothesis of the statements above is a
    consequence of maximal reduction, except the fragment. *)

(** A finite operand is a non-empty interval whose bounds are members. *)
Lemma maximally_reduced_dp_operand (l h : Z) (c : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l, WithTop.NotTop h), c) ->
  non_bottom (WithTop.NotTop l, WithTop.NotTop h)
  /\ l ∈ γ[cong] c /\ h ∈ γ[cong] c.
Proof.
  move=> Hmr.
  have [Hli Hlc] : l ∈ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), c)
    by apply: (maximally_reduced_low_member _ l Hmr eq_refl).
  have [_ Hhc] : h ∈ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), c)
    by apply: (maximally_reduced_high_member _ h Hmr eq_refl).
  have Hlh := gamma_itv_high _ _ _ Hli.
  by split.
Qed.

Lemma zic_bitop_split_sound_mr
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (a2 a1 : rawzic) (j : interval) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  zic_bitop_split raw a2 a1 = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  case: a2 => [[[|l2] [|h2]] [[r2 m2] Hm2]]; case: a1 => [[[|l1] [|h1]] [[r1 m1] Hm1]];
    move=> Hraw Hun Hag Hff Hmr2 Hmr1 Hres; try discriminate Hres.
  have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ Hmr2.
  have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ Hmr1.
  exact: (zic_bitop_split_sound raw opZ op l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 j
            Hraw Hun Hag Hff Hnb2 Hnb1 Hl2 Hh2 Hl1 Hh1 Hres).
Qed.

(** The raw result over-approximates wherever the split does — on maximally
    reduced operands, since the split's soundness needs bounds on the class. *)
Lemma zic_bitop_split_raw_sound (opZ : Z -> Z -> Z)
  (split : ZIntervalCongruence.t -> ZIntervalCongruence.t -> option interval)
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (kb_op : KnownBits.must0_must1 -> KnownBits.must0_must1 -> KnownBits.must0_must1)
  (a2 a1 : rawzic) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  binary_overapproximation KnownBitsTheory.knownbits KnownBitsTheory.knownbits
    KnownBitsTheory.knownbits kb_op (collecting_binary_forward opZ) ->
  (forall j, split a2 a1 = Some j ->
     Overapproximates (A:=itv) j
       (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1))) ->
  Overapproximates (A:=rawzic) (zic_bitop_split_raw split raw kb_op a2 a1)
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> Hraw Hkb Hs z Hz. rewrite /zic_bitop_split_raw.
  split; last exact: (zic_bitop_cong_sound opZ kb_op Hkb a2 a1 z Hz).
  have Hr : z ∈ γ[itv] (fst (raw a2 a1))
    by move: (Hraw a2 a1 z Hz); case: (raw a2 a1) => ? ? [].
  case: (zic_boxes_needed _ _) => //.
  case Ed: (split a2 a1) => [j|] //. exact: (Hs j Ed z Hz).
Qed.

Lemma zic_bitop_split_raw_nonempty (opZ : Z -> Z -> Z)
  (split : ZIntervalCongruence.t -> ZIntervalCongruence.t -> option interval)
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (kb_op : KnownBits.must0_must1 -> KnownBits.must0_must1 -> KnownBits.must0_must1)
  (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_bitop_split_raw split raw kb_op a2 a1)
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)) ->
  nonempty_pred (zic_bitop_split_raw split raw kb_op a2 a1).
Proof.
  move=> H2 H1 Hov.
  have [x2 Hx2] := rawzic_maximally_reduced_nonempty _ H2.
  have [x1 Hx1] := rawzic_maximally_reduced_nonempty _ H1.
  exists (opZ x2 x1). apply: Hov. by exists x2, x1.
Qed.

(** ** Bestness, on maximally reduced operands.

    The fragment is a modulus [0] or a power of two. *)
(** Best on maximally reduced operands on the fragment. *)
Theorem zic_bitop_split_best_mr
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (a2 a1 : rawzic) (j : interval) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  pow2_fragment (snd a2) -> pow2_fragment (snd a1) ->
  zic_bitop_split raw a2 a1 = Some j ->
  BestAbstraction (A:=itv) j
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  case: a2 => [[[|l2] [|h2]] [[r2 m2] Hm2]]; case: a1 => [[[|l1] [|h1]] [[r1 m1] Hm1]];
    move=> Hun Hag Hff Hmr2 Hmr1 Hf2 Hf1 Hres; try discriminate Hres.
  have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ Hmr2.
  have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ Hmr1.
  exact: (zic_bitop_split_best raw opZ op l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 j
            Hun Hag Hff Hf2 Hf1 Hnb2 Hnb1 Hl2 Hh2 Hl1 Hh1 Hres).
Qed.

(** The interval of the landed result: [reduce_ne] moves it down and keeps the
    set, so it stays best. Where the boxes are not needed, [raw]'s interval is
    the one. *)
Theorem zic_bitop_split_raw_itv_best (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (kb_op : KnownBits.must0_must1 -> KnownBits.must0_must1 -> KnownBits.must0_must1)
  (a2 a1 : rawzic) (j : interval) :
  bitop_agree opZ op -> op false false = false ->
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  binary_overapproximation KnownBitsTheory.knownbits KnownBitsTheory.knownbits
    KnownBitsTheory.knownbits kb_op (collecting_binary_forward opZ) ->
  raw_best_unneeded opZ raw ->
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  pow2_fragment (snd a2) -> pow2_fragment (snd a1) ->
  zic_bitop_split raw a2 a1 = Some j ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_bitop_split_raw (zic_bitop_split raw) raw kb_op a2 a1)))
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> Hag Hff Hraw Hkb Hun H2 H1 Hf2 Hf1 Hres.
  have Hunneeded : zic_boxes_needed a2 a1 = false ->
    BestAbstraction (A:=itv) (fst (raw a2 a1))
      (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
  { move: Hres H2 H1 Hf2 Hf1.
    case: a2 => [[[|l2] [|h2]] [[r2 m2] Hm2]]; case: a1 => [[[|l1] [|h1]] [[r1 m1] Hm1]];
      move=> Hres H2 H1 Hf2 Hf1; try discriminate Hres.
    have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ H2.
    have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ H1.
    move=> /norP [/norP [/negbTE Hv _] _].
    exact: (Hun l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 Hnb2 Hl2 Hh2 Hnb1 Hl1 Hh1 Hf2 Hf1 Hv). }
  have Hov := zic_bitop_split_raw_sound opZ (zic_bitop_split raw) raw kb_op a2 a1 Hraw Hkb
                (fun j' => zic_bitop_split_sound_mr raw opZ op a2 a1 j' Hraw Hun Hag Hff H2 H1).
  have Hne := zic_bitop_split_raw_nonempty opZ _ _ _ a2 a1 H2 H1 Hov.
  have Hbest : BestAbstraction (A:=itv)
                 (fst (zic_bitop_split_raw (zic_bitop_split raw) raw kb_op a2 a1))
                 (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
  { rewrite /zic_bitop_split_raw. cbn [fst].
    case Eg: (zic_boxes_needed _ _); last exact: Hunneeded.
    rewrite Hres.
    exact: zic_bitop_split_best_mr raw opZ op a2 a1 j Hun Hag Hff H2 H1 Hf2 Hf1 Hres. }
  have Hfst : forall p p' : rawzic, p' ⊑[rawzic] p -> fst p' ⊑[itv] fst p
    by move=> [? ?] [? ?] [].
  have Hmem : forall (p : rawzic) z, z ∈ γ[rawzic] p -> z ∈ γ[itv] (fst p)
    by move=> [? ?] z [].
  apply: (best_abstraction_below Hbest).
  - exact: Hfst (reduce_ne_refines _ Hne).
  - move=> z Hz. apply: Hmem. exact: (proj2 (reduce_ne_preserves_gamma _ Hne) z (Hov z Hz)).
Qed.

(** ** The three operations. *)

Lemma zic_lor_split_raw_sound (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_lor_split_raw a2 a1)
    (collecting_binary_forward Z.lor (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> H2 H1. apply: (zic_bitop_split_raw_sound _ _ _ _ _ _ ZicBitwise.lor_raw_sound
             Transfer_function.KnownBits.BitwiseTheory.kb_lor_sound).
  move=> j. exact: (zic_bitop_split_sound_mr _ _ _ _ _ j ZicBitwise.lor_raw_sound
                      (raw_itv_best_unneeded _ _ ZicBitwise.lor_raw_itv_best_gen) orb_agree orb_ff H2 H1).
Qed.

Lemma zic_land_split_raw_sound (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_land_split_raw a2 a1)
    (collecting_binary_forward Z.land (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> H2 H1. apply: (zic_bitop_split_raw_sound _ _ _ _ _ _ ZicBitwise.land_raw_sound
             Transfer_function.KnownBits.BitwiseTheory.kb_land_sound).
  move=> j. exact: (zic_bitop_split_sound_mr _ _ _ _ _ j ZicBitwise.land_raw_sound
                      land_raw_itv_best_unneeded andb_agree andb_ff H2 H1).
Qed.

Lemma zic_lxor_split_raw_sound (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_lxor_split_raw a2 a1)
    (collecting_binary_forward Z.lxor (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> H2 H1. apply: (zic_bitop_split_raw_sound _ _ _ _ _ _ ZicBitwise.lxor_raw_sound
             Transfer_function.KnownBits.BitwiseTheory.kb_lxor_sound).
  move=> j. exact: (zic_bitop_split_sound_mr _ _ _ _ _ j ZicBitwise.lxor_raw_sound
                      (raw_itv_best_unneeded _ _ ZicBitwise.lxor_raw_itv_best_gen) xorb_agree xorb_ff H2 H1).
Qed.

Lemma zic_lor_split_raw_nonempty (a2 a1 : rawzic)
  (H2 : MaximallyReduced (A:=rawzic) a2) (H1 : MaximallyReduced (A:=rawzic) a1) :
  nonempty_pred (zic_lor_split_raw a2 a1).
Proof. exact: (zic_bitop_split_raw_nonempty _ _ _ _ _ _ H2 H1 (zic_lor_split_raw_sound _ _ H2 H1)). Qed.

Lemma zic_land_split_raw_nonempty (a2 a1 : rawzic)
  (H2 : MaximallyReduced (A:=rawzic) a2) (H1 : MaximallyReduced (A:=rawzic) a1) :
  nonempty_pred (zic_land_split_raw a2 a1).
Proof. exact: (zic_bitop_split_raw_nonempty _ _ _ _ _ _ H2 H1 (zic_land_split_raw_sound _ _ H2 H1)). Qed.

Lemma zic_lxor_split_raw_nonempty (a2 a1 : rawzic)
  (H2 : MaximallyReduced (A:=rawzic) a2) (H1 : MaximallyReduced (A:=rawzic) a1) :
  nonempty_pred (zic_lxor_split_raw a2 a1).
Proof. exact: (zic_bitop_split_raw_nonempty _ _ _ _ _ _ H2 H1 (zic_lxor_split_raw_sound _ _ H2 H1)). Qed.

(** Best on the fragment, finite bounds being where the split answers. *)
Corollary zic_lor_split_itv_best (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_lor_split_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                                    ((WithTop.NotTop l1, WithTop.NotTop h1), c1))))
    (collecting_binary_forward Z.lor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1))).
Proof.
  move=> H2 H1 Hf2 Hf1.
  exact: (zic_bitop_split_raw_itv_best _ _ _ _ _ _ _ orb_agree orb_ff
            ZicBitwise.lor_raw_sound
            Transfer_function.KnownBits.BitwiseTheory.kb_lor_sound
            (raw_itv_best_unneeded _ _ ZicBitwise.lor_raw_itv_best_gen)
            H2 H1 Hf2 Hf1 eq_refl).
Qed.

Corollary zic_land_split_itv_best (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_land_split_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                                     ((WithTop.NotTop l1, WithTop.NotTop h1), c1))))
    (collecting_binary_forward Z.land
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1))).
Proof.
  move=> H2 H1 Hf2 Hf1.
  exact: (zic_bitop_split_raw_itv_best _ _ _ _ _ _ _ andb_agree andb_ff
            ZicBitwise.land_raw_sound
            Transfer_function.KnownBits.BitwiseTheory.kb_land_sound
            land_raw_itv_best_unneeded
            H2 H1 Hf2 Hf1 eq_refl).
Qed.

Corollary zic_lxor_split_itv_best (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_lxor_split_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                                     ((WithTop.NotTop l1, WithTop.NotTop h1), c1))))
    (collecting_binary_forward Z.lxor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1))).
Proof.
  move=> H2 H1 Hf2 Hf1.
  exact: (zic_bitop_split_raw_itv_best _ _ _ _ _ _ _ xorb_agree xorb_ff
            ZicBitwise.lxor_raw_sound
            Transfer_function.KnownBits.BitwiseTheory.kb_lxor_sound
            (raw_itv_best_unneeded _ _ ZicBitwise.lxor_raw_itv_best_gen)
            H2 H1 Hf2 Hf1 eq_refl).
Qed.

(** The congruence, best among power-of-two classes on the fragment
    ([zic_bitop_cong_best_pow2]); among all classes it is not
    ([zic_lor_cong_not_best]). *)
Corollary zic_lor_split_raw_cong_best_pow2
    (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) (c' : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 -> pow2_fragment c' ->
  collecting_binary_forward Z.lor
    (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
    (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1)) ⊆ γ[cong] c' ->
  snd (zic_lor_split_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                        ((WithTop.NotTop l1, WithTop.NotTop h1), c1)) ⊑[cong] c'.
Proof.
  move=> H2 H1 Hf2 Hf1 Hf'.
  have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ H2.
  have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ H1.
  exact: (zic_bitop_cong_best_pow2 _ _ l2 h2 c2 l1 h1 c1 c'
            Transfer_function.KnownBits.BitwiseTheory.kb_lor_alpha_complete
            Hf2 Hnb2 Hl2 Hh2 Hf1 Hnb1 Hl1 Hh1 Hf').
Qed.

Corollary zic_land_split_raw_cong_best_pow2
    (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) (c' : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 -> pow2_fragment c' ->
  collecting_binary_forward Z.land
    (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
    (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1)) ⊆ γ[cong] c' ->
  snd (zic_land_split_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                        ((WithTop.NotTop l1, WithTop.NotTop h1), c1)) ⊑[cong] c'.
Proof.
  move=> H2 H1 Hf2 Hf1 Hf'.
  have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ H2.
  have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ H1.
  exact: (zic_bitop_cong_best_pow2 _ _ l2 h2 c2 l1 h1 c1 c'
            Transfer_function.KnownBits.BitwiseTheory.kb_land_alpha_complete
            Hf2 Hnb2 Hl2 Hh2 Hf1 Hnb1 Hl1 Hh1 Hf').
Qed.

Corollary zic_lxor_split_raw_cong_best_pow2
    (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) (c' : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 -> pow2_fragment c' ->
  collecting_binary_forward Z.lxor
    (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
    (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1)) ⊆ γ[cong] c' ->
  snd (zic_lxor_split_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                        ((WithTop.NotTop l1, WithTop.NotTop h1), c1)) ⊑[cong] c'.
Proof.
  move=> H2 H1 Hf2 Hf1 Hf'.
  have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ H2.
  have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ H1.
  exact: (zic_bitop_cong_best_pow2 _ _ l2 h2 c2 l1 h1 c1 c'
            Transfer_function.KnownBits.BitwiseTheory.kb_lxor_alpha_complete
            Hf2 Hnb2 Hl2 Hh2 Hf1 Hnb1 Hl1 Hh1 Hf').
Qed.
