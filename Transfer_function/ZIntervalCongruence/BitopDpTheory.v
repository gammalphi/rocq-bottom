(** * BitopDpTheory.v - the digit DP on interval x congruence, split at zero
    on the class.

    Three facts compose and nothing else is needed:
    [gamma_zic_sub_fwin_operand2] / [_operand1] say a piece's γ sits inside its
    derived window, [bitop_forward_fin_ocovers] says the DP brackets the
    window's image, and [covers] is a bracket. The split
    ([ZIntervalCongruenceTheory.zic_split]) turns one scan over a
    sign-crossing operand into a join over sign-uniform pieces, and
    [ZTheory]'s [split_join_over] / [split_join_is_alpha] are what carry each
    piece's statement to the join.

    Bestness is *not* unconditional — it holds exactly where the derived masks
    are exact, which is the power-of-two fragment
    ([operand_mask_exact_pow2], and
    [ZCongruenceKnownBitsTheory.cong_kb_not_exact_odd] for why nowhere else).
    The hypothesis is asked of every *piece*, which costs nothing where it
    holds: [operand_mask_exact_pow2] does not look at the bounds. *)

From Stdlib Require Import ZArith Lia Bool.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice AbstractionCombination BoundAbstraction
  Split SplitTheory
  Primitives ZTheory
  ZInterval ZIntervalTheory
  KnownBits KnownBitsTheory
  ZCongruence ZCongruenceTheory ZCongruenceKnownBits ZCongruenceKnownBitsTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZInterval.BitwiseTheory
  Transfer_function.ZInterval.BitAutomatonOps
  Transfer_function.ZInterval.BitAutomatonTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardTheory
  Transfer_function.ZIntervalKnownBits.BitwiseForwardTheory
  Transfer_function.ZIntervalKnownBits.BitwiseForwardProductTheory
  Transfer_function.ZIntervalCongruence.BitopDpOps.

Open Scope Z_scope.

(** * The window.

    What the scan sees of an operand: its bounds, and its class's mask. *)

(** ** A class's mask, as the DP's obligation. *)
Lemma cong_kb_val (W : nat) (c : zcongruence) (d : Z) :
  d ∈ γ[cong_ad] c -> kb_val W (kb_from_cong c).(must0) (kb_from_cong c).(must1) d.
Proof.
  case: c => [[r m] Hm] Hc. exact: (kb_val_of_gamma W _ d (cong_kb_sound r m Hm d Hc)).
Qed.

(** ** The window relaxes the product.

    Both inclusions are the same proof read on the other operand; they are
    stated separately because [fwin_operand2] and [fwin_operand1] are. *)
Lemma gamma_zic_sub_fwin_operand2
  (W : nat) (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
  ⊆ fwin_operand2 W (fwin_of_zic l2 h2 c2 l1 h1 c1).
Proof.
  move=> d [Hdi Hdc]. rewrite /fwin_operand2. unfold_set. split.
  - split; [exact: (gamma_itv_low l2 _ d Hdi) | exact: (gamma_itv_high _ h2 d Hdi)].
  - exact: (cong_kb_val W c2 d Hdc).
Qed.

Lemma gamma_zic_sub_fwin_operand1
  (W : nat) (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1)
  ⊆ fwin_operand1 W (fwin_of_zic l2 h2 c2 l1 h1 c1).
Proof.
  move=> d [Hdi Hdc]. rewrite /fwin_operand1. unfold_set. split.
  - split; [exact: (gamma_itv_low l1 _ d Hdi) | exact: (gamma_itv_high _ h1 d Hdi)].
  - exact: (cong_kb_val W c1 d Hdc).
Qed.

(** ** The relaxation is exact on the fragment.

    The DP is best on the *relaxed* operand sets ([bitop_forward_itv_best]).
    Transporting that to γ needs the relaxation to be the identity — the
    derived mask must be not merely sound but **exact** on the operand: every
    value inside the bounds that the mask admits must genuinely lie in the
    class.

    That is a real hypothesis, not a formality ([operand_mask_not_exact_odd]
    below), and it is the whole content of "the power-of-two fragment": the
    derivation reads a congruence through its 2-adic valuation, so it sees a
    modulus exactly when the modulus is a power of two. The theorem is stated
    on the hypothesis it needs and the fragment supplies it. *)

Definition operand_mask_exact (W : nat) (l h : Z) (c : zcongruence) : Prop :=
  forall x, l <= x <= h ->
    kb_val W (kb_from_cong c).(must0) (kb_from_cong c).(must1) x ->
    x ∈ γ[cong_ad] c.

(** A power-of-two modulus is exactly what the mask pins: [n] is its valuation,
    and below that the two polarities together force [c] to agree with the
    residue bit for bit. The width side condition is not decoration — a modulus
    above [2 ^ W] has bits the window cannot constrain. *)
Lemma operand_mask_exact_pow2 (W : nat) (l h r : Z) (n : nat)
  (Hm : 0 <= pow2_nat n) :
  (n <= W)%nat ->
  operand_mask_exact W l h (mk_cong r (pow2_nat n) Hm).
Proof.
  move=> Hle x _ Hkb.
  have Hbits : forall k, (k < n)%nat ->
                 testbit_nat x k = testbit_nat r k.
  { move=> k Hk.
    (* the fragment hypothesis turns the width into the divisibility, and the
       same one serves both polarities: [Z.lnot] leaves [m] alone *)
    have Hdvd : (pow2_nat (S k) | pow2_nat n)
      by apply/pow2_nat_dvd_iff_le; lia.
    have Hd := Hkb k (ltac:(lia) : (k < W)%nat).
    rewrite /kb_from_cong /digit_ok /= in Hd.
    case Er: (testbit_nat r k).
    - have H1 : testbit_nat (cong_must1 r (pow2_nat n)) k = true
        := proj2 (cong_must1_bit r _ k Hm) (conj Hdvd Er).
      by move: Hd; rewrite H1; case: (testbit_nat x k).
    - have H0 : testbit_nat (cong_must0 r (pow2_nat n)) k = false.
      { rewrite /cong_must0 /cong_must0_position_mask testbit_nat_lnot.
        have Hnr : testbit_nat (Z.lnot r) k = true by rewrite testbit_nat_lnot Er.
        by rewrite (proj2 (cong_must1_bit (Z.lnot r) _ k Hm) (conj Hdvd Hnr)). }
      by move: Hd; rewrite H0; case: (testbit_nat x k). }
  exact: (cong_divides_of_bits_below n r (pow2_nat n) x eq_refl Hbits).
Qed.

(** The singleton class needs no mask at all: a bound pair reduced against it
    is a point, and the interval component alone is exact. This is the
    "constant operand" case, and it is why a constant needs no special
    treatment anywhere in this development. *)
Lemma operand_mask_exact_singleton (W : nat) (r : Z) (H0 : 0 <= 0) :
  operand_mask_exact W r r (mk_cong r 0 H0).
Proof.
  move=> x [Hl Hh] _. have -> : x = r by lia.
  have : (0 | r - r) by rewrite Z.sub_diag; exact: Z.divide_0_r.
  by [].
Qed.

(** Off the fragment the mask is strictly weaker than the class, and by the
    largest possible margin: [v2 3] is [0], so the congruence contributes *no*
    mask bit and the window degenerates to its interval. The DP is then still
    best on the relaxation and merely sound on γ. *)
Remark operand_mask_not_exact_odd (H3 : 0 <= 3) :
  ~ operand_mask_exact 2 0 3 (mk_cong 0 3 H3).
Proof.
  move=> H. have Hd := H 1 (ltac:(lia)).
  have Hkb : kb_val 2 (kb_from_cong (mk_cong 0 3 H3)).(must0)
                      (kb_from_cong (mk_cong 0 3 H3)).(must1) 1.
  { move=> k Hk. case: k Hk => [|[|k]] Hk; [by vm_compute | by vm_compute | by lia]. }
  have : (3 | 1 - 0) := Hd Hkb.
  by case=> z Hz; lia.
Qed.
Lemma fwin_operand2_sub_gamma
  (W : nat) (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  operand_mask_exact W l2 h2 c2 ->
  fwin_operand2 W (fwin_of_zic l2 h2 c2 l1 h1 c1)
  ⊆ γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2).
Proof.
  move=> Hex d. unfold_set => -[Hb Hkb].
  have Hb' : l2 <= d <= h2 := Hb.
  split.
  - by split; unfold_set; simpl; lia.
  - exact: (Hex d Hb' Hkb).
Qed.

Lemma fwin_operand1_sub_gamma
  (W : nat) (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  operand_mask_exact W l1 h1 c1 ->
  fwin_operand1 W (fwin_of_zic l2 h2 c2 l1 h1 c1)
  ⊆ γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1).
Proof.
  move=> Hex d. unfold_set => -[Hb Hkb].
  have Hb' : l1 <= d <= h1 := Hb.
  split.
  - by split; unfold_set; simpl; lia.
  - exact: (Hex d Hb' Hkb).
Qed.
(** * One cell.

    Everything the scan asks of a piece: it fits the window, it is inhabited,
    its low bound is on the class, and it does not cross zero.
    [ZIntervalCongruenceTheory.zic_split_bounds] produces all four. *)
Definition zic_piece_ok (W : nat) (r m : Z) (p : Z * Z) : Prop :=
  - pow2_nat (W - 1) <= fst p /\ fst p <= snd p /\ snd p < pow2_nat (W - 1)
  /\ (m | fst p - r) /\ (0 <= fst p \/ snd p < 0).

Lemma zic_piece_sfits (W : nat) (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1)
  (p2 p1 : Z * Z) :
  zic_piece_ok W r2 m2 p2 -> zic_piece_ok W r1 m1 p1 ->
  fwin_sfits W (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                     (fst p1) (snd p1) (mk_cong r1 m1 Hm1)).
Proof.
  move=> [A2 [B2 [C2 _]]] [A1 [B1 [C1 _]]].
  rewrite /fwin_sfits /fwin_of_zic /=. repeat split; lia.
Qed.

Lemma zic_piece_quadrant (W : nat) (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1)
  (p2 p1 : Z * Z) :
  zic_piece_ok W r2 m2 p2 -> zic_piece_ok W r1 m1 p1 ->
  fwin_quadrant (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                     (fst p1) (snd p1) (mk_cong r1 m1 Hm1)).
Proof.
  move=> [_ [_ [_ [_ F2]]]] [_ [_ [_ [_ F1]]]].
  by rewrite /fwin_quadrant /fwin_of_zic /=.
Qed.

(** The dispatch is gone: on a sign-uniform piece whose low bound is on the
    class, the early scan *is* the plain one, with no guard to take. *)
Lemma zic_cellE
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1) (p2 p1 : Z * Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  zic_piece_ok W r2 m2 p2 -> zic_piece_ok W r1 m1 p1 ->
  bitop_forward_fin_early opZ op W
    (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                     (fst p1) (snd p1) (mk_cong r1 m1 Hm1))
  = bitop_forward_fin op W
    (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                     (fst p1) (snd p1) (mk_cong r1 m1 Hm1)).
Proof.
  move=> Hag Hff HW Hok2 Hok1.
  have Hsf := zic_piece_sfits W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hok2 Hok1.
  have Hq := zic_piece_quadrant W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hok2 Hok1.
  move: (Hok2) => [_ [B2 [_ [D2 _]]]]. move: (Hok1) => [_ [B1 [_ [D1 _]]]].
  have Hi2 : fst p2 ∈ γ[itv] (WithTop.NotTop (fst p2), WithTop.NotTop (snd p2))
    by split; unfold_set; simpl; lia.
  have Hi1 : fst p1 ∈ γ[itv] (WithTop.NotTop (fst p1), WithTop.NotTop (snd p1))
    by split; unfold_set; simpl; lia.
  have K2 := cong_kb_val W _ (fst p2) (D2 : fst p2 ∈ γ[cong_ad] (mk_cong r2 m2 Hm2)).
  have K1 := cong_kb_val W _ (fst p1) (D1 : fst p1 ∈ γ[cong_ad] (mk_cong r1 m1 Hm1)).
  exact: (bitop_forward_fin_earlyE opZ op W _ Hag Hff HW Hsf Hq K2 K1).
Qed.

Lemma zic_cell_over
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1) (p2 p1 : Z * Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  zic_piece_ok W r2 m2 p2 -> zic_piece_ok W r1 m1 p1 ->
  Overapproximates (A:=itv) (zic_cell opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2 p1)
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (zic_piece_gamma (mk_cong r1 m1 Hm1) p1)).
Proof.
  move=> Hag Hff HW Hok2 Hok1.
  have Hsf := zic_piece_sfits W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hok2 Hok1.
  rewrite /zic_cell (zic_cellE opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1
                       Hag Hff HW Hok2 Hok1).
  have Hoc := bitop_forward_fin_ocovers opZ op W _ Hag Hff HW Hsf.
  have Hs2 := gamma_zic_sub_fwin_operand2 W (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                (fst p1) (snd p1) (mk_cong r1 m1 Hm1).
  have Hs1 := gamma_zic_sub_fwin_operand1 W (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                (fst p1) (snd p1) (mk_cong r1 m1 Hm1).
  have Hsub : collecting_binary_forward opZ
                (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                (zic_piece_gamma (mk_cong r1 m1 Hm1) p1)
              ⊆ collecting_binary_forward opZ
                  (fwin_operand2 W (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                                                (fst p1) (snd p1) (mk_cong r1 m1 Hm1)))
                  (fwin_operand1 W (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                                                (fst p1) (snd p1) (mk_cong r1 m1 Hm1))).
  { move=> c. unfold_set => -[e2 [e1 [H2 [H1 Hz]]]]. exists e2, e1.
    by split; [exact: (Hs2 _ H2) | split; [exact: (Hs1 _ H1) | exact: Hz]]. }
  move: Hoc. case Ed: (bitop_forward_fin op W _) => [[lo hi] |] /= Hoc.
  - move=> c Hc. have [_ [_ Hbd]] := Hoc. have := Hbd c (Hsub c Hc).
    by move=> Hlh; split; unfold_set; simpl; lia.
  - move=> c Hc. exfalso. exact: (Hoc c (Hsub c Hc)).
Qed.

Lemma zic_cell_is_alpha
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1) (p2 p1 : Z * Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  zic_piece_ok W r2 m2 p2 -> zic_piece_ok W r1 m1 p1 ->
  operand_mask_exact W (fst p2) (snd p2) (mk_cong r2 m2 Hm2) ->
  operand_mask_exact W (fst p1) (snd p1) (mk_cong r1 m1 Hm1) ->
  IsAlpha (A:=itv) (zic_cell opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2 p1)
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (zic_piece_gamma (mk_cong r1 m1 Hm1) p1)).
Proof.
  move=> Hag Hff HW Hok2 Hok1 Hx2 Hx1.
  have Hsf := zic_piece_sfits W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hok2 Hok1.
  rewrite /zic_cell (zic_cellE opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1
                       Hag Hff HW Hok2 Hok1).
  have E2 : fwin_operand2 W (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                                         (fst p1) (snd p1) (mk_cong r1 m1 Hm1))
            ⊆⊇ zic_piece_gamma (mk_cong r2 m2 Hm2) p2
    by split; [exact: (fwin_operand2_sub_gamma W _ _ (mk_cong r2 m2 Hm2) _ _ (mk_cong r1 m1 Hm1) Hx2)
             | exact: (gamma_zic_sub_fwin_operand2 W _ _ (mk_cong r2 m2 Hm2) _ _ (mk_cong r1 m1 Hm1))].
  have E1 : fwin_operand1 W (fwin_of_zic (fst p2) (snd p2) (mk_cong r2 m2 Hm2)
                                         (fst p1) (snd p1) (mk_cong r1 m1 Hm1))
            ⊆⊇ zic_piece_gamma (mk_cong r1 m1 Hm1) p1
    by split; [exact: (fwin_operand1_sub_gamma W _ _ (mk_cong r2 m2 Hm2) _ _ (mk_cong r1 m1 Hm1) Hx1)
             | exact: (gamma_zic_sub_fwin_operand1 W _ _ (mk_cong r2 m2 Hm2) _ _ (mk_cong r1 m1 Hm1))].
  have Hoc := bitop_forward_fin_ocovers opZ op W _ Hag Hff HW Hsf.
  have Hoc' := ocovers_equiv _ _ _
    (collecting_binary_forward_proper opZ _ _ E2 _ _ E1) Hoc.
  move: Hoc'. case Ed: (bitop_forward_fin op W _) => [[lo hi] |] /= Hcov;
    first exact: covers_alpha Hcov.
  exfalso. apply: (Hcov (opZ (fst p2) (fst p1))). unfold_set.
  move: Hok2 Hok1 => [_ [B2 [_ [D2 _]]]] [_ [B1 [_ [D1 _]]]].
  exists (fst p2), (fst p1). repeat split => //; lia.
Qed.

(** * The pieces of a split are cells.

    The bounds come from [zic_split_bounds]; the window fit is the original
    bounds' by transitivity, the pieces lying inside them. *)
Lemma zic_split_pieces_ok (W : nat) (l h r m : Z) (Hm : 0 <= m) :
  bound_reduced r m (WithTop.NotTop l) -> bound_reduced r m (WithTop.NotTop h) ->
  - pow2_nat (W - 1) <= l -> l <= h -> h < pow2_nat (W - 1) ->
  split_all (zic_piece_ok W r m) (zic_piece_ok W r m) (zic_split l h r m Hm).
Proof.
  move=> Hl0 Hh0 Hlf Hlh Hhf.
  apply: (split_all_mono _ _ _ _ _ _ _
            (zic_split_bounds l h r m Hm Hl0 Hh0 Hlh));
    move=> p [G1 [G2 [G3 [G4 G5]]]]; rewrite /zic_piece_ok;
    repeat split => //; lia.
Qed.

(** * The inner join.

    One piece of the left operand against the whole right one: the right
    operand's own split, joined. Stated apart because both transfer statements
    nest it under the left split, once each. *)
Lemma zic_quadrants_over
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) (r2 m2 : Z) (Hm2 : 0 <= m2) (p2 : Z * Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  l1 <= h1 ->
  zic_piece_ok W r2 m2 p2 ->
  split_all (zic_piece_ok W r1 m1) (zic_piece_ok W r1 m1) (zic_split l1 h1 r1 m1 Hm1) ->
  Overapproximates (A:=itv)
    (split_join ZInterval.join
       (zic_cell opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2) (zic_cell opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       ZInterval.bottom (zic_split l1 h1 r1 m1 Hm1))
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hag Hff HW Hr1l Hr1h Hlh1 Hp2 Hok1.
  apply: (split_join_over _ _ _ _
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))).
  - exact: itv_join_eq_al_join.
  - exact: (split_collecting_r opZ _ _ _ _ _
              (zic_split_exact l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1)).
  - apply: (split_all_mono _ _ _ _ _ _ _ Hok1); move=> p1 Hp1;
      exact: (zic_cell_over opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1
                Hag Hff HW Hp2 Hp1).
Qed.

Lemma zic_quadrants_is_alpha
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) (r2 m2 : Z) (Hm2 : 0 <= m2) (p2 : Z * Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  l1 <= h1 ->
  operand_mask_exact W (fst p2) (snd p2) (mk_cong r2 m2 Hm2) ->
  (forall lo hi, l1 <= lo -> hi <= h1 -> operand_mask_exact W lo hi (mk_cong r1 m1 Hm1)) ->
  zic_piece_ok W r2 m2 p2 ->
  split_all (zic_piece_ok W r1 m1) (zic_piece_ok W r1 m1) (zic_split l1 h1 r1 m1 Hm1) ->
  IsAlpha (A:=itv)
    (split_join ZInterval.join
       (zic_cell opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2) (zic_cell opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       ZInterval.bottom (zic_split l1 h1 r1 m1 Hm1))
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hag Hff HW Hr1l Hr1h Hlh1 Hx2 Hx1 Hp2 Hok1.
  apply: (split_join_is_alpha _ _ _ _
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))
    (fun p1 => collecting_binary_forward opZ
                 (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
                 (zic_piece_gamma (mk_cong r1 m1 Hm1) p1))).
  - exact: itv_join_eq_al_join.
  - exact: (split_collecting_r opZ _ _ _ _ _
              (zic_split_exact l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1)).
  - apply: (split_all_mono _ _ _ _ _ _ _
              (split_all_and _ _ _ _ _ Hok1
                 (zic_split_bounds l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1)));
      move=> p1 [Hp1 [Q1l [_ [Q1h _]]]];
      exact: (zic_cell_is_alpha opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1
                Hag Hff HW Hp2 Hp1 Hx2 (Hx1 _ _ Q1l Q1h)).
  - exact: (zic_split_not_none l1 h1 r1 m1 Hm1 Hr1l Hr1h Hlh1).
Qed.

(** * The transfer statements. *)

Lemma zic_dp_width_pos (i2 i1 : interval) : (0 < zic_dp_width i2 i1)%nat.
Proof. rewrite /zic_dp_width. lia. Qed.

(** Every piece of either split is a cell the scan can run on: the bounds are
    [zic_split_bounds]', the window fit the original bounds' by transitivity. *)
Lemma zic_dp_pieces_ok
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  split_all (zic_piece_ok (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                        (WithTop.NotTop l1, WithTop.NotTop h1)) r2 m2)
            (zic_piece_ok (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                        (WithTop.NotTop l1, WithTop.NotTop h1)) r2 m2)
            (zic_split l2 h2 r2 m2 Hm2)
  /\ split_all (zic_piece_ok (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                          (WithTop.NotTop l1, WithTop.NotTop h1)) r1 m1)
              (zic_piece_ok (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                          (WithTop.NotTop l1, WithTop.NotTop h1)) r1 m1)
              (zic_split l1 h1 r1 m1 Hm1).
Proof.
  move=> Hnb2 Hnb1 Hr2l Hr2h Hr1l Hr1h.
  have Hf2 := bitw_exp_fit_l (WithTop.NotTop l2, WithTop.NotTop h2)
                             (WithTop.NotTop l1, WithTop.NotTop h1).
  have Hf1 := bitw_exp_fit_r (WithTop.NotTop l2, WithTop.NotTop h2)
                             (WithTop.NotTop l1, WithTop.NotTop h1).
  have [[Ha2l Hab2] Hb2] := trunc_facts _ _ Hnb2 Hf2.
  have [[Hc1l Hcd1] Hd1] := trunc_facts _ _ Hnb1 Hf1.
  move: Ha2l Hab2 Hb2 Hc1l Hcd1 Hd1. cbn [trunc_lo trunc_hi fst snd]
    => Ha2l Hab2 Hb2 Hc1l Hcd1 Hd1.
  have Hw : (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                          (WithTop.NotTop l1, WithTop.NotTop h1) - 1
             = bitw_exp (WithTop.NotTop l2, WithTop.NotTop h2)
                        (WithTop.NotTop l1, WithTop.NotTop h1) + 1)%nat
    by rewrite /zic_dp_width; lia.
  split.
  - apply: (zic_split_pieces_ok _ l2 h2 r2 m2 Hm2) => //; rewrite Hw; lia.
  - apply: (zic_split_pieces_ok _ l1 h1 r1 m1 Hm1) => //; rewrite Hw; lia.
Qed.


Theorem zic_bitop_dp_sound
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  bitop_agree opZ op -> op false false = false ->
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_bitop_dp opZ op ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
                      ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)
    = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hag Hff Hnb2 Hnb1 Hr2l Hr2h Hr1l Hr1h Hres.
  have [Hok2 Hok1] := zic_dp_pieces_ok l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1
                        Hnb2 Hnb1 Hr2l Hr2h Hr1l Hr1h.
  have HW := zic_dp_width_pos (WithTop.NotTop l2, WithTop.NotTop h2)
                              (WithTop.NotTop l1, WithTop.NotTop h1).
  have Hlh2 : l2 <= h2 := Hnb2. have Hlh1 : l1 <= h1 := Hnb1.
  move: Hres. rewrite /zic_bitop_dp /mk_cong.
  cbn [fst snd proj1_sig proj2_sig]. move=> [<-].
  apply: split_join_over.
  - exact: itv_join_eq_al_join.
  - exact: (split_collecting_l opZ _ _ _ _ _
              (zic_split_exact l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2)).
  - apply: (split_all_mono _ _ _ _ _ _ _ Hok2); move=> p2 Hp2;
      exact: (zic_quadrants_over opZ op _ l1 h1 r1 m1 Hm1 r2 m2 Hm2 p2
                Hag Hff HW Hr1l Hr1h Hlh1 Hp2 Hok1).
Qed.

Corollary zic_lor_dp_sound
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_lor_dp ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
             ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1) = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward Z.lor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof. exact: (zic_bitop_dp_sound _ _ _ _ _ _ _ _ _ _ _ _ _ orb_agree orb_ff). Qed.

Corollary zic_land_dp_sound
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_land_dp ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
              ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1) = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward Z.land
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof. exact: (zic_bitop_dp_sound _ _ _ _ _ _ _ _ _ _ _ _ _ andb_agree andb_ff). Qed.

Corollary zic_lxor_dp_sound
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_lxor_dp ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
              ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1) = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward Z.lxor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof. exact: (zic_bitop_dp_sound _ _ _ _ _ _ _ _ _ _ _ _ _ xorb_agree xorb_ff). Qed.

(** * Bestness, on the fragment.

    Soundness needs the derived masks to be sound; bestness needs them to be
    *exact*, and they are exactly on the power-of-two fragment. The hypothesis
    is asked of every sub-box of the operand rather than of the operand alone,
    because the scan now runs on the pieces — and it costs nothing where it
    holds, [operand_mask_exact_pow2] being independent of the bounds.

    No [lo <= hi] side condition, unlike the pre-split statement: the answer is
    a joined interval rather than one scan's output, and each cell's
    non-emptiness follows from its low bound being on the class. *)
Theorem zic_bitop_dp_best
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  bitop_agree opZ op -> op false false = false ->
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  (forall lo hi, l2 <= lo -> hi <= h2 ->
     operand_mask_exact (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                      (WithTop.NotTop l1, WithTop.NotTop h1))
       lo hi (mk_cong r2 m2 Hm2)) ->
  (forall lo hi, l1 <= lo -> hi <= h1 ->
     operand_mask_exact (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                      (WithTop.NotTop l1, WithTop.NotTop h1))
       lo hi (mk_cong r1 m1 Hm1)) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_bitop_dp opZ op ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
                      ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)
    = Some j ->
  BestAbstraction (A:=itv) j
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hag Hff Hnb2 Hnb1 Hx2 Hx1 Hr2l Hr2h Hr1l Hr1h Hres.
  have [Hok2 Hok1] := zic_dp_pieces_ok l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1
                        Hnb2 Hnb1 Hr2l Hr2h Hr1l Hr1h.
  have HW := zic_dp_width_pos (WithTop.NotTop l2, WithTop.NotTop h2)
                              (WithTop.NotTop l1, WithTop.NotTop h1).
  have Hlh2 : l2 <= h2 := Hnb2. have Hlh1 : l1 <= h1 := Hnb1.
  move: Hres. rewrite /zic_bitop_dp /mk_cong.
  cbn [fst snd proj1_sig proj2_sig]. move=> [<-].
  apply: is_alpha_is_best_abstraction.
  apply: split_join_is_alpha.
  - exact: itv_join_eq_al_join.
  - exact: (split_collecting_l opZ _ _ _ _ _
              (zic_split_exact l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2)).
  - apply: (split_all_mono _ _ _ _ _ _ _
              (split_all_and _ _ _ _ _ Hok2
                 (zic_split_bounds l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2)));
      move=> p2 [Hp2 [Q2l [_ [Q2h _]]]];
      exact: (zic_quadrants_is_alpha opZ op _ l1 h1 r1 m1 Hm1 r2 m2 Hm2 p2
                Hag Hff HW Hr1l Hr1h Hlh1 (Hx2 _ _ Q2l Q2h) Hx1 Hp2 Hok1).
  - exact: (zic_split_not_none l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2).
Qed.
