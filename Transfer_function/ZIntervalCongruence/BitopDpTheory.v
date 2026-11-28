(** * BitopDpTheory.v - the digit DP on interval x congruence, split at zero
    on the class.

    Three facts compose and nothing else is needed:
    [gamma_zic_sub_fwin_operand2] / [_operand1] say a piece's γ sits inside its
    derived window, [bitop_forward_fin_ocovers] says the DP brackets the
    window's image, and [covers] is a bracket. The split
    ([ZIntervalCongruence.zic_split]) turns one scan over a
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
(* Not imported: its names would shadow [ZInterval.BitwiseTheory]'s. *)
Require Transfer_function.ZIntervalCongruence.BitwiseTheory.
Module ZicBitwise := Transfer_function.ZIntervalCongruence.BitwiseTheory.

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
(** The fragment: a modulus [0] or a power of two. *)
Definition pow2_fragment (c : zcongruence) : Prop :=
  let (_, m) := proj1_sig c in m = 0 \/ exists n : nat, m = pow2_nat n.

#[local] Lemma gamma_finE (l h r m : Z) (Hm : 0 <= m) (z : Z) :
  z ∈ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), mk_cong r m Hm)
  <-> (l <= z <= h) /\ (m | z - r).
Proof.
  rewrite rawzic_gammaE. cbn [fst snd]. rewrite cong_gammaE. split.
  - move=> [Hi Hc]. split; last exact: Hc.
    split; [exact: gamma_itv_low Hi | exact: gamma_itv_high Hi].
  - move=> [[Hl Hh] Hc]. split; last exact: Hc. by split; unfold_set; simpl; lia.
Qed.

(** [raw]'s interval is best on reduced finite operands of the fragment
    whose valuations agree: [raw_itv_best_unneeded] for [lor_raw] and
    [lxor_raw], [land_raw_itv_best_unneeded] for [land_raw]. *)
Definition raw_best_unneeded (opZ : Z -> Z -> Z)
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t) : Prop :=
  forall (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1),
  l2 <= h2 -> (m2 | l2 - r2) -> (m2 | h2 - r2) ->
  l1 <= h1 -> (m1 | l1 - r1) -> (m1 | h1 - r1) ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  zic_dp_valuations_differ (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) = false ->
  BestAbstraction (A:=itv)
    (fst (raw ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
              ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)))
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).

(** * One cell.

    Everything a cell asks of a piece: it fits the window, it is inhabited,
    its bounds are on the class, and it does not cross zero.
    [ZIntervalCongruenceTheory.zic_split_bounds] produces all four. *)
Definition zic_piece_ok (W : nat) (r m : Z) (p : Z * Z) : Prop :=
  - pow2_nat (W - 1) <= fst p /\ fst p <= snd p /\ snd p < pow2_nat (W - 1)
  /\ (m | fst p - r) /\ (m | snd p - r) /\ (0 <= fst p \/ snd p < 0).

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
  move=> [_ [_ [_ [_ [_ F2]]]]] [_ [_ [_ [_ [_ F1]]]]].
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

(** The piece's own class has the same members on the piece. *)
Lemma zic_piece_cong_gamma (r m : Z) (Hm : 0 <= m) (p : Z * Z) :
  (m | fst p - r) ->
  zic_piece_gamma (zic_piece_cong (mk_cong r m Hm) p) p
  ⊆⊇ zic_piece_gamma (mk_cong r m Hm) p.
Proof.
  move=> Hd. rewrite /zic_piece_cong. case: Z.eqb_spec => E; last reflexivity.
  apply/propset_equiv_iff => z.
  rewrite /zic_piece_gamma /ZCongruence.singleton !gamma_finE.
  split=> -[Hb _]; split=> //; have -> : z = fst p by lia.
  - exact: Hd.
  - rewrite Z.sub_diag. exact: Z.divide_0_r.
Qed.

Lemma zic_piece_cong_shape (r m : Z) (Hm : 0 <= m) (p : Z * Z) :
  (m | fst p - r) -> (m | snd p - r) -> pow2_fragment (mk_cong r m Hm) ->
  exists r' m' (Hm' : 0 <= m'),
    zic_piece_cong (mk_cong r m Hm) p = mk_cong r' m' Hm'
    /\ (m' | fst p - r') /\ (m' | snd p - r') /\ pow2_fragment (mk_cong r' m' Hm').
Proof.
  move=> Hl Hh Hf. rewrite /zic_piece_cong. case: Z.eqb_spec => E.
  - exists (fst p), 0, (Z.le_refl 0). rewrite -E Z.sub_diag.
    split=> //. split; first exact: Z.divide_0_r.
    split; first exact: Z.divide_0_r. by left.
  - by exists r, m, Hm.
Qed.

Lemma zic_cell_over
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1) (p2 p1 : Z * Z) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  zic_piece_ok W r2 m2 p2 -> zic_piece_ok W r1 m1 p1 ->
  Overapproximates (A:=itv) (zic_cell raw opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2 p1)
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (zic_piece_gamma (mk_cong r1 m1 Hm1) p1)).
Proof.
  move=> Hraw Hag Hff HW Hok2 Hok1.
  rewrite /zic_cell; cbv zeta. case: ifP => _; last first.
  { move: (Hok2) (Hok1) => [_ [_ [_ [D2 _]]]] [_ [_ [_ [D1 _]]]].
    have Heq := collecting_binary_forward_proper opZ _ _
                  (zic_piece_cong_gamma r2 m2 Hm2 p2 D2) _ _
                  (zic_piece_cong_gamma r1 m1 Hm1 p1 D1).
    move/propset_equiv_iff: Heq => Heq z Hz.
    have := Hraw ((WithTop.NotTop (fst p2), WithTop.NotTop (snd p2)),
                  zic_piece_cong (mk_cong r2 m2 Hm2) p2)
                 ((WithTop.NotTop (fst p1), WithTop.NotTop (snd p1)),
                  zic_piece_cong (mk_cong r1 m1 Hm1) p1) z (proj2 (Heq z) Hz).
    by case: (raw _ _) => i c [Hi _]. }
  have Hsf := zic_piece_sfits W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hok2 Hok1.
  rewrite (zic_cellE opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hag Hff HW Hok2 Hok1).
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
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (r2 m2 : Z) (Hm2 : 0 <= m2) (r1 m1 : Z) (Hm1 : 0 <= m1) (p2 p1 : Z * Z) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  zic_piece_ok W r2 m2 p2 -> zic_piece_ok W r1 m1 p1 ->
  operand_mask_exact W (fst p2) (snd p2) (mk_cong r2 m2 Hm2) ->
  operand_mask_exact W (fst p1) (snd p1) (mk_cong r1 m1 Hm1) ->
  IsAlpha (A:=itv) (zic_cell raw opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2 p1)
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (zic_piece_gamma (mk_cong r1 m1 Hm1) p1)).
Proof.
  move=> Hun Hag Hff HW Hf2 Hf1 Hok2 Hok1 Hx2 Hx1.
  rewrite /zic_cell; cbv zeta. case: ifP => Hv; last first.
  { move: (Hok2) (Hok1) => [_ [B2 [_ [D2 [E2 _]]]]] [_ [B1 [_ [D1 [E1 _]]]]].
    apply: (is_alpha_set_equiv _ _ _
              (collecting_binary_forward_proper opZ _ _
                 (zic_piece_cong_gamma r2 m2 Hm2 p2 D2) _ _
                 (zic_piece_cong_gamma r1 m1 Hm1 p1 D1))).
    have [r2' [m2' [Hm2' [Ec2 [L2 [H2 F2]]]]]] :=
      zic_piece_cong_shape r2 m2 Hm2 p2 D2 E2 Hf2.
    have [r1' [m1' [Hm1' [Ec1 [L1 [H1 F1]]]]]] :=
      zic_piece_cong_shape r1 m1 Hm1 p1 D1 E1 Hf1.
    rewrite Ec2 Ec1 in Hv *.
    apply/is_alpha_iff_best_abstraction.
    exact: (Hun (fst p2) (snd p2) r2' m2' Hm2' (fst p1) (snd p1) r1' m1' Hm1'
              B2 L2 H2 B1 L1 H1 F2 F1 Hv). }
  have Hsf := zic_piece_sfits W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hok2 Hok1.
  rewrite (zic_cellE opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1 Hag Hff HW Hok2 Hok1).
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
    move=> p [G1 [G2 [G3 [G4 [G5 G6]]]]]; rewrite /zic_piece_ok;
    repeat split => //; lia.
Qed.

(** * The inner join.

    One piece of the left operand against the whole right one: the right
    operand's own split, joined. Stated apart because both transfer statements
    nest it under the left split, once each. *)
Lemma zic_quadrants_over
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) (r2 m2 : Z) (Hm2 : 0 <= m2) (p2 : Z * Z) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  l1 <= h1 ->
  zic_piece_ok W r2 m2 p2 ->
  split_all (zic_piece_ok W r1 m1) (zic_piece_ok W r1 m1) (zic_split l1 h1 r1 m1 Hm1) ->
  Overapproximates (A:=itv)
    (split_join ZInterval.join
       (zic_cell raw opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2) (zic_cell raw opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       ZInterval.bottom (zic_split l1 h1 r1 m1 Hm1))
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hraw Hag Hff HW Hr1l Hr1h Hlh1 Hp2 Hok1.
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
      exact: (zic_cell_over raw opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1
                Hraw Hag Hff HW Hp2 Hp1).
Qed.

Lemma zic_quadrants_is_alpha
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) (r2 m2 : Z) (Hm2 : 0 <= m2) (p2 : Z * Z) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  l1 <= h1 ->
  operand_mask_exact W (fst p2) (snd p2) (mk_cong r2 m2 Hm2) ->
  (forall lo hi, l1 <= lo -> hi <= h1 -> operand_mask_exact W lo hi (mk_cong r1 m1 Hm1)) ->
  zic_piece_ok W r2 m2 p2 ->
  split_all (zic_piece_ok W r1 m1) (zic_piece_ok W r1 m1) (zic_split l1 h1 r1 m1 Hm1) ->
  IsAlpha (A:=itv)
    (split_join ZInterval.join
       (zic_cell raw opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2) (zic_cell raw opZ op W (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) p2)
       ZInterval.bottom (zic_split l1 h1 r1 m1 Hm1))
    (collecting_binary_forward opZ
       (zic_piece_gamma (mk_cong r2 m2 Hm2) p2)
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hun Hag Hff HW Hf2 Hf1 Hr1l Hr1h Hlh1 Hx2 Hx1 Hp2 Hok1.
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
      exact: (zic_cell_is_alpha raw opZ op W r2 m2 Hm2 r1 m1 Hm1 p2 p1
                Hun Hag Hff HW Hf2 Hf1 Hp2 Hp1 Hx2 (Hx1 _ _ Q1l Q1h)).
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
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  bitop_agree opZ op -> op false false = false ->
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  bound_reduced r2 m2 (WithTop.NotTop l2) -> bound_reduced r2 m2 (WithTop.NotTop h2) ->
  bound_reduced r1 m1 (WithTop.NotTop l1) -> bound_reduced r1 m1 (WithTop.NotTop h1) ->
  zic_bitop_dp raw opZ op ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
                          ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)
    = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hraw Hag Hff Hnb2 Hnb1 Hr2l Hr2h Hr1l Hr1h Hres.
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
      exact: (zic_quadrants_over raw opZ op _ l1 h1 r1 m1 Hm1 r2 m2 Hm2 p2
                Hraw Hag Hff HW Hr1l Hr1h Hlh1 Hp2 Hok1).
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
Proof.
  exact: (zic_bitop_dp_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
            ZicBitwise.lor_raw_sound orb_agree orb_ff).
Qed.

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
Proof.
  exact: (zic_bitop_dp_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
            ZicBitwise.land_raw_sound andb_agree andb_ff).
Qed.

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
Proof.
  exact: (zic_bitop_dp_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
            ZicBitwise.lxor_raw_sound xorb_agree xorb_ff).
Qed.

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
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1)
  (j : interval) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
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
  zic_bitop_dp raw opZ op ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
                          ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)
    = Some j ->
  BestAbstraction (A:=itv) j
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).
Proof.
  move=> Hun Hag Hff Hf2 Hf1 Hnb2 Hnb1 Hx2 Hx1 Hr2l Hr2h Hr1l Hr1h Hres.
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
      exact: (zic_quadrants_is_alpha raw opZ op _ l1 h1 r1 m1 Hm1 r2 m2 Hm2 p2
                Hun Hag Hff HW Hf2 Hf1 Hr1l Hr1h Hlh1 (Hx2 _ _ Q2l Q2h) Hx1 Hp2 Hok1).
  - exact: (zic_split_not_none l2 h2 r2 m2 Hm2 Hr2l Hr2h Hlh2).
Qed.

(** * On maximally reduced operands.

    What the API carriers hold. Every hypothesis of the statements above is a
    consequence of maximal reduction, except the fragment. *)

(** A finite operand is a non-empty interval whose bounds are members. *)
Lemma maximally_reduced_dp_operand (l h : Z) (c : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l, WithTop.NotTop h), c) ->
  non_bottom (WithTop.NotTop l, WithTop.NotTop h)
  /\ l ∈ γ[cong_ad] c /\ h ∈ γ[cong_ad] c.
Proof.
  move=> Hmr.
  have [Hli Hlc] : l ∈ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), c)
    by apply: (maximally_reduced_low_member _ l Hmr eq_refl).
  have [_ Hhc] : h ∈ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), c)
    by apply: (maximally_reduced_high_member _ h Hmr eq_refl).
  have Hlh := gamma_itv_high _ _ _ Hli.
  by split.
Qed.

Lemma zic_bitop_dp_sound_mr
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (a2 a1 : rawzic) (j : interval) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  bitop_agree opZ op -> op false false = false ->
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  zic_bitop_dp raw opZ op a2 a1 = Some j ->
  Overapproximates (A:=itv) j
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  case: a2 => [[[|l2] [|h2]] [[r2 m2] Hm2]]; case: a1 => [[[|l1] [|h1]] [[r1 m1] Hm1]];
    move=> Hraw Hag Hff Hmr2 Hmr1 Hres; try discriminate Hres.
  have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ Hmr2.
  have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ Hmr1.
  exact: (zic_bitop_dp_sound raw opZ op l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 j
            Hraw Hag Hff Hnb2 Hnb1 Hl2 Hh2 Hl1 Hh1 Hres).
Qed.

(** The raw result over-approximates wherever the DP does — on maximally
    reduced operands, since the DP's soundness needs bounds on the class. *)
Lemma zic_bitop_dp_raw_sound (opZ : Z -> Z -> Z)
  (dp : ZIntervalCongruence.t -> ZIntervalCongruence.t -> option interval)
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (a2 a1 : rawzic) :
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  (forall j, dp a2 a1 = Some j ->
     Overapproximates (A:=itv) j
       (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1))) ->
  Overapproximates (A:=rawzic) (zic_bitop_dp_raw dp raw a2 a1)
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> Hraw Hdp. rewrite /zic_bitop_dp_raw.
  have Hr := Hraw a2 a1.
  case: (zic_dp_needed _ _); last exact: Hr.
  case Ed: (dp a2 a1) => [j|]; last exact: Hr.
  have Hj := Hdp j Ed.
  move: Hr. case: (raw a2 a1) => i c Hr z Hz.
  have [_ Hc] := Hr z Hz. by split; [exact: Hj | exact: Hc].
Qed.

Lemma zic_bitop_dp_raw_nonempty (opZ : Z -> Z -> Z)
  (dp : ZIntervalCongruence.t -> ZIntervalCongruence.t -> option interval)
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_bitop_dp_raw dp raw a2 a1)
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)) ->
  nonempty_pred (zic_bitop_dp_raw dp raw a2 a1).
Proof.
  move=> H2 H1 Hov.
  have [x2 Hx2] := rawzic_maximally_reduced_nonempty _ H2.
  have [x1 Hx1] := rawzic_maximally_reduced_nonempty _ H1.
  exists (opZ x2 x1). apply: Hov. by exists x2, x1.
Qed.

(** ** Bestness, on maximally reduced operands.

    The fragment is a modulus [0] or a power of two. The DP's own hypothesis
    is exactness on every sub-box at its width; maximal reduction supplies it
    for any power of two, not only those below the width, because a modulus
    beyond it leaves room for one member only. *)
(** The window's fit, on the original bounds. *)
Lemma zic_dp_fit (l2 h2 l1 h1 : Z) :
  non_bottom (WithTop.NotTop l2, WithTop.NotTop h2) ->
  non_bottom (WithTop.NotTop l1, WithTop.NotTop h1) ->
  (- pow2_nat (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                            (WithTop.NotTop l1, WithTop.NotTop h1) - 1) <= l2
   /\ h2 < pow2_nat (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                  (WithTop.NotTop l1, WithTop.NotTop h1) - 1))
  /\ (- pow2_nat (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                               (WithTop.NotTop l1, WithTop.NotTop h1) - 1) <= l1
      /\ h1 < pow2_nat (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                                     (WithTop.NotTop l1, WithTop.NotTop h1) - 1)).
Proof.
  move=> Hnb2 Hnb1.
  have Hf2 := bitw_exp_fit_l (WithTop.NotTop l2, WithTop.NotTop h2)
                             (WithTop.NotTop l1, WithTop.NotTop h1).
  have Hf1 := bitw_exp_fit_r (WithTop.NotTop l2, WithTop.NotTop h2)
                             (WithTop.NotTop l1, WithTop.NotTop h1).
  have [[Ha2l _] Hb2] := trunc_facts _ _ Hnb2 Hf2.
  have [[Hc1l _] Hd1] := trunc_facts _ _ Hnb1 Hf1.
  move: Ha2l Hb2 Hc1l Hd1. cbn [trunc_lo trunc_hi fst snd] => Ha2l Hb2 Hc1l Hd1.
  have -> : (zic_dp_width (WithTop.NotTop l2, WithTop.NotTop h2)
                          (WithTop.NotTop l1, WithTop.NotTop h1) - 1
             = bitw_exp (WithTop.NotTop l2, WithTop.NotTop h2)
                        (WithTop.NotTop l1, WithTop.NotTop h1) + 1)%nat
    by rewrite /zic_dp_width; lia.
  lia.
Qed.

Lemma operand_mask_exact_mr (W : nat) (l h r m : Z) (Hm : 0 <= m) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l, WithTop.NotTop h), mk_cong r m Hm) ->
  (0 < W)%nat -> - pow2_nat (W - 1) <= l -> h < pow2_nat (W - 1) ->
  pow2_fragment (mk_cong r m Hm) ->
  forall lo hi, l <= lo -> hi <= h -> operand_mask_exact W lo hi (mk_cong r m Hm).
Proof.
  move=> Hmr HW Hlf Hhf Hfr lo hi Hlo Hhi.
  have [Hnb [Hl Hh]] := maximally_reduced_dp_operand _ _ _ Hmr.
  have Hlh : l <= h := Hnb.
  case: (Z.eq_dec l h) => [Elh | Nlh].
  - (* one member: exact whatever the mask *)
    subst h. move=> x Hx _. have -> : x = l by lia. exact: Hl.
  - have Hd : (m | h - l).
    { have E : h - r - (l - r) = h - l by lia.
      rewrite -E. exact: Z.divide_sub_r. }
    case: Hfr => [Hm0 | [n Hn]].
    + exfalso. subst m. case: Hd => k Hk. lia.
    + case: (Nat.le_gt_cases n W) => HnW.
      * subst m. exact: operand_mask_exact_pow2.
      * exfalso.
        have HWn : pow2_nat W <= m.
        { rewrite Hn. apply: Z.divide_pos_le; first exact: pow2_nat_pos.
          apply/pow2_nat_dvd_iff_le; lia. }
        have Hle : m <= h - l by apply: Z.divide_pos_le; [lia | exact: Hd].
        have := pow2_nat_pred W HW. lia.
Qed.

(** The DP's interval is best on maximally reduced operands on the fragment. *)
Theorem zic_bitop_dp_best_mr
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (a2 a1 : rawzic) (j : interval) :
  raw_best_unneeded opZ raw ->
  bitop_agree opZ op -> op false false = false ->
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  pow2_fragment (snd a2) -> pow2_fragment (snd a1) ->
  zic_bitop_dp raw opZ op a2 a1 = Some j ->
  BestAbstraction (A:=itv) j
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  case: a2 => [[[|l2] [|h2]] [[r2 m2] Hm2]]; case: a1 => [[[|l1] [|h1]] [[r1 m1] Hm1]];
    move=> Hun Hag Hff Hmr2 Hmr1 Hf2 Hf1 Hres; try discriminate Hres.
  have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ Hmr2.
  have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ Hmr1.
  have [[F2l F2h] [F1l F1h]] := zic_dp_fit l2 h2 l1 h1 Hnb2 Hnb1.
  have HW := zic_dp_width_pos (WithTop.NotTop l2, WithTop.NotTop h2)
                              (WithTop.NotTop l1, WithTop.NotTop h1).
  apply: (zic_bitop_dp_best raw opZ op l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 j
            Hun Hag Hff Hf2 Hf1 Hnb2 Hnb1 _ _ Hl2 Hh2 Hl1 Hh1 Hres).
  - exact: (operand_mask_exact_mr _ l2 h2 r2 m2 Hm2 Hmr2 HW F2l F2h Hf2).
  - exact: (operand_mask_exact_mr _ l1 h1 r1 m1 Hm1 Hmr1 HW F1l F1h Hf1).
Qed.

(** ** Where the DP is not needed.

    There [raw]'s interval is already best: [lor_raw_itv_best_gen] makes it
    best for the operands relaxed to [2^(lor_shift m2 m1)], and on the
    fragment that relaxation moves neither operand. *)

(** A modulus [0] (on a reduced operand, a singleton) or equal to the power
    of two relaxes to it without moving γ. *)
#[local] Lemma relax_gamma (l h r m : Z) (Hm : 0 <= m) (k : nat) :
  l <= h -> (m | l - r) -> (m | h - r) -> m = 0 \/ m = pow2_nat k ->
  γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), mk_cong r (pow2_nat k) (pow2_nat_nonneg k))
  ⊆⊇ γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), mk_cong r m Hm).
Proof.
  move=> Hlh Hl Hh Hm'. apply/propset_equiv_iff => z. rewrite !gamma_finE.
  case: Hm' => E.
  - subst m. have El : l - r = 0 by apply: Z.divide_0_l.
    have Eh : h - r = 0 by apply: Z.divide_0_l.
    split => -[Hb _]; split => //; have -> : z - r = 0 by lia.
    all: exact: Z.divide_0_r.
  - by rewrite -E.
Qed.

(** On the fragment, an unneeded DP means each modulus is [0] or the shift's
    power of two. *)
Lemma zic_dp_unneeded_shift (r2 m2 r1 m1 : Z) (Hm2 : 0 <= m2) (Hm1 : 0 <= m1) :
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  zic_dp_valuations_differ (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) = false ->
  (m2 = 0 \/ m2 = pow2_nat (lor_shift m2 m1))
  /\ (m1 = 0 \/ m1 = pow2_nat (lor_shift m2 m1)).
Proof.
  rewrite /zic_dp_valuations_differ /pow2_fragment. cbn [proj1_sig snd mk_cong].
  move=> Hf2 Hf1 Hg.
  have Hshift : forall n, Z.gcd m2 m1 = pow2_nat n -> pow2_nat (lor_shift m2 m1) = pow2_nat n.
  { move=> n Hgn.
    have Hpos : 0 < Z.gcd m2 m1 by rewrite Hgn; exact: pow2_nat_pos.
    rewrite (ZicBitwise.lor_shift_E _ _ Hpos) Hgn. exact: low_mask_pow2_id. }
  case: Hf2 => [E2 | [n2 E2]]; case: Hf1 => [E1 | [n1 E1]].
  - by split; left.
  - have Hgn : Z.gcd m2 m1 = pow2_nat n1.
    { rewrite E2 E1 Z.gcd_0_l. apply: Z.abs_eq. exact: pow2_nat_nonneg. }
    split; first by left.
    right. rewrite (Hshift n1 Hgn). exact: E1.
  - have Hgn : Z.gcd m2 m1 = pow2_nat n2.
    { rewrite E2 E1 Z.gcd_0_r. apply: Z.abs_eq. exact: pow2_nat_nonneg. }
    split; last by left.
    right. rewrite (Hshift n2 Hgn). exact: E2.
  - have Hn2 : (m2 =? 0) = false
      by apply/Z.eqb_neq; rewrite E2; have := pow2_nat_pos n2; lia.
    have Hn1 : (m1 =? 0) = false
      by apply/Z.eqb_neq; rewrite E1; have := pow2_nat_pos n1; lia.
    rewrite Hn2 Hn1 /= in Hg.
    have Em : m2 = m1.
    { move: Hg. rewrite E2 E1 !low_mask_pow2_id.
      by case: Z.eqb_spec. }
    have Hgn : Z.gcd m2 m1 = pow2_nat n2.
    { rewrite -Em Z.gcd_diag E2. apply: Z.abs_eq. exact: pow2_nat_nonneg. }
    split; right; rewrite (Hshift n2 Hgn); [exact: E2 | rewrite -Em; exact: E2].
Qed.

(** [raw]'s interval is best where the DP is not needed, given its bestness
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
          (γ[rawzic] (i2, mk_cong r2 (pow2_nat (lor_shift m2 m1))
                            (pow2_nat_nonneg (lor_shift m2 m1))))
          (γ[rawzic] (i1, mk_cong r1 (pow2_nat (lor_shift m2 m1))
                            (pow2_nat_nonneg (lor_shift m2 m1)))))) :
  raw_best_unneeded opZ raw.
Proof.
  move=> l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 Hlh2 Hl2 Hh2 Hlh1 Hl1 Hh1 Hf2 Hf1 Hg.
  have [E2 E1] := zic_dp_unneeded_shift _ _ _ _ Hm2 Hm1 Hf2 Hf1 Hg.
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
    move/gamma_finE: Hx2 => [Hb2 Hd2]. move/gamma_finE: Hx1 => [Hb1 Hd1].
    exists (Z.lnot x2), (Z.lnot x1). split; [|split].
    + apply/gamma_finE. split; first by rewrite Zlnot_alt; rewrite !Zlnot_alt in Hb2; lia.
      have := Hneg _ _ _ Hd2. by rewrite !Zlnot_involutive.
    + apply/gamma_finE. split; first by rewrite Zlnot_alt; rewrite !Zlnot_alt in Hb1; lia.
      have := Hneg _ _ _ Hd1. by rewrite !Zlnot_involutive.
    + by rewrite -lnot_lor Ez Zlnot_involutive.
  - move=> [y2 [y1 [Hy2 [Hy1 Ez]]]].
    move/gamma_finE: Hy2 => [Hb2 Hd2]. move/gamma_finE: Hy1 => [Hb1 Hd1].
    exists (Z.lnot y2), (Z.lnot y1). split; [|split].
    + apply/gamma_finE. split; first by rewrite !Zlnot_alt; lia.
      exact: Hneg.
    + apply/gamma_finE. split; first by rewrite !Zlnot_alt; lia.
      exact: Hneg.
    + by rewrite -lnot_land Ez.
Qed.

(** The interval of the landed result: [reduce_ne] moves it down and keeps the
    set, so it stays best. Where the DP is not needed, [raw]'s interval is
    the one. *)
Theorem zic_bitop_dp_raw_itv_best (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (a2 a1 : rawzic) (j : interval) :
  bitop_agree opZ op -> op false false = false ->
  binary_overapproximation rawzic rawzic rawzic raw (collecting_binary_forward opZ) ->
  raw_best_unneeded opZ raw ->
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  pow2_fragment (snd a2) -> pow2_fragment (snd a1) ->
  zic_bitop_dp raw opZ op a2 a1 = Some j ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_bitop_dp_raw (zic_bitop_dp raw opZ op) raw a2 a1)))
    (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> Hag Hff Hraw Hun H2 H1 Hf2 Hf1 Hres.
  have Hunneeded : zic_dp_needed a2 a1 = false ->
    BestAbstraction (A:=itv) (fst (raw a2 a1))
      (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
  { move: Hres H2 H1 Hf2 Hf1.
    case: a2 => [[[|l2] [|h2]] [[r2 m2] Hm2]]; case: a1 => [[[|l1] [|h1]] [[r1 m1] Hm1]];
      move=> Hres H2 H1 Hf2 Hf1; try discriminate Hres.
    have [Hnb2 [Hl2 Hh2]] := maximally_reduced_dp_operand _ _ _ H2.
    have [Hnb1 [Hl1 Hh1]] := maximally_reduced_dp_operand _ _ _ H1.
    move=> /norP [/norP [/negbTE Hv _] _].
    exact: (Hun l2 h2 r2 m2 Hm2 l1 h1 r1 m1 Hm1 Hnb2 Hl2 Hh2 Hnb1 Hl1 Hh1 Hf2 Hf1 Hv). }
  have Hov := zic_bitop_dp_raw_sound opZ (zic_bitop_dp raw opZ op) raw a2 a1 Hraw
                (fun j' => zic_bitop_dp_sound_mr raw opZ op a2 a1 j' Hraw Hag Hff H2 H1).
  have Hne := zic_bitop_dp_raw_nonempty opZ _ _ a2 a1 H2 H1 Hov.
  have Hbest : BestAbstraction (A:=itv)
                 (fst (zic_bitop_dp_raw (zic_bitop_dp raw opZ op) raw a2 a1))
                 (collecting_binary_forward opZ (γ[rawzic] a2) (γ[rawzic] a1)).
  { rewrite /zic_bitop_dp_raw.
    case Eg: (zic_dp_needed _ _); last exact: Hunneeded.
    rewrite Hres.
    exact: zic_bitop_dp_best_mr raw opZ op a2 a1 j Hun Hag Hff H2 H1 Hf2 Hf1 Hres. }
  have Hfst : forall p p' : rawzic, p' ⊑[rawzic] p -> fst p' ⊑[itv] fst p
    by move=> [? ?] [? ?] [].
  have Hmem : forall (p : rawzic) z, z ∈ γ[rawzic] p -> z ∈ γ[itv] (fst p)
    by move=> [? ?] z [].
  apply: (best_abstraction_below Hbest).
  - exact: Hfst (reduce_ne_refines _ Hne).
  - move=> z Hz. apply: Hmem. exact: (proj2 (reduce_ne_preserves_gamma _ Hne) z (Hov z Hz)).
Qed.

(** ** The three operations. *)

Lemma zic_lor_dp_raw_sound (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_lor_dp_raw a2 a1)
    (collecting_binary_forward Z.lor (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> H2 H1. apply: (zic_bitop_dp_raw_sound _ _ _ _ _ ZicBitwise.lor_raw_sound).
  move=> j. exact: (zic_bitop_dp_sound_mr _ _ _ _ _ j ZicBitwise.lor_raw_sound orb_agree orb_ff H2 H1).
Qed.

Lemma zic_land_dp_raw_sound (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_land_dp_raw a2 a1)
    (collecting_binary_forward Z.land (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> H2 H1. apply: (zic_bitop_dp_raw_sound _ _ _ _ _ ZicBitwise.land_raw_sound).
  move=> j. exact: (zic_bitop_dp_sound_mr _ _ _ _ _ j ZicBitwise.land_raw_sound andb_agree andb_ff H2 H1).
Qed.

Lemma zic_lxor_dp_raw_sound (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  Overapproximates (A:=rawzic) (zic_lxor_dp_raw a2 a1)
    (collecting_binary_forward Z.lxor (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> H2 H1. apply: (zic_bitop_dp_raw_sound _ _ _ _ _ ZicBitwise.lxor_raw_sound).
  move=> j. exact: (zic_bitop_dp_sound_mr _ _ _ _ _ j ZicBitwise.lxor_raw_sound xorb_agree xorb_ff H2 H1).
Qed.

Lemma zic_lor_dp_raw_nonempty (a2 a1 : rawzic)
  (H2 : MaximallyReduced (A:=rawzic) a2) (H1 : MaximallyReduced (A:=rawzic) a1) :
  nonempty_pred (zic_lor_dp_raw a2 a1).
Proof. exact: (zic_bitop_dp_raw_nonempty _ _ _ _ _ H2 H1 (zic_lor_dp_raw_sound _ _ H2 H1)). Qed.

Lemma zic_land_dp_raw_nonempty (a2 a1 : rawzic)
  (H2 : MaximallyReduced (A:=rawzic) a2) (H1 : MaximallyReduced (A:=rawzic) a1) :
  nonempty_pred (zic_land_dp_raw a2 a1).
Proof. exact: (zic_bitop_dp_raw_nonempty _ _ _ _ _ H2 H1 (zic_land_dp_raw_sound _ _ H2 H1)). Qed.

Lemma zic_lxor_dp_raw_nonempty (a2 a1 : rawzic)
  (H2 : MaximallyReduced (A:=rawzic) a2) (H1 : MaximallyReduced (A:=rawzic) a1) :
  nonempty_pred (zic_lxor_dp_raw a2 a1).
Proof. exact: (zic_bitop_dp_raw_nonempty _ _ _ _ _ H2 H1 (zic_lxor_dp_raw_sound _ _ H2 H1)). Qed.

(** Best on the fragment, finite bounds being where the DP answers. *)
Corollary zic_lor_dp_itv_best (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_lor_dp_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                                    ((WithTop.NotTop l1, WithTop.NotTop h1), c1))))
    (collecting_binary_forward Z.lor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1))).
Proof.
  move=> H2 H1 Hf2 Hf1.
  exact: (zic_bitop_dp_raw_itv_best _ _ _ _ _ _ orb_agree orb_ff
            ZicBitwise.lor_raw_sound
            (raw_itv_best_unneeded _ _ ZicBitwise.lor_raw_itv_best_gen)
            H2 H1 Hf2 Hf1 eq_refl).
Qed.

Corollary zic_land_dp_itv_best (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_land_dp_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                                     ((WithTop.NotTop l1, WithTop.NotTop h1), c1))))
    (collecting_binary_forward Z.land
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1))).
Proof.
  move=> H2 H1 Hf2 Hf1.
  exact: (zic_bitop_dp_raw_itv_best _ _ _ _ _ _ andb_agree andb_ff
            ZicBitwise.land_raw_sound
            land_raw_itv_best_unneeded
            H2 H1 Hf2 Hf1 eq_refl).
Qed.

Corollary zic_lxor_dp_itv_best (l2 h2 : Z) (c2 : zcongruence) (l1 h1 : Z) (c1 : zcongruence) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l2, WithTop.NotTop h2), c2) ->
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l1, WithTop.NotTop h1), c1) ->
  pow2_fragment c2 -> pow2_fragment c1 ->
  BestAbstraction (A:=itv)
    (fst (reduce_ne (zic_lxor_dp_raw ((WithTop.NotTop l2, WithTop.NotTop h2), c2)
                                     ((WithTop.NotTop l1, WithTop.NotTop h1), c1))))
    (collecting_binary_forward Z.lxor
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), c2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), c1))).
Proof.
  move=> H2 H1 Hf2 Hf1.
  exact: (zic_bitop_dp_raw_itv_best _ _ _ _ _ _ xorb_agree xorb_ff
            ZicBitwise.lxor_raw_sound
            (raw_itv_best_unneeded _ _ ZicBitwise.lxor_raw_itv_best_gen)
            H2 H1 Hf2 Hf1 eq_refl).
Qed.
