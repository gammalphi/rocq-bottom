(** * BitwiseForwardTheory.v - signed windows for the forward digit DP.

    [UnsignedBitwiseForwardTheory.v] proves the DP best on a _non-negative
    box_. This file takes it to signed windows, and the shape is the one
    [ZInterval/BitwiseTheory.v] established for the closed-form scans: encode
    a quadrant into [2 ^ W] residues, split each operand at zero, join. All of
    that machinery is reused — [covers], [collecting_split0_l] / [_r],
    [qoff_interval] and the truncation lemmas are stated about intervals, not
    about [Z.lor], and none of it is duplicated here.

    One thing does get shorter. The scans need an offset rule per operation
    ([Z.max] for [Z.lor], [Z.min] for [Z.land], [Z.lxor] for [Z.lxor]); the DP
    needs one rule, [ooff], because inside a quadrant every bit at or above
    [W - 1] is the operand's sign and so the result's sign is [op] of the two.
    The three shipped rules are that formula at three truth tables.

    [Top] is not here. A window is finite by construction, and the domains
    that run this DP widen an infinite bound to ⊤ rather than truncating it;
    the equality with the shipped [interval_lor] that would carry the [Top]
    layer across was proved and then dropped, because at [Top] the DP computes
    what the scans compute and nothing more. *)

From Stdlib Require Import Bool ZArith Lia List.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination BoundAbstraction
  Primitives ZTheory
  ZInterval ZIntervalTheory
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZInterval.BitwiseTheory
  Transfer_function.ZInterval.BitAutomatonOps
  Transfer_function.ZInterval.BitAutomatonTheory
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardTheory.

Open Scope Z_scope.

(** * A signed window from its bits.

    The signed counterpart of [bits_above_window]: what makes a value fit in
    [[-2^k, 2^k)] is that all its bits from [k] up agree, and that common bit
    is its sign. Both directions are used — one to bound [opZ x y], the other
    to read its sign off the table. *)

Lemma z_bits_const (b : bool) (u : Z) :
  (forall n, 0 <= n -> Z.testbit u n = b) -> u = (if b then -1 else 0).
Proof.
  case: b => H; apply: Z.bits_inj' => n Hn; rewrite (H n Hn).
  - by rewrite (Z.bits_m1 _ Hn).
  - by rewrite Z.bits_0.
Qed.

Lemma fits_of_bits_const (k : nat) (v : Z) (b : bool) :
  (forall n, Z.of_nat k <= n -> Z.testbit v n = b) ->
  - pow2_nat k <= v < pow2_nat k.
Proof.
  move=> H.
  have Hk : 0 <= Z.of_nat k by lia.
  have Hp : 0 < pow2_nat k := pow2_nat_pos k.
  have Hq : v / 2 ^ Z.of_nat k = (if b then -1 else 0).
  { apply: z_bits_const => n Hn.
    rewrite (Z.div_pow2_bits v (Z.of_nat k) n Hk Hn). apply: H. lia. }
  have Hm := Z.mod_pos_bound v (2 ^ Z.of_nat k) (ltac:(rewrite /pow2_nat in Hp; lia)).
  have He := Z_div_mod_eq_full v (2 ^ Z.of_nat k).
  rewrite Hq in He. clear H Hq. rewrite /pow2_nat. case: b He => He; lia.
Qed.

Lemma sign_bits_high (k v n : Z) :
  - 2 ^ k <= v < 2 ^ k -> 0 <= k -> k <= n -> Z.testbit v n = (v <? 0).
Proof.
  move=> Hv Hk Hn.
  case: (Z.ltb_spec v 0) => Hs.
  - have Hu : 0 <= Z.lnot v < 2 ^ k by rewrite Zlnot_alt; lia.
    have := bits_above_window k (Z.lnot v) n Hk Hu Hn.
    rewrite (Z.lnot_spec v n (ltac:(lia))). by case: (Z.testbit v n).
  - exact: (bits_above_window k v n Hk (ltac:(lia)) Hn).
Qed.

(** * One offset rule for every truth table.

    The section variables are the truth table and its two structural
    hypotheses; every statement below is generic in them and the three
    operations instantiate at the end. *)

Section Bitop_sign.

  Variables (opZ : Z -> Z -> Z) (op : bool -> bool -> bool).
  Hypothesis Hag : bitop_agree opZ op.
  Hypothesis Hff : op false false = false.

  (** The result stays representable. Where [lor_signed_range] and
      [land_signed_range] argue by De Morgan and [land_le_l], this reads the
      bits: above [W - 1] both operands are their own sign, so the result is
      constant there, and that is exactly what fits. *)
  Lemma bitop_signed_range (W : nat) (x y : Z) : (0 < W)%nat ->
    - pow2_nat (W - 1) <= x < pow2_nat (W - 1) ->
    - pow2_nat (W - 1) <= y < pow2_nat (W - 1) ->
    - pow2_nat (W - 1) <= opZ x y < pow2_nat (W - 1).
  Proof using Hag op opZ.
    move=> HW Hx Hy.
    apply: (fits_of_bits_const (W - 1) _ (op (x <? 0) (y <? 0))) => n Hn.
    have Hk : 0 <= Z.of_nat (W - 1) by lia.
    by rewrite Hag (sign_bits_high (Z.of_nat (W - 1)) x n Hx Hk Hn)
                   (sign_bits_high (Z.of_nat (W - 1)) y n Hy Hk Hn).
  Qed.

  (** The sign rule, which is the whole novelty: the result is negative
      exactly when the table says so of the two operand signs. *)
  Lemma bitop_sign (W : nat) (x y : Z) : (0 < W)%nat ->
    - pow2_nat (W - 1) <= x < pow2_nat (W - 1) ->
    - pow2_nat (W - 1) <= y < pow2_nat (W - 1) ->
    (opZ x y <? 0) = op (x <? 0) (y <? 0).
  Proof using Hag op opZ.
    move=> HW Hx Hy.
    have Hr := bitop_signed_range W x y HW Hx Hy.
    have Hk : 0 <= Z.of_nat (W - 1) by lia.
    have E0 := sign_bits_high (Z.of_nat (W - 1)) (opZ x y) (Z.of_nat (W - 1))
                 Hr Hk (Z.le_refl _).
    have E2 := sign_bits_high (Z.of_nat (W - 1)) x (Z.of_nat (W - 1))
                 Hx Hk (Z.le_refl _).
    have E1 := sign_bits_high (Z.of_nat (W - 1)) y (Z.of_nat (W - 1))
                 Hy Hk (Z.le_refl _).
    by rewrite -E0 Hag E2 E1.
  Qed.

  (** The transport identity, the generic [lor_shift_quadrant]. *)
  Lemma bitop_shift_quadrant (W : nat) (a b c d x y : Z) : (0 < W)%nat ->
    - pow2_nat (W - 1) <= a -> b < pow2_nat (W - 1) ->
    - pow2_nat (W - 1) <= c -> d < pow2_nat (W - 1) ->
    (0 <= a \/ b < 0) -> (0 <= c \/ d < 0) ->
    a <= x <= b -> c <= y <= d ->
    opZ (x + qoff W a) (y + qoff W c) = opZ x y + ooff op W a c.
  Proof using Hag Hff op opZ.
    move=> HW Ha1 Hb1 Hc1 Hd1 Ha Hc Hx Hy.
    have Hxr : - pow2_nat (W - 1) <= x < pow2_nat (W - 1) by lia.
    have Hyr : - pow2_nat (W - 1) <= y < pow2_nat (W - 1) by lia.
    have Hrr := bitop_signed_range W x y HW Hxr Hyr.
    have Esx : (x <? 0) = (a <? 0).
    { case: Ha => H.
      - have -> : (a <? 0) = false by apply/Z.ltb_ge; lia.
        apply/Z.ltb_ge; lia.
      - have -> : (a <? 0) = true by apply/Z.ltb_lt; lia.
        apply/Z.ltb_lt; lia. }
    have Esy : (y <? 0) = (c <? 0).
    { case: Hc => H.
      - have -> : (c <? 0) = false by apply/Z.ltb_ge; lia.
        apply/Z.ltb_ge; lia.
      - have -> : (c <? 0) = true by apply/Z.ltb_lt; lia.
        apply/Z.ltb_lt; lia. }
    have Hsign : op (a <? 0) (c <? 0) = (opZ x y <? 0)
      by rewrite -Esx -Esy (bitop_sign W x y HW Hxr Hyr).
    have E2 : encb W x = x mod 2 ^ Z.of_nat W := encb_mod W x HW Hxr.
    have E1 : encb W y = y mod 2 ^ Z.of_nat W := encb_mod W y HW Hyr.
    have E0 : encb W (opZ x y) = opZ x y mod 2 ^ Z.of_nat W
      := encb_mod W _ HW Hrr.
    rewrite -(encb_shift W a b x Ha Hx) -(encb_shift W c d y Hc Hy) E2 E1.
    rewrite -(bitop_mod opZ op W x y Hag Hff) -E0 /ooff /encb Hsign.
    case: (Z.leb_spec 0 (opZ x y)) => H0.
    - have -> : (opZ x y <? 0) = false by apply/Z.ltb_ge; lia.
      lia.
    - have -> : (opZ x y <? 0) = true by apply/Z.ltb_lt; lia.
      lia.
  Qed.

End Bitop_sign.

(** * [covers], with an empty answer.

    [BitwiseTheory.covers] says "these two values are in the set and bracket
    it". The DP can also answer that there is nothing to bracket — a scan over
    an interval never can, but a mask can empty a window — so every statement
    below is about [ocovers], which is [covers] on [Some] and emptiness on
    [None]. *)
Definition ocovers (o : option (Z * Z)) (S : ℘ Z) : Prop :=
  match o with
  | Some (lo, hi) => covers lo hi S
  | None => forall z, ~ (z ∈ S)
  end.

Lemma ocovers_equiv (o : option (Z * Z)) (S S' : ℘ Z) :
  S ⊆⊇ S' -> ocovers o S -> ocovers o S'.
Proof.
  move=> HE. case: o => [[lo hi] |] /=; first exact: (covers_equiv _ _ _ _ HE).
  move: HE => [_ Hb] H z Hz. exact: (H z (Hb z Hz)).
Qed.

(** The join, and the only place the [None]s interact: a half that is empty
    contributes nothing and the other half's witnesses still bracket the
    union. *)
Lemma ocovers_join (o2 o1 : option (Z * Z)) (S S2 S1 : ℘ Z) :
  S ⊆⊇ {[ z | z ∈ S2 \/ z ∈ S1 ]} ->
  ocovers o2 S2 -> ocovers o1 S1 -> ocovers (fopt_join o2 o1) S.
Proof.
  move=> HS H2 H1. case: o2 H2 => [[l2 h2] |] H2 /=; case: o1 H1 => [[l1 h1] |] H1 /=.
  - exact: (covers_split _ _ _ _ _ _ _ HS H2 H1).
  - apply: (ocovers_equiv (Some (l2, h2)) S2) => //.
    split=> z Hz; [ apply/(proj2 HS); unfold_set; by left
                  | by move: (proj1 HS z Hz); unfold_set => -[|/H1] ].
  - apply: (ocovers_equiv (Some (l1, h1)) S1) => //.
    split=> z Hz; [ apply/(proj2 HS); unfold_set; by right
                  | by move: (proj1 HS z Hz); unfold_set => -[/H2|] ].
  - move=> z Hz. move: (proj1 HS z Hz); unfold_set => -[/H2|/H1] //.
Qed.

(** * Encoding a quadrant.

    The masks survive the encoding untouched: adding [2 ^ W] changes no bit
    below [W], and [kb_val W] reads no other. That is why [fwin_enc] copies
    them rather than shifting them, and it is the reason the sign layer costs
    the known-bits component nothing. *)

Lemma testbit_nat_add_pow2 (W : nat) (c : Z) (k : nat) : (k < W)%nat ->
  testbit_nat (c + pow2_nat W) k = testbit_nat c k.
Proof.
  move=> Hk.
  have HA : Z.testbit ((c + pow2_nat W) mod 2 ^ Z.of_nat W) (Z.of_nat k)
          = Z.testbit (c + pow2_nat W) (Z.of_nat k)
    by apply: Z.mod_pow2_bits_low; lia.
  have HB : Z.testbit (c mod 2 ^ Z.of_nat W) (Z.of_nat k)
          = Z.testbit c (Z.of_nat k)
    by apply: Z.mod_pow2_bits_low; lia.
  have HE : c + pow2_nat W = c + 1 * 2 ^ Z.of_nat W by rewrite /pow2_nat; lia.
  have HM : (c + pow2_nat W) mod 2 ^ Z.of_nat W = c mod 2 ^ Z.of_nat W
    by rewrite HE Z_mod_plus_full.
  by rewrite /testbit_nat -HA -HB HM.
Qed.

Lemma kb_val_qoff (W : nat) (may mst c q : Z) :
  (q = 0 \/ q = pow2_nat W) ->
  (kb_val W may mst (c + q) <-> kb_val W may mst c).
Proof.
  case=> ->.
  - by have -> : c + 0 = c by lia.
  - split=> H k Hk; have := H k Hk;
      by rewrite (testbit_nat_add_pow2 W c k Hk).
Qed.

Definition fwin_sfits (W : nat) (w : FWin) : Prop :=
  - pow2_nat (W - 1) <= fw_lo2 w <= fw_hi2 w /\ fw_hi2 w < pow2_nat (W - 1) /\
  - pow2_nat (W - 1) <= fw_lo1 w <= fw_hi1 w /\ fw_hi1 w < pow2_nat (W - 1).

Definition fwin_quadrant (w : FWin) : Prop :=
  (0 <= fw_lo2 w \/ fw_hi2 w < 0) /\ (0 <= fw_lo1 w \/ fw_hi1 w < 0).

Lemma qoff_cases (W : nat) (a : Z) : qoff W a = 0 \/ qoff W a = pow2_nat W.
Proof. rewrite /qoff. by case: (Z.leb_spec 0 a) => _; [left | right]. Qed.

Lemma fwin_enc_fits (W : nat) (w : FWin) : (0 < W)%nat ->
  fwin_sfits W w -> fwin_quadrant w -> fwin_fits (fwin_enc W w) W.
Proof.
  move=> HW [S2 [S2' [S1 S1']]] [Q2 Q1].
  have [A2 B2] := qoff_interval W (fw_lo2 w) (fw_hi2 w) HW S2 S2' Q2.
  have [A1 B1] := qoff_interval W (fw_lo1 w) (fw_hi1 w) HW S1 S1' Q1.
  rewrite /fwin_fits /fwin_enc /= /pow2_nat in A2 B2 A1 B1 *. by repeat split; lia.
Qed.

(** The bridge: the encoded window's solutions are the original's, translated
    by the one offset. *)
Lemma fwin_solutions_enc (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (W : nat) (w : FWin) (v : Z) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  fwin_sfits W w -> fwin_quadrant w ->
  (fwin_solutions opZ W (fwin_enc W w) v
   <-> exists u, fwin_solutions opZ W w u
                 /\ v = u + ooff op W (fw_lo2 w) (fw_lo1 w)).
Proof.
  move=> Hag Hff HW Hfit Hq.
  move: (Hfit) => [S2 [S2' [S1 S1']]]. move: (Hq) => [Q2 Q1].
  have Hq2 := qoff_cases W (fw_lo2 w). have Hq1 := qoff_cases W (fw_lo1 w).
  rewrite /fwin_solutions /fwin_enc /=. split.
  - move=> [c2 [c1 [[Hb2 Hk2] [[Hb1 Hk1] Hv]]]].
    have Hx : fw_lo2 w <= c2 - qoff W (fw_lo2 w) <= fw_hi2 w by lia.
    have Hy : fw_lo1 w <= c1 - qoff W (fw_lo1 w) <= fw_hi1 w by lia.
    have Kx : kb_val W (fw_may2 w) (fw_mst2 w) (c2 - qoff W (fw_lo2 w)).
    { apply: (proj1 (kb_val_qoff W _ _ (c2 - qoff W (fw_lo2 w))
                       (qoff W (fw_lo2 w)) Hq2)).
      by have -> : c2 - qoff W (fw_lo2 w) + qoff W (fw_lo2 w) = c2 by lia. }
    have Ky : kb_val W (fw_may1 w) (fw_mst1 w) (c1 - qoff W (fw_lo1 w)).
    { apply: (proj1 (kb_val_qoff W _ _ (c1 - qoff W (fw_lo1 w))
                       (qoff W (fw_lo1 w)) Hq1)).
      by have -> : c1 - qoff W (fw_lo1 w) + qoff W (fw_lo1 w) = c1 by lia. }
    have Hsh := bitop_shift_quadrant opZ op Hag Hff W
                  (fw_lo2 w) (fw_hi2 w) (fw_lo1 w) (fw_hi1 w)
                  (c2 - qoff W (fw_lo2 w)) (c1 - qoff W (fw_lo1 w))
                  HW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Q2 Q1 Hx Hy.
    have E2 : c2 - qoff W (fw_lo2 w) + qoff W (fw_lo2 w) = c2 by lia.
    have E1 : c1 - qoff W (fw_lo1 w) + qoff W (fw_lo1 w) = c1 by lia.
    rewrite E2 E1 in Hsh.
    exists (opZ (c2 - qoff W (fw_lo2 w)) (c1 - qoff W (fw_lo1 w))). split; last lia.
    by exists (c2 - qoff W (fw_lo2 w)), (c1 - qoff W (fw_lo1 w)).
  - move=> [u [[x [y [[Hb2 Hk2] [[Hb1 Hk1] Hu]]]] Hv]].
    exists (x + qoff W (fw_lo2 w)), (y + qoff W (fw_lo1 w)).
    have Hsh := bitop_shift_quadrant opZ op Hag Hff W
                  (fw_lo2 w) (fw_hi2 w) (fw_lo1 w) (fw_hi1 w) x y
                  HW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Q2 Q1 Hb2 Hb1.
    repeat split; try lia.
    + exact: (proj2 (kb_val_qoff W _ _ x (qoff W (fw_lo2 w)) Hq2) Hk2).
    + exact: (proj2 (kb_val_qoff W _ _ y (qoff W (fw_lo1 w)) Hq1) Hk1).
Qed.

(** One quadrant: the DP's answer, decoded, brackets the signed image. *)
Theorem bitop_forward_q_ocovers
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  fwin_sfits W w -> fwin_quadrant w ->
  ocovers (bitop_forward_q op W w)
    (collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w)).
Proof.
  move=> Hag Hff HW Hfit Hq.
  have Hef := fwin_enc_fits W w HW Hfit Hq.
  rewrite /bitop_forward_q /bitop_forward_decode.
  case E: (bitop_forward op W (fwin_enc W w)) => [[lo hi] |].
  - have [Hlo [Hhi Hbd]] :=
      bitop_forward_spec opZ op W (fwin_enc W w) lo hi Hag Hff Hef E.
    have [ulo [Hulo Elo]] :=
      proj1 (fwin_solutions_enc opZ op W w lo Hag Hff HW Hfit Hq) Hlo.
    have [uhi [Huhi Ehi]] :=
      proj1 (fwin_solutions_enc opZ op W w hi Hag Hff HW Hfit Hq) Hhi.
    rewrite /ocovers /= /covers; split; [| split].
    + have -> : lo - ooff op W (fw_lo2 w) (fw_lo1 w) = ulo by lia.
      exact: (proj1 (fwin_solutions_collectingE opZ W w ulo) Hulo).
    + have -> : hi - ooff op W (fw_lo2 w) (fw_lo1 w) = uhi by lia.
      exact: (proj1 (fwin_solutions_collectingE opZ W w uhi) Huhi).
    + move=> z Hz.
      have Hs := proj2 (fwin_solutions_collectingE opZ W w z) Hz.
      have Hz' : fwin_solutions opZ W (fwin_enc W w)
                   (z + ooff op W (fw_lo2 w) (fw_lo1 w))
        by apply/(fwin_solutions_enc opZ op W w _ Hag Hff HW Hfit Hq); exists z.
      have := Hbd _ Hz'. lia.
  - have Hno := bitop_forward_spec_none opZ op W (fwin_enc W w) Hag Hff Hef E.
    move=> z Hz.
    have Hs := proj2 (fwin_solutions_collectingE opZ W w z) Hz.
    apply: (Hno (z + ooff op W (fw_lo2 w) (fw_lo1 w))).
    by apply/(fwin_solutions_enc opZ op W w _ Hag Hff HW Hfit Hq); exists z.
Qed.

(** * Splitting an operand at zero.

    The masked counterpart of [collecting_split0_l] / [_r]: the masks are
    untouched by the split, so only the bounds move. *)

Lemma fwin_collecting_split0_1 (opZ : Z -> Z -> Z) (W : nat) (w : FWin) :
  fw_lo1 w < 0 -> 0 <= fw_hi1 w ->
  collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w)
  ⊆⊇ {[ z | z ∈ collecting_binary_forward opZ (fwin_operand2 W w)
                  (fwin_operand1 W (fwin_seg1 (fw_lo1 w) (-1) w))
          \/ z ∈ collecting_binary_forward opZ (fwin_operand2 W w)
                  (fwin_operand1 W (fwin_seg1 0 (fw_hi1 w) w)) ]}.
Proof.
  move=> Hlo Hhi. rewrite /fwin_operand1 /fwin_operand2 /fwin_seg1 /=.
  unfold_set_equiv => z; unfold_set; split.
  - move=> [c2 [c1 [[Hb2 Hk2] [[Hb1 Hk1] Hz]]]].
    case: (Z.le_gt_cases 0 c1) => Hc; [right | left];
      exists c2, c1; repeat split; solve [lia | assumption].
  - move=> [H|H]; move: H => [c2 [c1 [[Hb2 Hk2] [[Hb1 Hk1] Hz]]]];
      exists c2, c1; repeat split; solve [lia | assumption].
Qed.

Lemma fwin_collecting_split0_2 (opZ : Z -> Z -> Z) (W : nat) (w : FWin) :
  fw_lo2 w < 0 -> 0 <= fw_hi2 w ->
  collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w)
  ⊆⊇ {[ z | z ∈ collecting_binary_forward opZ
                  (fwin_operand2 W (fwin_seg2 (fw_lo2 w) (-1) w))
                  (fwin_operand1 W w)
          \/ z ∈ collecting_binary_forward opZ
                  (fwin_operand2 W (fwin_seg2 0 (fw_hi2 w) w))
                  (fwin_operand1 W w) ]}.
Proof.
  move=> Hlo Hhi. rewrite /fwin_operand1 /fwin_operand2 /fwin_seg2 /=.
  unfold_set_equiv => z; unfold_set; split.
  - move=> [c2 [c1 [[Hb2 Hk2] [[Hb1 Hk1] Hz]]]].
    case: (Z.le_gt_cases 0 c2) => Hc; [right | left];
      exists c2, c1; repeat split; solve [lia | assumption].
  - move=> [H|H]; move: H => [c2 [c1 [[Hb2 Hk2] [[Hb1 Hk1] Hz]]]];
      exists c2, c1; repeat split; solve [lia | assumption].
Qed.

Lemma fwin_sfits_seg1 (W : nat) (w : FWin) (lo hi : Z) :
  fwin_sfits W w -> - pow2_nat (W - 1) <= lo <= hi -> hi < pow2_nat (W - 1) ->
  fwin_sfits W (fwin_seg1 lo hi w).
Proof.
  move=> [A [B [C D]]] H1 H2. rewrite /fwin_sfits /fwin_seg1 /=.
  by repeat split; lia.
Qed.

Lemma fwin_sfits_seg2 (W : nat) (w : FWin) (lo hi : Z) :
  fwin_sfits W w -> - pow2_nat (W - 1) <= lo <= hi -> hi < pow2_nat (W - 1) ->
  fwin_sfits W (fwin_seg2 lo hi w).
Proof.
  move=> [A [B [C D]]] H1 H2. rewrite /fwin_sfits /fwin_seg2 /=.
  by repeat split; lia.
Qed.

(** Right operand split; the left is already of constant sign. *)
Theorem fsplit_r_ocovers
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  fwin_sfits W w -> (0 <= fw_lo2 w \/ fw_hi2 w < 0) ->
  ocovers (fsplit_r (bitop_forward_q op) W w)
    (collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w)).
Proof.
  move=> Hag Hff HW Hfit Q2.
  move: (Hfit) => [A2 [B2 [A1 B1]]].
  have Hp : 0 < pow2_nat (W - 1) := pow2_nat_pos (W - 1).
  rewrite /fsplit_r.
  case: (Z.ltb_spec (fw_hi1 w) 0) => Hd0.
  { have Hq : fwin_quadrant w by split; [exact: Q2 | right; lia].
    exact: (bitop_forward_q_ocovers opZ op W w Hag Hff HW Hfit Hq). }
  case: (Z.leb_spec 0 (fw_lo1 w)) => Hc0.
  { have Hq : fwin_quadrant w by split; [exact: Q2 | left; lia].
    exact: (bitop_forward_q_ocovers opZ op W w Hag Hff HW Hfit Hq). }
  have Hsn : fwin_sfits W (fwin_seg1 (fw_lo1 w) (-1) w)
    by apply: fwin_sfits_seg1 => //; lia.
  have Hsp : fwin_sfits W (fwin_seg1 0 (fw_hi1 w) w)
    by apply: fwin_sfits_seg1 => //; lia.
  have Hqn : fwin_quadrant (fwin_seg1 (fw_lo1 w) (-1) w)
    by rewrite /fwin_quadrant /fwin_seg1 /=; split; [exact: Q2 | right; lia].
  have Hqp : fwin_quadrant (fwin_seg1 0 (fw_hi1 w) w)
    by rewrite /fwin_quadrant /fwin_seg1 /=; split; [exact: Q2 | left; lia].
  apply: (ocovers_join _ _ _ _ _
            (fwin_collecting_split0_1 opZ W w ltac:(lia) ltac:(lia))).
  - exact: (bitop_forward_q_ocovers opZ op W _ Hag Hff HW Hsn Hqn).
  - exact: (bitop_forward_q_ocovers opZ op W _ Hag Hff HW Hsp Hqp).
Qed.

(** Left operand split: the finite signed case, complete. *)
Theorem bitop_forward_fin_ocovers
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  fwin_sfits W w ->
  ocovers (bitop_forward_fin op W w)
    (collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w)).
Proof.
  move=> Hag Hff HW Hfit.
  move: (Hfit) => [A2 [B2 [A1 B1]]].
  have Hp : 0 < pow2_nat (W - 1) := pow2_nat_pos (W - 1).
  rewrite /bitop_forward_fin /fsplit_fin.
  case: (Z.ltb_spec (fw_hi2 w) 0) => Hb0.
  { apply: (fsplit_r_ocovers opZ op W w Hag Hff HW Hfit). right. lia. }
  case: (Z.leb_spec 0 (fw_lo2 w)) => Ha0.
  { apply: (fsplit_r_ocovers opZ op W w Hag Hff HW Hfit). left. lia. }
  have Hsn : fwin_sfits W (fwin_seg2 (fw_lo2 w) (-1) w)
    by apply: fwin_sfits_seg2 => //; lia.
  have Hsp : fwin_sfits W (fwin_seg2 0 (fw_hi2 w) w)
    by apply: fwin_sfits_seg2 => //; lia.
  apply: (ocovers_join _ _ _ _ _
            (fwin_collecting_split0_2 opZ W w ltac:(lia) ltac:(lia))).
  - apply: (fsplit_r_ocovers opZ op W _ Hag Hff HW Hsn).
    rewrite /fwin_seg2 /=. right. lia.
  - apply: (fsplit_r_ocovers opZ op W _ Hag Hff HW Hsp).
    rewrite /fwin_seg2 /=. left. lia.
Qed.

(** * The early start survives the sign layer.

    [fwin_weff] cuts the scan at the highest bit where either operand's bounds
    differ, and the encoding does not move that bit: [qoff] adds [2 ^ W] to
    both bounds of a quadrant at once, so their common prefix is unchanged
    below [W] and extended above it. The truncation makes the cut *longer*,
    not shorter — a [Top] bound truncates to [+-2^(p+1)] while the finite
    bounds are far below it — which is exactly the case the early start exists
    for.

    So the shipped core is the early one, and the two are proved equal here.
    The obligation [bitop_forward_early_E] carries is the legality of each low
    bound; a caller with derived masks discharges it through
    [DerivedMasksTheory.bitop_forward_early_E_zic], on the reduced bounds. *)

(** The early start is the plain scan on a window that does not cross zero.
    Nothing has to be complemented to reach the negative quadrant: the
    encoding adds [2 ^ W], which changes no bit below [W] and [kb_val W] reads
    no other ([kb_val_qoff]), so the low bound's legality transports to the
    encoded window unchanged. A negative bound's skipped prefix is all ones and
    the mask accepts it for the same reason it accepts the bound itself — the
    bound is a member.

    What this does *not* reach is a sign-crossing operand. There the split
    manufactures the bound [0] for the upper half, [0] need not be a member,
    and that half can be γ-empty — the [[0,3]] against [4 mod 8] case in
    [BitopDpOps.v]'s note, where an early run reports [{0}] for an empty
    window. *)
Lemma bitop_forward_q_earlyE
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  fwin_sfits W w -> fwin_quadrant w ->
  kb_val W (fw_may2 w) (fw_mst2 w) (fw_lo2 w) ->
  kb_val W (fw_may1 w) (fw_mst1 w) (fw_lo1 w) ->
  bitop_forward_q_early opZ op W w = bitop_forward_q op W w.
Proof.
  move=> Hag Hff HW Hfit Hq K2 K1.
  have Hef := fwin_enc_fits W w HW Hfit Hq.
  have E2 : kb_val W (fw_may2 (fwin_enc W w)) (fw_mst2 (fwin_enc W w))
                     (fw_lo2 (fwin_enc W w))
    by rewrite /fwin_enc /=; apply/(kb_val_qoff W _ _ _ _ (qoff_cases W _)).
  have E1 : kb_val W (fw_may1 (fwin_enc W w)) (fw_mst1 (fwin_enc W w))
                     (fw_lo1 (fwin_enc W w))
    by rewrite /fwin_enc /=; apply/(kb_val_qoff W _ _ _ _ (qoff_cases W _)).
  rewrite /bitop_forward_q_early /bitop_forward_q /bitop_forward_decode.
  rewrite (bitop_forward_early_E opZ op W (fwin_enc W w) Hag Hff Hef
             (fun j Hj => E2 j (proj2 Hj)) (fun j Hj => E1 j (proj2 Hj))) //.
Qed.

(** Neither operand crosses zero, so [fsplit_fin] and [fsplit_r] both collapse
    to the single quadrant call and the equation above is the whole story. A
    crossing operand is not handled here and does not need to be: the domains
    that run this DP cut themselves at zero first ([Split.v]), so every window
    reaching it is sign-uniform. *)
Lemma bitop_forward_fin_earlyE
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> (0 < W)%nat ->
  fwin_sfits W w -> fwin_quadrant w ->
  kb_val W (fw_may2 w) (fw_mst2 w) (fw_lo2 w) ->
  kb_val W (fw_may1 w) (fw_mst1 w) (fw_lo1 w) ->
  bitop_forward_fin_early opZ op W w = bitop_forward_fin op W w.
Proof.
  move=> Hag Hff HW Hfit Hq K2 K1.
  have Heq := bitop_forward_q_earlyE opZ op W w Hag Hff HW Hfit Hq K2 K1.
  move: (Hq) => [Q2 Q1].
  rewrite /bitop_forward_fin_early /bitop_forward_fin /fsplit_fin /fsplit_r.
  case: (Z.ltb_spec (fw_hi2 w) 0) => Hb0;
    last case: (Z.leb_spec 0 (fw_lo2 w)) => Ha0; last by lia.
  all: by case: (Z.ltb_spec (fw_hi1 w) 0) => Hd0;
       last case: (Z.leb_spec 0 (fw_lo1 w)) => Hc0; last lia.
Qed.

