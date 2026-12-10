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
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice AbstractionCombination BoundAbstraction
  ZTheory
  ZInterval ZIntervalTheory
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZInterval.BitwiseTheory
  Transfer_function.ZInterval.BitAutomatonOps
  Transfer_function.ZInterval.BitAutomatonTheory
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardTheory.

Import UnsignedBitwiseForwardOps.Private.

Open Scope Z_scope.

(** * A signed window from its bits.

    The signed counterpart of [bits_above_window]: what makes a value fit in
    [[-2^k, 2^k)] is that all its bits from [k] up agree, and that common bit
    is its sign. Both directions are used — one to bound [opZ x y], the other
    to read its sign off the table. *)

Lemma z_bits_const (b : bool) (u : Z) :
  (forall n : InBits.t, u.[n] = b) -> u = (if b then -1 else 0).
Proof.
  case: b => H; apply: Z_testbit_ext => n; rewrite (H n).
  - by rewrite testbit_m1.
  - by rewrite testbit_0.
Qed.

Lemma fits_of_bits_const (k : InBits.t) (v : Z) (b : bool) :
  (forall n : InBits.t, InBits.le k n -> v.[n] = b) ->
  - ZInBits.pow2 k <= v < ZInBits.pow2 k.
Proof.
  move=> H.
  have Hp : 0 < ZInBits.pow2 k := ZInBits.pow2_pos k.
  have Hq : v / ZInBits.pow2 k = (if b then -1 else 0).
  { apply: z_bits_const => n.
    have := testbit_prefix k v n. rewrite /prefix => ->. apply: H. lia. }
  have Hm := Z.mod_pos_bound v (ZInBits.pow2 k) Hp.
  have He := Z_div_mod_eq_full v (ZInBits.pow2 k).
  rewrite Hq in He. clear H Hq. case: b He => He; lia.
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
  Lemma bitop_signed_range (h : InBits.t) (x y : Z) : - ZInBits.pow2 h <= x < ZInBits.pow2 h ->
    - ZInBits.pow2 h <= y < ZInBits.pow2 h ->
    - ZInBits.pow2 h <= opZ x y < ZInBits.pow2 h.
  Proof using Hag op opZ.
    move=> Hx Hy.
    apply: (fits_of_bits_const h _ (op (x <? 0) (y <? 0))) => n Hn.
    by rewrite Hag (testbit_sign_high h x n Hx Hn) (testbit_sign_high h y n Hy Hn).
  Qed.

  (** The sign rule, which is the whole novelty: the result is negative
      exactly when the table says so of the two operand signs. *)
  Lemma bitop_sign (h : InBits.t) (x y : Z) : - ZInBits.pow2 h <= x < ZInBits.pow2 h ->
    - ZInBits.pow2 h <= y < ZInBits.pow2 h ->
    (opZ x y <? 0) = op (x <? 0) (y <? 0).
  Proof using Hag op opZ.
    move=> Hx Hy.
    have Hr := bitop_signed_range h x y Hx Hy.
    have E0 := testbit_sign_high h (opZ x y) h Hr ltac:(lia).
    have E2 := testbit_sign_high h x h Hx ltac:(lia).
    have E1 := testbit_sign_high h y h Hy ltac:(lia).
    by rewrite -E0 Hag E2 E1.
  Qed.

  (** The transport identity, the generic [lor_shift_quadrant]. *)
  Lemma bitop_shift_quadrant (h : InBits.t) (a b c d x y : Z) : - ZInBits.pow2 h <= a -> b < ZInBits.pow2 h ->
    - ZInBits.pow2 h <= c -> d < ZInBits.pow2 h ->
    (0 <= a \/ b < 0) -> (0 <= c \/ d < 0) ->
    a <= x <= b -> c <= y <= d ->
    opZ (x + BitwiseOps.qoff (InBits.succ h) a)
        (y + BitwiseOps.qoff (InBits.succ h) c) =
    opZ x y + ooff op (InBits.succ h) a c.
  Proof using Hag Hff op opZ.
    move=> Ha1 Hb1 Hc1 Hd1 Ha Hc Hx Hy.
    have Hxr : - ZInBits.pow2 h <= x < ZInBits.pow2 h by lia.
    have Hyr : - ZInBits.pow2 h <= y < ZInBits.pow2 h by lia.
    have Hrr := bitop_signed_range h x y Hxr Hyr.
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
      by rewrite -Esx -Esy (bitop_sign h x y Hxr Hyr).
    rewrite -(encb_shift (InBits.succ h) a b x Ha Hx) -(encb_shift (InBits.succ h) c d y Hc Hy).
    rewrite (encb_mod h x Hxr) (encb_mod h y Hyr).
    rewrite -(bitop_mod opZ op (InBits.succ h) x y Hag Hff) -(encb_mod h _ Hrr) /ooff /encb Hsign.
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

Lemma testbit_add_pow2 (W : InBits.t) (c : Z) (k : InBits.t) : InBits.lt k W ->
  (c + ZInBits.pow2 W).[k] = c.[k].
Proof.
  move=> Hk.
  have HM : low_bits W (c + ZInBits.pow2 W) = low_bits W c
    by rewrite -(ZBitSeq.low_bits_add_mul W c 1) Z.mul_1_r.
  by rewrite -(ZBitSeq.low_bits_lt W _ _ Hk) HM ZBitSeq.low_bits_lt.
Qed.

Lemma kb_val_qoff (W : InBits.t) (may mst c q : Z) :
  (q = 0 \/ q = ZInBits.pow2 W) ->
  (kb_val W may mst (c + q) <-> kb_val W may mst c).
Proof.
  case=> ->.
  - by have -> : c + 0 = c by lia.
  - split=> H k Hk; have := H k Hk;
      by rewrite (testbit_add_pow2 W c k Hk).
Qed.

Definition fwin_sfits (h : InBits.t) (w : FWin) : Prop :=
  - ZInBits.pow2 h <= fw_lo2 w <= fw_hi2 w /\ fw_hi2 w < ZInBits.pow2 h /\
  - ZInBits.pow2 h <= fw_lo1 w <= fw_hi1 w /\ fw_hi1 w < ZInBits.pow2 h.

Definition fwin_quadrant (w : FWin) : Prop :=
  (0 <= fw_lo2 w \/ fw_hi2 w < 0) /\ (0 <= fw_lo1 w \/ fw_hi1 w < 0).

Lemma qoff_cases (W : InBits.t) (a : Z) :
  BitwiseOps.qoff W a = 0 \/ BitwiseOps.qoff W a = ZInBits.pow2 W.
Proof.
  rewrite /BitwiseOps.qoff /BitwiseOps.Private.qoff.
  by case: (Z.leb_spec 0 a) => _; [left | right].
Qed.

Lemma fwin_enc_fits (h : InBits.t) (w : FWin) :
  fwin_sfits h w -> fwin_quadrant w -> fwin_fits (fwin_enc (InBits.succ h) w) (InBits.succ h).
Proof.
  move=> [S2 [S2' [S1 S1']]] [Q2 Q1].
  have [A2 B2] := qoff_interval h (fw_lo2 w) (fw_hi2 w) S2 S2' Q2.
  have [A1 B1] := qoff_interval h (fw_lo1 w) (fw_hi1 w) S1 S1' Q1.
  rewrite /fwin_fits /fwin_enc /= /BitwiseOps.qoff.
  by repeat split; lia.
Qed.

(** The bridge: the encoded window's solutions are the original's, translated
    by the one offset. *)
Lemma fwin_solutions_enc (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (h : InBits.t) (w : FWin) (v : Z) :
  bitop_agree opZ op -> op false false = false -> fwin_sfits h w -> fwin_quadrant w ->
  (fwin_solutions opZ (InBits.succ h) (fwin_enc (InBits.succ h) w) v
   <-> exists u, fwin_solutions opZ (InBits.succ h) w u
                 /\ v = u + ooff op (InBits.succ h) (fw_lo2 w) (fw_lo1 w)).
Proof.
  move=> Hag Hff Hfit Hq.
  move: (Hfit) => [S2 [S2' [S1 S1']]]. move: (Hq) => [Q2 Q1].
  have Hq2 := qoff_cases (InBits.succ h) (fw_lo2 w). have Hq1 := qoff_cases (InBits.succ h) (fw_lo1 w).
  rewrite /fwin_solutions /fwin_enc /=. split.
  - move=> [c2 [c1 [[Hb2 Hk2] [[Hb1 Hk1] Hv]]]].
    have Hx : fw_lo2 w <= c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w) <= fw_hi2 w by lia.
    have Hy : fw_lo1 w <= c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w) <= fw_hi1 w by lia.
    have Kx : kb_val (InBits.succ h) (fw_may2 w) (fw_mst2 w)
                (c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w)).
    { apply: (proj1 (kb_val_qoff (InBits.succ h) _ _
                       (c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w))
                       (BitwiseOps.qoff (InBits.succ h) (fw_lo2 w)) Hq2)).
      by have -> : c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w)
                  + BitwiseOps.qoff (InBits.succ h) (fw_lo2 w) = c2 by lia. }
    have Ky : kb_val (InBits.succ h) (fw_may1 w) (fw_mst1 w)
                (c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w)).
    { apply: (proj1 (kb_val_qoff (InBits.succ h) _ _
                       (c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w))
                       (BitwiseOps.qoff (InBits.succ h) (fw_lo1 w)) Hq1)).
      by have -> : c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w)
                  + BitwiseOps.qoff (InBits.succ h) (fw_lo1 w) = c1 by lia. }
    have Hsh := bitop_shift_quadrant opZ op Hag Hff h
                  (fw_lo2 w) (fw_hi2 w) (fw_lo1 w) (fw_hi1 w)
                  (c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w))
                  (c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w))
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Q2 Q1 Hx Hy.
    have E2 : c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w)
              + BitwiseOps.qoff (InBits.succ h) (fw_lo2 w) = c2 by lia.
    have E1 : c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w)
              + BitwiseOps.qoff (InBits.succ h) (fw_lo1 w) = c1 by lia.
    rewrite E2 E1 in Hsh.
    exists (opZ (c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w))
                (c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w))). split; last lia.
    by exists (c2 - BitwiseOps.qoff (InBits.succ h) (fw_lo2 w)),
               (c1 - BitwiseOps.qoff (InBits.succ h) (fw_lo1 w)).
  - move=> [u [[x [y [[Hb2 Hk2] [[Hb1 Hk1] Hu]]]] Hv]].
    exists (x + BitwiseOps.qoff (InBits.succ h) (fw_lo2 w)),
           (y + BitwiseOps.qoff (InBits.succ h) (fw_lo1 w)).
    have Hsh := bitop_shift_quadrant opZ op Hag Hff h
                  (fw_lo2 w) (fw_hi2 w) (fw_lo1 w) (fw_hi1 w) x y
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Q2 Q1 Hb2 Hb1.
    repeat split; try lia.
    + exact: (proj2 (kb_val_qoff (InBits.succ h) _ _ x
                       (BitwiseOps.qoff (InBits.succ h) (fw_lo2 w)) Hq2) Hk2).
    + exact: (proj2 (kb_val_qoff (InBits.succ h) _ _ y
                       (BitwiseOps.qoff (InBits.succ h) (fw_lo1 w)) Hq1) Hk1).
Qed.

(** One quadrant: the DP's answer, decoded, brackets the signed image. *)
Theorem bitop_forward_q_ocovers
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (h : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> fwin_sfits h w -> fwin_quadrant w ->
  ocovers (bitop_forward_q op (InBits.succ h) w)
    (collecting_binary_forward opZ (fwin_operand2 (InBits.succ h) w) (fwin_operand1 (InBits.succ h) w)).
Proof.
  move=> Hag Hff Hfit Hq.
  have Hef := fwin_enc_fits h w Hfit Hq.
  rewrite /bitop_forward_q /bitop_forward_decode.
  case E: (bitop_forward op (InBits.succ h) (fwin_enc (InBits.succ h) w)) => [[lo hi] |].
  - have [Hlo [Hhi Hbd]] :=
      bitop_forward_spec opZ op (InBits.succ h) (fwin_enc (InBits.succ h) w) lo hi Hag Hff Hef E.
    have [ulo [Hulo Elo]] :=
      proj1 (fwin_solutions_enc opZ op h w lo Hag Hff Hfit Hq) Hlo.
    have [uhi [Huhi Ehi]] :=
      proj1 (fwin_solutions_enc opZ op h w hi Hag Hff Hfit Hq) Hhi.
    rewrite /ocovers /= /covers; split; [| split].
    + have -> : lo - ooff op (InBits.succ h) (fw_lo2 w) (fw_lo1 w) = ulo by lia.
      exact: (proj1 (fwin_solutions_collectingE opZ (InBits.succ h) w ulo) Hulo).
    + have -> : hi - ooff op (InBits.succ h) (fw_lo2 w) (fw_lo1 w) = uhi by lia.
      exact: (proj1 (fwin_solutions_collectingE opZ (InBits.succ h) w uhi) Huhi).
    + move=> z Hz.
      have Hs := proj2 (fwin_solutions_collectingE opZ (InBits.succ h) w z) Hz.
      have Hz' : fwin_solutions opZ (InBits.succ h) (fwin_enc (InBits.succ h) w)
                   (z + ooff op (InBits.succ h) (fw_lo2 w) (fw_lo1 w))
        by apply/(fwin_solutions_enc opZ op h w _ Hag Hff Hfit Hq); exists z.
      have := Hbd _ Hz'. lia.
  - have Hno := bitop_forward_spec_none opZ op (InBits.succ h) (fwin_enc (InBits.succ h) w) Hag Hff Hef E.
    move=> z Hz.
    have Hs := proj2 (fwin_solutions_collectingE opZ (InBits.succ h) w z) Hz.
    apply: (Hno (z + ooff op (InBits.succ h) (fw_lo2 w) (fw_lo1 w))).
    by apply/(fwin_solutions_enc opZ op h w _ Hag Hff Hfit Hq); exists z.
Qed.

(** * Splitting an operand at zero.

    The masked counterpart of [collecting_split0_l] / [_r]: the masks are
    untouched by the split, so only the bounds move. *)

Lemma fwin_collecting_split0_1 (opZ : Z -> Z -> Z) (W : InBits.t) (w : FWin) :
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

Lemma fwin_collecting_split0_2 (opZ : Z -> Z -> Z) (W : InBits.t) (w : FWin) :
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

Lemma fwin_sfits_seg1 (h : InBits.t) (w : FWin) (lo hi : Z) :
  fwin_sfits h w -> - ZInBits.pow2 h <= lo <= hi -> hi < ZInBits.pow2 h ->
  fwin_sfits h (fwin_seg1 lo hi w).
Proof.
  move=> [A [B [C D]]] H1 H2. rewrite /fwin_sfits /fwin_seg1 /=.
  by repeat split; lia.
Qed.

Lemma fwin_sfits_seg2 (h : InBits.t) (w : FWin) (lo hi : Z) :
  fwin_sfits h w -> - ZInBits.pow2 h <= lo <= hi -> hi < ZInBits.pow2 h ->
  fwin_sfits h (fwin_seg2 lo hi w).
Proof.
  move=> [A [B [C D]]] H1 H2. rewrite /fwin_sfits /fwin_seg2 /=.
  by repeat split; lia.
Qed.

(** Right operand split; the left is already of constant sign. *)
Theorem fsplit_r_ocovers
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (h : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> fwin_sfits h w -> (0 <= fw_lo2 w \/ fw_hi2 w < 0) ->
  ocovers (fsplit_r (bitop_forward_q op) (InBits.succ h) w)
    (collecting_binary_forward opZ (fwin_operand2 (InBits.succ h) w) (fwin_operand1 (InBits.succ h) w)).
Proof.
  move=> Hag Hff Hfit Q2.
  move: (Hfit) => [A2 [B2 [A1 B1]]].
  have Hp : 0 < ZInBits.pow2 h := ZInBits.pow2_pos h.
  rewrite /fsplit_r.
  case: (Z.ltb_spec (fw_hi1 w) 0) => Hd0.
  { have Hq : fwin_quadrant w by split; [exact: Q2 | right; lia].
    exact: (bitop_forward_q_ocovers opZ op h w Hag Hff Hfit Hq). }
  case: (Z.leb_spec 0 (fw_lo1 w)) => Hc0.
  { have Hq : fwin_quadrant w by split; [exact: Q2 | left; lia].
    exact: (bitop_forward_q_ocovers opZ op h w Hag Hff Hfit Hq). }
  have Hsn : fwin_sfits h (fwin_seg1 (fw_lo1 w) (-1) w)
    by apply: fwin_sfits_seg1 => //; lia.
  have Hsp : fwin_sfits h (fwin_seg1 0 (fw_hi1 w) w)
    by apply: fwin_sfits_seg1 => //; lia.
  have Hqn : fwin_quadrant (fwin_seg1 (fw_lo1 w) (-1) w)
    by rewrite /fwin_quadrant /fwin_seg1 /=; split; [exact: Q2 | right; lia].
  have Hqp : fwin_quadrant (fwin_seg1 0 (fw_hi1 w) w)
    by rewrite /fwin_quadrant /fwin_seg1 /=; split; [exact: Q2 | left; lia].
  apply: (ocovers_join _ _ _ _ _
            (fwin_collecting_split0_1 opZ (InBits.succ h) w ltac:(lia) ltac:(lia))).
  - exact: (bitop_forward_q_ocovers opZ op h _ Hag Hff Hsn Hqn).
  - exact: (bitop_forward_q_ocovers opZ op h _ Hag Hff Hsp Hqp).
Qed.

(** Left operand split: the finite signed case, complete. *)
Theorem bitop_forward_fin_ocovers
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (h : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> fwin_sfits h w ->
  ocovers (bitop_forward_fin op (InBits.succ h) w)
    (collecting_binary_forward opZ (fwin_operand2 (InBits.succ h) w) (fwin_operand1 (InBits.succ h) w)).
Proof.
  move=> Hag Hff Hfit.
  move: (Hfit) => [A2 [B2 [A1 B1]]].
  have Hp : 0 < ZInBits.pow2 h := ZInBits.pow2_pos h.
  rewrite /bitop_forward_fin /fsplit_fin.
  case: (Z.ltb_spec (fw_hi2 w) 0) => Hb0.
  { apply: (fsplit_r_ocovers opZ op h w Hag Hff Hfit). right. lia. }
  case: (Z.leb_spec 0 (fw_lo2 w)) => Ha0.
  { apply: (fsplit_r_ocovers opZ op h w Hag Hff Hfit). left. lia. }
  have Hsn : fwin_sfits h (fwin_seg2 (fw_lo2 w) (-1) w)
    by apply: fwin_sfits_seg2 => //; lia.
  have Hsp : fwin_sfits h (fwin_seg2 0 (fw_hi2 w) w)
    by apply: fwin_sfits_seg2 => //; lia.
  apply: (ocovers_join _ _ _ _ _
            (fwin_collecting_split0_2 opZ (InBits.succ h) w ltac:(lia) ltac:(lia))).
  - apply: (fsplit_r_ocovers opZ op h _ Hag Hff Hsn).
    rewrite /fwin_seg2 /=. right. lia.
  - apply: (fsplit_r_ocovers opZ op h _ Hag Hff Hsp).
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
    bound; a caller with derived masks discharges it on bounds that are
    members. *)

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
    [BitopSplitOps.v]'s note, where an early run reports [{0}] for an empty
    window. *)
Lemma bitop_forward_q_earlyE
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (h : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> fwin_sfits h w -> fwin_quadrant w ->
  kb_val (InBits.succ h) (fw_may2 w) (fw_mst2 w) (fw_lo2 w) ->
  kb_val (InBits.succ h) (fw_may1 w) (fw_mst1 w) (fw_lo1 w) ->
  bitop_forward_q_early opZ op (InBits.succ h) w = bitop_forward_q op (InBits.succ h) w.
Proof.
  move=> Hag Hff Hfit Hq K2 K1.
  have Hef := fwin_enc_fits h w Hfit Hq.
  have E2 : kb_val (InBits.succ h) (fw_may2 (fwin_enc (InBits.succ h) w)) (fw_mst2 (fwin_enc (InBits.succ h) w))
                     (fw_lo2 (fwin_enc (InBits.succ h) w))
    by rewrite /fwin_enc /=; apply/(kb_val_qoff (InBits.succ h) _ _ _ _ (qoff_cases (InBits.succ h) _)).
  have E1 : kb_val (InBits.succ h) (fw_may1 (fwin_enc (InBits.succ h) w)) (fw_mst1 (fwin_enc (InBits.succ h) w))
                     (fw_lo1 (fwin_enc (InBits.succ h) w))
    by rewrite /fwin_enc /=; apply/(kb_val_qoff (InBits.succ h) _ _ _ _ (qoff_cases (InBits.succ h) _)).
  rewrite /bitop_forward_q_early /bitop_forward_q /bitop_forward_decode.
  rewrite (bitop_forward_early_E opZ op (InBits.succ h) (fwin_enc (InBits.succ h) w) Hag Hff Hef
             (fun j Hj => E2 j (proj2 Hj)) (fun j Hj => E1 j (proj2 Hj))) //.
Qed.

(** Neither operand crosses zero, so [fsplit_fin] and [fsplit_r] both collapse
    to the single quadrant call and the equation above is the whole story. A
    crossing operand is not handled here and does not need to be: the domains
    that run this DP cut themselves at zero first ([Split.v]), so every window
    reaching it is sign-uniform. *)
Lemma bitop_forward_fin_earlyE
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (h : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false -> fwin_sfits h w -> fwin_quadrant w ->
  kb_val (InBits.succ h) (fw_may2 w) (fw_mst2 w) (fw_lo2 w) ->
  kb_val (InBits.succ h) (fw_may1 w) (fw_mst1 w) (fw_lo1 w) ->
  bitop_forward_fin_early opZ op (InBits.succ h) w = bitop_forward_fin op (InBits.succ h) w.
Proof.
  move=> Hag Hff Hfit Hq K2 K1.
  have Heq := bitop_forward_q_earlyE opZ op h w Hag Hff Hfit Hq K2 K1.
  move: (Hq) => [Q2 Q1].
  rewrite /bitop_forward_fin_early /bitop_forward_fin /fsplit_fin /fsplit_r.
  case: (Z.ltb_spec (fw_hi2 w) 0) => Hb0;
    last case: (Z.leb_spec 0 (fw_lo2 w)) => Ha0; last by lia.
  all: by case: (Z.ltb_spec (fw_hi1 w) 0) => Hd0;
       last case: (Z.leb_spec 0 (fw_lo1 w)) => Hc0; last lia.
Qed.

