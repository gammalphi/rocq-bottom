(* BitwiseTheory.v - bitwise transfer functions for the ZInterval single-value
   abstraction, in the sense [GOAL] asks for: negative integers are read as
   prefixed by infinitely many ones, which is exactly [Z.lnot] / [Z.lor] /
   [Z.land] / [Z.lxor] on [Z].

   This is *not* a KnownBits file. [Abstraction/KnownBits/] abstracts bits and
   already has exact [kb_lor] / [kb_land] / [kb_lxor]; that is a different
   question. Here the abstract element is an interval and [must0_must1] never
   appears. What is needed is bit-level reasoning about [Z], not the known-bits
   domain, so nothing below depends on it.

   STATUS: complete. lnot (Z.lnot): exact and best, even when the interval may
     be bottom (interval_lnot_exact, is_alpha_lnot_iff).
     lor (Z.lor), land (Z.land) and lxor (Z.lxor): best on non-bottom operands,
     infinite bounds included (interval_lor_best, interval_land_best,
     interval_lxor_best, and the universal nb_interval_*_best on nbitv).
     None is exact and none is α-complete, and neither is achievable for any
     interval-valued transfer function — see the Lor_notions and Lxor_notions
     sections, which record a brute-forced witness for each.

     [Z.land] is [Z.lor] conjugated by the exact [interval_lnot], so it costs a
     few lines. [Z.lxor] gets nothing from De Morgan and needs its own
     development: Warren's maxXOR must scan every bit rather than stopping at
     the first feasible one, so there is no closed form (Section Max_lxor); the
     quadrant offset is the *xor* of the operand offsets rather than a max or a
     min (Section Signed_lxor); and the boundedness rule has four disjuncts
     rather than three (Section Lxor_unbounded). What it does reuse verbatim is
     the whole truncation layer — bitw_exp, trunc_itv, Section Cofinal — which
     is stated about arbitrary intervals, not about Z.lor. *)

From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.

Require Import ZTheory.
Require Import Abstraction AbstractLattice.
Require Import ssreflect ssrbool ssrfun.
Require Import BoundAbstraction.
Require Import AbstractionCombination.
Require Import BoundLattice.
Require Import autoreflect.
Require Import Stdlib.Bool.Bool.
Require Import Quadrivalent.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.BitwiseOps.
Import BitwiseOps.Private.

Open Scope Z_scope.
Generalizable All Variables.

(** * [Z.lnot].

    [Z.lnot] is [-x-1]: an antitone involution on [Z]. Like [interval_opp],
    [interval_lnot] swaps the two bounds and maps each one (see
    [ZIntervalOps.v]); being a bijection it is exact, and being an involution
    it transports best abstraction in both directions. Everything below is
    that, written out concretely — the antitone case does not fit the
    [Z_interval_lift2_alpha_complete] machinery, which asks for *monotone*
    binops.

    Note that going instead through the monotone machinery — writing
    [Z.lnot x] as [Z.opp (x + 1)] and composing [interval_add] with
    [interval_opp] — does not give this result. [interval_add] is not exact on
    possibly-bottom intervals ([interval_add_not_exact] in [AddTheory.v]), so
    the composition would only be α-complete under a non-emptiness side
    condition, whereas [Z.lnot] being a bijection makes it unconditional. Hence
    the separate lemma. *)

Section Interval_lnot.

  Lemma Zlnot_alt (x : Z) : Z.lnot x = -x - 1.
  Proof. unfold Z.lnot, Z.pred. lia. Qed.

  Lemma Zlnot_involutive (x : Z) : Z.lnot (Z.lnot x) = x.
  Proof. rewrite !Zlnot_alt; lia. Qed.

  Lemma Zlnot_antitone (x y : Z) : x <= y -> Z.lnot y <= Z.lnot x.
  Proof. rewrite !Zlnot_alt; lia. Qed.

  (** Soundness: [lnot] of a point of the input interval lands in the output
      interval. One application of antitonicity per side ([Zlnot_antitone]). *)
  Lemma interval_lnot_sound :
    unary_overapproximation itv itv interval_lnot (collecting_forward Z.lnot).
  Proof.
    move=> a c. unfold_set. move=> [c0 [Hc0 <-]].
    move: a Hc0 => [[|l] [|h]] /=; unfold_set => Hc0; unfold_set; split => //=.
    all: apply Zlnot_antitone; tauto.
  Qed.

  Lemma interval_lnot_involutive (i : interval) :
    interval_lnot (interval_lnot i) = i.
  Proof.
    case: i => [[|l] [|h]] //=; by rewrite ?Zlnot_involutive.
  Qed.

  (** [interval_lnot] preserves ⊑; same bound check as
      [interval_opp_monotone]. *)
  Lemma interval_lnot_monotone (a b : interval) :
    a ⊑[itv] b -> interval_lnot a ⊑[itv] interval_lnot b.
  Proof.
    move: a b => [[|la] [|ha]] [[|lb] [|hb]] //=; try done.
    all: rewrite /GLB.glb_is_included /= ?Zlnot_alt; try done; lia.
  Qed.

  Lemma propset_lnot_involutive (S : ℘ Z) :
    {[ z | Z.lnot z ∈ {[ z' | Z.lnot z' ∈ S ]} ]} ⊆⊇ S.
  Proof.
    exact: (propset_preimage_cancel Z.lnot Z.lnot Zlnot_involutive S).
  Qed.

  (** The [Z.opp] section has had these three since the quot quarters
      needed them; [Z.lnot] never did, but they come with the instance. *)
  Lemma propset_lnot_equiv (S S' : ℘ Z) :
    S ⊆⊇ S' -> {[ z | Z.lnot z ∈ S ]} ⊆⊇ {[ z | Z.lnot z ∈ S' ]}.
  Proof. exact: (propset_preimage_equiv Z.lnot S S'). Qed.

  Lemma propset_lnot_equiv_inv (S S' : ℘ Z) :
    S ⊆⊇ {[ z | Z.lnot z ∈ S' ]} -> {[ z | Z.lnot z ∈ S ]} ⊆⊇ S'.
  Proof.
    exact: (propset_preimage_equiv_inv Z.lnot Z.lnot Zlnot_involutive S S').
  Qed.

  Lemma lnot_nonempty (S : ℘ Z) :
    (exists c, c ∈ S) -> exists c, c ∈ {[ z | Z.lnot z ∈ S ]}.
  Proof. exact: (preimage_nonempty Z.lnot Z.lnot Zlnot_involutive S). Qed.

  (** Exact, even when the interval is bottom: a bijection maps the empty
      concretization to the empty image. [interval_lnot] is an involution in the
      abstract and [Z.lnot] in the concrete, so soundness + the two
      involutions give exactness ([sound_involutive_exact]). *)
  Lemma interval_lnot_exact :
    unary_exact itv itv interval_lnot (collecting_forward Z.lnot).
  Proof.
    apply: (sound_involutive_exact itv Z.lnot interval_lnot
              Zlnot_involutive interval_lnot_involutive interval_lnot_sound).
  Qed.

  (** Best abstraction transfers through [Z.lnot]: if [a] is best for [S],
      then [interval_lnot a] is best for the [Z.lnot]-image of [S]. *)
  Lemma best_abstraction_lnot (a : interval) (S : ℘ Z) :
    BestAbstraction (A:=itv) a S ->
    BestAbstraction (A:=itv) (interval_lnot a) {[ z | Z.lnot z ∈ S ]}.
  Proof.
    exact: (best_abstraction_bijection itv Z.lnot Z.lnot interval_lnot interval_lnot
              Zlnot_involutive Zlnot_involutive
              interval_lnot_involutive interval_lnot_involutive
              interval_lnot_monotone interval_lnot_monotone
              interval_lnot_sound interval_lnot_sound a S).
  Qed.

  (** IsAlpha transports through [interval_lnot] / [Z.lnot] on both sides,
      since [lnot] is an involutive bijection (concrete and abstract) and
      exact. This is the form the De Morgan reduction of [Z.land] to [Z.lor]
      will consume, in the same way [QuotTheory.v] consumes
      [is_alpha_opp_iff]. *)
  Lemma is_alpha_lnot_iff (a : interval) (S : ℘ Z) :
    IsAlpha (A:=itv) a S <->
    IsAlpha (A:=itv) (interval_lnot a) {[ z | Z.lnot z ∈ S ]}.
  Proof.
    exact: (is_alpha_bijection_iff itv Z.lnot Z.lnot interval_lnot interval_lnot
              Zlnot_involutive Zlnot_involutive
              interval_lnot_involutive interval_lnot_involutive
              interval_lnot_monotone interval_lnot_monotone
              interval_lnot_sound interval_lnot_sound a S).
  Qed.

  (** α-completeness of [interval_lnot]: if [a] is the best abstraction of
      [S], then [interval_lnot a] is the best abstraction of the
      [Z.lnot]-image of [S].  The forward direction of [is_alpha_lnot_iff]
      above, transported from the set form [{[ z | Z.lnot z ∈ S ]}] to the
      [collecting_forward] form — [Z.lnot] is a bijection, so the two images
      are the same set.  The unary analogue of
      [Z_interval_lift2_alpha_complete]. *)
  Lemma interval_lnot_alpha_complete (a : interval) (S : ℘ Z) :
    unary_alpha_complete itv itv interval_lnot (collecting_forward Z.lnot) a S.
  Proof.
    exact: (bijection_alpha_complete itv Z.lnot Z.lnot interval_lnot interval_lnot
              Zlnot_involutive Zlnot_involutive
              interval_lnot_involutive interval_lnot_involutive
              interval_lnot_monotone interval_lnot_monotone
              interval_lnot_sound interval_lnot_sound a S).
  Qed.

  Lemma interval_lnot_preserves_non_bottom (i : interval) :
    non_bottom i -> non_bottom (interval_lnot i).
  Proof. move: i => [[|l] [|h]] //=; rewrite ?Zlnot_alt; lia. Qed.

  Program Definition nb_interval_lnot (i : nb_interval) : nb_interval :=
    interval_lnot i.
  Next Obligation.
    move: i => [i Hnb]. simpl. by apply interval_lnot_preserves_non_bottom.
  Defined.

End Interval_lnot.

(** * [Z.lor] on non-negatives: the toolkit and the two closed forms.

    Everything here is about [Z] and sets of [Z], not about intervals: it is
    the mathematical content that the interval recursion is assembled from.
    Two things are proved:

    - the *window* base case: when one operand ranges over all of
      [[0, 2^n-1]], the result set is exactly [[min R, 2^n - 1]]. This is where
      the recursion terminates, and it is why the recursion is [O(n)] rather
      than [4^n] — once an operand goes free on both sides there is nothing
      left to split;

    - the *both-free* closed form: [max {x|y | x <= B, y <= D}] with both lower
      bounds at 0. This is the shape a straddling split leaves behind, and the
      answer is [B|D] with every bit below the highest bit shared by [B] and
      [D] forced to 1 — the "waste" of OR-ing two 1s into one, spent on filling
      the low bits. *)

Section Lor_nonneg.

  (** ** Toolkit. *)

  Lemma log2_lt_of_lt_pow2 (n a : Z) : 0 < n -> 0 <= a < 2^n -> Z.log2 a < n.
  Proof.
    move=> Hn [Ha0 Ha].
    case: (Z.eq_dec a 0) => [->|Hne]; first by rewrite Z.log2_nonpos; lia.
    apply Z.log2_lt_pow2; lia.
  Qed.

  (** [Z.ldiff x y] collects exactly the bits of [x] that [y] does not have, so
      it is disjoint from [y] and adding it to [y] cannot carry. *)
  Lemma land_ldiff_disjoint (x y : Z) : Z.land y (Z.ldiff x y) = 0.
  Proof.
    apply Z.bits_inj'; move=> n Hn.
    rewrite Z.land_spec Z.ldiff_spec Z.bits_0.
    by case: (Z.testbit y n); case: (Z.testbit x n).
  Qed.

  Lemma lor_as_add (x y : Z) : Z.lor x y = y + Z.ldiff x y.
  Proof.
    rewrite (Z.add_nocarry_lxor _ _ (land_ldiff_disjoint x y)).
    apply Z.bits_inj'; move=> n Hn.
    rewrite Z.lxor_spec Z.ldiff_spec Z.lor_spec.
    by case: (Z.testbit y n); case: (Z.testbit x n).
  Qed.

  Lemma ldiff_as_land (x y : Z) : Z.ldiff x y = Z.land x (Z.lnot y).
  Proof.
    apply Z.bits_inj'; move=> n Hn.
    by rewrite Z.ldiff_spec Z.land_spec Z.lnot_spec.
  Qed.

  Lemma ldiff_nonneg_l (x y : Z) : 0 <= x -> 0 <= Z.ldiff x y.
  Proof. move=> Hx. rewrite ldiff_as_land Z.land_nonneg. by left. Qed.

  (** OR only ever sets bits, so it dominates each operand. *)
  Lemma lor_ge_r (x y : Z) : 0 <= x -> 0 <= y -> y <= Z.lor x y.
  Proof.
    move=> Hx Hy. rewrite lor_as_add.
    have := ldiff_nonneg_l x y Hx. lia.
  Qed.

  Lemma lor_ge_l (x y : Z) : 0 <= x -> 0 <= y -> x <= Z.lor x y.
  Proof. move=> Hx Hy. rewrite Z.lor_comm. exact: lor_ge_r. Qed.

  (** OR stays inside the window its operands live in. *)
  Lemma lor_lt_pow2 (n x y : Z) :
    0 <= n -> 0 <= x < 2^n -> 0 <= y < 2^n -> Z.lor x y < 2^n.
  Proof.
    move=> Hn0 Hx Hy.
    case: (Z.eq_dec n 0) => [Heq|Hne].
    { move: Hx Hy. rewrite Heq Z.pow_0_r => Hx Hy.
      have -> : x = 0 by lia. have -> : y = 0 by lia.
      rewrite Z.lor_0_l. lia. }
    have Hn : 0 < n by lia.
    have Hnn : 0 <= Z.lor x y by rewrite Z.lor_nonneg; lia.
    case: (Z.eq_dec (Z.lor x y) 0) => [->|Hnz].
    - have := Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia). lia.
    - have Hx0 : 0 <= x by lia.
      have Hy0 : 0 <= y by lia.
      apply Z.log2_lt_pow2; first lia.
      rewrite (Z.log2_lor _ _ Hx0 Hy0).
      have := log2_lt_of_lt_pow2 n x Hn Hx.
      have := log2_lt_of_lt_pow2 n y Hn Hy.
      lia.
  Qed.

  (** The two halves of a split at bit [n]: OR commutes with both, which is
      what lets the recursion peel one bit at a time. *)
  Lemma lor_mod_pow2 (n x y : Z) : 0 <= n ->
    (Z.lor x y) mod 2^n = Z.lor (x mod 2^n) (y mod 2^n).
  Proof. move=> Hn. by rewrite -!Z.land_ones // Z.land_lor_distr_l. Qed.

  Lemma lor_div_pow2 (n x y : Z) : 0 <= n ->
    (Z.lor x y) / 2^n = Z.lor (x / 2^n) (y / 2^n).
  Proof. move=> Hn. by rewrite -!Z.shiftr_div_pow2 // Z.shiftr_lor. Qed.

  (** [Z.land] splits the same way. The induction needs it to relate the shared
      bits of [B] and [D] at the top bit to those of the two halves. *)
  Lemma land_mod_pow2 (n x y : Z) : 0 <= n ->
    (Z.land x y) mod 2^n = Z.land (x mod 2^n) (y mod 2^n).
  Proof.
    move=> Hn. rewrite -!Z.land_ones //.
    apply Z.bits_inj'; move=> i Hi. rewrite !Z.land_spec.
    by case: (Z.testbit x i); case: (Z.testbit y i);
       case: (Z.testbit (Z.ones n) i).
  Qed.

  Lemma land_div_pow2 (n x y : Z) : 0 <= n ->
    (Z.land x y) / 2^n = Z.land (x / 2^n) (y / 2^n).
  Proof. move=> Hn. by rewrite -!Z.shiftr_div_pow2 // Z.shiftr_land. Qed.

  (** [Z.land x y] and [Z.ldiff x y] partition the bits of [x], so they add up
      to it without carrying — whence [Z.land x y <= x]. *)
  Lemma land_ldiff_disjoint_l (x y : Z) :
    Z.land (Z.land x y) (Z.ldiff x y) = 0.
  Proof.
    apply Z.bits_inj'; move=> n Hn.
    rewrite !Z.land_spec Z.ldiff_spec Z.bits_0.
    by case: (Z.testbit x n); case: (Z.testbit y n).
  Qed.

  Lemma land_add_ldiff (x y : Z) : Z.land x y + Z.ldiff x y = x.
  Proof.
    rewrite (Z.add_nocarry_lxor _ _ (land_ldiff_disjoint_l x y)).
    apply Z.bits_inj'; move=> n Hn.
    rewrite Z.lxor_spec Z.land_spec Z.ldiff_spec.
    by case: (Z.testbit x n); case: (Z.testbit y n).
  Qed.

  Lemma land_le_l (x y : Z) : 0 <= x -> Z.land x y <= x.
  Proof.
    move=> Hx. have := land_add_ldiff x y. have := ldiff_nonneg_l x y Hx. lia.
  Qed.

  (** A set bit forces a lower bound. This is what pins [Z.log2 (B & D)] to the
      shared top bit in the decisive case of the closed form. *)
  Lemma pow2_le_of_testbit (a n : Z) :
    0 <= a -> 0 <= n -> Z.testbit a n = true -> 2^n <= a.
  Proof.
    move=> Ha Hn Hb.
    have Hpos : 0 < a.
    { case: (Z.eq_dec a 0) => [Heq|Hne]; last lia.
      by rewrite Heq Z.bits_0 in Hb. }
    have Hle : n <= Z.log2 a.
    { case: (Z.le_gt_cases n (Z.log2 a)) => [//|Hgt].
      by rewrite (Z.bits_above_log2 a n Ha ltac:(lia)) in Hb. }
    have Hsp := Z.log2_spec a Hpos.
    have Hmono := Z.pow_le_mono_r 2 n (Z.log2 a) ltac:(lia) Hle.
    lia.
  Qed.

  (** ** Peeling the top bit.

      Each of these says how [Z.lor] / [Z.land] decompose when one or both
      operands carry the bit [2^k] above a low part. They are the algebraic
      form of "split the interval at bit [k]", and the induction below is
      nothing but a case analysis over which of the two operands has that
      bit. *)

  Lemma div_mod_low (k w : Z) : 0 <= k -> 0 <= w < 2^k ->
    w / 2^k = 0 /\ w mod 2^k = w.
  Proof.
    move=> Hk Hw. split; [apply Z.div_small | apply Z.mod_small]; lia.
  Qed.

  Lemma div_mod_high (k w : Z) : 0 <= k -> 0 <= w < 2^k ->
    (2^k + w) / 2^k = 1 /\ (2^k + w) mod 2^k = w.
  Proof.
    move=> Hk Hw.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    split.
    - have -> : 2^k + w = 1 * 2^k + w by lia.
      rewrite Z.div_add_l; first lia. rewrite Z.div_small; lia.
    - have -> : 2^k + w = w + 1 * 2^k by lia.
      rewrite Z.mod_add; first lia. rewrite Z.mod_small; lia.
  Qed.

  (** Reconstruct a value from its two halves at [2^k]. *)
  Local Lemma from_div_mod (k z q r : Z) : 0 < 2^k ->
    z / 2^k = q -> z mod 2^k = r -> z = 2^k * q + r.
  Proof. move=> Hp Hq Hr. have := Z.div_mod z (2^k) ltac:(lia). lia. Qed.

  Lemma lor_split_top (k w v : Z) : 0 <= k ->
    0 <= w < 2^k -> 0 <= v < 2^k -> Z.lor (2^k + w) v = 2^k + Z.lor w v.
  Proof.
    move=> Hk Hw Hv.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    have [Hwq Hwr] := div_mod_high k w Hk Hw.
    have [Hvq Hvr] := div_mod_low  k v Hk Hv.
    have H : Z.lor (2^k + w) v = 2^k * 1 + Z.lor w v.
    { apply: (from_div_mod k _ 1 (Z.lor w v) Hp).
      - by rewrite (lor_div_pow2 k _ _ Hk) Hwq Hvq.
      - by rewrite (lor_mod_pow2 k _ _ Hk) Hwr Hvr. }
    lia.
  Qed.

  Lemma lor_split_both (k w v : Z) : 0 <= k ->
    0 <= w < 2^k -> 0 <= v < 2^k ->
    Z.lor (2^k + w) (2^k + v) = 2^k + Z.lor w v.
  Proof.
    move=> Hk Hw Hv.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    have [Hwq Hwr] := div_mod_high k w Hk Hw.
    have [Hvq Hvr] := div_mod_high k v Hk Hv.
    have H : Z.lor (2^k + w) (2^k + v) = 2^k * 1 + Z.lor w v.
    { apply: (from_div_mod k _ 1 (Z.lor w v) Hp).
      - by rewrite (lor_div_pow2 k _ _ Hk) Hwq Hvq.
      - by rewrite (lor_mod_pow2 k _ _ Hk) Hwr Hvr. }
    lia.
  Qed.

  Lemma land_split_top (k w v : Z) : 0 <= k ->
    0 <= w < 2^k -> 0 <= v < 2^k -> Z.land (2^k + w) v = Z.land w v.
  Proof.
    move=> Hk Hw Hv.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    have [Hwq Hwr] := div_mod_high k w Hk Hw.
    have [Hvq Hvr] := div_mod_low  k v Hk Hv.
    have H : Z.land (2^k + w) v = 2^k * 0 + Z.land w v.
    { apply: (from_div_mod k _ 0 (Z.land w v) Hp).
      - by rewrite (land_div_pow2 k _ _ Hk) Hwq Hvq.
      - by rewrite (land_mod_pow2 k _ _ Hk) Hwr Hvr. }
    lia.
  Qed.

  Lemma land_split_both (k w v : Z) : 0 <= k ->
    0 <= w < 2^k -> 0 <= v < 2^k ->
    Z.land (2^k + w) (2^k + v) = 2^k + Z.land w v.
  Proof.
    move=> Hk Hw Hv.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    have [Hwq Hwr] := div_mod_high k w Hk Hw.
    have [Hvq Hvr] := div_mod_high k v Hk Hv.
    have H : Z.land (2^k + w) (2^k + v) = 2^k * 1 + Z.land w v.
    { apply: (from_div_mod k _ 1 (Z.land w v) Hp).
      - by rewrite (land_div_pow2 k _ _ Hk) Hwq Hvq.
      - by rewrite (land_mod_pow2 k _ _ Hk) Hwr Hvr. }
    lia.
  Qed.

  (** ** The window base case.

      With one operand free over the whole window [[0, 2^n-1]], the maximum is
      [2^n - 1] (take it to be all ones) and the minimum is [min R] (take it to
      be zero). Both bounds are attained, so this pins [α] exactly. *)

  Lemma lor_full_max_attained (n y : Z) : 0 <= n -> 0 <= y < 2^n ->
    Z.lor (2^n - 1) y = 2^n - 1.
  Proof.
    move=> Hn0 Hy.
    case: (Z.eq_dec n 0) => [Heq|Hne].
    { move: Hy. rewrite Heq Z.pow_0_r => Hy.
      have -> : y = 0 by lia. by rewrite Z.lor_0_l. }
    have Hn : 0 < n by lia.
    have -> : 2^n - 1 = Z.ones n by rewrite Z.ones_equiv; lia.
    rewrite Z.lor_comm. apply Z.lor_ones_low; [lia | exact: log2_lt_of_lt_pow2].
  Qed.

  Lemma lor_full_min_attained (y : Z) : Z.lor 0 y = y.
  Proof. exact: Z.lor_0_l. Qed.

  (** The matching bounds: nothing in the window exceeds [2^n - 1], and nothing
      drops below the free operand's partner. *)
  Lemma lor_full_max_bound (n x y : Z) :
    0 <= n -> 0 <= x < 2^n -> 0 <= y < 2^n -> Z.lor x y <= 2^n - 1.
  Proof. move=> Hn Hx Hy. have := lor_lt_pow2 n x y Hn Hx Hy. lia. Qed.

  Lemma lor_full_min_bound (x y : Z) : 0 <= x -> 0 <= y -> y <= Z.lor x y.
  Proof. exact: lor_ge_r. Qed.

  (** With [z] anywhere in the window [[2^n, 2^(n+1))], filling every bit below
      [n] saturates that window. This is the decisive step of the closed form:
      when [B] and [D] share their top bit, one of the two copies is redundant
      in the OR, and spending it on the low bits reaches the largest value
      available — with no recursion left to do. *)
  Lemma lor_ones_window (n z : Z) :
    0 <= n -> 2^n <= z < 2^(n+1) -> Z.lor z (Z.ones n) = 2^(n+1) - 1.
  Proof.
    move=> Hnn [Hlo Hhi].
    have Hp : 0 < 2^n by apply Z.pow_pos_nonneg; lia.
    have Hpow : 2^(n+1) = 2 * 2^n.
    { replace (n+1) with (Z.succ n) by lia. by rewrite (Z.pow_succ_r 2 n Hnn). }
    have Hones : Z.ones n = 2^n - 1 by rewrite Z.ones_equiv; lia.
    have Hzr : z mod 2^n = z - 2^n.
    { have -> : z = (z - 2^n) + 1 * 2^n by lia.
      rewrite Z.mod_add; first lia. rewrite Z.mod_small; lia. }
    have Hzq : z / 2^n = 1.
    { have -> : z = (z - 2^n) + 1 * 2^n by lia.
      rewrite Z.div_add; first lia. rewrite Z.div_small; lia. }
    have Hoq : (Z.ones n) / 2^n = 0 by rewrite Hones Z.div_small; lia.
    have Hor : (Z.ones n) mod 2^n = 2^n - 1 by rewrite Hones Z.mod_small; lia.
    have Hd : (Z.lor z (Z.ones n)) / 2^n = 1
      by rewrite (lor_div_pow2 n _ _ Hnn) Hzq Hoq.
    have Hm : (Z.lor z (Z.ones n)) mod 2^n = 2^n - 1.
    { rewrite (lor_mod_pow2 n _ _ Hnn) Hzr Hor Z.lor_comm.
      apply lor_full_max_attained; lia. }
    have := Z.div_mod (Z.lor z (Z.ones n)) (2^n) ltac:(lia).
    rewrite Hd Hm. lia.
  Qed.

  (** ** The both-free closed form.

      [max_lor_free] itself is in [BitwiseOps.v]: [max_lor] dispatches on
      [a = c = 0] and calls it, so it is on the executable path. *)

  Lemma log2_window (k z : Z) : 0 <= k -> 2^k <= z < 2^(k+1) -> Z.log2 z = k.
  Proof. move=> Hk Hz. apply Z.log2_unique; lia. Qed.

  Lemma ones_nonneg (p : Z) : 0 <= p -> 0 <= Z.ones p.
  Proof.
    move=> Hp. rewrite Z.ones_equiv.
    have := Z.pow_pos_nonneg 2 p ltac:(lia) Hp. lia.
  Qed.

  (** [Z.ones (Z.log2 s)] is the block of bits strictly below [s]'s top bit, so
      it never escapes a bound that [s] respects. *)
  Lemma ones_log2_lt (s M : Z) : 0 <= s -> 0 < M -> s < M ->
    Z.ones (Z.log2 s) < M.
  Proof.
    move=> Hs HM Hlt.
    case: (Z.eq_dec s 0) => [Heq|Hne].
    - rewrite Heq Z.log2_nonpos // Z.ones_equiv Z.pow_0_r; lia.
    - have := Z.log2_spec s ltac:(lia). rewrite Z.ones_equiv. lia.
  Qed.

  (** The spec form. [max_lor_free] dispatches on [0 < B land D] because that
      is the branch [ZInBits.log2_positive] needs; [Z.log2] answers [0] on the
      other side, which is the [Z.ones 0 = 0] its comment relies on. Unfolding
      leaves that case split open, so this lemma — which discharges it — is
      the way through. *)
  Lemma max_lor_free_E (B D : Z) :
    max_lor_free B D = Z.lor (Z.lor B D) (Z.ones (Z.log2 (Z.land B D))).
  Proof.
    rewrite /max_lor_free. case: (Z_lt_le_dec 0 (Z.land B D)) => H.
    - by rewrite ZInBits.onesE ZInBits.log2_positiveE.
    - by rewrite (Z.log2_nonpos _ H) Z.ones_equiv /= Z.lor_0_r.
  Qed.

  Lemma max_lor_free_comm (B D : Z) : max_lor_free B D = max_lor_free D B.
  Proof. by rewrite !max_lor_free_E (Z.lor_comm B D) (Z.land_comm B D). Qed.

  Lemma max_lor_free_nonneg (B D : Z) :
    0 <= B -> 0 <= D -> 0 <= max_lor_free B D.
  Proof.
    move=> HB HD. rewrite !max_lor_free_E Z.lor_nonneg. split.
    - by rewrite Z.lor_nonneg.
    - apply ones_nonneg, Z.log2_nonneg.
  Qed.

  Lemma max_lor_free_ge_lor (B D : Z) :
    0 <= B -> 0 <= D -> Z.lor B D <= max_lor_free B D.
  Proof.
    move=> HB HD. rewrite !max_lor_free_E. apply lor_ge_l.
    - by rewrite Z.lor_nonneg.
    - apply ones_nonneg, Z.log2_nonneg.
  Qed.

  (** Peeling the top bit off [B] alone. Since [D] lives strictly below it,
      the shared bits are untouched and the whole formula shifts by [2^k]. *)
  Lemma max_lor_free_peel (k B D : Z) : 0 <= k ->
    2^k <= B < 2^(k+1) -> 0 <= D < 2^k ->
    max_lor_free B D = 2^k + max_lor_free (B - 2^k) D.
  Proof.
    move=> Hk HB HD.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    have HB' : 0 <= B - 2^k < 2^k.
    { have Hpow : 2^(k+1) = 2 * 2^k.
      { replace (k+1) with (Z.succ k) by lia. by rewrite (Z.pow_succ_r 2 k Hk). }
      lia. }
    have HBeq : B = 2^k + (B - 2^k) by lia.
    have Hland : Z.land B D = Z.land (B - 2^k) D
      by rewrite {1}HBeq (land_split_top k (B - 2^k) D Hk HB' HD).
    have Hlor : Z.lor B D = 2^k + Z.lor (B - 2^k) D
      by rewrite {1}HBeq (lor_split_top k (B - 2^k) D Hk HB' HD).
    have Hs : 0 <= Z.land (B - 2^k) D < 2^k.
    { split; first by rewrite Z.land_nonneg; left; lia.
      have := land_le_l (B - 2^k) D ltac:(lia). lia. }
    have Hon : 0 <= Z.ones (Z.log2 (Z.land (B - 2^k) D)) < 2^k.
    { split; first by apply ones_nonneg, Z.log2_nonneg.
      apply ones_log2_lt; lia. }
    have Hw : 0 <= Z.lor (B - 2^k) D < 2^k.
    { split; first by rewrite Z.lor_nonneg; lia.
      apply lor_lt_pow2; lia. }
    rewrite !max_lor_free_E Hland Hlor.
    exact: (lor_split_top k _ _ Hk Hw Hon).
  Qed.

  (** Both operands carrying the top bit: the shared bit pins
      [Z.log2 (B & D)] to [k], and filling everything below it saturates the
      window. No recursion left — this is the case that terminates the
      closed form. *)
  Lemma max_lor_free_saturate (k B D : Z) : 0 <= k ->
    2^k <= B < 2^(k+1) -> 2^k <= D < 2^(k+1) ->
    max_lor_free B D = 2^(k+1) - 1.
  Proof.
    move=> Hk HB HD.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    have Hpow : 2^(k+1) = 2 * 2^k.
    { replace (k+1) with (Z.succ k) by lia. by rewrite (Z.pow_succ_r 2 k Hk). }
    have HB' : 0 <= B - 2^k < 2^k by lia.
    have HD' : 0 <= D - 2^k < 2^k by lia.
    have HBeq : B = 2^k + (B - 2^k) by lia.
    have HDeq : D = 2^k + (D - 2^k) by lia.
    have Hland : Z.land B D = 2^k + Z.land (B - 2^k) (D - 2^k)
      by rewrite {1}HBeq {1}HDeq (land_split_both k _ _ Hk HB' HD').
    have Hlor : Z.lor B D = 2^k + Z.lor (B - 2^k) (D - 2^k)
      by rewrite {1}HBeq {1}HDeq (lor_split_both k _ _ Hk HB' HD').
    have Hsb : Z.land (B - 2^k) (D - 2^k) <= B - 2^k
      by apply land_le_l; lia.
    have Hsnn : 0 <= Z.land (B - 2^k) (D - 2^k)
      by rewrite Z.land_nonneg; left; lia.
    have Hwb : Z.lor (B - 2^k) (D - 2^k) < 2^k by apply lor_lt_pow2; lia.
    have Hwnn : 0 <= Z.lor (B - 2^k) (D - 2^k) by rewrite Z.lor_nonneg; lia.
    have Hlog : Z.log2 (Z.land B D) = k by apply log2_window; lia.
    rewrite !max_lor_free_E Hlog. apply lor_ones_window; lia.
  Qed.

  (** One induction step, with the induction hypothesis passed in. Stated
      separately so the [B] high / [D] low case can be reused verbatim for its
      mirror image via [max_lor_free_comm]. *)
  Local Lemma bound_step_high_low (k B D x y : Z)
    (IH : forall B' D' x' y',
            0 <= B' < 2^k -> 0 <= D' < 2^k -> 0 <= x' <= B' -> 0 <= y' <= D' ->
            Z.lor x' y' <= max_lor_free B' D') :
    0 <= k -> 2^k <= B < 2^(k+1) -> 0 <= D < 2^k ->
    0 <= x <= B -> 0 <= y <= D ->
    Z.lor x y <= max_lor_free B D.
  Proof.
    move=> Hk HB HD Hx Hy.
    have Hp : 0 < 2^k by apply Z.pow_pos_nonneg; lia.
    have Hpow : 2^(k+1) = 2 * 2^k.
    { replace (k+1) with (Z.succ k) by lia. by rewrite (Z.pow_succ_r 2 k Hk). }
    have Hpeel := max_lor_free_peel k B D Hk HB HD.
    case: (Z.lt_ge_cases x (2^k)) => Hxm.
    - (* [x] stays below the split, so the result cannot reach [B] itself. *)
      have H1 : Z.lor x y < 2^k by apply lor_lt_pow2; lia.
      have H2 : B <= Z.lor B D by apply lor_ge_l; lia.
      have H3 : Z.lor B D <= max_lor_free B D by apply max_lor_free_ge_lor; lia.
      lia.
    - (* [x] carries the top bit; strip it and appeal to the hypothesis. *)
      have Hu : 0 <= x - 2^k < 2^k by lia.
      have Hxu : x = 2^k + (x - 2^k) by lia.
      have Hsplit : Z.lor x y = 2^k + Z.lor (x - 2^k) y
        by rewrite {1}Hxu (lor_split_top k (x - 2^k) y Hk Hu ltac:(lia)).
      have Hrec : Z.lor (x - 2^k) y <= max_lor_free (B - 2^k) D
        by apply: (IH (B - 2^k) D (x - 2^k) y); lia.
      lia.
  Qed.

  (** The bound, by induction on the window size. Four cases on which operands
      carry the top bit; only the mixed ones use the hypothesis, and the
      both-carry case needs no recursion at all. *)
  Lemma max_lor_free_bound_aux (n : InBits.t) : forall B D x y,
    0 <= B < ZInBits.pow2 n -> 0 <= D < ZInBits.pow2 n ->
    0 <= x <= B -> 0 <= y <= D ->
    Z.lor x y <= max_lor_free B D.
  Proof.
    elim/InBits.ind: n => [|n IH] B D x y HB HD Hx Hy.
    - move: HB HD. rewrite pow2_0 => HB HD.
      have -> : x = 0 by lia. have -> : y = 0 by lia.
      rewrite Z.lor_0_l. apply max_lor_free_nonneg; lia.
    - have Hk : 0 <= InBits.to_Z n by lia.
      have Hp : 0 < 2^(InBits.to_Z n) by apply Z.pow_pos_nonneg; lia.
      rewrite ZInBits.pow2E InBits.to_Z_succ in HB HD. rewrite ZInBits.pow2E in IH.
      have Hpow := pow2_succ _ Hk.
      case: (Z.lt_ge_cases B (2^(InBits.to_Z n))) => HBm;
      case: (Z.lt_ge_cases D (2^(InBits.to_Z n))) => HDm.
      + (* both below the split: the top bit plays no part *)
        apply: (IH B D x y); lia.
      + (* [D] carries it: mirror image of the next case *)
        rewrite max_lor_free_comm Z.lor_comm.
        apply: (bound_step_high_low (InBits.to_Z n) D B y x) => //; try lia.
      + (* [B] carries it *)
        apply: (bound_step_high_low (InBits.to_Z n) B D x y) => //; try lia.
      + (* both carry it: the window saturates, no recursion needed *)
        rewrite (max_lor_free_saturate (InBits.to_Z n) B D Hk ltac:(lia) ltac:(lia)).
        have := lor_lt_pow2 (InBits.to_Z n + 1) x y ltac:(lia) ltac:(lia) ltac:(lia).
        lia.
  Qed.

  Lemma lt_pow2_log2_succ (a : Z) : 0 <= a -> a < 2^(Z.log2 a + 1).
  Proof.
    move=> Ha. case: (Z.eq_dec a 0) => [Heq|Hne].
    - rewrite Heq Z.log2_nonpos //=; lia.
    - have := Z.log2_spec a ltac:(lia). lia.
  Qed.

  (** The both-free closed form is an upper bound, at any size. *)
  Lemma max_lor_free_bound (B D x y : Z) :
    0 <= x <= B -> 0 <= y <= D -> Z.lor x y <= max_lor_free B D.
  Proof.
    move=> Hx Hy.
    have HlB := Z.log2_nonneg B. have HlD := Z.log2_nonneg D.
    have Hm : 0 <= Z.max (Z.log2 B) (Z.log2 D) + 1 by lia.
    set n := InBits.of_Z_unchecked _ Hm.
    have Hn : InBits.to_Z n = Z.max (Z.log2 B) (Z.log2 D) + 1 by exact: InBits.of_Z_uncheckedE.
    have Hbound : forall a, 0 <= a -> Z.log2 a <= Z.max (Z.log2 B) (Z.log2 D) ->
                            a < ZInBits.pow2 n.
    { move=> a Ha Hla. rewrite ZInBits.pow2E Hn.
      have H1 := lt_pow2_log2_succ a Ha.
      have H2 : 2^(Z.log2 a + 1) <= 2^(Z.max (Z.log2 B) (Z.log2 D) + 1)
        by apply Z.pow_le_mono_r; lia.
      lia. }
    apply: (max_lor_free_bound_aux n B D x y); try lia.
    - split; [lia | apply Hbound; lia].
    - split; [lia | apply Hbound; lia].
  Qed.

  Lemma max_lor_free_0 : max_lor_free 0 0 = 0.
  Proof. by rewrite !max_lor_free_E Z.land_0_l Z.log2_nonpos // Z.ones_equiv. Qed.

  (** ... and it is attained, by the same case analysis. The witnesses are
      what Warren's algorithm computes: keep both bounds while their top bits
      are disjoint, and at the first bit they share, drop it from one side and
      fill everything below. *)
  Lemma max_lor_free_attained_aux (n : InBits.t) : forall B D,
    0 <= B < ZInBits.pow2 n -> 0 <= D < ZInBits.pow2 n ->
    exists x y, 0 <= x <= B /\ 0 <= y <= D /\ Z.lor x y = max_lor_free B D.
  Proof.
    elim/InBits.ind: n => [|n IH] B D HB HD.
    - move: HB HD. rewrite pow2_0 => HB HD.
      have -> : B = 0 by lia. have -> : D = 0 by lia.
      exists 0, 0. rewrite Z.lor_0_l max_lor_free_0. by repeat split.
    - have Hk : 0 <= InBits.to_Z n by lia.
      have Hp : 0 < 2^(InBits.to_Z n) by apply Z.pow_pos_nonneg; lia.
      rewrite ZInBits.pow2E InBits.to_Z_succ in HB HD. rewrite ZInBits.pow2E in IH.
      have Hpow := pow2_succ _ Hk.
      case: (Z.lt_ge_cases B (2^(InBits.to_Z n))) => HBm;
      case: (Z.lt_ge_cases D (2^(InBits.to_Z n))) => HDm.
      + (* both below: the top bit plays no part *)
        apply: (IH B D); lia.
      + (* [D] carries it: recurse on its low part and put the bit back *)
        have Hpeel : max_lor_free B D
                     = 2^(InBits.to_Z n) + max_lor_free B (D - 2^(InBits.to_Z n)).
        { rewrite max_lor_free_comm
            (max_lor_free_peel (InBits.to_Z n) D B Hk ltac:(lia) ltac:(lia)).
          by rewrite (max_lor_free_comm (D - 2^(InBits.to_Z n)) B). }
        have [x [y [Hx [Hy Heq]]]] :=
          IH B (D - 2^(InBits.to_Z n)) ltac:(lia) ltac:(lia).
        exists x, (2^(InBits.to_Z n) + y). repeat split; try lia.
        rewrite Z.lor_comm (lor_split_top (InBits.to_Z n) y x Hk ltac:(lia) ltac:(lia)).
        rewrite Z.lor_comm Heq. lia.
      + (* [B] carries it *)
        have Hpeel := max_lor_free_peel (InBits.to_Z n) B D Hk ltac:(lia) ltac:(lia).
        have [x [y [Hx [Hy Heq]]]] :=
          IH (B - 2^(InBits.to_Z n)) D ltac:(lia) ltac:(lia).
        exists (2^(InBits.to_Z n) + x), y. repeat split; try lia.
        rewrite (lor_split_top (InBits.to_Z n) x y Hk ltac:(lia) ltac:(lia)) Heq. lia.
      + (* both carry it: drop the shared bit from the left and fill below *)
        have Hsat :=
          max_lor_free_saturate (InBits.to_Z n) B D Hk ltac:(lia) ltac:(lia).
        exists (2^(InBits.to_Z n) - 1), D. repeat split; try lia.
        have HD' : 0 <= D - 2^(InBits.to_Z n) < 2^(InBits.to_Z n) by lia.
        have HDeq : D = 2^(InBits.to_Z n) + (D - 2^(InBits.to_Z n)) by lia.
        rewrite Z.lor_comm {1}HDeq
          (lor_split_top (InBits.to_Z n) (D - 2^(InBits.to_Z n)) (2^(InBits.to_Z n) - 1)
             Hk HD' ltac:(lia)).
        rewrite Z.lor_comm (lor_full_max_attained (InBits.to_Z n) _ Hk HD'). lia.
  Qed.

  Lemma max_lor_free_attained (B D : Z) : 0 <= B -> 0 <= D ->
    exists x y, 0 <= x <= B /\ 0 <= y <= D /\ Z.lor x y = max_lor_free B D.
  Proof.
    move=> HB HD.
    have HlB := Z.log2_nonneg B. have HlD := Z.log2_nonneg D.
    have Hm : 0 <= Z.max (Z.log2 B) (Z.log2 D) + 1 by lia.
    set n := InBits.of_Z_unchecked _ Hm.
    have Hn : InBits.to_Z n = Z.max (Z.log2 B) (Z.log2 D) + 1 by exact: InBits.of_Z_uncheckedE.
    have Hbound : forall a, 0 <= a -> Z.log2 a <= Z.max (Z.log2 B) (Z.log2 D) ->
                            a < ZInBits.pow2 n.
    { move=> a Ha Hla. rewrite ZInBits.pow2E Hn.
      have H1 := lt_pow2_log2_succ a Ha.
      have H2 : 2^(Z.log2 a + 1) <= 2^(Z.max (Z.log2 B) (Z.log2 D) + 1)
        by apply Z.pow_le_mono_r; lia.
      lia. }
    apply: (max_lor_free_attained_aux n B D).
    - split; [lia | apply Hbound; lia].
    - split; [lia | apply Hbound; lia].
  Qed.

End Lor_nonneg.

(** * [Z.lor] on intervals: the both-free case, at the abstraction level.

    The first genuinely α-complete bitwise transfer function. For two intervals
    with lower bound 0, the best abstraction of the OR image is
    [[0, max_lor_free B D]]: the minimum is [0|0], the maximum is the closed
    form of [Lor_nonneg].

    Note the shape of the proof. Everything abstract is discharged by the one
    call to [is_alpha_itv_attained]; what remains is arithmetic — an
    attainment witness for each bound and a bracketing fact. That is the whole
    method, and it is what the general case (lower bounds, then the sign split)
    will reuse unchanged: only the two witnesses and the two bounds change. *)

Section Interval_lor_free.

  Lemma interval_lor_free_is_alpha (B D : Z) : 0 <= B -> 0 <= D ->
    IsAlpha (A:=itv)
      (WithTop.NotTop 0, WithTop.NotTop (max_lor_free B D))
      (collecting_binary_forward Z.lor
         (γ[itv] (WithTop.NotTop 0, WithTop.NotTop B))
         (γ[itv] (WithTop.NotTop 0, WithTop.NotTop D))).
  Proof.
    move=> HB HD.
    have [x [y [Hx [Hy Heq]]]] := max_lor_free_attained B D HB HD.
    apply: is_alpha_itv_attained.
    - (* [0] is attained, by [0|0] *)
      unfold_set. exists 0, 0. rewrite Z.lor_0_l.
      repeat split; unfold_set; simpl; lia.
    - (* the closed form is attained, by step 3's witnesses *)
      unfold_set. exists x, y.
      repeat split; unfold_set; simpl; lia.
    - (* and every element is bracketed *)
      move=> z. unfold_set => -[c2 [c1 [Hc2 [Hc1 Hz]]]].
      unfold_set in Hc2; unfold_set in Hc1; simpl in Hc2, Hc1.
      rewrite -Hz. split.
      + rewrite Z.lor_nonneg. lia.
      + apply max_lor_free_bound; lia.
  Qed.

End Interval_lor_free.

(** * Bit-order machinery for the general (lower-bounded) case.

    [max_lor_free] handles [a = c = 0], where the move that produces it — at
    the highest bit shared by [b] and [d], clear it on one side and fill
    everything below — is always legal. With a lower bound it is legal only if
    the lowered value stays [>= a], and the whole of Warren's [maxOR] is that
    guard. Reasoning about it needs to compare two numbers by their highest
    differing bit, which is what this section provides.

    The key trick: the highest bit where [v] and [w] differ is
    [Z.log2 (Z.lxor v w)] — no bounded search needed, since [lxor] has a bit
    set exactly where they differ. *)

Section Bit_order.

  (** [v] and [w] have the same bits strictly above [r]. *)
  Definition agree_above (r v w : Z) : Prop :=
    forall i, r < i -> Z.testbit v i = Z.testbit w i.

  (** Agreement above [r] is the same as agreeing on the high half. *)
  Lemma agree_above_refl (r v : Z) : agree_above r v v.
  Proof. by move=> i Hi. Qed.

  Lemma agree_above_sym (r v w : Z) : agree_above r v w -> agree_above r w v.
  Proof. move=> H i Hi. by rewrite (H i Hi). Qed.

  Lemma agree_above_trans (r u v w : Z) :
    agree_above r u v -> agree_above r v w -> agree_above r u w.
  Proof. move=> H1 H2 i Hi. by rewrite (H1 i Hi) (H2 i Hi). Qed.

  Lemma agree_above_div (r v w : Z) : 0 <= r ->
    agree_above r v w -> v / 2^(r+1) = w / 2^(r+1).
  Proof.
    move=> Hr Hag. apply Z.bits_inj'; move=> i Hi.
    rewrite !Z.div_pow2_bits; try lia.
    apply: Hag. lia.
  Qed.

  (** A value below [2^(r+1)] with bit [r] clear is below [2^r]. *)
  Lemma lt_pow2_of_bit_clear (r z : Z) : 0 <= r ->
    0 <= z < 2^(r+1) -> Z.testbit z r = false -> z < 2^r.
  Proof.
    move=> Hr Hz Hb.
    case: (Z.lt_ge_cases z (2^r)) => [//|Hge].
    have Hlog : Z.log2 z = r by apply log2_window; lia.
    have Hpos : 0 < z.
    { have := Z.pow_pos_nonneg 2 r ltac:(lia) Hr. lia. }
    by move: (Z.bit_log2 z Hpos); rewrite Hlog Hb.
  Qed.

  (** Two values agreeing above [r] are ordered by bit [r]. *)
  Lemma lt_of_agree_above (r v w : Z) :
    0 <= r -> 0 <= v -> 0 <= w -> agree_above r v w ->
    Z.testbit v r = true -> Z.testbit w r = false -> w < v.
  Proof.
    move=> Hr Hv Hw Hag Hbv Hbw.
    have Hr1 : 0 <= r + 1 by lia.
    have Hp : 0 < 2^(r+1) by apply Z.pow_pos_nonneg; lia.
    have Hdiv := agree_above_div r v w Hr Hag.
    have Hmv : 2^r <= v mod 2^(r+1).
    { apply: (pow2_le_of_testbit _ r); [ apply Z.mod_pos_bound; lia | lia |].
      by rewrite Z.mod_pow2_bits_low //; lia. }
    have Hmw : w mod 2^(r+1) < 2^r.
    { apply: (lt_pow2_of_bit_clear r); [lia | | ].
      - have := Z.mod_pos_bound w (2^(r+1)) ltac:(lia). lia.
      - by rewrite Z.mod_pow2_bits_low //; lia. }
    have Hv' := Z.div_mod v (2^(r+1)) ltac:(lia).
    have Hw' := Z.div_mod w (2^(r+1)) ltac:(lia).
    rewrite Hdiv in Hv'. lia.
  Qed.

  (** The highest bit at which [v] and [B] differ, read off [Z.lxor]. If [v]
      has a 1 where [B] has a 0, that bit is *not* the highest difference —
      above it [B] must carry a 1 that [v] lacks, which is what makes
      [v <= B] possible. This is the workhorse of the upper-bound proof, used
      twice. *)
  Lemma le_highest_diff (v B k : Z) :
    0 <= v -> v <= B -> 0 <= k ->
    Z.testbit v k = true -> Z.testbit B k = false ->
    exists r, k < r /\ Z.testbit B r = true /\ Z.testbit v r = false
              /\ agree_above r v B.
  Proof.
    move=> Hv Hle Hk Hbv HbB.
    have HB : 0 <= B by lia.
    have Hx : 0 <= Z.lxor v B by rewrite Z.lxor_nonneg; split; lia.
    have Hxk : Z.testbit (Z.lxor v B) k = true by rewrite Z.lxor_spec Hbv HbB.
    have Hxpos : 0 < Z.lxor v B.
    { have := pow2_le_of_testbit _ k Hx Hk Hxk.
      have := Z.pow_pos_nonneg 2 k ltac:(lia) Hk. lia. }
    set r := Z.log2 (Z.lxor v B).
    have Hr0 : 0 <= r by apply Z.log2_nonneg.
    have Hdiff : Z.testbit v r <> Z.testbit B r.
    { move: (Z.bit_log2 _ Hxpos). rewrite -/r Z.lxor_spec.
      by case: (Z.testbit v r); case: (Z.testbit B r). }
    have Hag : agree_above r v B.
    { move=> i Hi. move: (Z.bits_above_log2 (Z.lxor v B) i Hx ltac:(lia)).
      rewrite Z.lxor_spec. by case: (Z.testbit v i); case: (Z.testbit B i). }
    have Hkr : k <= r.
    { have H1 := pow2_le_of_testbit _ k Hx Hk Hxk.
      have H2 : Z.log2 (2^k) <= r.
      { rewrite /r. by apply Z.log2_le_mono. }
      have H3 : Z.log2 (2^k) = k by apply Z.log2_pow2; lia.
      lia. }
    have HBr : Z.testbit B r = true.
    { case Hcase : (Z.testbit B r) => //.
      have Hvr : Z.testbit v r = true by move: Hdiff; rewrite Hcase; case: (Z.testbit v r).
      have := lt_of_agree_above r v B Hr0 Hv HB Hag Hvr Hcase. lia. }
    have Hvr : Z.testbit v r = false
      by move: Hdiff; rewrite HBr; case: (Z.testbit v r).
    exists r; repeat split => //.
    have : k <> r by move=> Heq; move: HbB; rewrite Heq HBr.
    lia.
  Qed.

  (** Companion for a strict inequality with no bit supplied: the highest
      differing bit is where the larger value carries the 1. *)
  Lemma lt_highest_bit (P u : Z) :
    0 <= P -> P < u ->
    exists q, 0 <= q /\ Z.testbit u q = true /\ Z.testbit P q = false
              /\ agree_above q u P.
  Proof.
    move=> HP Hlt.
    have Hu : 0 <= u by lia.
    have Hx : 0 <= Z.lxor P u by rewrite Z.lxor_nonneg; split; lia.
    have Hne : Z.lxor P u <> 0.
    { move=> H. have HPu : P = u.
      { apply Z.bits_inj'; move=> i Hi.
        move: (f_equal (fun z => Z.testbit z i) H).
        rewrite Z.lxor_spec Z.bits_0.
        by case: (Z.testbit P i); case: (Z.testbit u i). }
      lia. }
    have Hxpos : 0 < Z.lxor P u by lia.
    set q := Z.log2 (Z.lxor P u).
    have Hq0 : 0 <= q by apply Z.log2_nonneg.
    have Hdiff : Z.testbit P q <> Z.testbit u q.
    { move: (Z.bit_log2 _ Hxpos). rewrite -/q Z.lxor_spec.
      by case: (Z.testbit P q); case: (Z.testbit u q). }
    have Hag : agree_above q u P.
    { move=> i Hi. move: (Z.bits_above_log2 (Z.lxor P u) i Hx ltac:(lia)).
      rewrite Z.lxor_spec. by case: (Z.testbit P i); case: (Z.testbit u i). }
    have Huq : Z.testbit u q = true.
    { case Hcase : (Z.testbit u q) => //.
      have HPq : Z.testbit P q = true
        by move: Hdiff; rewrite Hcase; case: (Z.testbit P q).
      have Hag2 : agree_above q P u
        by move=> i Hi; symmetry; exact: (Hag i Hi).
      have := lt_of_agree_above q P u Hq0 HP Hu Hag2 HPq Hcase. lia. }
    have HPq : Z.testbit P q = false
      by move: Hdiff; rewrite Huq; case: (Z.testbit P q).
    by exists q.
  Qed.

End Bit_order.

(** * [lower_at]: the bound-lowering move, and what it does to an OR. *)

Section Lower_at.

  (** The scans pass the place value [2^p] rather than the index [p], so
      [lower_at] takes the mask. Everything below is stated at [2^p], and this
      is the one lemma that unfolds it: [Z.pred (2^p)] is [Z.ones p]
      ([Z.ones_equiv]), so the theory reads exactly as it did when [lower_at]
      took the index. *)
  Lemma lower_at_pow2 (v p : Z) :
    lower_at v (2^p) = Z.lor (Z.ldiff v (2^p)) (Z.ones p).
  Proof. by rewrite /lower_at Z.ones_equiv. Qed.

  Lemma lor_le_add (x y : Z) : 0 <= x -> 0 <= y -> Z.lor x y <= x + y.
  Proof.
    move=> Hx Hy. rewrite lor_as_add.
    have H : Z.ldiff x y <= x.
    { have Hs := land_add_ldiff x y.
      have : 0 <= Z.land x y by rewrite Z.land_nonneg; left.
      lia. }
    lia.
  Qed.

  Lemma testbit_lower_at (v p i : Z) : 0 <= p -> 0 <= i ->
    Z.testbit (lower_at v (2^p)) i =
      (if i <? p then true else if i =? p then false else Z.testbit v i).
  Proof.
    move=> Hp Hi. rewrite lower_at_pow2 Z.lor_spec Z.ldiff_spec Z.pow2_bits_eqb //.
    case: (Z.ltb_spec i p) => Hip.
    - have -> : Z.testbit (Z.ones p) i = true by apply Z.ones_spec_low; lia.
      by rewrite orbT.
    - have -> : Z.testbit (Z.ones p) i = false by apply Z.ones_spec_high; lia.
      case: (Z.eqb_spec i p) => Hie.
      + by rewrite Hie Z.eqb_refl andbF.
      + have -> : (p =? i) = false by apply/Z.eqb_neq; lia.
        by rewrite andbT orbF.
  Qed.

  Lemma lower_at_nonneg (v p : Z) : 0 <= p -> 0 <= v -> 0 <= lower_at v (2^p).
  Proof.
    move=> Hp Hv. rewrite lower_at_pow2 Z.lor_nonneg.
    split; [exact: ldiff_nonneg_l | exact: ones_nonneg].
  Qed.

  Lemma testbit_lower_at_at (v p : Z) : 0 <= p -> Z.testbit (lower_at v (2^p)) p = false.
  Proof.
    move=> Hp.
    by rewrite (testbit_lower_at v p p Hp Hp) Z.ltb_irrefl Z.eqb_refl.
  Qed.

  (** Clearing a set bit is subtraction. *)
  Lemma ldiff_pow2_eq (v p : Z) : 0 <= p ->
    Z.testbit v p = true -> Z.ldiff v (2^p) = v - 2^p.
  Proof.
    move=> Hp Hb.
    have Hsum := land_add_ldiff v (2^p).
    have Hl : Z.land v (2^p) = 2^p.
    { apply Z.bits_inj'; move=> i Hi.
      rewrite Z.land_spec Z.pow2_bits_eqb //.
      case: (Z.eqb_spec p i) => [<-|Hne]; first by rewrite Hb.
      by rewrite andbF. }
    lia.
  Qed.

  (** Lowering strictly decreases a bound whose bit [p] is set. *)
  Lemma lower_at_lt (v p : Z) : 0 <= p -> 0 <= v ->
    Z.testbit v p = true -> lower_at v (2^p) < v.
  Proof.
    move=> Hp Hv Hb.
    have Hpp : 0 < 2^p by apply Z.pow_pos_nonneg; lia.
    have Hd := ldiff_pow2_eq v p Hp Hb.
    have Hones : Z.ones p = 2^p - 1 by rewrite Z.ones_equiv; lia.
    have Hnn : 0 <= Z.ldiff v (2^p) by apply ldiff_nonneg_l.
    have := lor_le_add (Z.ldiff v (2^p)) (Z.ones p) Hnn (ones_nonneg p Hp).
    rewrite lower_at_pow2 Hd Hones. lia.
  Qed.

  (** The whole point of the move: OR-ing the lowered bound against the other
      one fills every bit below [p], and changes nothing above.

      The [Z.lor_spec] rewrites are split on purpose. A single [!Z.lor_spec]
      keeps going after the outer OR and unfolds straight through [lower_at]'s
      [Definition] to reach the one inside it, and then [testbit_lower_at] has
      nothing to match. One rewrite for the outer OR, the bit profile lemma,
      then the rest. *)
  Lemma lower_at_lor (b d p : Z) : 0 <= p ->
    Z.testbit b p = true -> Z.testbit d p = true ->
    Z.lor (lower_at b (2^p)) d = Z.lor (Z.lor b d) (Z.ones p).
  Proof.
    move=> Hp Hb Hd. apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lor_spec (testbit_lower_at b p i Hp Hi) !Z.lor_spec.
    case: (Z.ltb_spec i p) => Hip.
    - have -> : Z.testbit (Z.ones p) i = true by apply Z.ones_spec_low; lia.
      by rewrite orbT.
    - have -> : Z.testbit (Z.ones p) i = false by apply Z.ones_spec_high; lia.
      rewrite orbF. case: (Z.eqb_spec i p) => Hie; last by [].
      by rewrite Hie Hb Hd.
  Qed.

  Lemma lower_at_agree (B r : Z) : 0 <= r -> agree_above r (lower_at B (2^r)) B.
  Proof.
    move=> Hr i Hi. rewrite (testbit_lower_at B r i Hr ltac:(lia)).
    have -> : (i <? r) = false by apply/Z.ltb_ge; lia.
    have -> : (i =? r) = false by apply/Z.eqb_neq; lia.
    done.
  Qed.

  (** Below the split, the lowered bound is all ones. *)
  Lemma lower_at_mod (B r : Z) : 0 <= r -> 0 <= B ->
    Z.testbit B r = true -> lower_at B (2^r) mod 2^(r+1) = 2^r - 1.
  Proof.
    move=> Hr HB Hb.
    have Hpp : 0 < 2^r by apply Z.pow_pos_nonneg; lia.
    have Hpow : 2^(r+1) = 2 * 2^r.
    { replace (r+1) with (Z.succ r) by lia. by rewrite (Z.pow_succ_r 2 r Hr). }
    have Hones : Z.ones r = 2^r - 1 by rewrite Z.ones_equiv; lia.
    have HBm : 2^r <= B mod 2^(r+1).
    { apply: (pow2_le_of_testbit _ r); [apply Z.mod_pos_bound; lia | lia |].
      by rewrite Z.mod_pow2_bits_low //; lia. }
    have HBm2 := Z.mod_pos_bound B (2^(r+1)) ltac:(lia).
    have Hsub : (B - 2^r) mod 2^(r+1) = B mod 2^(r+1) - 2^r.
    { have HBdm := Z.div_mod B (2^(r+1)) ltac:(lia).
      have -> : B - 2^r = (B mod 2^(r+1) - 2^r) + (B / 2^(r+1)) * 2^(r+1) by lia.
      rewrite Z.mod_add; first lia. apply Z.mod_small; lia. }
    rewrite lower_at_pow2 (lor_mod_pow2 (r+1) _ _ ltac:(lia))
            (ldiff_pow2_eq B r Hr Hb) Hsub.
    have -> : Z.ones r mod 2^(r+1) = 2^r - 1
      by rewrite Hones; apply Z.mod_small; lia.
    rewrite Z.lor_comm. apply lor_full_max_attained; lia.
  Qed.

  (** Anything that agrees with [B] above [r] and has bit [r] clear is below
      the lowered bound. This is what turns "[x] is in range" into "bit [r]
      was feasible". *)
  Lemma le_lower_at (v B r : Z) :
    0 <= r -> 0 <= v -> 0 <= B ->
    Z.testbit v r = false -> Z.testbit B r = true ->
    agree_above r v B -> v <= lower_at B (2^r).
  Proof.
    move=> Hr Hv HB Hvr HBr Hag.
    have Hpp : 0 < 2^r by apply Z.pow_pos_nonneg; lia.
    have Hp1 : 0 < 2^(r+1) by apply Z.pow_pos_nonneg; lia.
    have Hdv := agree_above_div r v B Hr Hag.
    have Hdl := agree_above_div r (lower_at B (2^r)) B Hr (lower_at_agree B r Hr).
    have Hml := lower_at_mod B r Hr HB HBr.
    have Hmv : v mod 2^(r+1) < 2^r.
    { apply: (lt_pow2_of_bit_clear r); [lia | |].
      - have := Z.mod_pos_bound v (2^(r+1)) ltac:(lia). lia.
      - by rewrite Z.mod_pow2_bits_low //; lia. }
    have Hv2 := Z.div_mod v (2^(r+1)) ltac:(lia).
    have Hl2 := Z.div_mod (lower_at B (2^r)) (2^(r+1)) ltac:(lia).
    rewrite Hdv in Hv2. rewrite Hdl Hml in Hl2. lia.
  Qed.

  Lemma testbit_lor_ones (w p i : Z) : 0 <= p -> 0 <= i ->
    Z.testbit (Z.lor w (Z.ones p)) i =
      (if i <? p then true else Z.testbit w i).
  Proof.
    move=> Hp Hi. rewrite Z.lor_spec.
    case: (Z.ltb_spec i p) => Hip.
    - have -> : Z.testbit (Z.ones p) i = true by apply Z.ones_spec_low; lia.
      by rewrite orbT.
    - have -> : Z.testbit (Z.ones p) i = false by apply Z.ones_spec_high; lia.
      by rewrite orbF.
  Qed.

End Lower_at.

(** * [max_lor]: Warren's [maxOR] for non-negative bounds. *)

Section Max_lor.

  (** The spec forms of the two definitions this section reasons about.
      [scan_fuel] dispatches on [0 < b lor d] so that a proof-carrying
      primitive can be named instead of a guard, and [max_lor] masks with
      [ZInBits.ones] at the scan's own [InBits.t] index (see [BitwiseOps.v]); these
      state them in the plain [Z.log2] / [Z.ones] vocabulary everything below
      uses. [scan_fuel] is shared with the [land] and [lxor] scans — it is
      stated here because this is where it is first needed. *)
  Lemma scan_fuel_E (b d : Z) :
    InBits.to_Z (scan_fuel b d) = Z.log2 (Z.lor b d) + 1.
  Proof.
    rewrite /scan_fuel /scan_fuel_of. case: (Z_lt_le_dec 0 (Z.lor b d)) => H.
    - exact: ZInBits.numbits_pos.
    - by have := Z.log2_nonpos _ H; lia.
  Qed.

  Lemma max_lor_E (a b c d : Z) :
    max_lor a b c d
    = if ((a =? 0) && (c =? 0))%bool then max_lor_free b d
      else Z.lor (Z.lor b d)
             (Z.ones (InBits.to_Z (max_lor_aux (scan_fuel b d) a b c d))).
  Proof.
    rewrite /max_lor. case: ((a =? 0) && (c =? 0))%bool => //.
    by rewrite ZInBits.onesE.
  Qed.

  (** ** What the search returns. Everything below uses only these three
      facts, never the search itself.

      [max_lor_aux_S] is the one place [find_down] is visible: it presents a
      step at the index's own [ZInBits.pow2 k]. *)

  (** The scans index bits by the [InBits.t] they count down, so that
      [ZInBits.testbit] extracts to a bare [Z.testbit]; the theory
      reads them at [InBits.to_Z], because that is what [le_highest_diff] and
      friends hand it. [InBits.of_Z_unchecked] / [InBits.to_Z] are the whole
      difference, and this lemma is where it is paid. *)
  Lemma shared_feasibleE (a b c d : Z) (k : InBits.t) :
    shared_feasible a b c d (Z.land b d) k (ZInBits.pow2 k)
    = (Z.testbit (Z.land b d) (InBits.to_Z k)
       && ((a <=? lower_at b (2 ^ InBits.to_Z k))
           || (c <=? lower_at d (2 ^ InBits.to_Z k))))%bool.
  Proof. by rewrite /shared_feasible ZInBits.testbitE ZInBits.pow2E. Qed.

  Lemma max_lor_aux_S (k : InBits.t) (a b c d : Z) :
    max_lor_aux (InBits.succ k) a b c d
    = if shared_feasible a b c d (Z.land b d) k (ZInBits.pow2 k)
      then k
      else max_lor_aux k a b c d.
  Proof.
    rewrite /max_lor_aux InBits.find_down_succ /lor_step.
    by case: ifP.
  Qed.

  Lemma max_lor_aux_sound (fuel : InBits.t) (a b c d : Z) :
    max_lor_aux fuel a b c d = InBits.zero \/
    shared_feasible a b c d (Z.land b d) (max_lor_aux fuel a b c d)
                    (ZInBits.pow2 (max_lor_aux fuel a b c d)) = true.
  Proof.
    elim/InBits.ind: fuel => [|k IH]; first by left.
    rewrite max_lor_aux_S.
    by case Hcase : (shared_feasible a b c d (Z.land b d) k (ZInBits.pow2 k));
      [right|].
  Qed.

  (** Nothing feasible below the fuel is missed: the result really is the
      *highest* one, which is what the upper-bound proof needs. *)
  Lemma max_lor_aux_ge (fuel : InBits.t) (a b c d : Z) (q : InBits.t) :
    InBits.lt q fuel ->
    shared_feasible a b c d (Z.land b d) q (ZInBits.pow2 q) = true ->
    InBits.le q (max_lor_aux fuel a b c d).
  Proof.
    elim/InBits.ind: fuel => [|k IH].
    - move=> Hq Hf. lia.
    - move=> Hq Hf. rewrite max_lor_aux_S.
      case Hcase : (shared_feasible a b c d (Z.land b d) k (ZInBits.pow2 k));
        first by lia.
      apply: IH; last exact Hf.
      have Hne : q <> k.
      { move=> Heq. rewrite Heq in Hf. by rewrite Hf in Hcase. }
      lia.
  Qed.

  (** ** Attainment. *)

  Lemma max_lor_attained (a b c d : Z) :
    0 <= a <= b -> 0 <= c <= d ->
    exists x y, a <= x <= b /\ c <= y <= d /\ Z.lor x y = max_lor a b c d.
  Proof.
    move=> Ha Hc. rewrite max_lor_E.
    case Hfree : ((a =? 0) && (c =? 0)).
    { (* both lower bounds free: the closed form, attained by [Lor_nonneg] *)
      move: Hfree => /andP [/Z.eqb_eq Ha0 /Z.eqb_eq Hc0]; subst a c.
      exact: (max_lor_free_attained b d ltac:(lia) ltac:(lia)). }
    set p := max_lor_aux _ a b c d.
    have Hp0 := InBits.to_Z_nonneg p.
    case: (InBits.eqP p InBits.zero) => [Hp|Hpne].
    - (* nothing can be lowered: the answer is just [b|d] *)
      exists b, d.
      have Hones0 : Z.ones 0 = 0 by rewrite Z.ones_equiv Z.pow_0_r.
      rewrite Hp InBits.to_Z_zero Hones0 Z.lor_0_r. repeat split; lia.
    - (* [p] is a feasible shared bit *)
      have Hfeas : shared_feasible a b c d (Z.land b d) p (ZInBits.pow2 p) = true.
      { case: (max_lor_aux_sound (scan_fuel b d) a b c d) => [H|//].
        by exfalso; apply: Hpne. }
      have Hplt : 0 < InBits.to_Z p by lia.
      move: Hfeas; rewrite shared_feasibleE => /andP [Hshare Hlow].
      move: Hshare; rewrite Z.land_spec => /andP [Hbp Hdp].
      move: Hlow => /orP [Hl|Hl]; move: Hl => /Z.leb_le Hl.
      + exists (lower_at b (2^InBits.to_Z p)), d. repeat split; try lia.
        * have := lower_at_lt b (InBits.to_Z p) Hp0 ltac:(lia) Hbp. lia.
        * exact: (lower_at_lor b d (InBits.to_Z p) Hp0 Hbp Hdp).
      + exists b, (lower_at d (2^InBits.to_Z p)). repeat split; try lia.
        * have := lower_at_lt d (InBits.to_Z p) Hp0 ltac:(lia) Hdp. lia.
        * rewrite Z.lor_comm (lower_at_lor d b (InBits.to_Z p) Hp0 Hdp Hbp).
          by rewrite (Z.lor_comm d b).
  Qed.

  (** ** The upper bound.

      Suppose some [x|y] exceeds [max_lor a b c d]. Look at the highest bit [q]
      where they differ. It sits above [p] (below [p] the answer is all ones),
      and [b] and [d] are both 0 there. Whichever operand supplies the 1 must,
      to stay under its own upper bound, have a *higher* bit where that bound
      carries a 1 it does not — and at that bit the lowering move is available,
      making it feasible and hence [<= p]. Contradiction. The second case needs
      the same step once more, one level up. *)

  Lemma shared_feasible_comm (a b c d : Z) (k : InBits.t) (pv : Z) :
    shared_feasible c d a b (Z.land d b) k pv = shared_feasible a b c d (Z.land b d) k pv.
  Proof. by rewrite /shared_feasible (Z.land_comm d b) orbC. Qed.

  (** The core step, with the operand that carries the offending bit on the
      left. Applied twice, the second time with the two operands swapped. *)
  Local Lemma no_higher_feasible (a b c d x y : Z) (p : InBits.t) (q : Z) :
    0 <= a -> a <= x -> x <= b -> 0 <= c -> c <= y -> y <= d ->
    InBits.to_Z p <= q -> 0 <= q ->
    Z.testbit b q = false -> Z.testbit d q = false -> Z.testbit x q = true ->
    (forall i, q < i -> Z.testbit (Z.lor x y) i = Z.testbit (Z.lor b d) i) ->
    (forall k : InBits.t,
       shared_feasible a b c d (Z.land b d) k (ZInBits.pow2 k) = true -> InBits.le k p) ->
    False.
  Proof.
    move=> Ha Hax Hxb Hc Hcy Hyd Hpq Hq0 Hbq Hdq Hxq Hag Hfeas.
    have Hxnn : 0 <= x by lia.
    have Hynn : 0 <= y by lia.
    have Hbnn : 0 <= b by lia.
    have Hdnn : 0 <= d by lia.
    have [r [Hqr [Hbr [Hxr Hagr]]]] := le_highest_diff x b q Hxnn Hxb Hq0 Hxq Hbq.
    have Hr0 : 0 <= r by lia.
    have Hxyr : Z.testbit (Z.lor x y) r = true.
    { rewrite (Hag r ltac:(lia)). by rewrite Z.lor_spec Hbr. }
    have Hyr : Z.testbit y r = true by move: Hxyr; rewrite Z.lor_spec Hxr.
    case Hdr : (Z.testbit d r).
    - have Hle := le_lower_at x b r Hr0 Hxnn Hbnn Hxr Hbr Hagr.
      have Hfr : shared_feasible a b c d (Z.land b d) (InBits.of_Z_unchecked r Hr0)
                   (ZInBits.pow2 (InBits.of_Z_unchecked r Hr0)) = true.
      { rewrite shared_feasibleE InBits.of_Z_uncheckedE Z.land_spec Hbr Hdr /=.
        apply/orP; left. apply/Z.leb_le. lia. }
      have := Hfeas _ Hfr. have := InBits.of_Z_uncheckedE r Hr0. lia.
    - have [s [Hrs [Hds [Hys Hags]]]] := le_highest_diff y d r Hynn Hyd Hr0 Hyr Hdr.
      have Hs0 : 0 <= s by lia.
      have Hxys : Z.testbit (Z.lor x y) s = true.
      { rewrite (Hag s ltac:(lia)). by rewrite Z.lor_spec Hds orbT. }
      have Hxs : Z.testbit x s = true by move: Hxys; rewrite Z.lor_spec Hys orbF.
      have Hbs : Z.testbit b s = true by rewrite -(Hagr s ltac:(lia)).
      have Hle := le_lower_at y d s Hs0 Hynn Hdnn Hys Hds Hags.
      have Hfs : shared_feasible a b c d (Z.land b d) (InBits.of_Z_unchecked s Hs0)
                   (ZInBits.pow2 (InBits.of_Z_unchecked s Hs0)) = true.
      { rewrite shared_feasibleE InBits.of_Z_uncheckedE Z.land_spec Hbs Hds /=.
        apply/orP; right. apply/Z.leb_le. lia. }
      have := Hfeas _ Hfs. have := InBits.of_Z_uncheckedE s Hs0. lia.
  Qed.

  Lemma max_lor_bound (a b c d x y : Z) :
    0 <= a <= b -> 0 <= c <= d -> a <= x <= b -> c <= y <= d ->
    Z.lor x y <= max_lor a b c d.
  Proof.
    move=> Hab Hcd Hx Hy. rewrite max_lor_E.
    case Hfree : ((a =? 0) && (c =? 0)).
    { move: Hfree => /andP [/Z.eqb_eq Ha0 /Z.eqb_eq Hc0]; subst a c.
      apply: max_lor_free_bound; lia. }
    set fuel := scan_fuel b d.
    set p := max_lor_aux fuel a b c d.
    have Hp0 := InBits.to_Z_nonneg p.
    set z := InBits.to_Z p in Hp0 |- *.
    set P := Z.lor (Z.lor b d) (Z.ones z).
    have HPnn : 0 <= P.
    { rewrite /P Z.lor_nonneg.
      split; [rewrite Z.lor_nonneg; lia | apply ones_nonneg; lia]. }
    case: (Z.le_gt_cases (Z.lor x y) P) => [//|Hgt]. exfalso.
    have [q [Hq0 [Huq [HPq Hagq]]]] := lt_highest_bit P (Z.lor x y) HPnn Hgt.
    (* below [p] the answer is all ones, so the difference sits above it *)
    have Hqp : z <= q.
    { case: (Z.le_gt_cases z q) => [//|Hlt]. exfalso.
      move: HPq. rewrite /P (testbit_lor_ones _ z q Hp0 Hq0).
      have -> : (q <? z) = true by apply/Z.ltb_lt; lia.
      done. }
    have Hbdq : Z.testbit (Z.lor b d) q = false.
    { move: HPq. rewrite /P (testbit_lor_ones _ z q Hp0 Hq0).
      have -> : (q <? z) = false by apply/Z.ltb_ge; lia. done. }
    have Hbq : Z.testbit b q = false
      by move: Hbdq; rewrite Z.lor_spec; case: (Z.testbit b q).
    have Hdq : Z.testbit d q = false
      by move: Hbdq; rewrite Z.lor_spec;
         case: (Z.testbit b q); case: (Z.testbit d q).
    have Hag : forall i, q < i -> Z.testbit (Z.lor x y) i = Z.testbit (Z.lor b d) i.
    { move=> i Hi. rewrite (Hagq i Hi) /P (testbit_lor_ones _ z i Hp0 ltac:(lia)).
      have -> : (i <? z) = false by apply/Z.ltb_ge; lia. done. }
    (* every feasible bit is below the fuel, hence [<= p] *)
    have Hfuel : forall s, 0 <= s -> Z.testbit (Z.land b d) s = true ->
                           s < InBits.to_Z fuel.
    { move=> s Hs Hbit.
      have Hlnn : 0 <= Z.land b d by rewrite Z.land_nonneg; left; lia.
      have H1 := pow2_le_of_testbit _ s Hlnn Hs Hbit.
      have H2 : Z.land b d <= b by apply land_le_l; lia.
      have H3 : b <= Z.lor b d by apply lor_ge_l; lia.
      have H4 : 0 < 2^s by apply Z.pow_pos_nonneg; lia.
      have H5 : Z.log2 (2^s) <= Z.log2 (Z.lor b d) by apply Z.log2_le_mono; lia.
      have H6 : Z.log2 (2^s) = s by apply Z.log2_pow2; lia.
      have H7 := Z.log2_nonneg (Z.lor b d).
      rewrite /fuel scan_fuel_E; lia. }
    have Hfeas : forall k : InBits.t,
        shared_feasible a b c d (Z.land b d) k (ZInBits.pow2 k) = true -> InBits.le k p.
    { move=> k Hfk.
      have Hbit : Z.testbit (Z.land b d) (InBits.to_Z k) = true
        by move: Hfk; rewrite shared_feasibleE => /andP [H _]; exact H.
      have Hkf := Hfuel _ (InBits.to_Z_nonneg k) Hbit.
      exact: (max_lor_aux_ge fuel a b c d k ltac:(lia) Hfk). }
    have Hxyq : Z.testbit x q = true \/ Z.testbit y q = true.
    { move: Huq; rewrite Z.lor_spec.
      by case: (Z.testbit x q); case: (Z.testbit y q); auto. }
    case: Hxyq => Hcase.
    - exact: (no_higher_feasible a b c d x y p q ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hqp Hq0 Hbq Hdq Hcase
                Hag Hfeas).
    - apply: (no_higher_feasible c d a b y x p q ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hqp Hq0 Hdq Hbq Hcase).
      + move=> i Hi. rewrite (Z.lor_comm y x) (Z.lor_comm d b). exact: Hag.
      + move=> k Hfk. rewrite shared_feasible_comm in Hfk.
        exact: (Hfeas k Hfk).
  Qed.

  (** ** [max_lor_free] is the degenerate case.

      With both lower bounds at 0 the guard is vacuous — [lower_at] is always
      non-negative — so every shared bit is feasible and the search returns the
      highest one, which is [Z.log2 (B & D)]. Step 3's closed form is therefore
      not a separate result but [max_lor 0 B 0 D]. *)

  Lemma shared_feasible_free (B D : Z) (k : InBits.t) : 0 <= B ->
    shared_feasible 0 B 0 D (Z.land B D) k (ZInBits.pow2 k)
      = Z.testbit (Z.land B D) (InBits.to_Z k).
  Proof.
    move=> HB. rewrite shared_feasibleE.
    have -> : (0 <=? lower_at B (2 ^ InBits.to_Z k)) = true
      by apply/Z.leb_le; exact: (lower_at_nonneg B _ (InBits.to_Z_nonneg k) HB).
    by rewrite andbT.
  Qed.

  Lemma max_lor_aux_free (B D : Z) : 0 <= B -> 0 <= D ->
    InBits.to_Z (max_lor_aux (scan_fuel B D) 0 B 0 D)
      = Z.log2 (Z.land B D).
  Proof.
    move=> HB HD.
    set fuel := scan_fuel B D.
    have Hsnn : 0 <= Z.land B D by rewrite Z.land_nonneg; left.
    have Hr0 := InBits.to_Z_nonneg (max_lor_aux fuel 0 B 0 D).
    have Hfnat : InBits.to_Z fuel = Z.log2 (Z.lor B D) + 1 by rewrite /fuel scan_fuel_E.
    have Hle : Z.land B D <= Z.lor B D.
    { have H1 : Z.land B D <= B by apply land_le_l.
      have H2 : B <= Z.lor B D by apply lor_ge_l. lia. }
    case: (Z.eq_dec (Z.land B D) 0) => [Hz|Hnz].
    - rewrite Hz Z.log2_nonpos //.
      case: (max_lor_aux_sound fuel 0 B 0 D) => [Hz0|Hf]; first by rewrite Hz0.
      exfalso. move: Hf.
      rewrite shared_feasible_free // Hz Z.bits_0. done.
    - have Hspos : 0 < Z.land B D by lia.
      have HL0 : 0 <= Z.log2 (Z.land B D) by apply Z.log2_nonneg.
      have HbL : Z.testbit (Z.land B D) (Z.log2 (Z.land B D)) = true
        by apply Z.bit_log2.
      have HLfuel : Z.log2 (Z.land B D) < InBits.to_Z fuel.
      { rewrite Hfnat.
        have : Z.log2 (Z.land B D) <= Z.log2 (Z.lor B D)
          by apply Z.log2_le_mono; lia.
        lia. }
      have HLr : Z.log2 (Z.land B D) <= InBits.to_Z (max_lor_aux fuel 0 B 0 D).
      { have HC := InBits.of_Z_uncheckedE _ HL0.
        have := max_lor_aux_ge fuel 0 B 0 D (InBits.of_Z_unchecked _ HL0)
                  ltac:(lia) ltac:(by rewrite shared_feasible_free // HC).
        lia. }
      have HrL : InBits.to_Z (max_lor_aux fuel 0 B 0 D) <= Z.log2 (Z.land B D).
      { case: (max_lor_aux_sound fuel 0 B 0 D) => [Hz0|Hf];
          first by rewrite Hz0.
        have Hbr : Z.testbit (Z.land B D)
                     (InBits.to_Z (max_lor_aux fuel 0 B 0 D)) = true
          by move: Hf; rewrite shared_feasible_free.
        have H1 := pow2_le_of_testbit _ _ Hsnn Hr0 Hbr.
        have H2 : Z.log2 (2^(InBits.to_Z (max_lor_aux fuel 0 B 0 D)))
                    <= Z.log2 (Z.land B D) by apply Z.log2_le_mono; lia.
        have H3 : Z.log2 (2^(InBits.to_Z (max_lor_aux fuel 0 B 0 D)))
                    = InBits.to_Z (max_lor_aux fuel 0 B 0 D)
          by apply Z.log2_pow2; lia.
        lia. }
      lia.
  Qed.

  (** The dispatch [max_lor] makes on [a = c = 0] is not an approximation: the
      scan branch would return the same value. This is what licenses skipping
      it. *)
  Lemma max_lor_scan_free (B D : Z) : 0 <= B -> 0 <= D ->
    Z.lor (Z.lor B D) (Z.ones (InBits.to_Z (max_lor_aux (scan_fuel B D) 0 B 0 D)))
      = max_lor_free B D.
  Proof.
    move=> HB HD. by rewrite !max_lor_free_E (max_lor_aux_free B D HB HD).
  Qed.

  Lemma max_lor_free_eq (B D : Z) : 0 <= B -> 0 <= D ->
    max_lor 0 B 0 D = max_lor_free B D.
  Proof. by rewrite max_lor_E. Qed.

End Max_lor.

(** * [max_land]: Warren's [maxAND] for non-negative bounds.

    Every lemma of [Bit_order] and [Lower_at] transfers unchanged; only the
    shape of the answer differs, as noted at the definition in
    [ZIntervalOps.v]. Attainment is nearly free here, because the recursion
    returns the witnessed value rather than a bit position. *)

Section Max_land.

  (** The spec form. [max_land_free] dispatches on [0 < B lxor D] rather than
      on [B =? D] because that is the test [ZInBits.log2_positive] needs; on
      non-negative bounds the two agree, since [B lxor D] is then non-negative
      and zero exactly when [B = D]. Outside that contract nothing is claimed
      — and nothing is computed there either. *)
  Lemma max_land_free_E (B D : Z) : 0 <= B -> 0 <= D ->
    max_land_free B D =
      if B =? D then Z.land B D
      else if D <? B
           then Z.land (lower_at B (2 ^ Z.log2 (Z.lxor B D))) D
           else Z.land B (lower_at D (2 ^ Z.log2 (Z.lxor B D))).
  Proof.
    move=> HB HD.
    have Hnn : 0 <= Z.lxor B D by rewrite Z.lxor_nonneg; split=> _; lia.
    rewrite /max_land_free. case: (Z_lt_le_dec 0 (Z.lxor B D)) => H.
    - have -> : (B =? D) = false.
      { apply/Z.eqb_neq => E. move: H. by rewrite E Z.lxor_nilpotent. }
      by rewrite !ZInBits.pow2E !ZInBits.log2_positiveE.
    - have E : B = D by apply/Z.lxor_eq; lia.
      by rewrite E Z.eqb_refl.
  Qed.

  (** Either scan move is legal at bit [p]: [b] alone carries it (lowering [b]
      costs the AND nothing, since [d] has a 0 there), or [d] does. Theory
      vocabulary, not extracted: [max_land_aux] calls only
      [lower_b_feasible] / [lower_d_feasible]. *)
  Definition and_feasible (a b c d p : Z) : bool :=
    (Z.testbit b p && negb (Z.testbit d p) && (a <=? lower_at b (2^p))
     || negb (Z.testbit b p) && Z.testbit d p && (c <=? lower_at d (2^p)))%bool.

  (** The [Z]-indexed view of the two executable predicates, as
      [shared_feasibleE] is for [shared_feasible]. *)
  Lemma and_feasibleE (a b c d : Z) (k : InBits.t) :
    (lower_b_feasible a b d k (ZInBits.pow2 k)
     || lower_d_feasible b c d k (ZInBits.pow2 k))%bool
    = and_feasible a b c d (InBits.to_Z k).
  Proof.
    by rewrite /lower_b_feasible /lower_d_feasible /and_feasible
               !ZInBits.testbitE ZInBits.pow2E.
  Qed.

  Lemma max_land_aux_S (k : InBits.t) (a b c d : Z) :
    max_land_aux (InBits.succ k) a b c d
    = if lower_b_feasible a b d k (ZInBits.pow2 k)
      then Z.land (lower_at b (ZInBits.pow2 k)) d
      else if lower_d_feasible b c d k (ZInBits.pow2 k)
           then Z.land b (lower_at d (ZInBits.pow2 k))
           else max_land_aux k a b c d.
  Proof.
    rewrite /max_land_aux InBits.find_down_succ /land_step.
    by do !case: ifP.
  Qed.

  (** ** The shape of the result.

      Either no bit could be lowered, or a highest one could — and nothing
      above it. Everything below reads [max_land_aux] only through this. *)
  Lemma max_land_aux_spec (fuel : InBits.t) (a b c d : Z) :
    ((forall q, 0 <= q < InBits.to_Z fuel -> and_feasible a b c d q = false)
     /\ max_land_aux fuel a b c d = Z.land b d)
    \/ (exists p, 0 <= p < InBits.to_Z fuel
          /\ (forall q, p < q < InBits.to_Z fuel -> and_feasible a b c d q = false)
          /\ ((Z.testbit b p = true /\ Z.testbit d p = false
               /\ a <= lower_at b (2^p)
               /\ max_land_aux fuel a b c d = Z.land (lower_at b (2^p)) d)
              \/ (Z.testbit b p = false /\ Z.testbit d p = true
                  /\ c <= lower_at d (2^p)
                  /\ max_land_aux fuel a b c d = Z.land b (lower_at d (2^p))))).
  Proof.
    elim/InBits.ind: fuel => [|k IH].
    - left. split; [move=> q Hq; lia | done].
    - rewrite max_land_aux_S.
      case Hb : (lower_b_feasible a b d k (ZInBits.pow2 k)).
      + right. exists (InBits.to_Z k). split; first lia.
        split; first (move=> q Hq; lia).
        move: (Hb); rewrite /lower_b_feasible !ZInBits.testbitE ZInBits.pow2E
          => /andP [/andP [Hbp Hdp] Hle].
        left. repeat split.
        * exact Hbp.
        * by move: Hdp; case: (Z.testbit d (InBits.to_Z k)).
        * by move: Hle => /Z.leb_le.
      + case Hd : (lower_d_feasible b c d k (ZInBits.pow2 k)).
        * right. exists (InBits.to_Z k). split; first lia.
          split; first (move=> q Hq; lia).
          move: (Hd); rewrite /lower_d_feasible !ZInBits.testbitE ZInBits.pow2E
            => /andP [/andP [Hbp Hdp] Hle].
          right. repeat split.
          -- by move: Hbp; case: (Z.testbit b (InBits.to_Z k)).
          -- exact Hdp.
          -- by move: Hle => /Z.leb_le.
        * have Hnf : and_feasible a b c d (InBits.to_Z k) = false
            by rewrite -and_feasibleE Hb Hd.
          case: IH => [[Hnone Heq]|[p [Hp [Hnone Hshape]]]].
          -- left. split; last exact Heq.
             move=> q Hq.
             case: (Z.eq_dec q (InBits.to_Z k)) => [->|Hne]; first exact Hnf.
             apply: Hnone. lia.
          -- right. exists p. split; first lia.
             split; last exact Hshape.
             move=> q Hq.
             case: (Z.eq_dec q (InBits.to_Z k)) => [->|Hne]; first exact Hnf.
             apply: Hnone. lia.
  Qed.

  (** Attainment falls out of the shape: every branch of [max_land_aux] is the
      AND of two points of the two intervals. *)
  Lemma max_land_aux_attained (fuel : InBits.t) (a b c d : Z) :
    0 <= a <= b -> 0 <= c <= d ->
    exists x y, a <= x <= b /\ c <= y <= d /\
                Z.land x y = max_land_aux fuel a b c d.
  Proof.
    move=> Hab Hcd.
    case: (max_land_aux_spec fuel a b c d)
      => [[_ ->] | [p [Hp [_ [[Hbp [_ [Hle ->]]] | [_ [Hdp [Hle ->]]]]]]]].
    - by exists b, d; repeat split; lia.
    - have Hlt := lower_at_lt b p ltac:(lia) ltac:(lia) Hbp.
      by exists (lower_at b (2^p)), d; repeat split; lia.
    - have Hlt := lower_at_lt d p ltac:(lia) ltac:(lia) Hdp.
      by exists b, (lower_at d (2^p)); repeat split; lia.
  Qed.

  (** The bit profile of the two lowered shapes. *)
  Lemma testbit_land_lower_b (b d p i : Z) : 0 <= p -> 0 <= i ->
    Z.testbit (Z.land (lower_at b (2^p)) d) i =
      (if i <? p then Z.testbit d i
       else if i =? p then false
       else (Z.testbit b i && Z.testbit d i)%bool).
  Proof.
    move=> Hp Hi. rewrite Z.land_spec (testbit_lower_at b p i Hp Hi).
    case: (Z.ltb_spec i p) => Hip; first by rewrite andTb.
    by case: (Z.eqb_spec i p) => Hie.
  Qed.

  Lemma testbit_land_lower_d (b d p i : Z) : 0 <= p -> 0 <= i ->
    Z.testbit (Z.land b (lower_at d (2^p))) i =
      (if i <? p then Z.testbit b i
       else if i =? p then false
       else (Z.testbit b i && Z.testbit d i)%bool).
  Proof.
    move=> Hp Hi. rewrite Z.land_spec (testbit_lower_at d p i Hp Hi).
    case: (Z.ltb_spec i p) => Hip; first by rewrite andbT.
    by case: (Z.eqb_spec i p) => Hie; first by rewrite andbF.
  Qed.

  (** Any feasible bit lives below the fuel, since it needs a 1 in [b] or
      in [d]. *)
  Lemma and_feasible_lt_fuel (a b c d r : Z) : 0 <= b -> 0 <= d -> 0 <= r ->
    and_feasible a b c d r = true ->
    r < InBits.to_Z (scan_fuel b d).
  Proof.
    move=> Hb Hd Hr Hf.
    have Hset : Z.testbit b r = true \/ Z.testbit d r = true.
    { move: Hf; rewrite /and_feasible.
      case: (Z.testbit b r); case: (Z.testbit d r); by auto. }
    have Hle : 2^r <= Z.lor b d.
    { have H1 : b <= Z.lor b d by apply lor_ge_l.
      have H2 : d <= Z.lor b d by apply lor_ge_r.
      case: Hset => Hs.
      - have := pow2_le_of_testbit b r Hb Hr Hs. lia.
      - have := pow2_le_of_testbit d r Hd Hr Hs. lia. }
    have Hpos : 0 < 2^r by apply Z.pow_pos_nonneg; lia.
    have H3 : Z.log2 (2^r) <= Z.log2 (Z.lor b d) by apply Z.log2_le_mono; lia.
    have H4 : Z.log2 (2^r) = r by apply Z.log2_pow2; lia.
    have H5 := Z.log2_nonneg (Z.lor b d).
    rewrite scan_fuel_E; lia.
  Qed.

  (** The core step, shared by every case: a 1 in [x&y] that [b&d] lacks, with
      agreement above it, forces a strictly higher feasible bit. *)
  Local Lemma and_feasible_above (a b c d x y q : Z) :
    0 <= a -> a <= x -> x <= b -> 0 <= c -> c <= y -> y <= d -> 0 <= q ->
    Z.testbit x q = true -> Z.testbit y q = true ->
    Z.testbit (Z.land b d) q = false ->
    (forall i, q < i -> Z.testbit (Z.land x y) i = Z.testbit (Z.land b d) i) ->
    exists r, q < r /\ and_feasible a b c d r = true.
  Proof.
    move=> Ha Hax Hxb Hc Hcy Hyd Hq Hxq Hyq Hbdq Hag.
    have Hxnn : 0 <= x by lia.
    have Hynn : 0 <= y by lia.
    have Hbnn : 0 <= b by lia.
    have Hdnn : 0 <= d by lia.
    move: Hbdq; rewrite Z.land_spec => Hbdq.
    case Hbq : (Z.testbit b q).
    - (* then [d] must be the one missing the bit *)
      have Hdq : Z.testbit d q = false by move: Hbdq; rewrite Hbq andTb.
      have [r [Hqr [Hdr [Hyr Hagr]]]] :=
        le_highest_diff y d q Hynn Hyd Hq Hyq Hdq.
      have Hr0 : 0 <= r by lia.
      have Hxyr : Z.testbit (Z.land x y) r = false
        by rewrite Z.land_spec Hyr andbF.
      have Hbdr : Z.testbit (Z.land b d) r = false
        by rewrite -(Hag r ltac:(lia)).
      have Hbr : Z.testbit b r = false
        by move: Hbdr; rewrite Z.land_spec Hdr andbT.
      have Hle := le_lower_at y d r Hr0 Hynn Hdnn Hyr Hdr Hagr.
      exists r. split; first lia.
      rewrite /and_feasible Hbr Hdr /=.
      apply/Z.leb_le. lia.
    - have [r [Hqr [Hbr [Hxr Hagr]]]] :=
        le_highest_diff x b q Hxnn Hxb Hq Hxq Hbq.
      have Hr0 : 0 <= r by lia.
      have Hxyr : Z.testbit (Z.land x y) r = false
        by rewrite Z.land_spec Hxr andFb.
      have Hbdr : Z.testbit (Z.land b d) r = false
        by rewrite -(Hag r ltac:(lia)).
      have Hdr : Z.testbit d r = false
        by move: Hbdr; rewrite Z.land_spec Hbr andTb.
      have Hle := le_lower_at x b r Hr0 Hxnn Hbnn Hxr Hbr Hagr.
      exists r. split; first lia.
      rewrite /and_feasible Hbr Hdr /= orbF.
      apply/Z.leb_le. lia.
  Qed.

  (** ** The upper bound.

      Split on where the highest differing bit [q] sits relative to the lowered
      bit [p]. Above [p] the answer agrees with [b & d], so [and_feasible_above]
      applies directly; at or below [p] the answer takes its bits from the
      operand that was *not* lowered, and chasing that operand's bound produces
      a feasible bit above [p]. Either way maximality is contradicted. *)
  (** ** The both-free closed form.

      With [a = c = 0] the two feasibility guards are vacuous, so a bit is
      feasible exactly when [b] and [d] differ there. The scan therefore stops
      at [Z.log2 (b lxor d)], which [max_land_free] computes outright. *)

  Lemma and_feasible_free (B D p : Z) : 0 <= B -> 0 <= D -> 0 <= p ->
    and_feasible 0 B 0 D p = Z.testbit (Z.lxor B D) p.
  Proof.
    move=> HB HD Hp.
    rewrite /and_feasible.
    have -> : (0 <=? lower_at B (2^p)) = true
      by apply/Z.leb_le; exact: (lower_at_nonneg B p Hp HB).
    have -> : (0 <=? lower_at D (2^p)) = true
      by apply/Z.leb_le; exact: (lower_at_nonneg D p Hp HD).
    rewrite !andbT Z.lxor_spec.
    by case: (Z.testbit B p); case: (Z.testbit D p).
  Qed.

  Lemma max_land_aux_free (B D : Z) : 0 <= B -> 0 <= D ->
    max_land_aux (scan_fuel B D) 0 B 0 D = max_land_free B D.
  Proof.
    move=> HB HD. rewrite (max_land_free_E B D HB HD).
    have Hxnn : 0 <= Z.lxor B D by rewrite Z.lxor_nonneg; split=> _; lia.
    case: (Z.eqb_spec B D) => [Heq|Hne].
    - (* nothing differs, so no bit is feasible and the scan returns [B & D] *)
      have Hx0 : Z.lxor B D = 0 by rewrite Heq Z.lxor_nilpotent.
      case: (max_land_aux_spec (scan_fuel B D) 0 B 0 D)
        => [[_ ->]|[p [Hp [_ Hshape]]]] //.
      exfalso.
      have Hdiff : Z.testbit (Z.lxor B D) p = true
        by rewrite Z.lxor_spec; case: Hshape => [[-> [-> _]]|[-> [-> _]]].
      by move: Hdiff; rewrite Hx0 Z.bits_0.
    - (* [L] is the highest differing bit, and it is the one that fires *)
      have Hx0 : Z.lxor B D <> 0
        by move=> H0; apply: Hne; exact/Z.lxor_eq_0_iff.
      set L := Z.log2 (Z.lxor B D).
      have HL0 : 0 <= L by apply Z.log2_nonneg.
      have HbL : Z.testbit (Z.lxor B D) L = true by apply Z.bit_log2; lia.
      have Habove : forall i, L < i -> Z.testbit (Z.lxor B D) i = false
        by move=> i Hi; apply Z.bits_above_log2; lia.
      have HfL : and_feasible 0 B 0 D L = true
        by rewrite (and_feasible_free B D L HB HD HL0).
      have HLfuel : L < InBits.to_Z (scan_fuel B D)
        by exact: (and_feasible_lt_fuel 0 B 0 D L HB HD HL0 HfL).
      case: (max_land_aux_spec (scan_fuel B D) 0 B 0 D)
        => [[Hnone _]|[p [Hp [Hnone Hshape]]]].
      + by move: (Hnone L ltac:(lia)); rewrite HfL.
      + have Hdiff : Z.testbit (Z.lxor B D) p = true
          by rewrite Z.lxor_spec; case: Hshape => [[-> [-> _]]|[-> [-> _]]].
        have HpL : p <= L.
        { case: (Z.le_gt_cases p L) => [//|Hgt]; exfalso.
          by move: Hdiff; rewrite (Habove p ltac:(lia)). }
        have HLp : L <= p.
        { case: (Z.le_gt_cases L p) => [//|Hgt]; exfalso.
          by move: (Hnone L ltac:(lia)); rewrite HfL. }
        have HpE : p = L by lia.
        (* above [L] the two bounds agree, so the one with the 1 there is bigger *)
        have Hagree : agree_above L B D.
        { move=> i Hi; have := Habove i Hi; rewrite Z.lxor_spec.
          by case: (Z.testbit B i); case: (Z.testbit D i). }
        rewrite HpE in Hshape.
        case: Hshape => [[HB1 [HD1 [_ ->]]]|[HB1 [HD1 [_ ->]]]].
        * have -> : (D <? B) = true
            by apply/Z.ltb_lt;
               exact: (lt_of_agree_above L B D HL0 HB HD Hagree HB1 HD1).
          done.
        * have -> : (D <? B) = false.
          { apply/Z.ltb_ge.
            have := lt_of_agree_above L D B HL0 HD HB
                      (agree_above_sym L B D Hagree) HD1 HB1. lia. }
          done.
  Qed.

  (** The dispatch is not an approximation: the scan branch returns the same
      value. This is what licenses skipping it. *)
  Lemma max_land_scan (a b c d : Z) : 0 <= b -> 0 <= d ->
    max_land a b c d = max_land_aux (scan_fuel b d) a b c d.
  Proof.
    move=> Hb Hd; rewrite /max_land.
    case Hfree : ((a =? 0) && (c =? 0)) => //.
    move: Hfree => /andP [/Z.eqb_eq -> /Z.eqb_eq ->].
    by rewrite (max_land_aux_free b d Hb Hd).
  Qed.

  Lemma max_land_free_eq (B D : Z) : 0 <= B -> 0 <= D ->
    max_land 0 B 0 D = max_land_free B D.
  Proof. by rewrite /max_land. Qed.

  Lemma max_land_attained (a b c d : Z) :
    0 <= a <= b -> 0 <= c <= d ->
    exists x y, a <= x <= b /\ c <= y <= d /\ Z.land x y = max_land a b c d.
  Proof.
    move=> Hab Hcd. rewrite (max_land_scan a b c d ltac:(lia) ltac:(lia)).
    exact: max_land_aux_attained.
  Qed.

  Lemma max_land_bound (a b c d x y : Z) :
    0 <= a <= b -> 0 <= c <= d -> a <= x <= b -> c <= y <= d ->
    Z.land x y <= max_land a b c d.
  Proof.
    move=> Hab Hcd Hx Hy.
    rewrite (max_land_scan a b c d ltac:(lia) ltac:(lia)).
    set fuel := scan_fuel b d.
    have Hfuel : forall r, 0 <= r -> and_feasible a b c d r = true ->
                           r < InBits.to_Z fuel
      by move=> r Hr Hf;
         exact: (and_feasible_lt_fuel a b c d r ltac:(lia) ltac:(lia) Hr Hf).
    case: (max_land_aux_spec fuel a b c d)
      => [[Hnone Heq]|[p [Hp [Hnone Hshape]]]].
    - rewrite Heq.
      case: (Z.le_gt_cases (Z.land x y) (Z.land b d)) => [//|Hgt]. exfalso.
      have Hbdnn : 0 <= Z.land b d by rewrite Z.land_nonneg; left; lia.
      have [q [Hq0 [Huq [HMq Hagq]]]] := lt_highest_bit _ _ Hbdnn Hgt.
      have Hxq : Z.testbit x q = true
        by move: Huq; rewrite Z.land_spec; case: (Z.testbit x q).
      have Hyq : Z.testbit y q = true
        by move: Huq; rewrite Z.land_spec;
           case: (Z.testbit x q); case: (Z.testbit y q).
      have [r [Hqr Hfr]] :=
        and_feasible_above a b c d x y q ltac:(lia) ltac:(lia) ltac:(lia)
          ltac:(lia) ltac:(lia) ltac:(lia) Hq0 Hxq Hyq HMq Hagq.
      have Hrf := Hfuel r ltac:(lia) Hfr.
      have Hcontra := Hnone r ltac:(lia).
      by rewrite Hfr in Hcontra.
    - have Hp0 : 0 <= p by lia.
      case: Hshape => [[Hbp [Hdp [Hle HM]]]|[Hbp [Hdp [Hle HM]]]]; rewrite HM.
      + (* [b] was lowered: below [p] the answer is [d] *)
        set M := Z.land (lower_at b (2^p)) d.
        have HMnn : 0 <= M by rewrite /M Z.land_nonneg; right; lia.
        case: (Z.le_gt_cases (Z.land x y) M) => [//|Hgt]. exfalso.
        have [q [Hq0 [Huq [HMq Hagq]]]] := lt_highest_bit _ _ HMnn Hgt.
        have Hxq : Z.testbit x q = true
          by move: Huq; rewrite Z.land_spec; case: (Z.testbit x q).
        have Hyq : Z.testbit y q = true
          by move: Huq; rewrite Z.land_spec;
             case: (Z.testbit x q); case: (Z.testbit y q).
        have HMbit : forall i, 0 <= i -> Z.testbit M i =
          (if i <? p then Z.testbit d i
           else if i =? p then false
           else (Z.testbit b i && Z.testbit d i)%bool)
          by move=> i Hi; rewrite /M (testbit_land_lower_b b d p i Hp0 Hi).
        case: (Z.le_gt_cases q p) => [Hqp|Hqp].
        * have Hdq : Z.testbit d q = false.
          { case: (Z.eq_dec q p) => [Heq|Hne]; first by rewrite Heq.
            move: HMq. rewrite (HMbit q Hq0).
            have -> : (q <? p) = true by apply/Z.ltb_lt; lia. done. }
          have [r [Hqr [Hdr [Hyr Hagr]]]] :=
            le_highest_diff y d q ltac:(lia) ltac:(lia) Hq0 Hyq Hdq.
          have Hr0 : 0 <= r by lia.
          have HMr : Z.testbit M r = false.
          { rewrite -(Hagq r ltac:(lia)). by rewrite Z.land_spec Hyr andbF. }
          have Hrp : p < r.
          { case: (Z.le_gt_cases r p) => [Hle2|//]. exfalso.
            case: (Z.eq_dec r p) => [Heq|Hne].
            - by move: Hdr; rewrite Heq Hdp.
            - move: HMr. rewrite (HMbit r Hr0).
              have -> : (r <? p) = true by apply/Z.ltb_lt; lia.
              by rewrite Hdr. }
          have Hbr : Z.testbit b r = false.
          { move: HMr. rewrite (HMbit r Hr0).
            have -> : (r <? p) = false by apply/Z.ltb_ge; lia.
            have -> : (r =? p) = false by apply/Z.eqb_neq; lia.
            by rewrite Hdr andbT. }
          have Hlow := le_lower_at y d r Hr0 ltac:(lia) ltac:(lia) Hyr Hdr Hagr.
          have Hfr : and_feasible a b c d r = true.
          { rewrite /and_feasible Hbr Hdr /=.
            apply/Z.leb_le. lia. }
          have Hrf := Hfuel r Hr0 Hfr.
          have Hcontra := Hnone r ltac:(lia).
          by rewrite Hfr in Hcontra.
        * have Hbdq : Z.testbit (Z.land b d) q = false.
          { move: HMq. rewrite (HMbit q Hq0).
            have -> : (q <? p) = false by apply/Z.ltb_ge; lia.
            have -> : (q =? p) = false by apply/Z.eqb_neq; lia.
            by rewrite Z.land_spec. }
          have Hag : forall i, q < i ->
            Z.testbit (Z.land x y) i = Z.testbit (Z.land b d) i.
          { move=> i Hi. rewrite (Hagq i Hi) (HMbit i ltac:(lia)).
            have -> : (i <? p) = false by apply/Z.ltb_ge; lia.
            have -> : (i =? p) = false by apply/Z.eqb_neq; lia.
            by rewrite Z.land_spec. }
          have [r [Hqr Hfr]] :=
            and_feasible_above a b c d x y q ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(lia) ltac:(lia) Hq0 Hxq Hyq Hbdq Hag.
          have Hrf := Hfuel r ltac:(lia) Hfr.
          have Hcontra := Hnone r ltac:(lia).
          by rewrite Hfr in Hcontra.
      + (* [d] was lowered: below [p] the answer is [b] — the mirror *)
        set M := Z.land b (lower_at d (2^p)).
        have HMnn : 0 <= M by rewrite /M Z.land_nonneg; left; lia.
        case: (Z.le_gt_cases (Z.land x y) M) => [//|Hgt]. exfalso.
        have [q [Hq0 [Huq [HMq Hagq]]]] := lt_highest_bit _ _ HMnn Hgt.
        have Hxq : Z.testbit x q = true
          by move: Huq; rewrite Z.land_spec; case: (Z.testbit x q).
        have Hyq : Z.testbit y q = true
          by move: Huq; rewrite Z.land_spec;
             case: (Z.testbit x q); case: (Z.testbit y q).
        have HMbit : forall i, 0 <= i -> Z.testbit M i =
          (if i <? p then Z.testbit b i
           else if i =? p then false
           else (Z.testbit b i && Z.testbit d i)%bool)
          by move=> i Hi; rewrite /M (testbit_land_lower_d b d p i Hp0 Hi).
        case: (Z.le_gt_cases q p) => [Hqp|Hqp].
        * have Hbq : Z.testbit b q = false.
          { case: (Z.eq_dec q p) => [Heq|Hne]; first by rewrite Heq.
            move: HMq. rewrite (HMbit q Hq0).
            have -> : (q <? p) = true by apply/Z.ltb_lt; lia. done. }
          have [r [Hqr [Hbr [Hxr Hagr]]]] :=
            le_highest_diff x b q ltac:(lia) ltac:(lia) Hq0 Hxq Hbq.
          have Hr0 : 0 <= r by lia.
          have HMr : Z.testbit M r = false.
          { rewrite -(Hagq r ltac:(lia)). by rewrite Z.land_spec Hxr andFb. }
          have Hrp : p < r.
          { case: (Z.le_gt_cases r p) => [Hle2|//]. exfalso.
            case: (Z.eq_dec r p) => [Heq|Hne].
            - by move: Hbr; rewrite Heq Hbp.
            - move: HMr. rewrite (HMbit r Hr0).
              have -> : (r <? p) = true by apply/Z.ltb_lt; lia.
              by rewrite Hbr. }
          have Hdr : Z.testbit d r = false.
          { move: HMr. rewrite (HMbit r Hr0).
            have -> : (r <? p) = false by apply/Z.ltb_ge; lia.
            have -> : (r =? p) = false by apply/Z.eqb_neq; lia.
            by rewrite Hbr andTb. }
          have Hlow := le_lower_at x b r Hr0 ltac:(lia) ltac:(lia) Hxr Hbr Hagr.
          have Hfr : and_feasible a b c d r = true.
          { rewrite /and_feasible Hbr Hdr /= orbF.
            apply/Z.leb_le. lia. }
          have Hrf := Hfuel r Hr0 Hfr.
          have Hcontra := Hnone r ltac:(lia).
          by rewrite Hfr in Hcontra.
        * have Hbdq : Z.testbit (Z.land b d) q = false.
          { move: HMq. rewrite (HMbit q Hq0).
            have -> : (q <? p) = false by apply/Z.ltb_ge; lia.
            have -> : (q =? p) = false by apply/Z.eqb_neq; lia.
            by rewrite Z.land_spec. }
          have Hag : forall i, q < i ->
            Z.testbit (Z.land x y) i = Z.testbit (Z.land b d) i.
          { move=> i Hi. rewrite (Hagq i Hi) (HMbit i ltac:(lia)).
            have -> : (i <? p) = false by apply/Z.ltb_ge; lia.
            have -> : (i =? p) = false by apply/Z.eqb_neq; lia.
            by rewrite Z.land_spec. }
          have [r [Hqr Hfr]] :=
            and_feasible_above a b c d x y q ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(lia) ltac:(lia) Hq0 Hxq Hyq Hbdq Hag.
          have Hrf := Hfuel r ltac:(lia) Hfr.
          have Hcontra := Hnone r ltac:(lia).
          by rewrite Hfr in Hcontra.
  Qed.

End Max_land.

(** * The two notions that are *not* available for [Z.lor].

    [binary_best] is the ceiling for the bitwise transfer functions, and it is
    worth recording why, so that no one spends a session chasing a
    strengthening that cannot exist.

    - **Exactness fails** because the image of a bitwise operation is full of
      holes: no interval concretizes to it. Contrast [interval_lnot_exact]
      above, which *is* exact — [Z.lnot] is a bijection, so it leaves no gaps.

    - **α-completeness is impossible**, and not just for some particular
      algorithm: [α] of the image is not a function of the operands' [α]s at
      all, so *no* [interval -> interval -> interval] can satisfy
      [binary_alpha_complete] for [Z.lor]. Two operand pairs with the same
      abstractions and different images settle it.

    The contrast with [Z.add] is the point. [interval_add_alpha_complete]
    holds because the min and max of a sum set depend only on the operands'
    min and max; [Z.lor] is not monotone, so the interior of the operand sets
    changes the answer. This is exactly the gap that
    [binary_alpha_complete_to_binary_best] crosses in the other direction. *)

Section Lor_notions.

(** ** Exactness. [γ([0,2]) | γ([1,1])] is [{1,3}] — the [2] is missing. *)

(** The concretization of an interval is convex; that is the whole obstruction
    to representing an image with holes. *)

Example lor_image_not_representable :
  ~ (exists i : interval,
        ExactlyRepresents (A:=itv) i
          (collecting_binary_forward Z.lor
             (γ[itv] (WithTop.NotTop 0, WithTop.NotTop 2))
             (γ[itv] (WithTop.NotTop 1, WithTop.NotTop 1)))).
Proof.
  move=> [i Hi]. move: Hi; rewrite /ExactlyRepresents => -[Hfwd Hbwd].
  (* [1 = 0|1] and [3 = 2|1] are both in the image, hence in [γ i]. *)
  have H1 : (1:Z) ∈ γ[itv] i
    by apply: Hbwd; unfold_set; exists 0, 1; repeat split; unfold_set; simpl; lia.
  have H3 : (3:Z) ∈ γ[itv] i
    by apply: Hbwd; unfold_set; exists 2, 1; repeat split; unfold_set; simpl; lia.
  (* [γ i] is an interval, so it must also contain [2]. *)
  have H2 : (2:Z) ∈ γ[itv] i
    by apply: (itv_convex i 1 3 2 H1 H3); lia.
  (* But nothing in the image is [2]: the right operand is [1], and
     [0|1 = 1], [1|1 = 1], [2|1 = 3]. *)
  move: (Hfwd _ H2); unfold_set => -[c2 [c1 [Hc2 [Hc1 Heq]]]].
  move: Hc2 Hc1; unfold_set; simpl => Hc2 Hc1.
  have Hc1' : c1 = 1 by lia.
  rewrite Hc1' in Heq.
  have Hcase : c2 = 0 \/ c2 = 1 \/ c2 = 2 by lia.
  move: Hcase => [Hc|[Hc|Hc]]; rewrite Hc in Heq; compute in Heq; discriminate.
Qed.

(** ** α-completeness. Both operand pairs abstract to [[2,2]] and [[0,2]], but
    [{2} | {0,2} = {2}] while [γ([2,2]) | γ([0,2]) = {2,3}]. *)

Local Definition T2 : ℘ Z := {[ z | z = 2 ]}.
Local Definition T1 : ℘ Z := {[ z | z = 0 \/ z = 2 ]}.

Local Lemma alpha_T2 : IsAlpha (A:=itv) (WithTop.NotTop 2, WithTop.NotTop 2) T2.
Proof. apply: is_alpha_itv_attained; rewrite /T2; unfold_set; lia. Qed.

Local Lemma alpha_T1 : IsAlpha (A:=itv) (WithTop.NotTop 0, WithTop.NotTop 2) T1.
Proof. apply: is_alpha_itv_attained; rewrite /T1; unfold_set; lia. Qed.

Local Lemma alpha_g2 :
  IsAlpha (A:=itv) (WithTop.NotTop 2, WithTop.NotTop 2)
    (γ[itv] (WithTop.NotTop 2, WithTop.NotTop 2)).
Proof. apply: is_alpha_itv_attained; unfold_set; simpl; lia. Qed.

Local Lemma alpha_g1 :
  IsAlpha (A:=itv) (WithTop.NotTop 0, WithTop.NotTop 2)
    (γ[itv] (WithTop.NotTop 0, WithTop.NotTop 2)).
Proof. apply: is_alpha_itv_attained; unfold_set; simpl; lia. Qed.

Local Lemma image_T_is_2 :
  collecting_binary_forward Z.lor T2 T1 ⊆⊇ {[ z | z = 2 ]}.
Proof.
  unfold_set_equiv => c; unfold_set; split.
  - move=> [c2 [c1 [Hc2 [Hc1 Heq]]]].
    move: Hc2 Hc1; rewrite /T2 /T1; unfold_set => Hc2 Hc1.
    rewrite Hc2 in Heq.
    by move: Hc1 => [Hc1|Hc1]; rewrite Hc1 in Heq; rewrite -Heq.
  - move=> ->. exists 2, 0. rewrite /T2 /T1; unfold_set.
    split; first done. split; last done. by left.
Qed.

Example interval_lor_no_alpha_complete_transfer :
  ~ (exists f : interval -> interval -> interval,
        forall (i2 i1 : interval) (S2 S1 : ℘ Z),
          IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) i1 S1 ->
          IsAlpha (A:=itv) (f i2 i1) (collecting_binary_forward Z.lor S2 S1)).
Proof.
  move=> [f Hf].
  set i2 := (WithTop.NotTop 2, WithTop.NotTop 2).
  set i1 := (WithTop.NotTop 0, WithTop.NotTop 2).
  (* On the finite sets the image is [{2}], so [f i2 i1] is its best
     abstraction, hence below [[2,2]]. *)
  have Hsmall : IsAlpha (A:=itv) (f i2 i1) {[ z | z = 2 ]}
    by apply: (is_alpha_set_equiv _ _ _ image_T_is_2);
       exact: (Hf i2 i1 T2 T1 alpha_T2 alpha_T1).
  have Hincl : {[ z | z = 2 ]} ⊆ γ[itv] i2.
  { move=> c; unfold_set => Hc. rewrite /i2; unfold_set; simpl; lia. }
  have Hle := proj1 (Hsmall i2) Hincl.
  (* On the concretizations of the *same* two intervals, [f i2 i1] must
     over-approximate the image — which would now have to fit in [[2,2]]. *)
  have Hbig := Hf i2 i1 _ _ alpha_g2 alpha_g1.
  have Hsub := proj2 (Hbig i2) Hle.
  (* It does not: [3 = 2|1]. *)
  have H3 : (3:Z) ∈ collecting_binary_forward Z.lor (γ[itv] i2) (γ[itv] i1)
    by unfold_set; exists 2, 1; rewrite /i2 /i1;
       repeat split; unfold_set; simpl; lia.
  by move: (Hsub _ H3); rewrite /i2; unfold_set; simpl; lia.
Qed.

End Lor_notions.

(** * The windowed complement, and the two minima. *)

Section Windowed_complement.

  (** [BitwiseOps.wcompl] takes an [InBits.t] window, because that is what lets it
      reach [ZInBits.ones] and so extract without converting or sign-testing a
      count (see [InBits]). Every lemma below is about the same
      function at a [Z] index — the window meets [Z.testbit] indices and [2^n]
      throughout, and carrying [InBits.to_Z] into all of that buys nothing.
      [wcompl_z] is that spelling, and [wcompl_zE] the bridge. *)
  Definition wcompl_z (n x : Z) : Z := Z.lxor x (Z.ones n).

  Lemma wcompl_zE (k : InBits.t) (x : Z) : wcompl k x = wcompl_z (InBits.to_Z k) x.
  Proof. by rewrite /wcompl /wcompl_z ZInBits.onesE. Qed.

  (** Likewise for the three minima built on it: [BitwiseOps]' take the [InBits.t]
      window, these are the same functions read at [InBits.to_Z] of it. *)
  Definition min_lor_z (n a b c d : Z) : Z :=
    wcompl_z n (max_land (wcompl_z n b) (wcompl_z n a) (wcompl_z n d) (wcompl_z n c)).

  Definition min_lxor_z (n a b c d : Z) : Z :=
    wcompl_z n (max_lxor (wcompl_z n b) (wcompl_z n a) c d).

  Lemma min_lorE (k : InBits.t) (a b c d : Z) :
    min_lor k a b c d = min_lor_z (InBits.to_Z k) a b c d.
  Proof. by rewrite /min_lor /min_lor_z !wcompl_zE. Qed.

  Lemma min_lxorE (k : InBits.t) (a b c d : Z) :
    min_lxor k a b c d = min_lxor_z (InBits.to_Z k) a b c d.
  Proof. by rewrite /min_lxor /min_lxor_z !wcompl_zE. Qed.

  Lemma wcompl_involutive (n x : Z) : wcompl_z n (wcompl_z n x) = x.
  Proof. by rewrite /wcompl_z Z.lxor_assoc Z.lxor_nilpotent Z.lxor_0_r. Qed.

  (** Inside the window it is exactly [2^n-1-x], hence antitone and range
      preserving; both facts are then pure arithmetic. *)
  Lemma wcompl_value (n x : Z) : 0 <= n -> 0 <= x < 2^n ->
    wcompl_z n x = 2^n - 1 - x.
  Proof.
    move=> Hn Hx.
    have Hones : Z.ones n = 2^n - 1 by rewrite Z.ones_equiv; lia.
    rewrite /wcompl_z.
    case: (Z.eq_dec x 0) => [->|Hne]; first by rewrite Z.lxor_0_l Hones; lia.
    have Hlog : Z.log2 x < n by apply Z.log2_lt_pow2; lia.
    rewrite -(Z.ldiff_ones_l_low x n ltac:(lia) Hlog).
    have Hsum := land_add_ldiff (Z.ones n) x.
    have Hland : Z.land (Z.ones n) x = x
      by rewrite Z.land_comm; apply Z.land_ones_low; lia.
    lia.
  Qed.

  Lemma wcompl_land (n x y : Z) : 0 <= n -> 0 <= x < 2^n -> 0 <= y < 2^n ->
    wcompl_z n (Z.land x y) = Z.lor (wcompl_z n x) (wcompl_z n y).
  Proof.
    move=> Hn Hx Hy. rewrite /wcompl_z. apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lxor_spec Z.land_spec Z.lor_spec !Z.lxor_spec.
    case: (Z.ltb_spec i n) => Hin.
    - have -> : Z.testbit (Z.ones n) i = true by apply Z.ones_spec_low; lia.
      by case: (Z.testbit x i); case: (Z.testbit y i).
    - have -> : Z.testbit (Z.ones n) i = false by apply Z.ones_spec_high; lia.
      rewrite (bits_above_window n x i Hn Hx ltac:(lia)).
      by rewrite (bits_above_window n y i Hn Hy ltac:(lia)).
  Qed.

  Lemma wcompl_lor (n x y : Z) : 0 <= n -> 0 <= x < 2^n -> 0 <= y < 2^n ->
    wcompl_z n (Z.lor x y) = Z.land (wcompl_z n x) (wcompl_z n y).
  Proof.
    move=> Hn Hx Hy. rewrite /wcompl_z. apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lxor_spec Z.lor_spec Z.land_spec !Z.lxor_spec.
    case: (Z.ltb_spec i n) => Hin.
    - have -> : Z.testbit (Z.ones n) i = true by apply Z.ones_spec_low; lia.
      by case: (Z.testbit x i); case: (Z.testbit y i).
    - have -> : Z.testbit (Z.ones n) i = false by apply Z.ones_spec_high; lia.
      rewrite (bits_above_window n x i Hn Hx ltac:(lia)).
      by rewrite (bits_above_window n y i Hn Hy ltac:(lia)).
  Qed.

End Windowed_complement.

Section Min_from_max.

  Lemma min_lor_attained (n a b c d : Z) :
    0 <= n -> 0 <= a <= b -> b < 2^n -> 0 <= c <= d -> d < 2^n ->
    exists x y, a <= x <= b /\ c <= y <= d /\ Z.lor x y = min_lor_z n a b c d.
  Proof.
    move=> Hn Hab Hb Hcd Hd.
    have Hwa := wcompl_value n a Hn ltac:(lia).
    have Hwb := wcompl_value n b Hn ltac:(lia).
    have Hwc := wcompl_value n c Hn ltac:(lia).
    have Hwd := wcompl_value n d Hn ltac:(lia).
    have [u [v [Hu [Hv Heq]]]] :=
      max_land_attained (wcompl_z n b) (wcompl_z n a) (wcompl_z n d) (wcompl_z n c)
        ltac:(lia) ltac:(lia).
    have Hun : 0 <= u < 2^n by lia.
    have Hvn : 0 <= v < 2^n by lia.
    have Hwu := wcompl_value n u Hn Hun.
    have Hwv := wcompl_value n v Hn Hvn.
    exists (wcompl_z n u), (wcompl_z n v). repeat split; try lia.
    by rewrite /min_lor_z -Heq (wcompl_land n u v Hn Hun Hvn).
  Qed.

  Lemma min_lor_bound (n a b c d x y : Z) :
    0 <= n -> 0 <= a <= b -> b < 2^n -> 0 <= c <= d -> d < 2^n ->
    a <= x <= b -> c <= y <= d -> min_lor_z n a b c d <= Z.lor x y.
  Proof.
    move=> Hn Hab Hb Hcd Hd Hx Hy.
    have Hwa := wcompl_value n a Hn ltac:(lia).
    have Hwb := wcompl_value n b Hn ltac:(lia).
    have Hwc := wcompl_value n c Hn ltac:(lia).
    have Hwd := wcompl_value n d Hn ltac:(lia).
    have Hxn : 0 <= x < 2^n by lia.
    have Hyn : 0 <= y < 2^n by lia.
    have Hwx := wcompl_value n x Hn Hxn.
    have Hwy := wcompl_value n y Hn Hyn.
    set M := max_land (wcompl_z n b) (wcompl_z n a) (wcompl_z n d) (wcompl_z n c).
    have HMr : 0 <= M < 2^n.
    { have [u [v [Hu [Hv Heq]]]] :=
        max_land_attained (wcompl_z n b) (wcompl_z n a) (wcompl_z n d) (wcompl_z n c)
          ltac:(lia) ltac:(lia).
      have Hnn : 0 <= Z.land u v by rewrite Z.land_nonneg; left; lia.
      have := land_le_l u v ltac:(lia). rewrite /M -Heq. lia. }
    have Hle := max_land_bound (wcompl_z n b) (wcompl_z n a) (wcompl_z n d)
                  (wcompl_z n c) (wcompl_z n x) (wcompl_z n y)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia).
    have Hlorn : 0 <= Z.lor x y < 2^n
      by split; [rewrite Z.lor_nonneg; lia | apply lor_lt_pow2; lia].
    have Hwlor := wcompl_value n (Z.lor x y) Hn Hlorn.
    move: Hle. rewrite -(wcompl_lor n x y Hn Hxn Hyn) Hwlor -/M => Hle.
    rewrite /min_lor_z -/M (wcompl_value n M Hn HMr). lia.
  Qed.

End Min_from_max.

(** * [Z.lor] and [Z.land] on non-negative intervals, at the abstraction level.

    The payoff. Both extrema are attained and bracket the image, so
    [is_alpha_itv_attained] closes it in one step, exactly as
    [interval_lor_free_is_alpha] did for its special case. Everything abstract is
    that single [apply:]; the rest is the four arithmetic results.

    Recall from [Lor_notions] that [IsAlpha] is the strongest notion available
    here: the image has holes, so exactness fails, and α-completeness is
    impossible for *any* interval transfer function. *)

Section Interval_bitwise_nonneg.

  Lemma interval_lor_nonneg_is_alpha (n a b c d : Z) :
    0 <= n -> 0 <= a <= b -> b < 2^n -> 0 <= c <= d -> d < 2^n ->
    IsAlpha (A:=itv)
      (WithTop.NotTop (min_lor_z n a b c d), WithTop.NotTop (max_lor a b c d))
      (collecting_binary_forward Z.lor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hn Hab Hb Hcd Hd.
    have [xm [ym [Hxm [Hym Hmin]]]] :=
      min_lor_attained n a b c d Hn Hab Hb Hcd Hd.
    have [xM [yM [HxM [HyM Hmax]]]] :=
      max_lor_attained a b c d ltac:(lia) ltac:(lia).
    apply: is_alpha_itv_attained.
    - unfold_set. exists xm, ym. repeat split; unfold_set; simpl; lia.
    - unfold_set. exists xM, yM. repeat split; unfold_set; simpl; lia.
    - move=> z. unfold_set => -[c2 [c1 [Hc2 [Hc1 Hz]]]].
      unfold_set in Hc2; unfold_set in Hc1; simpl in Hc2, Hc1.
      rewrite -Hz. split.
      + apply min_lor_bound => //; lia.
      + apply max_lor_bound; lia.
  Qed.

End Interval_bitwise_nonneg.

(** * Signed operands: the two's-complement bridge.

    Everything above is about non-negative operands. The way in is not to redo
    the bit reasoning but to observe that the windowed encoding *commutes* with
    the operation — [encb W] is a ring-free homomorphism for [Z.lor] and
    [Z.land] on the representable range. Splitting each interval at 0 then
    leaves four quadrants on which [encb] is monotone and contiguous, i.e. four
    ordinary non-negative windowed problems, which [Section
    Interval_bitwise_nonneg] already solves.

    Nothing here needs [Z.testbit] beyond two De Morgan identities: the real
    content is that [lor_mod_pow2] and [land_mod_pow2] were proved for *all*
    [x, y], negatives included. *)

(** Two's-complement encoding into a [2^W] window. Equal to [v mod 2^W] on the
    representable range. On an interval of *constant sign* it is monotone and
    contiguous, which is exactly what makes the split-at-zero work: each of the
    four quadrants becomes an ordinary non-negative windowed problem. Theory
    vocabulary — the extracted code manipulates offsets through [qoff], never
    through [encb]. *)
Definition encb (W : InBits.t) (v : Z) : Z := if 0 <=? v then v else v + ZInBits.pow2 W.

Section Signed_bridge.

  Lemma lnot_lor (x y : Z) : Z.lnot (Z.lor x y) = Z.land (Z.lnot x) (Z.lnot y).
  Proof.
    apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lnot_spec // Z.lor_spec Z.land_spec !Z.lnot_spec //.
    by case: (Z.testbit x i); case: (Z.testbit y i).
  Qed.

  Lemma lnot_land (x y : Z) : Z.lnot (Z.land x y) = Z.lor (Z.lnot x) (Z.lnot y).
  Proof.
    apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lnot_spec // Z.land_spec Z.lor_spec !Z.lnot_spec //.
    by case: (Z.testbit x i); case: (Z.testbit y i).
  Qed.

  (** On the representable range the encoding is the residue. *)
  Lemma encb_mod (w : InBits.t) (v : Z) :
    - ZInBits.pow2 w <= v < ZInBits.pow2 w ->
    encb (InBits.succ w) v = low_bits (InBits.succ w) v.
  Proof.
    move=> Hv.
    have Hp1 : 0 < ZInBits.pow2 w := ZInBits.pow2_pos w.
    have Hpow : ZInBits.pow2 (InBits.succ w) = 2 * ZInBits.pow2 w := pow2S w.
    rewrite /encb. case: (Z.leb_spec 0 v) => Hv0.
    - symmetry. apply: ZBitSeq.low_bits_small. lia.
    - rewrite -(ZBitSeq.low_bits_add_mul (InBits.succ w) v 1) Z.mul_1_r.
      rewrite ZBitSeq.low_bits_small //. lia.
  Qed.

  Lemma encb_range (w : InBits.t) (v : Z) :
    - ZInBits.pow2 w <= v < ZInBits.pow2 w ->
    0 <= encb (InBits.succ w) v < ZInBits.pow2 (InBits.succ w).
  Proof.
    move=> Hv.
    have Hp1 : 0 < ZInBits.pow2 w := ZInBits.pow2_pos w.
    have Hpow : ZInBits.pow2 (InBits.succ w) = 2 * ZInBits.pow2 w := pow2S w.
    rewrite /encb. by case: (Z.leb_spec 0 v) => Hv0; lia.
  Qed.

  (** The results stay representable, so the encoding can be undone. *)
  Lemma lor_signed_range (w : InBits.t) (x y : Z) :
    - ZInBits.pow2 w <= x < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= y < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= Z.lor x y < ZInBits.pow2 w.
  Proof.
    move=> Hx Hy.
    have Hp1 : 0 < ZInBits.pow2 w := ZInBits.pow2_pos w.
    have Hpe := ZInBits.pow2E w.
    case: (Z.le_gt_cases 0 (Z.lor x y)) => Hs.
    - have [Hx0 Hy0] : 0 <= x /\ 0 <= y by move: Hs; rewrite Z.lor_nonneg.
      have := lor_lt_pow2 (InBits.to_Z w) x y ltac:(lia) ltac:(lia) ltac:(lia).
      lia.
    - (* negative: complement and bound the [land] *)
      have Hneg : ~ (0 <= x /\ 0 <= y).
      { move=> H. have : 0 <= Z.lor x y by rewrite Z.lor_nonneg. lia. }
      have Hln : Z.lnot (Z.lor x y) = Z.land (Z.lnot x) (Z.lnot y) by apply lnot_lor.
      have Hbound : Z.land (Z.lnot x) (Z.lnot y) < ZInBits.pow2 w.
      { case: (Z.le_gt_cases 0 x) => Hx0.
        - have Hy0 : y < 0 by lia.
          have H1 : 0 <= Z.lnot y by rewrite Zlnot_alt; lia.
          rewrite Z.land_comm.
          have := land_le_l (Z.lnot y) (Z.lnot x) H1. rewrite Zlnot_alt. lia.
        - have H1 : 0 <= Z.lnot x by rewrite Zlnot_alt; lia.
          have := land_le_l (Z.lnot x) (Z.lnot y) H1. rewrite Zlnot_alt. lia. }
      move: Hln. rewrite Zlnot_alt. lia.
  Qed.

  Lemma land_signed_range (w : InBits.t) (x y : Z) :
    - ZInBits.pow2 w <= x < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= y < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= Z.land x y < ZInBits.pow2 w.
  Proof.
    move=> Hx Hy.
    have Hp1 : 0 < ZInBits.pow2 w := ZInBits.pow2_pos w.
    have Hpe := ZInBits.pow2E w.
    case: (Z.le_gt_cases 0 (Z.land x y)) => Hs.
    - have Hor : 0 <= x \/ 0 <= y by move: Hs; rewrite Z.land_nonneg.
      case: Hor => H0.
      + have := land_le_l x y H0. lia.
      + rewrite Z.land_comm in Hs *. have := land_le_l y x H0. lia.
    - have Hln : Z.lnot (Z.land x y) = Z.lor (Z.lnot x) (Z.lnot y) by apply lnot_land.
      have Hxy : x < 0 /\ y < 0.
      { split; [case: (Z.le_gt_cases 0 x) => H | case: (Z.le_gt_cases 0 y) => H];
          try lia.
        all: have : 0 <= Z.land x y by rewrite Z.land_nonneg; auto.
        all: lia. }
      have H1 : 0 <= Z.lnot x < ZInBits.pow2 w by rewrite Zlnot_alt; lia.
      have H2 : 0 <= Z.lnot y < ZInBits.pow2 w by rewrite Zlnot_alt; lia.
      have Hlt := lor_lt_pow2 (InBits.to_Z w) (Z.lnot x) (Z.lnot y) ltac:(lia) H1 H2.
      move: Hln. rewrite !Zlnot_alt.
      rewrite Zlnot_alt in Hlt. rewrite Zlnot_alt in Hlt.
      move=> Hln. lia.
  Qed.

  (** The bridge: encoding commutes with the operation. *)
  Lemma lor_encb (w : InBits.t) (x y : Z) :
    - ZInBits.pow2 w <= x < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= y < ZInBits.pow2 w ->
    Z.lor (encb (InBits.succ w) x) (encb (InBits.succ w) y) = encb (InBits.succ w) (Z.lor x y).
  Proof.
    move=> Hx Hy.
    rewrite (encb_mod w x Hx) (encb_mod w y Hy)
            (encb_mod w _ (lor_signed_range w x y Hx Hy)).
    by rewrite !ZBitSeq.low_bits_mod (lor_mod_pow2 (InBits.to_Z (InBits.succ w)) x y ltac:(lia)).
  Qed.

  Lemma land_encb (w : InBits.t) (x y : Z) :
    - ZInBits.pow2 w <= x < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= y < ZInBits.pow2 w ->
    Z.land (encb (InBits.succ w) x) (encb (InBits.succ w) y) = encb (InBits.succ w) (Z.land x y).
  Proof.
    move=> Hx Hy.
    rewrite (encb_mod w x Hx) (encb_mod w y Hy)
            (encb_mod w _ (land_signed_range w x y Hx Hy)).
    by rewrite !ZBitSeq.low_bits_mod (land_mod_pow2 (InBits.to_Z (InBits.succ w)) x y ltac:(lia)).
  Qed.

End Signed_bridge.

(** * One quadrant: intervals of constant sign. *)

Section Quadrant.

  Lemma encb_shift (W : InBits.t) (a b x : Z) :
    (0 <= a \/ b < 0) -> a <= x <= b -> encb W x = x + qoff W a.
  Proof.
    move=> Hsign Hx. rewrite /encb /qoff ZInBits.pow2E. case: Hsign => Hs.
    - have -> : (0 <=? a) = true by apply/Z.leb_le; lia.
      have -> : (0 <=? x) = true by apply/Z.leb_le; lia. lia.
    - have -> : (0 <=? a) = false by apply/Z.leb_gt; lia.
      have -> : (0 <=? x) = false by apply/Z.leb_gt; lia. lia.
  Qed.

  (** The encoded quadrant is a legal non-negative windowed interval. *)
  Lemma qoff_interval (w : InBits.t) (a b : Z) :
    - ZInBits.pow2 w <= a <= b -> b < ZInBits.pow2 w -> (0 <= a \/ b < 0) ->
    0 <= a + qoff (InBits.succ w) a <= b + qoff (InBits.succ w) a /\ b + qoff (InBits.succ w) a < ZInBits.pow2 (InBits.succ w).
  Proof.
    move=> Hab Hb Hsign.
    have Hp1 : 0 < ZInBits.pow2 w := ZInBits.pow2_pos w.
    have Hpow : ZInBits.pow2 (InBits.succ w) = 2 * ZInBits.pow2 w := pow2S w.
    rewrite /qoff. case: Hsign => Hs.
    - have -> : (0 <=? a) = true by apply/Z.leb_le; lia. lia.
    - have -> : (0 <=? a) = false by apply/Z.leb_gt; lia. lia.
  Qed.

  (** The transport identity: within a quadrant, encoding both operands shifts
      the result by a constant determined by the quadrant alone. *)
  Lemma lor_shift_quadrant (w : InBits.t) (a b c d x y : Z) :
    - ZInBits.pow2 w <= a -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c -> d < ZInBits.pow2 w ->
    (0 <= a \/ b < 0) -> (0 <= c \/ d < 0) ->
    a <= x <= b -> c <= y <= d ->
    Z.lor (x + qoff (InBits.succ w) a) (y + qoff (InBits.succ w) c)
      = Z.lor x y + Z.max (qoff (InBits.succ w) a) (qoff (InBits.succ w) c).
  Proof.
    move=> Ha1 Hb1 Hc1 Hd1 Ha Hc Hx Hy.
    have Hxr : - ZInBits.pow2 w <= x < ZInBits.pow2 w by lia.
    have Hyr : - ZInBits.pow2 w <= y < ZInBits.pow2 w by lia.
    have Hpw : 0 < ZInBits.pow2 (InBits.succ w) := ZInBits.pow2_pos (InBits.succ w).
    rewrite -(encb_shift (InBits.succ w) a b x Ha Hx) -(encb_shift (InBits.succ w) c d y Hc Hy)
            (lor_encb w x y Hxr Hyr) /encb /qoff.
    case: (Z.leb_spec 0 (Z.lor x y)) => Hs.
    - have [Hx0 Hy0] : 0 <= x /\ 0 <= y by move: Hs; rewrite Z.lor_nonneg.
      have -> : (0 <=? a) = true by apply/Z.leb_le; lia.
      have -> : (0 <=? c) = true by apply/Z.leb_le; lia. lia.
    - have Hxs : x < 0 \/ y < 0.
      { case: (Z.le_gt_cases 0 x) => H1; case: (Z.le_gt_cases 0 y) => H2;
          try lia.
        exfalso. have : 0 <= Z.lor x y by rewrite Z.lor_nonneg. lia. }
      case: (Z.leb_spec 0 a) => Ha0; case: (Z.leb_spec 0 c) => Hc0; lia.
  Qed.

  Lemma land_shift_quadrant (w : InBits.t) (a b c d x y : Z) :
    - ZInBits.pow2 w <= a -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c -> d < ZInBits.pow2 w ->
    (0 <= a \/ b < 0) -> (0 <= c \/ d < 0) ->
    a <= x <= b -> c <= y <= d ->
    Z.land (x + qoff (InBits.succ w) a) (y + qoff (InBits.succ w) c)
      = Z.land x y + Z.min (qoff (InBits.succ w) a) (qoff (InBits.succ w) c).
  Proof.
    move=> Ha1 Hb1 Hc1 Hd1 Ha Hc Hx Hy.
    have Hxr : - ZInBits.pow2 w <= x < ZInBits.pow2 w by lia.
    have Hyr : - ZInBits.pow2 w <= y < ZInBits.pow2 w by lia.
    have Hpw : 0 < ZInBits.pow2 (InBits.succ w) := ZInBits.pow2_pos (InBits.succ w).
    rewrite -(encb_shift (InBits.succ w) a b x Ha Hx) -(encb_shift (InBits.succ w) c d y Hc Hy)
            (land_encb w x y Hxr Hyr) /encb /qoff.
    case: (Z.leb_spec 0 (Z.land x y)) => Hs.
    - have Hor : 0 <= x \/ 0 <= y by move: Hs; rewrite Z.land_nonneg.
      case: (Z.leb_spec 0 a) => Ha0; case: (Z.leb_spec 0 c) => Hc0; lia.
    - have Hxs : x < 0 /\ y < 0.
      { split; [case: (Z.le_gt_cases 0 x) => H | case: (Z.le_gt_cases 0 y) => H];
          try lia.
        all: have : 0 <= Z.land x y by rewrite Z.land_nonneg; auto.
        all: lia. }
      have -> : (0 <=? a) = false by apply/Z.leb_gt; lia.
      have -> : (0 <=? c) = false by apply/Z.leb_gt; lia. lia.
  Qed.

End Quadrant.

(** * Assembling quadrants.

    A quadrant result is "these two values are attained in the image and
    bracket it" — exactly the hypotheses of [is_alpha_itv_attained]. Naming
    that predicate lets the split-and-join be proved once, generically, instead
    of once per operation and per case. *)

Section Covers.

  Definition covers (lo hi : Z) (S : ℘ Z) : Prop :=
    lo ∈ S /\ hi ∈ S /\ (forall z, z ∈ S -> lo <= z <= hi).

  Lemma covers_is_alpha (lo hi : Z) (S : ℘ Z) :
    covers lo hi S ->
    IsAlpha (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi) S.
  Proof. move=> [H1 [H2 H3]]. exact: is_alpha_itv_attained. Qed.

  (** One side at a time: a [covers] witness is already the best bound of its
      own component, which is what lets the two be computed apart. *)
  Lemma covers_alpha_lo (lo hi : Z) (S : ℘ Z) :
    covers lo hi S -> IsAlpha (A:=glbtop) (WithTop.NotTop lo) S.
  Proof. by move=> /covers_is_alpha /Conjunction.is_alpha_pair_iff []. Qed.

  Lemma covers_alpha_hi (lo hi : Z) (S : ℘ Z) :
    covers lo hi S -> IsAlpha (A:=lubtop) (WithTop.NotTop hi) S.
  Proof. by move=> /covers_is_alpha /Conjunction.is_alpha_pair_iff []. Qed.

  Lemma covers_equiv (lo hi : Z) (S S' : ℘ Z) :
    S ⊆⊇ S' -> covers lo hi S -> covers lo hi S'.
  Proof.
    move=> [Hf Hb] [H1 [H2 H3]]. rewrite /covers; split; [| split].
    - exact: (Hf _ H1).
    - exact: (Hf _ H2).
    - move=> w Hw. exact: (H3 _ (Hb _ Hw)).
  Qed.

  (** Min of the mins, max of the maxes — exact, because min/max over a union
      is the min/max of the parts. This is the whole content of the join. *)
  Lemma covers_union (lo1 hi1 lo2 hi2 : Z) (S1 S2 : ℘ Z) :
    covers lo1 hi1 S1 -> covers lo2 hi2 S2 ->
    covers (Z.min lo1 lo2) (Z.max hi1 hi2)
           {[ z | z ∈ S1 \/ z ∈ S2 ]}.
  Proof.
    move=> [Ha1 [Hb1 Hc1]] [Ha2 [Hb2 Hc2]].
    rewrite /covers; split; [| split].
    - unfold_set. case: (Z.min_spec lo1 lo2) => -[_ ->]; [by left | by right].
    - unfold_set. case: (Z.max_spec hi1 hi2) => -[_ ->]; [by right | by left].
    - move=> w; unfold_set => -[Hw|Hw].
      + have := Hc1 _ Hw. lia.
      + have := Hc2 _ Hw. lia.
  Qed.

  (** [covers_union] read back along a split of the image: the [covers]
      counterpart of [is_alpha_join_split]. *)
  Lemma covers_split (lo1 hi1 lo2 hi2 : Z) (S S1 S2 : ℘ Z) :
    S ⊆⊇ {[ z | z ∈ S1 \/ z ∈ S2 ]} ->
    covers lo1 hi1 S1 -> covers lo2 hi2 S2 ->
    covers (Z.min lo1 lo2) (Z.max hi1 hi2) S.
  Proof.
    move=> HS H1 H2.
    apply: (covers_equiv _ _ _ _ _ (covers_union _ _ _ _ _ _ H1 H2)).
    by symmetry.
  Qed.

  (** Splitting an operand interval splits the image. *)
  Lemma collecting_split_l (f : Z -> Z -> Z) (a m b : Z) (S1 : ℘ Z) :
    a <= m -> m < b ->
    collecting_binary_forward f
      (γ[itv] (WithTop.NotTop a, WithTop.NotTop b)) S1
    ⊆⊇ {[ z | z ∈ collecting_binary_forward f
                    (γ[itv] (WithTop.NotTop a, WithTop.NotTop m)) S1
            \/ z ∈ collecting_binary_forward f
                    (γ[itv] (WithTop.NotTop (m+1), WithTop.NotTop b)) S1 ]}.
  Proof.
    move=> Ham Hmb. split => w; unfold_set => H.
    - move: H => [e2 [e1 [He2 [He1 Hz]]]].
      unfold_set in He2; simpl in He2.
      case: (Z.le_gt_cases e2 m) => Hcase.
      + left. unfold_set. exists e2, e1. split.
        * by unfold_set; simpl; lia.
        * by split; [exact He1 | exact Hz].
      + right. unfold_set. exists e2, e1. split.
        * by unfold_set; simpl; lia.
        * by split; [exact He1 | exact Hz].
    - case: H => H; move: H; unfold_set => -[e2 [e1 [He2 [He1 Hz]]]];
        unfold_set in He2; simpl in He2; exists e2, e1.
      + split; first (by unfold_set; simpl; lia).
        by split; [exact He1 | exact Hz].
      + split; first (by unfold_set; simpl; lia).
        by split; [exact He1 | exact Hz].
  Qed.

  Lemma collecting_split_r (f : Z -> Z -> Z) (S2 : ℘ Z) (c m d : Z) :
    c <= m -> m < d ->
    collecting_binary_forward f S2
      (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))
    ⊆⊇ {[ z | z ∈ collecting_binary_forward f S2
                    (γ[itv] (WithTop.NotTop c, WithTop.NotTop m))
            \/ z ∈ collecting_binary_forward f S2
                    (γ[itv] (WithTop.NotTop (m+1), WithTop.NotTop d)) ]}.
  Proof.
    move=> Hcm Hmd. split => w; unfold_set => H.
    - move: H => [e2 [e1 [He2 [He1 Hz]]]].
      unfold_set in He1; simpl in He1.
      case: (Z.le_gt_cases e1 m) => Hcase.
      + left. unfold_set. exists e2, e1. split; first exact He2.
        by split; [by unfold_set; simpl; lia | exact Hz].
      + right. unfold_set. exists e2, e1. split; first exact He2.
        by split; [by unfold_set; simpl; lia | exact Hz].
    - case: H => H; move: H; unfold_set => -[e2 [e1 [He2 [He1 Hz]]]];
        unfold_set in He1; simpl in He1; exists e2, e1.
      + split; first exact He2.
        by split; [by unfold_set; simpl; lia | exact Hz].
      + split; first exact He2.
        by split; [by unfold_set; simpl; lia | exact Hz].
  Qed.

End Covers.

(** * One quadrant.

    Encode, use [Section Interval_bitwise_nonneg], decode. The only content is
    the shift identity; everything else is arithmetic. *)

Section Interval_bitwise_quadrant.

  Lemma covers_lor_quadrant (w : InBits.t) (a b c d : Z) :
    - ZInBits.pow2 w <= a <= b -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c <= d -> d < ZInBits.pow2 w ->
    (0 <= a \/ b < 0) -> (0 <= c \/ d < 0) ->
    covers (min_lor_q (InBits.succ w) a b c d) (max_lor_q (InBits.succ w) a b c d)
      (collecting_binary_forward Z.lor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hab Hb Hcd Hd Hsa Hsc.
    have HW0 : 0 <= InBits.to_Z (InBits.succ w) by lia.
    have [HA HB] := qoff_interval w a b Hab Hb Hsa.
    have [HC HD] := qoff_interval w c d Hcd Hd Hsc.
    have [um [vm [Hum [Hvm Hmin]]]] :=
      min_lor_attained (InBits.to_Z (InBits.succ w)) (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a) (c + qoff (InBits.succ w) c)
        (d + qoff (InBits.succ w) c) HW0 HA HB HC HD.
    have [uM [vM [HuM [HvM Hmax]]]] :=
      max_lor_attained (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a) (c + qoff (InBits.succ w) c)
        (d + qoff (InBits.succ w) c) ltac:(lia) ltac:(lia).
    rewrite /covers; split; [| split].
    - unfold_set. exists (um - qoff (InBits.succ w) a), (vm - qoff (InBits.succ w) c).
      have Hsh := lor_shift_quadrant w a b c d (um - qoff (InBits.succ w) a) (vm - qoff (InBits.succ w) c)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hsa Hsc
                    ltac:(lia) ltac:(lia).
      have E1 : um - qoff (InBits.succ w) a + qoff (InBits.succ w) a = um by lia.
      have E2 : vm - qoff (InBits.succ w) c + qoff (InBits.succ w) c = vm by lia.
      rewrite E1 E2 in Hsh.
      repeat split; unfold_set; simpl; rewrite /min_lor_q ?min_lorE; lia.
    - unfold_set. exists (uM - qoff (InBits.succ w) a), (vM - qoff (InBits.succ w) c).
      have Hsh := lor_shift_quadrant w a b c d (uM - qoff (InBits.succ w) a) (vM - qoff (InBits.succ w) c)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hsa Hsc
                    ltac:(lia) ltac:(lia).
      have E1 : uM - qoff (InBits.succ w) a + qoff (InBits.succ w) a = uM by lia.
      have E2 : vM - qoff (InBits.succ w) c + qoff (InBits.succ w) c = vM by lia.
      rewrite E1 E2 in Hsh.
      repeat split; unfold_set; simpl; rewrite /max_lor_q; lia.
    - move=> z. unfold_set => -[e2 [e1 [He2 [He1 Hz]]]].
      unfold_set in He2; unfold_set in He1; simpl in He2, He1.
      have Hsh := lor_shift_quadrant w a b c d e2 e1 ltac:(lia) ltac:(lia)
                    ltac:(lia) ltac:(lia) Hsa Hsc ltac:(lia) ltac:(lia).
      have Hlo := min_lor_bound (InBits.to_Z (InBits.succ w)) (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a) (c + qoff (InBits.succ w) c)
                    (d + qoff (InBits.succ w) c) (e2 + qoff (InBits.succ w) a) (e1 + qoff (InBits.succ w) c)
                    HW0 HA HB HC HD ltac:(lia) ltac:(lia).
      have Hhi := max_lor_bound (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a) (c + qoff (InBits.succ w) c)
                    (d + qoff (InBits.succ w) c) (e2 + qoff (InBits.succ w) a) (e1 + qoff (InBits.succ w) c)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia).
      rewrite -Hz /min_lor_q ?min_lorE /max_lor_q. lia.
  Qed.

End Interval_bitwise_quadrant.

(** * Split at zero and join.

    The image of a straddling operand is a union of quadrant images, and the
    min / max of a union is the min / max of the parts, so the split is exact
    on the [covers] witnesses ([covers_split]). That is [ZInterval.join] taken
    one component at a time, which is what lets [bitw_interval] compute only
    the component it keeps. *)

Section Split_at_zero.

  Lemma collecting_split0_l (f : Z -> Z -> Z) (a b : Z) (S1 : ℘ Z) :
    a < 0 -> 0 <= b ->
    collecting_binary_forward f
      (γ[itv] (WithTop.NotTop a, WithTop.NotTop b)) S1
    ⊆⊇ {[ z | z ∈ collecting_binary_forward f
                    (γ[itv] (WithTop.NotTop a, WithTop.NotTop (-1))) S1
            \/ z ∈ collecting_binary_forward f
                    (γ[itv] (WithTop.NotTop 0, WithTop.NotTop b)) S1 ]}.
  Proof.
    move=> Ha Hb.
    have := collecting_split_l f a (-1) b S1 ltac:(lia) ltac:(lia).
    by have -> : (-1) + 1 = 0 by lia.
  Qed.

  Lemma collecting_split0_r (f : Z -> Z -> Z) (S2 : ℘ Z) (c d : Z) :
    c < 0 -> 0 <= d ->
    collecting_binary_forward f S2
      (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))
    ⊆⊇ {[ z | z ∈ collecting_binary_forward f S2
                    (γ[itv] (WithTop.NotTop c, WithTop.NotTop (-1)))
            \/ z ∈ collecting_binary_forward f S2
                    (γ[itv] (WithTop.NotTop 0, WithTop.NotTop d)) ]}.
  Proof.
    move=> Hc Hd.
    have := collecting_split_r f S2 c (-1) d ltac:(lia) ltac:(lia).
    by have -> : (-1) + 1 = 0 by lia.
  Qed.

  (** Right operand split; the left is already of constant sign. *)
  Lemma covers_lor_r (w : InBits.t) (a b c d : Z) :
    - ZInBits.pow2 w <= a <= b -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c <= d -> d < ZInBits.pow2 w -> (0 <= a \/ b < 0) ->
    covers (min_lor_r (InBits.succ w) a b c d) (max_lor_r (InBits.succ w) a b c d)
      (collecting_binary_forward Z.lor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hab Hb Hcd Hd Hsa. rewrite /min_lor_r /max_lor_r /split_quadrant.
    case: (Z.ltb_spec d 0) => Hd0; first by apply: covers_lor_quadrant; lia.
    case: (Z.leb_spec 0 c) => Hc0; first by apply: covers_lor_quadrant; lia.
    apply: (covers_split _ _ _ _ _ _ _
              (collecting_split0_r Z.lor
                 (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
                 c d ltac:(lia) ltac:(lia)));
      apply: covers_lor_quadrant; lia.
  Qed.

  (** Left operand split: the finite signed case, complete. *)
  Lemma covers_lor_fin (w : InBits.t) (a b c d : Z) :
    - ZInBits.pow2 w <= a <= b -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c <= d -> d < ZInBits.pow2 w ->
    covers (min_lor_fin (InBits.succ w) a b c d) (max_lor_fin (InBits.succ w) a b c d)
      (collecting_binary_forward Z.lor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hab Hb Hcd Hd. rewrite /min_lor_fin /max_lor_fin /split_fin.
    case: (Z.ltb_spec b 0) => Hb0; first by apply: covers_lor_r; lia.
    case: (Z.leb_spec 0 a) => Ha0; first by apply: covers_lor_r; lia.
    apply: (covers_split _ _ _ _ _ _ _
              (collecting_split0_l Z.lor a b
                 (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))
                 ltac:(lia) ltac:(lia)));
      apply: covers_lor_r; lia.
  Qed.

End Split_at_zero.

(** * Infinite bounds.

    Two experiments settled the design before any of this was written:
    boundedness of the image is a clean predicate on
    the four bounds, and on the bounded side truncating [Top] to a large finite
    value gives the *correct* finite extreme. So the two components are handled
    separately — [Top] when unbounded, the truncated finite answer otherwise.

    The bounded side is a transfer-of-best pattern. On the finite truncation
    the extrema are computed exactly by the closed forms ([covers_lor_fin]
    and the [*_attained] lemmas below); the truncation is then a set of
    representative elements of the original image that preserve the bound — it
    is cofinal, sharing the same lower / upper envelope via the [*_cofinal]
    witnesses — so those extrema are carried back to the unbounded image by
    [glbtop_cofinal] / [lubtop_cofinal]. Neither step is redundant: the closed
    forms cannot run on a [Top] bound, and the cofinal transport only carries a
    bound it never computes. *)

Section Unbounded_tools.

  (** For a negative operand, OR only ever sets bits that are already 1 in the
      infinite prefix, so it can only increase. (False for a non-negative [x]:
      [2 | -1 = -1].) *)
  Lemma lor_ge_neg_l (x y : Z) : x < 0 -> x <= Z.lor x y.
  Proof.
    move=> Hx.
    have Heq : Z.lor x y = x + Z.ldiff y x
      by rewrite Z.lor_comm (lor_as_add y x).
    have Hnn : 0 <= Z.ldiff y x.
    { rewrite ldiff_as_land Z.land_nonneg. right. rewrite Zlnot_alt. lia. }
    lia.
  Qed.

  Lemma lor_ge_neg_r (x y : Z) : y < 0 -> y <= Z.lor x y.
  Proof. move=> Hy. rewrite Z.lor_comm. exact: lor_ge_neg_l. Qed.

  (** A negative operand OR'd with a non-negative one cannot exceed the sum,
      so pushing the negative operand to [-∞] pushes the result there too. *)
  Lemma lor_le_add_mixed (x y : Z) : x < 0 -> 0 <= y -> Z.lor x y <= x + y.
  Proof.
    move=> Hx Hy.
    have Heq : Z.lor x y = x + Z.ldiff y x
      by rewrite Z.lor_comm (lor_as_add y x).
    have Hle : Z.ldiff y x <= y.
    { have Hs := land_add_ldiff y x.
      have : 0 <= Z.land y x by rewrite Z.land_nonneg; left.
      lia. }
    lia.
  Qed.

  (** The four ways to build one component of an [IsAlpha] on [itv] —
      [glbtop_of_min] / [lubtop_of_max] from an attained bound,
      [glbtop_top_of_unbounded] / [lubtop_top_of_unbounded] from an unbounded
      set — are not about [Z.lor] and used to live here. They are now in
      [ZIntervalTheory.v], instantiating the generic
      [BoundAbstraction.GLBUnbounded] / [LUBUnbounded] lemmas. *)

End Unbounded_tools.

Section Lor_unbounded.

  Lemma collecting_lor_comm (S2 S1 : ℘ Z) :
    collecting_binary_forward Z.lor S2 S1
    ⊆⊇ collecting_binary_forward Z.lor S1 S2.
  Proof.
    split=> w; unfold_set => -[e2 [e1 [H2 [H1 Hz]]]]; exists e1, e2;
      (split; first exact H1); (split; first exact H2);
      by rewrite Z.lor_comm.
  Qed.

  (** [+∞] above: a non-negative partner lets the unbounded operand carry the
      result up, since [x <= x|y] there. *)
  Lemma lor_unbounded_above (i1 i2 : interval) :
    (forall M, exists x, x ∈ γ[itv] i1 /\ M < x) ->
    (exists y, y ∈ γ[itv] i2 /\ 0 <= y) ->
    forall M, exists c,
      c ∈ collecting_binary_forward Z.lor (γ[itv] i1) (γ[itv] i2) /\ M < c.
  Proof.
    move=> H1 [y [Hy Hy0]] M.
    have [x [Hx Hxgt]] := H1 (Z.max M 0).
    exists (Z.lor x y). split.
    - unfold_set. exists x, y. by repeat split.
    - have := lor_ge_l x y ltac:(lia) Hy0. lia.
  Qed.

  (** [-∞] below, mixed signs: [lor_le_add_mixed] drags the result down with
      the operand. *)
  Lemma lor_unbounded_below_mixed (i1 i2 : interval) :
    (forall M, exists x, x ∈ γ[itv] i1 /\ x < M) ->
    (exists y, y ∈ γ[itv] i2 /\ 0 <= y) ->
    forall M, exists c,
      c ∈ collecting_binary_forward Z.lor (γ[itv] i1) (γ[itv] i2) /\ c < M.
  Proof.
    move=> H1 [y [Hy Hy0]] M.
    have [x [Hx Hxlt]] := H1 (Z.min (M - y) 0).
    exists (Z.lor x y). split.
    - unfold_set. exists x, y. by repeat split.
    - have := lor_le_add_mixed x y ltac:(lia) Hy0. lia.
  Qed.

  (** [-∞] below with both operands unbounded below: take the *same* very
      negative value on both sides, where [Z.lor_diag] makes the result that
      value. Stated on [γ] of intervals rather than arbitrary sets, because it
      needs a common element — which two intervals unbounded below always
      share. *)
  Lemma lor_diag_mem (h1 h2 : WithTop.with_top Z) (x : Z) :
    x ∈ γ[itv] (WithTop.Top, h1) -> x ∈ γ[itv] (WithTop.Top, h2) ->
    x ∈ collecting_binary_forward Z.lor
          (γ[itv] (WithTop.Top, h1)) (γ[itv] (WithTop.Top, h2)).
  Proof.
    move=> H1 H2. unfold_set. exists x, x.
    split; first exact H1. split; first exact H2. exact: Z.lor_diag.
  Qed.

  Lemma lor_unbounded_below_both (h1 h2 : WithTop.with_top Z) :
    forall M, exists c,
      c ∈ collecting_binary_forward Z.lor
            (γ[itv] (WithTop.Top, h1)) (γ[itv] (WithTop.Top, h2)) /\ c < M.
  Proof.
    move=> M.
    have Hw : exists x, x ∈ γ[itv] (WithTop.Top, h1)
                     /\ x ∈ γ[itv] (WithTop.Top, h2) /\ x < M.
    { case: h1 => [|v1]; case: h2 => [|v2].
      - exists (M-1). repeat split; unfold_set; simpl; lia.
      - exists (Z.min (M-1) v2). repeat split; unfold_set; simpl; lia.
      - exists (Z.min (M-1) v1). repeat split; unfold_set; simpl; lia.
      - exists (Z.min (M-1) (Z.min v1 v2)).
        repeat split; unfold_set; simpl; lia. }
    move: Hw => [x [Hx1 [Hx2 HxM]]].
    exists x. split; last exact HxM. exact: lor_diag_mem.
  Qed.

End Lor_unbounded.

(** * The bounded side: the arithmetic of the tails.

    Each non-[Top] component has to equal the extreme of a truncated finite
    problem. The content is that the part of [γ] outside the truncation cannot
    beat what is inside — which comes down to the two facts below, one per
    direction. *)

Section Lor_tails.

  Lemma land_pow2_low (k u : Z) : 0 <= k -> 0 <= u < 2^k -> Z.land (2^k) u = 0.
  Proof.
    move=> Hk Hu. apply Z.bits_inj'; move=> i Hi.
    rewrite Z.land_spec Z.pow2_bits_eqb // Z.bits_0.
    case: (Z.eqb_spec k i) => [Heq|Hne]; last by rewrite andFb.
    by rewrite (bits_above_window k u i Hk Hu ltac:(lia)) andbF.
  Qed.

  (** With both operands negative, the trivial upper bound [-1] is *attained*:
      take [x = -2^k - 1], whose complement is the single bit [2^k], chosen
      above every bit of [lnot y]. So a negative interval unbounded below needs
      no search for its maximum — the answer is [-1]. *)
  Lemma lor_neg_attains_m1 (y : Z) (k : InBits.t) :
    y < 0 -> Z.lnot y < ZInBits.pow2 k -> Z.lor (- ZInBits.pow2 k - 1) y = -1.
  Proof.
    rewrite !ZInBits.pow2E => Hy Hlt.
    have Hln := lnot_lor (- 2 ^ InBits.to_Z k - 1) y.
    have Hx : Z.lnot (- 2 ^ InBits.to_Z k - 1) = 2 ^ InBits.to_Z k by rewrite Zlnot_alt; lia.
    have Hyn : 0 <= Z.lnot y by rewrite Zlnot_alt; lia.
    move: Hln.
    rewrite Hx (land_pow2_low (InBits.to_Z k) (Z.lnot y) ltac:(lia) ltac:(lia)) Zlnot_alt.
    lia.
  Qed.

End Lor_tails.

(** * Absorption: how a value can be replaced by one inside the truncation.

    Every witness the truncation argument needs is one of four shapes, and each
    says that some value already inside the window reproduces — or dominates —
    what a value outside it achieves. *)

Section Lor_absorb.

  (** OR with a negative operand is negative: the infinite prefix of ones
      survives. This is what caps the image whenever one side is entirely
      negative, however far the other one runs. *)
  Lemma lor_neg_l (x y : Z) : x < 0 -> Z.lor x y < 0.
  Proof.
    move=> Hx.
    have H := lnot_lor x y.
    have Hnn : 0 <= Z.land (Z.lnot x) (Z.lnot y)
      by rewrite Z.land_nonneg; left; rewrite Zlnot_alt; lia.
    move: H; rewrite Zlnot_alt; lia.
  Qed.

  Lemma lor_neg_r (x y : Z) : y < 0 -> Z.lor x y < 0.
  Proof. move=> Hy. rewrite Z.lor_comm. exact: lor_neg_l. Qed.

  (** [-2^n] is the complement of [Z.ones n], so it shares no bit with anything
      inside the window. *)
  Lemma land_neg_pow2_low (n u : Z) : 0 <= n -> 0 <= u < 2^n ->
    Z.land u (-2^n) = 0.
  Proof.
    move=> Hn Hu.
    have Hones : -2^n = Z.lnot (Z.ones n)
      by rewrite Zlnot_alt Z.ones_equiv; lia.
    rewrite Hones -ldiff_as_land.
    have Hs := land_add_ldiff u (Z.ones n).
    have Hm : Z.land u (Z.ones n) = u
      by rewrite Z.land_ones //; apply: Z.mod_small.
    lia.
  Qed.

  (** Addition without carry is OR. *)
  Lemma add_as_lor (u v : Z) : Z.land u v = 0 -> u + v = Z.lor u v.
  Proof.
    move=> H. rewrite (Z.add_nocarry_lxor _ _ H).
    apply Z.bits_inj'; move=> n Hn.
    have Hb : (Z.testbit u n && Z.testbit v n)%bool = false
      by have := f_equal (fun z => Z.testbit z n) H;
         rewrite Z.land_spec Z.bits_0.
    rewrite Z.lxor_spec Z.lor_spec.
    by move: Hb; case: (Z.testbit u n); case: (Z.testbit v n).
  Qed.

  (** The truncated lower bound OR'd with a non-negative value is their sum —
      so pushing an operand below the truncation only lowers the result. *)
  Lemma lor_pow2_low_add (n y : Z) : 0 <= n -> 0 <= y < 2^n ->
    Z.lor (-2^n) y = -2^n + y.
  Proof.
    move=> Hn Hy. rewrite -(add_as_lor (-2^n) y) //.
    rewrite Z.land_comm. exact: land_neg_pow2_low.
  Qed.

  (** The truncated *upper* bound is [Z.ones]: it fills a negative operand's
      window completely, so the trivial upper bound [-1] is attained. *)
  Lemma lor_ones_neg (n b : Z) : 0 <= n -> -2^n <= b < 0 ->
    Z.lor b (2^n - 1) = -1.
  Proof.
    move=> Hn Hb.
    have H := lnot_lor b (2^n - 1).
    have Hz : Z.land (Z.lnot b) (Z.lnot (2^n - 1)) = 0.
    { have -> : Z.lnot (2^n - 1) = -2^n by rewrite Zlnot_alt; lia.
      apply: land_neg_pow2_low; rewrite ?Zlnot_alt; lia. }
    move: H; rewrite Hz Zlnot_alt. lia.
  Qed.

  (** A negative [y] whose complement fits below bit [k] already has bit [k]
      set, so [2^k] disappears into it. *)
  Lemma lor_absorb_pow2 (k y : Z) : 0 <= k -> y < 0 -> Z.lnot y < 2^k ->
    Z.lor (2^k) y = y.
  Proof.
    move=> Hk Hy Hlt.
    have Hu : 0 <= Z.lnot y < 2^k by move: Hlt; rewrite Zlnot_alt; lia.
    rewrite lor_as_add ldiff_as_land.
    have -> : Z.land (2^k) (Z.lnot y) = 0 by apply: land_pow2_low.
    lia.
  Qed.

  Lemma lor_ldiff_absorb (y t : Z) : Z.lor (Z.ldiff y t) y = y.
  Proof.
    apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lor_spec Z.ldiff_spec.
    by case: (Z.testbit y i); case: (Z.testbit t i).
  Qed.

  (** Same fact one level down: clearing bit [k] of such a [y] is exactly
      subtracting [2^k], and OR-ing the two puts it back. *)
  Lemma sub_pow2_as_ldiff (k y : Z) : 0 <= k -> y < 0 -> Z.lnot y < 2^k ->
    y - 2^k = Z.ldiff y (2^k).
  Proof.
    move=> Hk Hy Hlt.
    have Hu : 0 <= Z.lnot y < 2^k by move: Hlt; rewrite Zlnot_alt; lia.
    have Hz : Z.land (Z.lnot y) (2^k) = 0
      by rewrite Z.land_comm; apply: land_pow2_low.
    have Hadd : Z.lnot y + 2^k = Z.lor (Z.lnot y) (2^k) by apply: add_as_lor.
    have Hl : Z.lnot (Z.lor (Z.lnot y) (2^k)) = Z.ldiff y (2^k)
      by rewrite lnot_lor Zlnot_involutive ldiff_as_land.
    rewrite -Hl -Hadd !Zlnot_alt. lia.
  Qed.

  Lemma lor_absorb_sub_pow2 (k y : Z) : 0 <= k -> y < 0 -> Z.lnot y < 2^k ->
    Z.lor (y - 2^k) y = y.
  Proof.
    move=> Hk Hy Hlt.
    rewrite (sub_pow2_as_ldiff k y) //. exact: lor_ldiff_absorb.
  Qed.

End Lor_absorb.

(** Transporting an [IsAlpha] along a cofinal subset is what makes the
    truncation legitimate, and it is what the two components of
    [interval_lor] / [interval_lxor] are assembled with. The truncated image
    [S'] is a set of representative elements of the original [S] ([S'] ⊆ [S],
    via [trunc_subset]) that *preserve the bound*: cofinality says every
    element of [S] is matched-or-beaten by one of [S'], so [S'] has the same
    lower / upper envelope, and the extreme is read off [S'] alone. Thus a
    bound that is best for the truncated image is best for the whole. It is
    not about [Z.lor] either: [lubtop_cofinal] / [glbtop_cofinal] are in
    [ZIntervalTheory.v], instantiating [BoundAbstraction]'s
    [LUBUnbounded.cofinal_above_same_is_alpha] / [GLBUnbounded.cofinal_below_same_is_alpha]. *)

(** * Reading the boundedness flags back off the intervals.

    [lor_low_top] and [lor_high_top] are the eight-row boundedness rule
    written as booleans; here they are turned into the
    unboundedness witnesses that [glbtop_top_of_unbounded] and
    [lubtop_top_of_unbounded] consume. *)

Section Boundedness_flags.

  Lemma collecting_lor_mem (S2 S1 : ℘ Z) (x y : Z) :
    x ∈ S2 -> y ∈ S1 -> Z.lor x y ∈ collecting_binary_forward Z.lor S2 S1.
  Proof. move=> H2 H1. unfold_set. by exists x, y. Qed.

  Lemma itv_nn_witness (i : interval) :
    non_bottom i -> itv_nnb i -> exists y, y ∈ γ[itv] i /\ 0 <= y.
  Proof.
    rewrite /itv_nnb. case: i => [[|u] [|v]] /= Hnb Hnn.
    - exists 0. split; last lia. by unfold_set.
    - exists 0. split; last lia.
      move: Hnn => /Z.leb_le Hv. unfold_set; simpl; lia.
    - exists (Z.max u 0). split; last lia. unfold_set; simpl; lia.
    - move: Hnn => /Z.leb_le Hv.
      exists (Z.max u 0). split; last lia. unfold_set; simpl; lia.
  Qed.

  Lemma itv_hi_top_unbounded (i : interval) (M : Z) :
    bound_topb (snd i) -> exists x, x ∈ γ[itv] i /\ M < x.
  Proof.
    case: i => [[|u] [|v]] //= _.
    - exists (M+1). split; last lia. by unfold_set.
    - exists (Z.max u (M+1)). split; last lia. unfold_set; simpl; lia.
  Qed.

  Lemma itv_lo_top_unbounded (i : interval) (M : Z) :
    bound_topb (fst i) -> exists x, x ∈ γ[itv] i /\ x < M.
  Proof.
    case: i => [[|u] [|v]] //= _.
    - exists (M-1). split; last lia. by unfold_set.
    - exists (Z.min v (M-1)). split; last lia. unfold_set; simpl; lia.
  Qed.

  (** An interval whose lower bound is [Top] *is* one of that shape — the form
      [lor_unbounded_below_both] and [lor_diag_mem] are stated in. *)
  Lemma itv_lo_top_eta (i : interval) :
    bound_topb (fst i) -> i = (WithTop.Top, snd i).
  Proof. by case: i => [[|u] h]. Qed.

  (** The three unboundedness witnesses of [Section Lor_unbounded], selected by
      the flag. Nothing new happens here: the flag's three disjuncts are one
      witness each, and the commuted forms go through [collecting_lor_comm]. *)
  Lemma lor_high_unbounded (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 -> lor_high_top i2 i1 ->
    forall M, exists z,
      z ∈ collecting_binary_forward Z.lor (γ[itv] i2) (γ[itv] i1) /\ M < z.
  Proof.
    rewrite /lor_high_top => Hnb2 Hnb1 /andP [/andP [Hn2 Hn1] Ht] M.
    case/orP: Ht => Ht.
    - apply: lor_unbounded_above; first by move=> M'; exact: itv_hi_top_unbounded.
      exact: itv_nn_witness.
    - have [z [Hz HM]] :
        exists z, z ∈ collecting_binary_forward Z.lor (γ[itv] i1) (γ[itv] i2)
                  /\ M < z.
      { apply: lor_unbounded_above; first by move=> M'; exact: itv_hi_top_unbounded.
        exact: itv_nn_witness. }
      exists z. split=> //. exact: (proj1 (collecting_lor_comm _ _) z Hz).
  Qed.

  Lemma lor_low_unbounded (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 -> lor_low_top i2 i1 ->
    forall M, exists z,
      z ∈ collecting_binary_forward Z.lor (γ[itv] i2) (γ[itv] i1) /\ z < M.
  Proof.
    rewrite /lor_low_top => Hnb2 Hnb1 Ht M.
    case/orP: Ht => [/orP [/andP [Ht2 Hn1] | /andP [Ht1 Hn2]] | /andP [Ht2 Ht1]].
    - apply: lor_unbounded_below_mixed; first by move=> M'; exact: itv_lo_top_unbounded.
      exact: itv_nn_witness.
    - have [z [Hz HM]] :
        exists z, z ∈ collecting_binary_forward Z.lor (γ[itv] i1) (γ[itv] i2)
                  /\ z < M.
      { apply: lor_unbounded_below_mixed;
          first by move=> M'; exact: itv_lo_top_unbounded.
        exact: itv_nn_witness. }
      exists z. split=> //. exact: (proj1 (collecting_lor_comm _ _) z Hz).
    - rewrite {1}(itv_lo_top_eta i2 Ht2) {1}(itv_lo_top_eta i1 Ht1).
      exact: lor_unbounded_below_both.
  Qed.

End Boundedness_flags.

(** * The truncated interval and the window it lives in.

    [trunc_itv p i] replaces each [Top] bound of [i] by the edge of the
    [2^(p+1)] window, leaving finite bounds alone. When [p] is [bitw_exp], every
    finite bound is already strictly inside the *half* window [2^p]; that extra
    bit of slack is what the attainment witnesses below spend. *)

Definition bounds_fit (p : InBits.t) (i : interval) : Prop :=
  (forall v, fst i = WithTop.NotTop v -> Z.abs v < ZInBits.pow2 p)
  /\ (forall v, snd i = WithTop.NotTop v -> Z.abs v < ZInBits.pow2 p).

Definition trunc_itv (p : InBits.t) (i : interval) : interval :=
  (WithTop.NotTop (trunc_lo p (fst i)), WithTop.NotTop (trunc_hi p (snd i))).

Section Trunc.

  Lemma pow2_pos (p : Z) : 0 <= p -> 0 < 2^p.
  Proof. move=> Hp. apply: Z.pow_pos_nonneg; lia. Qed.

  (** The truncation edge, as the theory spells it. *)
  Lemma trunc_pow2E (p : InBits.t) :
    ZInBits.pow2_succ p = ZInBits.pow2 (InBits.succ p).
  Proof.
    by rewrite ZInBits.pow2_succE pow2S.
  Qed.

  Lemma trunc_lo_top (p : InBits.t) (i : interval) :
    bound_topb (fst i) -> trunc_lo p (fst i) = - ZInBits.pow2 (InBits.succ p).
  Proof. by case: (fst i) => [|u] //= _; rewrite trunc_pow2E. Qed.

  Lemma trunc_hi_top (p : InBits.t) (i : interval) :
    bound_topb (snd i) -> trunc_hi p (snd i) = ZInBits.pow2 (InBits.succ p) - 1.
  Proof. by case: (snd i) => [|v] //= _; rewrite trunc_pow2E. Qed.

  Lemma trunc_lo_fit (p : InBits.t) (i : interval) :
    bounds_fit p i -> bound_topb (fst i) = false ->
    Z.abs (trunc_lo p (fst i)) < ZInBits.pow2 p.
  Proof. move=> [Hl _]. case E: (fst i) => [|u] //= _. exact: Hl. Qed.

  Lemma trunc_hi_fit (p : InBits.t) (i : interval) :
    bounds_fit p i -> bound_topb (snd i) = false ->
    Z.abs (trunc_hi p (snd i)) < ZInBits.pow2 p.
  Proof. move=> [_ Hh]. case E: (snd i) => [|v] //= _. exact: Hh. Qed.

  Lemma mem_ge_trunc_lo (p : InBits.t) (i : interval) (x : Z) :
    bound_topb (fst i) = false -> x ∈ γ[itv] i -> trunc_lo p (fst i) <= x.
  Proof.
    case: i => [[|u] h] //= _ Hx. exact: (gamma_itv_low u h).
  Qed.

  Lemma mem_le_trunc_hi (p : InBits.t) (i : interval) (x : Z) :
    bound_topb (snd i) = false -> x ∈ γ[itv] i -> x <= trunc_hi p (snd i).
  Proof.
    case: i => [l [|v]] //= _ Hx. exact: (gamma_itv_high l v).
  Qed.

  (** The truncation is inside the doubled window, and non-bottom. *)
  Lemma trunc_facts (p : InBits.t) (i : interval) :
    non_bottom i -> bounds_fit p i ->
    - ZInBits.pow2 (InBits.succ p) <= trunc_lo p (fst i) <= trunc_hi p (snd i)
    /\ trunc_hi p (snd i) < ZInBits.pow2 (InBits.succ p).
  Proof.
    move=> Hnb [Hl Hh].
    have Hpp := ZInBits.pow2_pos p. have Hps := pow2S p.
    move: Hnb Hl Hh. case: i => [[|u] [|v]] /= Hnb Hl Hh; rewrite ?trunc_pow2E.
    - lia.
    - have := Hh v erefl. lia.
    - have := Hl u erefl. lia.
    - have := Hl u erefl. have := Hh v erefl. lia.
  Qed.

  Lemma mem_trunc (p : InBits.t) (i : interval) (x : Z) :
    trunc_lo p (fst i) <= x -> x <= trunc_hi p (snd i) ->
    x ∈ γ[itv] (trunc_itv p i).
  Proof. move=> H1 H2. rewrite /trunc_itv. unfold_set; simpl; lia. Qed.

  Lemma trunc_subset (p : InBits.t) (i : interval) : γ[itv] (trunc_itv p i) ⊆ γ[itv] i.
  Proof.
    rewrite /trunc_itv. case: i => [[|u] [|v]] x Hx;
      move: Hx; unfold_set; simpl; lia.
  Qed.

  Lemma itv_nnb_of_nonneg_mem (i : interval) (x : Z) :
    x ∈ γ[itv] i -> 0 <= x -> itv_nnb i.
  Proof.
    rewrite /itv_nnb. case: i => [l [|v]] //= Hx Hx0.
    apply/Z.leb_le. have := gamma_itv_high l v x Hx. lia.
  Qed.

  Lemma itv_nnb_false_neg (i : interval) (x : Z) :
    x ∈ γ[itv] i -> itv_nnb i = false -> x < 0.
  Proof.
    rewrite /itv_nnb. case: i => [l [|v]] //= Hx /Z.leb_gt Hv.
    have := gamma_itv_high l v x Hx. lia.
  Qed.

End Trunc.

(** * Cofinality of the truncation, above.

    This section is the *attained-extrema* half of best abstraction for the
    upper bound. When the image is bounded above ([lor_high_top] is false),
    every value it reaches is matched or beaten by one reached inside the
    truncation — the truncated set is cofinal above, so its lub is still the
    lub of the unbounded image. Four shapes of witness, one per sign pattern of
    the operands; the two mixed ones are the same lemma applied with the
    operands swapped. *)

Section Lor_max_cofinal.

  Lemma bound_topb_hi_nnb (i : interval) : bound_topb (snd i) -> itv_nnb i.
  Proof. rewrite /itv_nnb /bound_topb. by case: (snd i). Qed.

  Lemma itv_nnb_false_hi (p : InBits.t) (i : interval) :
    itv_nnb i = false -> bound_topb (snd i) = false /\ trunc_hi p (snd i) < 0.
  Proof.
    rewrite /itv_nnb /bound_topb /trunc_hi.
    case: (snd i) => [|v] //= /Z.leb_gt Hv. by split.
  Qed.

  Lemma neg_le_trunc_hi (p : InBits.t) (i : interval) (x : Z) :
    x ∈ γ[itv] i -> x < 0 -> x <= trunc_hi p (snd i).
  Proof.
    move=> Hx Hx0. case E: (bound_topb (snd i)); last exact: mem_le_trunc_hi.
    rewrite (trunc_hi_top p i E). have := ZInBits.pow2_pos (InBits.succ p). lia.
  Qed.

  Lemma nonneg_ge_trunc_lo (p : InBits.t) (i : interval) (x : Z) :
    x ∈ γ[itv] i -> 0 <= x -> trunc_lo p (fst i) <= x.
  Proof.
    move=> Hx Hx0. case E: (bound_topb (fst i)); last exact: mem_ge_trunc_lo.
    rewrite (trunc_lo_top p i E). have := ZInBits.pow2_pos (InBits.succ p). lia.
  Qed.

  (** Both operands negative, one interval unbounded below: the trivial upper
      bound [-1] is attained inside the truncation. [-2^p - 1] is the witness of
      [lor_neg_attains_m1], and it fits because the truncation reaches to
      [-2^(p+1)] while every finite bound stops short of [2^p]. *)
  Lemma lor_max_m1_witness (p : InBits.t) (i2 i1 : interval) (y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    bound_topb (fst i2) -> y ∈ γ[itv] i1 -> y < 0 ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lor xw yw = -1.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Ht2 Hy Hy0.
    have Hpp := ZInBits.pow2_pos p.
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    have Hlo2 := trunc_lo_top p i2 Ht2.
    have Hcm1 : trunc_lo p (fst i1) <= -1.
    { case E: (bound_topb (fst i1)); last by have := mem_ge_trunc_lo p i1 y E Hy; lia.
      rewrite (trunc_lo_top p i1 E). lia. }
    have Hlnot : Z.lnot (Z.min (trunc_hi p (snd i1)) (-1)) < ZInBits.pow2 p.
    { rewrite Zlnot_alt.
      case E: (bound_topb (snd i1)); last by have := trunc_hi_fit p i1 Hf1 E; lia.
      rewrite (trunc_hi_top p i1 E). lia. }
    have Hb2' : - ZInBits.pow2 p - 1 <= trunc_hi p (snd i2).
    { case E: (bound_topb (snd i2)); last by have := trunc_hi_fit p i2 Hf2 E; lia.
      rewrite (trunc_hi_top p i2 E). lia. }
    exists (- ZInBits.pow2 p - 1), (Z.min (trunc_hi p (snd i1)) (-1)).
    split; first by apply: mem_trunc; rewrite ?Hlo2; lia.
    split; first by apply: mem_trunc; lia.
    apply: lor_neg_attains_m1 => //. lia.
  Qed.

  (** One operand negative, the other not. Either the non-negative one runs
      past the truncation — and then the other interval is entirely negative,
      so [-1] is reached at the corner — or the negative one does, and the
      truncated lower bound already dominates it. *)
  Lemma lor_max_cofinal_mixed (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    (bound_topb (snd i1) -> itv_nnb i2 = false) ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 -> x < 0 -> 0 <= y ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lor x y <= Z.lor xw yw.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hcond Hx Hy Hx0 Hy0.
    have Hpp := ZInBits.pow2_pos p.
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    have Hxb := neg_le_trunc_hi p i2 x Hx Hx0.
    have Hyc := nonneg_ge_trunc_lo p i1 y Hy Hy0.
    case: (Z_lt_le_dec (trunc_hi p (snd i1)) y) => Hyd.
    - have Ht1 : bound_topb (snd i1)
        by case E: (bound_topb (snd i1)) => //;
           have := mem_le_trunc_hi p i1 y E Hy; lia.
      have [Hbfin Hbneg] := itv_nnb_false_hi p i2 (Hcond Ht1).
      have Hm1 : Z.lor (trunc_hi p (snd i2)) (ZInBits.pow2 (InBits.succ p) - 1) = -1
        by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lor_ones_neg; lia.
      exists (trunc_hi p (snd i2)), (trunc_hi p (snd i1)).
      split; first by apply: mem_trunc; lia.
      split; first by apply: mem_trunc; lia.
      rewrite (trunc_hi_top p i1 Ht1) Hm1.
      have := lor_neg_l x y Hx0. lia.
    - case: (Z_lt_le_dec x (trunc_lo p (fst i2))) => Hxa.
      + have Ht2 : bound_topb (fst i2)
          by case E: (bound_topb (fst i2)) => //;
             have := mem_ge_trunc_lo p i2 x E Hx; lia.
        have Hlo2 := trunc_lo_top p i2 Ht2.
        have Hadd : Z.lor (- ZInBits.pow2 (InBits.succ p)) y = - ZInBits.pow2 (InBits.succ p) + y
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lor_pow2_low_add; lia.
        exists (trunc_lo p (fst i2)), y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        rewrite Hlo2 Hadd.
        have := lor_le_add_mixed x y Hx0 Hy0. lia.
      + exists x, y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        lia.
  Qed.

  Lemma lor_max_cofinal (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    lor_high_top i2 i1 = false ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 ->
    exists z, z ∈ collecting_binary_forward Z.lor
                   (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
              /\ Z.lor x y <= z.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hhigh Hx Hy.
    have Hpp := ZInBits.pow2_pos p.
    have Hpair : forall xw yw, xw ∈ γ[itv] (trunc_itv p i2) ->
                 yw ∈ γ[itv] (trunc_itv p i1) -> Z.lor x y <= Z.lor xw yw ->
                 exists z, z ∈ collecting_binary_forward Z.lor
                                (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
                           /\ Z.lor x y <= z.
    { move=> xw yw Hxw Hyw Hle.
      exists (Z.lor xw yw). split=> //. exact: collecting_lor_mem. }
    case: (Z_lt_le_dec x 0) => Hx0; case: (Z_lt_le_dec y 0) => Hy0.
    - (* both negative: [-1] if either side runs past the truncation *)
      case: (Z_lt_le_dec x (trunc_lo p (fst i2))) => Hxa.
      + have Ht2 : bound_topb (fst i2)
          by case E: (bound_topb (fst i2)) => //;
             have := mem_ge_trunc_lo p i2 x E Hx; lia.
        have [xw [yw [Hxw [Hyw Hv]]]] :=
          lor_max_m1_witness p i2 i1 y Hnb2 Hnb1 Hf2 Hf1 Ht2 Hy Hy0.
        apply: (Hpair xw yw) => //. rewrite Hv.
        have := lor_neg_l x y Hx0. lia.
      + case: (Z_lt_le_dec y (trunc_lo p (fst i1))) => Hyc.
        * have Ht1 : bound_topb (fst i1)
            by case E: (bound_topb (fst i1)) => //;
               have := mem_ge_trunc_lo p i1 y E Hy; lia.
          have [yw [xw [Hyw [Hxw Hv]]]] :=
            lor_max_m1_witness p i1 i2 x Hnb1 Hnb2 Hf1 Hf2 Ht1 Hx Hx0.
          apply: (Hpair xw yw) => //. rewrite (Z.lor_comm xw yw) Hv.
          have := lor_neg_l x y Hx0. lia.
        * apply: (Hpair x y);
            [ apply: mem_trunc => //; exact: neg_le_trunc_hi
            | apply: mem_trunc => //; exact: neg_le_trunc_hi
            | lia ].
    - (* x negative, y not *)
      have Hcond : bound_topb (snd i1) -> itv_nnb i2 = false.
      { move=> Ht1. move: Hhigh. rewrite /lor_high_top.
        rewrite (bound_topb_hi_nnb i1 Ht1) Ht1 orbT andbT andbT. by []. }
      have [xw [yw [Hxw [Hyw Hle]]]] :=
        lor_max_cofinal_mixed p i2 i1 x y Hnb2 Hnb1 Hf2 Hf1 Hcond Hx Hy Hx0 Hy0.
      exact: (Hpair xw yw).
    - (* y negative, x not: the same lemma with the operands swapped *)
      have Hcond : bound_topb (snd i2) -> itv_nnb i1 = false.
      { move=> Ht2. move: Hhigh. rewrite /lor_high_top.
        rewrite (bound_topb_hi_nnb i2 Ht2) Ht2 /=.
        by case: (itv_nnb i1). }
      have [yw [xw [Hyw [Hxw Hle]]]] :=
        lor_max_cofinal_mixed p i1 i2 y x Hnb1 Hnb2 Hf1 Hf2 Hcond Hy Hx Hy0 Hx0.
      apply: (Hpair xw yw) => //.
      by rewrite (Z.lor_comm x y) (Z.lor_comm xw yw).
    - (* both non-negative: bounded above forces both upper bounds finite *)
      have Hn2 := itv_nnb_of_nonneg_mem i2 x Hx Hx0.
      have Hn1 := itv_nnb_of_nonneg_mem i1 y Hy Hy0.
      have Hors : (bound_topb (snd i2) || bound_topb (snd i1))%bool = false
        by move: Hhigh; rewrite /lor_high_top Hn2 Hn1.
      have Ht2 : bound_topb (snd i2) = false by move: Hors; case: (bound_topb (snd i2)).
      have Ht1 : bound_topb (snd i1) = false by move: Hors; case: (bound_topb (snd i1)); case: (bound_topb (snd i2)).
      apply: (Hpair x y); last lia.
      + apply: mem_trunc; [exact: nonneg_ge_trunc_lo | exact: mem_le_trunc_hi].
      + apply: mem_trunc; [exact: nonneg_ge_trunc_lo | exact: mem_le_trunc_hi].
  Qed.

End Lor_max_cofinal.

(** * Cofinality of the truncation, below.

    Dual of the section above — the attained-extrema half for the lower bound.
    Same shape as above, but the witnesses are different: OR with a negative
    operand only *adds* bits, so the minimum is reached by an [x] whose
    complement swallows [y]'s — [y - 2^p] deep inside the truncation, or [2^p]
    at the top of it. *)

Section Lor_min_cofinal.

  Lemma trunc_lo_nonneg_lt (p : InBits.t) (i : interval) :
    bounds_fit p i -> 0 <= trunc_lo p (fst i) -> trunc_lo p (fst i) < ZInBits.pow2 p.
  Proof.
    move=> Hf Hnn.
    have Hpp := ZInBits.pow2_pos p.
    have Hps := pow2S p.
    case E: (bound_topb (fst i)); last by have := trunc_lo_fit p i Hf E; lia.
    move: Hnn. rewrite (trunc_lo_top p i E). lia.
  Qed.

  (** [y - 2^p] has [y]'s complement plus one bit above it, so OR-ing the two
      gives [y] back — the smallest value the pair can reach at all. *)
  Lemma lor_min_deep (p : InBits.t) (i2 i1 : interval) (y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    bound_topb (fst i2) -> bound_topb (fst i1) = false ->
    y ∈ γ[itv] i1 -> y < 0 ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lor xw yw = y.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Ht2 Ht1 Hy Hy0.
    have Hpp := ZInBits.pow2_pos p.
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have Hlo2 := trunc_lo_top p i2 Ht2.
    have Hyc := mem_ge_trunc_lo p i1 y Ht1 Hy.
    have Hcfit := trunc_lo_fit p i1 Hf1 Ht1.
    have Hyd := neg_le_trunc_hi p i1 y Hy Hy0.
    have Hlnot : Z.lnot y < ZInBits.pow2 p by rewrite Zlnot_alt; lia.
    have Hb2' : - ZInBits.pow2 p < trunc_hi p (snd i2).
    { case E: (bound_topb (snd i2)); last by have := trunc_hi_fit p i2 Hf2 E; lia.
      rewrite (trunc_hi_top p i2 E). lia. }
    exists (y - ZInBits.pow2 p), y.
    split; first by apply: mem_trunc; rewrite ?Hlo2; lia.
    split; first by apply: mem_trunc; lia.
    have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p). apply: lor_absorb_sub_pow2; lia.
  Qed.

  (** Dually, [2^p] is a bit a negative [y] already has, so it is absorbed —
      and it lives at the top of the truncation, where an unbounded upper
      bound gets cut. *)
  Lemma lor_min_absorb_hi (p : InBits.t) (i2 i1 : interval) (y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    bound_topb (snd i2) -> bound_topb (fst i1) = false ->
    y ∈ γ[itv] i1 -> y < 0 ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lor xw yw = y.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Ht2 Ht1 Hy Hy0.
    have Hpp := ZInBits.pow2_pos p.
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have Hhi2 := trunc_hi_top p i2 Ht2.
    have Hyc := mem_ge_trunc_lo p i1 y Ht1 Hy.
    have Hcfit := trunc_lo_fit p i1 Hf1 Ht1.
    have Hyd := neg_le_trunc_hi p i1 y Hy Hy0.
    have Hlnot : Z.lnot y < ZInBits.pow2 p by rewrite Zlnot_alt; lia.
    have Ha2' : trunc_lo p (fst i2) <= ZInBits.pow2 p.
    { case E: (bound_topb (fst i2)); last by have := trunc_lo_fit p i2 Hf2 E; lia.
      rewrite (trunc_lo_top p i2 E). lia. }
    exists (ZInBits.pow2 p), y.
    split; first by apply: mem_trunc; rewrite ?Hhi2; lia.
    split; first by apply: mem_trunc; lia.
    have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p). apply: lor_absorb_pow2; lia.
  Qed.

  (** The pair of truncated lower bounds: never large, so it beats anything an
      operand running past the top of the window can produce. *)
  Lemma lor_min_corner (p : InBits.t) (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lor xw yw < ZInBits.pow2 (InBits.succ p).
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1.
    have Hpp := ZInBits.pow2_pos p.
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    exists (trunc_lo p (fst i2)), (trunc_lo p (fst i1)).
    split; first by apply: mem_trunc; lia.
    split; first by apply: mem_trunc; lia.
    case: (Z_lt_le_dec (trunc_lo p (fst i2)) 0) => Ha0.
    - have := lor_neg_l (trunc_lo p (fst i2)) (trunc_lo p (fst i1)) Ha0. lia.
    - case: (Z_lt_le_dec (trunc_lo p (fst i1)) 0) => Hc0.
      + have := lor_neg_r (trunc_lo p (fst i2)) (trunc_lo p (fst i1)) Hc0. lia.
      + have Halt := trunc_lo_nonneg_lt p i2 Hf2 Ha0.
        have Hclt := trunc_lo_nonneg_lt p i1 Hf1 Hc0.
        have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p).
        have Hlt := lor_lt_pow2 (InBits.to_Z p) (trunc_lo p (fst i2)) (trunc_lo p (fst i1))
                  ltac:(lia) ltac:(lia) ltac:(lia).
        lia.
  Qed.

  Lemma lor_min_cofinal (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    lor_low_top i2 i1 = false ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 ->
    exists z, z ∈ collecting_binary_forward Z.lor
                   (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
              /\ z <= Z.lor x y.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hlow Hx Hy.
    have Hpp := ZInBits.pow2_pos p.
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    move: Hlow. rewrite /lor_low_top => Hlow.
    have [Hor12 H3] := orb_false_elim _ _ Hlow.
    have [H1 H2] := orb_false_elim _ _ Hor12.
    have Hpair : forall xw yw, xw ∈ γ[itv] (trunc_itv p i2) ->
                 yw ∈ γ[itv] (trunc_itv p i1) -> Z.lor xw yw <= Z.lor x y ->
                 exists z, z ∈ collecting_binary_forward Z.lor
                                (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
                           /\ z <= Z.lor x y.
    { move=> xw yw Hxw Hyw Hle.
      exists (Z.lor xw yw). split=> //. exact: collecting_lor_mem. }
    case: (Z_lt_le_dec x (trunc_lo p (fst i2))) => Hxa.
    - have Ht2 : bound_topb (fst i2)
        by case E: (bound_topb (fst i2)) => //;
           have := mem_ge_trunc_lo p i2 x E Hx; lia.
      move: H1 H3. rewrite Ht2 !andTb => Hn1 Ht1.
      have Hy0 := itv_nnb_false_neg i1 y Hy Hn1.
      have [xw [yw [Hxw [Hyw Hv]]]] :=
        lor_min_deep p i2 i1 y Hnb2 Hnb1 Hf2 Hf1 Ht2 Ht1 Hy Hy0.
      apply: (Hpair xw yw) => //. rewrite Hv.
      exact: lor_ge_neg_r.
    - case: (Z_lt_le_dec y (trunc_lo p (fst i1))) => Hyc.
      + have Ht1 : bound_topb (fst i1)
          by case E: (bound_topb (fst i1)) => //;
             have := mem_ge_trunc_lo p i1 y E Hy; lia.
        move: H2 H3. rewrite Ht1 andTb andbT => Hn2 Ht2.
        have Hx0 := itv_nnb_false_neg i2 x Hx Hn2.
        have [yw [xw [Hyw [Hxw Hv]]]] :=
          lor_min_deep p i1 i2 x Hnb1 Hnb2 Hf1 Hf2 Ht1 Ht2 Hx Hx0.
        apply: (Hpair xw yw) => //. rewrite (Z.lor_comm xw yw) Hv.
        exact: lor_ge_neg_l.
      + case: (Z_lt_le_dec (trunc_hi p (snd i2)) x) => Hxb.
        * have Ht2h : bound_topb (snd i2)
            by case E: (bound_topb (snd i2)) => //;
               have := mem_le_trunc_hi p i2 x E Hx; lia.
          move: H2. rewrite (bound_topb_hi_nnb i2 Ht2h) andbT => Ht1.
          have Hhi2 := trunc_hi_top p i2 Ht2h.
          case: (Z_lt_le_dec y 0) => Hy0.
          -- have [xw [yw [Hxw [Hyw Hv]]]] :=
               lor_min_absorb_hi p i2 i1 y Hnb2 Hnb1 Hf2 Hf1 Ht2h Ht1 Hy Hy0.
             apply: (Hpair xw yw) => //. rewrite Hv. exact: lor_ge_neg_r.
          -- have [xw [yw [Hxw [Hyw Hv]]]] :=
               lor_min_corner p i2 i1 Hnb2 Hnb1 Hf2 Hf1.
             apply: (Hpair xw yw) => //.
             have := lor_ge_l x y ltac:(lia) Hy0. lia.
        * case: (Z_lt_le_dec (trunc_hi p (snd i1)) y) => Hyd.
          -- have Ht1h : bound_topb (snd i1)
               by case E: (bound_topb (snd i1)) => //;
                  have := mem_le_trunc_hi p i1 y E Hy; lia.
             move: H1. rewrite (bound_topb_hi_nnb i1 Ht1h) andbT => Ht2.
             have Hhi1 := trunc_hi_top p i1 Ht1h.
             case: (Z_lt_le_dec x 0) => Hx0.
             ++ have [yw [xw [Hyw [Hxw Hv]]]] :=
                  lor_min_absorb_hi p i1 i2 x Hnb1 Hnb2 Hf1 Hf2 Ht1h Ht2 Hx Hx0.
                apply: (Hpair xw yw) => //. rewrite (Z.lor_comm xw yw) Hv.
                exact: lor_ge_neg_l.
             ++ have [xw [yw [Hxw [Hyw Hv]]]] :=
                  lor_min_corner p i2 i1 Hnb2 Hnb1 Hf2 Hf1.
                apply: (Hpair xw yw) => //.
                have := lor_ge_r x y Hx0 ltac:(lia). lia.
          -- apply: (Hpair x y); [apply: mem_trunc; lia | apply: mem_trunc; lia | lia].
  Qed.

End Lor_min_cofinal.

(** * [interval_lor]: total, and the best abstraction.

    The two components are assembled independently — [Top] where the flags say
    the image is unbounded, the truncated finite answer elsewhere — which is
    exactly what [Conjunction.is_alpha_pair_iff] licenses. *)

Section Interval_lor.

  Lemma is_alpha_itv_split (i : interval) (S : ℘ Z) :
    IsAlpha (A:=itv) i S <->
    IsAlpha (A:=glbtop) (fst i) S /\ IsAlpha (A:=lubtop) (snd i) S.
  Proof. case: i => [l h]. exact: Conjunction.is_alpha_pair_iff. Qed.

  (** [bitw_interval]'s shape, proved once for both operations: the components
      are independent, and both flags set collapses the pair to [itv_top]. *)
  Lemma is_alpha_pair_flags (lo hi : bool) (l h : Z) (S : ℘ Z) :
    IsAlpha (A:=glbtop) (if lo then WithTop.Top else WithTop.NotTop l) S ->
    IsAlpha (A:=lubtop) (if hi then WithTop.Top else WithTop.NotTop h) S ->
    IsAlpha (A:=itv)
      (if (lo && hi)%bool then ZInterval.itv_top
       else (if lo then WithTop.Top else WithTop.NotTop l,
             if hi then WithTop.Top else WithTop.NotTop h)) S.
  Proof.
    move=> Hlo Hhi.
    by case: lo Hlo => Hlo; case: hi Hhi => Hhi; apply/is_alpha_itv_split.
  Qed.

  Lemma bound_absmax_nonneg (x : WithTop.with_top Z) : 0 <= bound_absmax x.
  Proof. by case: x => [|v] /=; [lia | apply Z.abs_nonneg]. Qed.

  Lemma bound_absmax_sum_pos (i2 i1 : interval) :
    0 < bound_absmax (fst i2) + bound_absmax (snd i2)
        + bound_absmax (fst i1) + bound_absmax (snd i1) + 1.
  Proof.
    have := bound_absmax_nonneg (fst i2). have := bound_absmax_nonneg (snd i2).
    have := bound_absmax_nonneg (fst i1). have := bound_absmax_nonneg (snd i1).
    lia.
  Qed.

  Lemma bitw_exp_E (i2 i1 : interval) :
    InBits.to_Z (bitw_exp i2 i1)
    = Z.log2 (bound_absmax (fst i2) + bound_absmax (snd i2)
              + bound_absmax (fst i1) + bound_absmax (snd i1) + 1) + 1.
  Proof. exact: ZInBits.numbits_pos _ (bound_absmax_sum_pos i2 i1). Qed.

  Lemma bitw_exp_bound (i2 i1 : interval) (m : Z) :
    0 <= m -> m <= bound_absmax (fst i2) + bound_absmax (snd i2)
                   + bound_absmax (fst i1) + bound_absmax (snd i1) ->
    m < ZInBits.pow2 (bitw_exp i2 i1).
  Proof.
    move=> Hm Hle. rewrite ZInBits.pow2E bitw_exp_E.
    have H1 := bound_absmax_nonneg (fst i2). have H2 := bound_absmax_nonneg (snd i2).
    have H3 := bound_absmax_nonneg (fst i1). have H4 := bound_absmax_nonneg (snd i1).
    have := lt_pow2_log2_succ
              (bound_absmax (fst i2) + bound_absmax (snd i2)
               + bound_absmax (fst i1) + bound_absmax (snd i1) + 1) ltac:(lia).
    lia.
  Qed.

  Lemma bitw_exp_fit_l (i2 i1 : interval) : bounds_fit (bitw_exp i2 i1) i2.
  Proof.
    have H2 := bound_absmax_nonneg (snd i2).
    have H3 := bound_absmax_nonneg (fst i1). have H4 := bound_absmax_nonneg (snd i1).
    have H1 := bound_absmax_nonneg (fst i2).
    split=> v Hv; apply: bitw_exp_bound; rewrite ?Hv /=;
      have := Z.abs_nonneg v; lia.
  Qed.

  Lemma bitw_exp_fit_r (i2 i1 : interval) : bounds_fit (bitw_exp i2 i1) i1.
  Proof.
    have H2 := bound_absmax_nonneg (snd i2).
    have H3 := bound_absmax_nonneg (fst i1). have H4 := bound_absmax_nonneg (snd i1).
    have H1 := bound_absmax_nonneg (fst i2).
    split=> v Hv; apply: bitw_exp_bound; rewrite ?Hv /=;
      have := Z.abs_nonneg v; lia.
  Qed.

  (** The assembled result. Each side is best by exactly one of the two
      routes, chosen by the boundedness flag: [Top] when the image is
      unbounded (via [glbtop_top_of_unbounded] / [lubtop_top_of_unbounded]),
      otherwise the finite answer computed on the truncation and carried back
      by [glbtop_cofinal] / [lubtop_cofinal]. *)
  Theorem interval_lor_is_alpha (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    IsAlpha (A:=itv) (interval_lor i2 i1)
      (collecting_binary_forward Z.lor (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    have Hf2 := bitw_exp_fit_l i2 i1.
    have Hf1 := bitw_exp_fit_r i2 i1.
    set p := bitw_exp i2 i1 in Hf2 Hf1 *.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    have Hw : InBits.add p InBits.two = InBits.succ (InBits.succ p) by lia.
    have Hfin : covers
        (min_lor_fin (InBits.add p InBits.two) (trunc_lo p (fst i2)) (trunc_hi p (snd i2))
                           (trunc_lo p (fst i1)) (trunc_hi p (snd i1)))
        (max_lor_fin (InBits.add p InBits.two) (trunc_lo p (fst i2)) (trunc_hi p (snd i2))
                           (trunc_lo p (fst i1)) (trunc_hi p (snd i1)))
        (collecting_binary_forward Z.lor
           (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1)))
      by rewrite Hw; apply: covers_lor_fin; lia.
    have Hsub : collecting_binary_forward Z.lor
                  (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
                ⊆ collecting_binary_forward Z.lor (γ[itv] i2) (γ[itv] i1).
    { apply: collecting_binary_forward_mono; exact: trunc_subset. }
    rewrite /interval_lor /bitw_interval /=.
    apply: is_alpha_pair_flags.
    - case E: (lor_low_top i2 i1).
      + apply: glbtop_top_of_unbounded. exact: lor_low_unbounded.
      + apply: (glbtop_cofinal _ _ _ Hsub _ (covers_alpha_lo _ _ _ Hfin)).
        move=> z; unfold_set => -[e2 [e1 [H2 [H1 Hz]]]].
        have [w [Hw' Hle]] :=
          lor_min_cofinal p i2 i1 e2 e1 Hnb2 Hnb1 Hf2 Hf1 E H2 H1.
        exists w. split=> //. lia.
    - case E: (lor_high_top i2 i1).
      + apply: lubtop_top_of_unbounded. exact: lor_high_unbounded.
      + apply: (lubtop_cofinal _ _ _ Hsub _ (covers_alpha_hi _ _ _ Hfin)).
        move=> z; unfold_set => -[e2 [e1 [H2 [H1 Hz]]]].
        have [w [Hw' Hle]] :=
          lor_max_cofinal p i2 i1 e2 e1 Hnb2 Hnb1 Hf2 Hf1 E H2 H1.
        exists w. split=> //. lia.
  Qed.


  (** The headline, in [BestAbstraction] form. [binary_best itv itv itv] is out
      of reach and not for want of precision: a bottom operand makes the image
      empty, and [itv] has no least element to be its best abstraction — the
      same reason [interval_mul_best] carries non-bottom hypotheses. *)
  Theorem interval_lor_best (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    BestAbstraction (A:=itv) (interval_lor i2 i1)
      (collecting_binary_forward Z.lor (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    apply: is_alpha_is_best_abstraction. exact: interval_lor_is_alpha.
  Qed.

  (** Soundness on the raw carrier, unconditionally: the two concrete
      witnesses [binary_overapproximation] hands over establish non-bottomness
      of both operands, which is all [interval_lor_best] was missing. *)
  Lemma interval_lor_sound :
    binary_overapproximation itv itv itv interval_lor
      (collecting_binary_forward Z.lor).
  Proof.
    overapproximation_proof.
    have Hnb2 : non_bottom a2 by apply/non_bottom_non_empty; exists c2.
    have Hnb1 : non_bottom a1 by apply/non_bottom_non_empty; exists c1.
    have HB := interval_lor_best a2 a1 Hnb2 Hnb1.
    apply: best_abstraction_overapproximates.
    unfold_set. by exists c2, c1.
  Qed.

  Definition nb_interval_lor :=
    non_bottom_lift_total_binary interval_lor Z.lor (Hsound:=interval_lor_sound).

  (** On [nbitv] the non-bottom side condition is carried by the subset type,
      so the [binary_best] is universal. [γ] and [⊑] are inherited unchanged
      from [itv], and the optimality quantifier ranges over fewer elements. *)
  Theorem nb_interval_lor_best :
    binary_best nbitv nbitv nbitv nb_interval_lor (collecting_binary_forward Z.lor).
  Proof.
    move=> [j2 P2] [j1 P1].
    have [Hover Hopt] :=
      proj1 (best_abstraction_iff _ _) (interval_lor_best j2 j1 P2 P1).
    apply/best_abstraction_iff. split; first exact: Hover.
    by move=> [a' Pa'] Ha'; apply: (Hopt a').
  Qed.

End Interval_lor.

(** * [Z.land], by De Morgan.

    And it really is a few lines: the conjugate of a best abstraction by an
    *exact* unary transfer function is again a best abstraction, and
    [interval_lnot] is exact unconditionally
    ([interval_lnot_exact]). Note this also covers infinite bounds — the
    complement of a [Top] bound is a [Top] bound — so no boundedness rule of
    its own is needed. *)

Section Interval_land.

  Lemma gamma_lnot_iff (i : interval) (u : Z) :
    u ∈ γ[itv] (interval_lnot i) <-> Z.lnot u ∈ γ[itv] i.
  Proof.
    case: i => [[|l] [|h]]; unfold_set; simpl; rewrite ?Zlnot_alt; lia.
  Qed.

  Lemma collecting_land_lnot (i2 i1 : interval) :
    collecting_binary_forward Z.lor
      (γ[itv] (interval_lnot i2)) (γ[itv] (interval_lnot i1))
    ⊆⊇ {[ z | Z.lnot z ∈
               collecting_binary_forward Z.land (γ[itv] i2) (γ[itv] i1) ]}.
  Proof.
    split=> z.
    - unfold_set => -[u [v [Hu [Hv Hz]]]].
      exists (Z.lnot u), (Z.lnot v).
      split; first exact: (proj1 (gamma_lnot_iff i2 u)).
      split; first exact: (proj1 (gamma_lnot_iff i1 v)).
      have Hd := lnot_land (Z.lnot u) (Z.lnot v).
      rewrite !Zlnot_involutive Hz in Hd.
      by rewrite -Hd Zlnot_involutive.
    - unfold_set => -[x [y [Hx [Hy Hz]]]].
      exists (Z.lnot x), (Z.lnot y).
      split; first by apply/gamma_lnot_iff; rewrite Zlnot_involutive.
      split; first by apply/gamma_lnot_iff; rewrite Zlnot_involutive.
      by rewrite -lnot_land Hz Zlnot_involutive.
  Qed.

  Theorem interval_land_is_alpha (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    IsAlpha (A:=itv) (interval_land i2 i1)
      (collecting_binary_forward Z.land (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    have Hn2 := interval_lnot_preserves_non_bottom i2 Hnb2.
    have Hn1 := interval_lnot_preserves_non_bottom i1 Hnb1.
    rewrite /interval_land.
    apply/is_alpha_lnot_iff. rewrite interval_lnot_involutive.
    rewrite -(collecting_land_lnot i2 i1).
    exact: interval_lor_is_alpha.
  Qed.

  Theorem interval_land_best (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    BestAbstraction (A:=itv) (interval_land i2 i1)
      (collecting_binary_forward Z.land (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    apply: is_alpha_is_best_abstraction. exact: interval_land_is_alpha.
  Qed.

  Lemma interval_land_sound :
    binary_overapproximation itv itv itv interval_land
      (collecting_binary_forward Z.land).
  Proof.
    overapproximation_proof.
    have Hnb2 : non_bottom a2 by apply/non_bottom_non_empty; exists c2.
    have Hnb1 : non_bottom a1 by apply/non_bottom_non_empty; exists c1.
    have HB := interval_land_best a2 a1 Hnb2 Hnb1.
    apply: best_abstraction_overapproximates.
    unfold_set. by exists c2, c1.
  Qed.

  Definition nb_interval_land :=
    non_bottom_lift_total_binary interval_land Z.land (Hsound:=interval_land_sound).

  Theorem nb_interval_land_best :
    binary_best nbitv nbitv nbitv nb_interval_land (collecting_binary_forward Z.land).
  Proof.
    move=> [j2 P2] [j1 P1].
    have [Hover Hopt] :=
      proj1 (best_abstraction_iff _ _) (interval_land_best j2 j1 P2 P1).
    apply/best_abstraction_iff. split; first exact: Hover.
    by move=> [a' Pa'] Ha'; apply: (Hopt a').
  Qed.

End Interval_land.

(** * [Z.lxor]: the window toolkit.

    Almost every comparison the [lxor] development makes is "which side of the
    [±2^k] window is this on", and all of them reduce to one identity:
    [Z.lxor] commutes with division by [2^k]. So instead of chasing bits, the
    proofs below compute the *quotient*, where the operands are [0], [-1], or
    plainly out of range, and read the answer off [Z.div_mod]. That is also
    where the sign rule lives: [x ^ y] is negative exactly when the quotients
    have opposite signs, which is the whole difference from [Z.lor]. *)

Section Lxor_bits.

  Lemma lnot_as_lxor (x : Z) : Z.lnot x = Z.lxor x (-1).
  Proof.
    apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lxor_spec (Z.lnot_spec x i Hi) (Z.bits_m1 i Hi).
    by case: (Z.testbit x i).
  Qed.

  Lemma lxor_lnot_l (x y : Z) : Z.lxor (Z.lnot x) y = Z.lnot (Z.lxor x y).
  Proof.
    apply Z.bits_inj'; move=> i Hi.
    rewrite Z.lnot_spec // !Z.lxor_spec Z.lnot_spec //.
    by case: (Z.testbit x i); case: (Z.testbit y i).
  Qed.

  Lemma lxor_lnot_r (x y : Z) : Z.lxor x (Z.lnot y) = Z.lnot (Z.lxor x y).
  Proof. by rewrite Z.lxor_comm lxor_lnot_l (Z.lxor_comm y x). Qed.

  (** Complementing *both* operands leaves the result alone — this is what
      turns a both-negative problem into a both-non-negative one. *)
  Lemma lxor_lnot_lnot (x y : Z) : Z.lxor (Z.lnot x) (Z.lnot y) = Z.lxor x y.
  Proof.
    apply Z.bits_inj'; move=> i Hi.
    rewrite !Z.lxor_spec !Z.lnot_spec //.
    by case: (Z.testbit x i); case: (Z.testbit y i).
  Qed.

  Lemma lxor_ones_m1 (k : Z) : Z.lxor (-2^k) (2^k - 1) = -1.
  Proof.
    have Hl : -2^k = Z.lnot (2^k - 1) by rewrite Zlnot_alt; lia.
    by rewrite Hl lxor_lnot_l Z.lxor_nilpotent.
  Qed.

  (** The two halves of a split at bit [n]. [Z.lxor] commutes with both; the
      [mod] half is what [lxor_encb] needs and it holds for all signs. *)
  Lemma lxor_div_pow2 (n x y : Z) : 0 <= n ->
    (Z.lxor x y) / 2^n = Z.lxor (x / 2^n) (y / 2^n).
  Proof. move=> Hn. by rewrite -!Z.shiftr_div_pow2 // Z.shiftr_lxor. Qed.

  Lemma lxor_mod_pow2 (n x y : Z) : 0 <= n ->
    (Z.lxor x y) mod 2^n = Z.lxor (x mod 2^n) (y mod 2^n).
  Proof.
    move=> Hn. rewrite -!Z.land_ones //.
    apply Z.bits_inj'; move=> i Hi.
    rewrite !Z.land_spec !Z.lxor_spec !Z.land_spec.
    by case: (Z.testbit x i); case: (Z.testbit y i);
       case: (Z.testbit (Z.ones n) i).
  Qed.

  (** ** Reading a value's position off its quotient. *)

  Lemma div_pow2_bounds (k z : Z) : 0 <= k ->
    (z / 2^k) * 2^k <= z < (z / 2^k) * 2^k + 2^k.
  Proof.
    move=> Hk. have Hp := pow2_pos k Hk.
    have := Z.div_mod z (2^k) ltac:(lia).
    have := Z.mod_pos_bound z (2^k) ltac:(lia). lia.
  Qed.

  Lemma div_pow2_mul_le (k u v : Z) : 0 <= k -> u <= v -> u * 2^k <= v * 2^k.
  Proof.
    move=> Hk Huv. have Hp := pow2_pos k Hk.
    apply Z.mul_le_mono_nonneg_r; lia.
  Qed.

  Lemma div_pow2_neg_small (k z : Z) : 0 <= k -> -2^k <= z < 0 -> z / 2^k = -1.
  Proof.
    move=> Hk Hz. have Hp := pow2_pos k Hk.
    have H2 : (z + 1 * 2^k) / 2^k = z / 2^k + 1 by apply Z.div_add; lia.
    have H1 : (z + 1 * 2^k) / 2^k = 0 by apply Z.div_small; lia.
    lia.
  Qed.

  Lemma div_pow2_ge (k z : Z) : 0 <= k -> 2^k <= z -> 1 <= z / 2^k.
  Proof.
    move=> Hk Hz. have Hp := pow2_pos k Hk.
    case: (Z.le_gt_cases 1 (z / 2^k)) => [//|Hq].
    have := div_pow2_mul_le k (z / 2^k) 0 Hk ltac:(lia).
    have := div_pow2_bounds k z Hk. lia.
  Qed.

  Lemma div_pow2_lt (k z : Z) : 0 <= k -> z < -2^k -> z / 2^k <= -2.
  Proof.
    move=> Hk Hz. have Hp := pow2_pos k Hk.
    case: (Z.le_gt_cases (z / 2^k) (-2)) => [//|Hq].
    have := div_pow2_mul_le k (-1) (z / 2^k) Hk ltac:(lia).
    have := div_pow2_bounds k z Hk. lia.
  Qed.

  Lemma ge_pow2_of_div_ge (k z : Z) : 0 <= k -> 1 <= z / 2^k -> 2^k <= z.
  Proof.
    move=> Hk Hq. have Hp := pow2_pos k Hk.
    have := div_pow2_mul_le k 1 (z / 2^k) Hk Hq.
    have := div_pow2_bounds k z Hk. lia.
  Qed.

  Lemma lt_pow2_of_div_le0 (k z : Z) : 0 <= k -> z / 2^k <= 0 -> z < 2^k.
  Proof.
    move=> Hk Hq. have Hp := pow2_pos k Hk.
    have := div_pow2_mul_le k (z / 2^k) 0 Hk Hq.
    have := div_pow2_bounds k z Hk. lia.
  Qed.

  Lemma ge_neg_pow2_of_div_ge (k z : Z) : 0 <= k -> -1 <= z / 2^k -> -2^k <= z.
  Proof.
    move=> Hk Hq. have Hp := pow2_pos k Hk.
    have := div_pow2_mul_le k (-1) (z / 2^k) Hk Hq.
    have := div_pow2_bounds k z Hk. lia.
  Qed.

  Lemma lt_neg_pow2_of_div_le (k z : Z) : 0 <= k -> z / 2^k <= -2 -> z < -2^k.
  Proof.
    move=> Hk Hq. have Hp := pow2_pos k Hk.
    have := div_pow2_mul_le k (z / 2^k) (-2) Hk Hq.
    have := div_pow2_bounds k z Hk. lia.
  Qed.

  (** ** The window comparisons themselves.

      An operand strictly inside [[0, 2^k)] cannot change the quotient, so
      whichever side of the window the other operand is on, the result stays
      there. *)
  Lemma lxor_div_window (k x y : Z) : 0 <= k -> 0 <= y < 2^k ->
    Z.lxor x y / 2^k = x / 2^k.
  Proof.
    move=> Hk Hy.
    by rewrite (lxor_div_pow2 k x y Hk) (Z.div_small y _ Hy) Z.lxor_0_r.
  Qed.

  Lemma lxor_lt_pow2 (k x y : Z) : 0 <= k ->
    0 <= x < 2^k -> 0 <= y < 2^k -> 0 <= Z.lxor x y < 2^k.
  Proof.
    move=> Hk Hx Hy.
    have Hnn : 0 <= Z.lxor x y by rewrite Z.lxor_nonneg; lia.
    split=> //. apply: (lt_pow2_of_div_le0 k) => //.
    by rewrite (lxor_div_window k x y Hk Hy) (Z.div_small x _ Hx).
  Qed.

  (** Above the window on one side, above it in the result. *)
  Lemma lxor_ge_pow2 (k x y : Z) : 0 <= k -> 2^k <= x -> 0 <= y < 2^k ->
    2^k <= Z.lxor x y.
  Proof.
    move=> Hk Hx Hy. apply: (ge_pow2_of_div_ge k) => //.
    rewrite (lxor_div_window k x y Hk Hy). exact: div_pow2_ge.
  Qed.

  Lemma lxor_ge_neg_pow2 (k x y : Z) : 0 <= k -> -2^k <= x -> 0 <= y < 2^k ->
    -2^k <= Z.lxor x y.
  Proof.
    move=> Hk Hx Hy. apply: (ge_neg_pow2_of_div_ge k) => //.
    rewrite (lxor_div_window k x y Hk Hy).
    case: (Z.lt_ge_cases x 0) => Hx0.
    - by rewrite (div_pow2_neg_small k x Hk ltac:(lia)).
    - have Hp := pow2_pos k Hk.
      have : 0 <= x / 2^k by apply Z.div_pos; lia.
      lia.
  Qed.

  Lemma lxor_lt_neg_pow2 (k x y : Z) : 0 <= k -> x < -2^k -> 0 <= y < 2^k ->
    Z.lxor x y < -2^k.
  Proof.
    move=> Hk Hx Hy. apply: (lt_neg_pow2_of_div_le k) => //.
    rewrite (lxor_div_window k x y Hk Hy). exact: div_pow2_lt.
  Qed.

  (** The other escape: a *negative* value inside the window against an
      operand above it. The quotients are [-1] and [>= 1], so the result is
      below [-2^k]. *)
  Lemma lxor_neg_window_ge (k x y : Z) : 0 <= k ->
    -2^k <= x < 0 -> 2^k <= y -> Z.lxor x y < -2^k.
  Proof.
    move=> Hk Hx Hy. apply: (lt_neg_pow2_of_div_le k) => //.
    rewrite (lxor_div_pow2 k x y Hk) (div_pow2_neg_small k x Hk Hx).
    have Hq := div_pow2_ge k y Hk Hy.
    rewrite Z.lxor_comm -lnot_as_lxor Zlnot_alt. lia.
  Qed.

  (** Both operands below [-2^k]: the two [-1]-ish quotients cancel and the
      result lands back above the window. *)
  Lemma lxor_both_neg_ge (k x y : Z) : 0 <= k ->
    x < -2^k -> -2^k <= y < 0 -> 2^k <= Z.lxor x y.
  Proof.
    move=> Hk Hx Hy. apply: (ge_pow2_of_div_ge k) => //.
    rewrite (lxor_div_pow2 k x y Hk) (div_pow2_neg_small k y Hk Hy).
    have Hq := div_pow2_lt k x Hk Hx.
    rewrite -lnot_as_lxor Zlnot_alt. lia.
  Qed.

  Lemma lxor_neg_window_lt (k x y : Z) : 0 <= k ->
    -2^k <= x < 0 -> -2^k <= y < 0 -> Z.lxor x y < 2^k.
  Proof.
    move=> Hk Hx Hy. apply: (lt_pow2_of_div_le0 k) => //.
    rewrite (lxor_div_pow2 k x y Hk) (div_pow2_neg_small k x Hk Hx)
            (div_pow2_neg_small k y Hk Hy) Z.lxor_nilpotent. lia.
  Qed.

  (** The sign rule, and the additive bound that drives the [Top] side. *)
  Lemma lxor_neg_mixed (x y : Z) : x < 0 -> 0 <= y -> Z.lxor x y < 0.
  Proof.
    move=> Hx Hy.
    case: (Z.lt_ge_cases (Z.lxor x y) 0) => [//|Hs].
    move: Hs; rewrite Z.lxor_nonneg => -[H1 H2]. have := H2 Hy. lia.
  Qed.

  Lemma lxor_nonneg_same (x y : Z) : x < 0 -> y < 0 -> 0 <= Z.lxor x y.
  Proof. move=> Hx Hy. rewrite Z.lxor_nonneg. lia. Qed.

  Lemma lxor_le_add (x y : Z) : 0 <= x -> 0 <= y -> Z.lxor x y <= x + y.
  Proof.
    move=> Hx Hy.
    have Hnn : 0 <= Z.land x y by rewrite Z.land_nonneg; left.
    have := Z.add_lxor_2land x y. lia.
  Qed.

  Lemma lxor_ge_sub (x y : Z) : 0 <= x -> 0 <= y -> x - y <= Z.lxor x y.
  Proof.
    move=> Hx Hy.
    have Hnn : 0 <= Z.lxor x y by rewrite Z.lxor_nonneg; lia.
    have Hback : Z.lxor (Z.lxor x y) y = x
      by rewrite Z.lxor_assoc Z.lxor_nilpotent Z.lxor_0_r.
    have := lxor_le_add (Z.lxor x y) y Hnn Hy. lia.
  Qed.

End Lxor_bits.

(** * [max_lxor]: Warren's [maxXOR], and why the scan cannot stop.

    [max_lor] is a closed form plus a search for a single bit; nothing
    downstream ever touches its [Fixpoint]. [max_lxor] cannot be written that
    way. Lowering [b] at a shared bit [p] leaves [b] all ones below [p], which
    creates fresh shared bits, and each of them is worth another pass — so the
    recursion carries the adjusted bounds and there is no closed form to state.

    What that buys back is *attainment for free*: the recursion only ever moves
    a bound to another point of its own interval, so the answer is a genuine
    [x ^ y]. All the work is in the upper bound, and it is one invariant:

      after the pass over bits [< fuel], every pair of the original box is
      dominated by a pair that agrees with the current bounds from bit [fuel]
      up.

    At [fuel = 0] "agrees from bit 0 up" means "is the bound", so the invariant
    degenerates to the bound itself. The step is a case analysis on the two
    bits at [p] and the two bits the candidate pair has there; the one case
    with real content is [x] carrying the shared 1 and [y] not, where [y]'s
    interval must straddle bit [p] as well — so it contains the value with [p]
    set and nothing below, which paired with [lower_at b (2^p)] reaches every bit
    from [p] down. *)

Section Max_lxor.

  (** [agree_above] and "same high half" are the same thing; [agree_above_div]
      is one direction and this is the other. *)
  Lemma agree_above_of_div (r v w : Z) : 0 <= r ->
    v / 2^(r+1) = w / 2^(r+1) -> agree_above r v w.
  Proof.
    move=> Hr Heq i Hi.
    have H1 := Z.div_pow2_bits v (r+1) (i - (r+1)) ltac:(lia) ltac:(lia).
    have H2 := Z.div_pow2_bits w (r+1) (i - (r+1)) ltac:(lia) ltac:(lia).
    have He : i - (r+1) + (r+1) = i by lia.
    rewrite He in H1 H2. by rewrite -H1 -H2 Heq.
  Qed.

  (** Agreeing above [r] *and* at [r] is agreeing above [r-1]; this is the
      invariant being handed down one bit. *)
  Lemma div_pow2_eq_of_agree (r v w : Z) : 0 <= r ->
    agree_above r v w -> Z.testbit v r = Z.testbit w r -> v / 2^r = w / 2^r.
  Proof.
    move=> Hr Hag Hb. apply Z.bits_inj'; move=> i Hi.
    rewrite (Z.div_pow2_bits v r i Hr Hi) (Z.div_pow2_bits w r i Hr Hi).
    case: (Z.eq_dec i 0) => [->|Hne]; first by have -> : 0 + r = r by lia.
    apply: Hag. lia.
  Qed.

  (** All ones from [r] down beats anything agreeing above [r]. This is the
      one place the [lxor] argument needs more than "bit [r] decides". *)
  Lemma le_of_agree_above_full (r u v : Z) :
    0 <= r -> 0 <= u -> 0 <= v -> agree_above r u v ->
    (forall i, 0 <= i <= r -> Z.testbit v i = true) -> u <= v.
  Proof.
    move=> Hr Hu Hv Hag Hfull.
    have Hp1 : 0 < 2^(r+1) by apply: pow2_pos; lia.
    have Hd := agree_above_div r u v Hr Hag.
    have Hones : Z.ones (r+1) = 2^(r+1) - 1 by rewrite Z.ones_equiv; lia.
    have Hmv : v mod 2^(r+1) = 2^(r+1) - 1.
    { have HL : Z.land v (Z.ones (r+1)) = v mod 2^(r+1)
        by apply Z.land_ones; lia.
      rewrite -HL -Hones.
      apply Z.bits_inj'; move=> i Hi. rewrite Z.land_spec.
      case: (Z.ltb_spec i (r+1)) => Hir.
      - by rewrite (Hfull i ltac:(lia)) andTb.
      - by rewrite (Z.ones_spec_high (r+1) i ltac:(lia)) andbF. }
    have Hmu := Z.mod_pos_bound u (2^(r+1)) ltac:(lia).
    have Hu' := Z.div_mod u (2^(r+1)) ltac:(lia).
    have Hv' := Z.div_mod v (2^(r+1)) ltac:(lia).
    rewrite Hd in Hu'. lia.
  Qed.

  (** ** The second witness. [lower_at v (2^p)] is the largest value agreeing with
      [v] above [p] with bit [p] clear; [clear_below v p] is the smallest one
      agreeing with it from [p] up. The [lxor] of the two is all ones from [p]
      down, which is what no [lor] argument ever needed. *)

  Definition clear_below (v p : Z) : Z := Z.ldiff v (Z.ones p).

  Lemma testbit_clear_below (v p i : Z) : 0 <= p -> 0 <= i ->
    Z.testbit (clear_below v p) i = (if i <? p then false else Z.testbit v i).
  Proof.
    move=> Hp Hi. rewrite /clear_below Z.ldiff_spec.
    case: (Z.ltb_spec i p) => Hip.
    - by rewrite (Z.ones_spec_low p i ltac:(lia)) andbF.
    - by rewrite (Z.ones_spec_high p i ltac:(lia)) andbT.
  Qed.

  Lemma clear_below_nonneg (v p : Z) : 0 <= v -> 0 <= clear_below v p.
  Proof. move=> Hv. exact: ldiff_nonneg_l. Qed.

  Lemma clear_below_le (v p : Z) : 0 <= v -> clear_below v p <= v.
  Proof.
    move=> Hv. rewrite /clear_below.
    have := land_add_ldiff v (Z.ones p).
    have : 0 <= Z.land v (Z.ones p) by rewrite Z.land_nonneg; left.
    lia.
  Qed.

  Lemma clear_below_agree (v p : Z) : 0 <= p -> agree_above p (clear_below v p) v.
  Proof.
    move=> Hp i Hi. rewrite (testbit_clear_below v p i Hp ltac:(lia)).
    by have -> : (i <? p) = false by apply/Z.ltb_ge; lia.
  Qed.

  Lemma testbit_clear_below_at (v p : Z) : 0 <= p ->
    Z.testbit (clear_below v p) p = Z.testbit v p.
  Proof.
    move=> Hp. by rewrite (testbit_clear_below v p p Hp Hp) Z.ltb_irrefl.
  Qed.

  Lemma lower_at_lt_clear_below (v p : Z) : 0 <= p -> 0 <= v ->
    Z.testbit v p = true -> lower_at v (2^p) < clear_below v p.
  Proof.
    move=> Hp Hv Hb.
    apply: (lt_of_agree_above p (clear_below v p) (lower_at v (2^p)) Hp
              (clear_below_nonneg v p Hv) (lower_at_nonneg v p Hp Hv)).
    - apply: (agree_above_trans _ _ v); first exact: clear_below_agree.
      apply: agree_above_sym. exact: lower_at_agree.
    - by rewrite (testbit_clear_below_at v p Hp).
    - exact: testbit_lower_at_at.
  Qed.

  (** ** The scan.

      This one never stops early: lowering a bound creates fresh shared bits
      below it (see [BitwiseOps.v]), so every position is visited. The two
      lemmas below present one step at the index's own [ZInBits.pow2 k]. *)

  Lemma max_lxor_aux_O (a b c d : Z) : max_lxor_aux InBits.zero a b c d = (b, d).
  Proof. by []. Qed.

  Lemma max_lxor_aux_S (k : InBits.t) (a b c d : Z) :
    max_lxor_aux (InBits.succ k) a b c d
    = (if (Z.testbit b (InBits.to_Z k) && Z.testbit d (InBits.to_Z k))%bool then
         if a <=? lower_at b (2 ^ InBits.to_Z k)
         then max_lxor_aux (k) a (lower_at b (2 ^ InBits.to_Z k)) c d
         else if c <=? lower_at d (2 ^ InBits.to_Z k)
              then max_lxor_aux (k) a b c (lower_at d (2 ^ InBits.to_Z k))
              else max_lxor_aux (k) a b c d
       else max_lxor_aux (k) a b c d).
  Proof.
    rewrite /max_lxor_aux InBits.for_down_succ /lxor_step.
    by rewrite !ZInBits.testbitE ZInBits.pow2E; do !case: ifP.
  Qed.

  Lemma max_lxor_aux_range (fuel : InBits.t) (a c : Z) : 0 <= a -> 0 <= c ->
    forall b d, a <= b -> c <= d ->
      a <= fst (max_lxor_aux fuel a b c d) <= b
      /\ c <= snd (max_lxor_aux fuel a b c d) <= d.
  Proof.
    move=> Ha Hc. elim/InBits.ind: fuel => [|k IH] b d Hab Hcd;
      first by rewrite max_lxor_aux_O /=; lia.
    have Hp : 0 <= InBits.to_Z k by lia.
    rewrite max_lxor_aux_S.
    case Ebd : (Z.testbit b (InBits.to_Z k) && Z.testbit d (InBits.to_Z k))%bool;
      last exact: IH.
    move: Ebd => /andP [Ebb Edd].
    case Ea : (a <=? lower_at b (2^InBits.to_Z k)).
    - move: Ea => /Z.leb_le Ea.
      have Hlt := lower_at_lt b (InBits.to_Z k) Hp ltac:(lia) Ebb.
      have := IH (lower_at b (2^InBits.to_Z k)) d ltac:(lia) Hcd. lia.
    - case Ec : (c <=? lower_at d (2^InBits.to_Z k)); last exact: IH.
      move: Ec => /Z.leb_le Ec.
      have Hlt := lower_at_lt d (InBits.to_Z k) Hp ltac:(lia) Edd.
      have := IH b (lower_at d (2^InBits.to_Z k)) Hab ltac:(lia). lia.
  Qed.

  Lemma max_lxor_aux_bound (fuel : InBits.t) (a c : Z) : 0 <= a -> 0 <= c ->
    forall b d x y, a <= x <= b -> c <= y <= d ->
      x / 2^(InBits.to_Z fuel) = b / 2^(InBits.to_Z fuel) ->
      y / 2^(InBits.to_Z fuel) = d / 2^(InBits.to_Z fuel) ->
      Z.lxor x y <= Z.lxor (fst (max_lxor_aux fuel a b c d))
                           (snd (max_lxor_aux fuel a b c d)).
  Proof.
    move=> Ha Hc.
    elim/InBits.ind: fuel => [|k IH] b d x y Hx Hy Hdx Hdy.
    - have Hxb : x = b by move: Hdx; rewrite /= !Z.div_1_r.
      have Hyd : y = d by move: Hdy; rewrite /= !Z.div_1_r.
      rewrite max_lxor_aux_O /= Hxb Hyd. lia.
    - have Hp : 0 <= InBits.to_Z k by lia.
      have Hsk : InBits.to_Z (InBits.succ k) = InBits.to_Z k + 1 by lia.
      rewrite Hsk in Hdx Hdy.
      have Hagx := agree_above_of_div (InBits.to_Z k) x b Hp Hdx.
      have Hagy := agree_above_of_div (InBits.to_Z k) y d Hp Hdy.
      have Hx0 : 0 <= x by lia.  have Hy0 : 0 <= y by lia.
      have Hb0 : 0 <= b by lia.  have Hd0 : 0 <= d by lia.
      (* Hand the invariant down one bit and chain with the induction. *)
      have Hclose : forall x' y' b' d',
          a <= x' <= b' -> c <= y' <= d' ->
          agree_above (InBits.to_Z k) x' b' -> agree_above (InBits.to_Z k) y' d' ->
          Z.testbit x' (InBits.to_Z k) = Z.testbit b' (InBits.to_Z k) ->
          Z.testbit y' (InBits.to_Z k) = Z.testbit d' (InBits.to_Z k) ->
          Z.lxor x y <= Z.lxor x' y' ->
          Z.lxor x y <= Z.lxor (fst (max_lxor_aux (k) a b' c d'))
                               (snd (max_lxor_aux (k) a b' c d')).
      { move=> x' y' b' d' Hx' Hy' Hax Hay Hbx Hby Hle.
        have H1 := div_pow2_eq_of_agree (InBits.to_Z k) x' b' Hp Hax Hbx.
        have H2 := div_pow2_eq_of_agree (InBits.to_Z k) y' d' Hp Hay Hby.
        have := IH b' d' x' y' Hx' Hy' H1 H2. lia. }
      (* Two ways for a replacement pair to beat [(x, y)]. *)
      have Hwin : forall x' y', 0 <= x' -> 0 <= y' ->
          agree_above (InBits.to_Z k) x' x -> agree_above (InBits.to_Z k) y' y ->
          xorb (Z.testbit x' (InBits.to_Z k)) (Z.testbit y' (InBits.to_Z k)) = true ->
          xorb (Z.testbit x (InBits.to_Z k)) (Z.testbit y (InBits.to_Z k)) = false ->
          Z.lxor x y <= Z.lxor x' y'.
      { move=> x' y' Hx'0 Hy'0 Hax Hay Ht Hf.
        have Hn1 : 0 <= Z.lxor x' y' by rewrite Z.lxor_nonneg; lia.
        have Hn2 : 0 <= Z.lxor x y by rewrite Z.lxor_nonneg; lia.
        have Hag : agree_above (InBits.to_Z k) (Z.lxor x' y') (Z.lxor x y)
          by move=> i Hi; rewrite !Z.lxor_spec (Hax i Hi) (Hay i Hi).
        have Hb1 : Z.testbit (Z.lxor x' y') (InBits.to_Z k) = true
          by rewrite Z.lxor_spec; exact: Ht.
        have Hb2 : Z.testbit (Z.lxor x y) (InBits.to_Z k) = false
          by rewrite Z.lxor_spec; exact: Hf.
        have := lt_of_agree_above (InBits.to_Z k) (Z.lxor x' y') (Z.lxor x y)
                  Hp Hn1 Hn2 Hag Hb1 Hb2. lia. }
      have Hfull : forall x' y', 0 <= x' -> 0 <= y' ->
          agree_above (InBits.to_Z k) x' x -> agree_above (InBits.to_Z k) y' y ->
          (forall i, 0 <= i <= InBits.to_Z k ->
             xorb (Z.testbit x' i) (Z.testbit y' i) = true) ->
          Z.lxor x y <= Z.lxor x' y'.
      { move=> x' y' Hx'0 Hy'0 Hax Hay Hbits.
        have Hn1 : 0 <= Z.lxor x' y' by rewrite Z.lxor_nonneg; lia.
        have Hn2 : 0 <= Z.lxor x y by rewrite Z.lxor_nonneg; lia.
        apply: (le_of_agree_above_full (InBits.to_Z k) (Z.lxor x y) (Z.lxor x' y')
                  Hp Hn2 Hn1).
        - by move=> i Hi; rewrite !Z.lxor_spec (Hax i Hi) (Hay i Hi).
        - move=> i Hi. rewrite Z.lxor_spec. exact: Hbits. }
      (* A bound with bit [p] clear forces the same of anything below it. *)
      have Hforce_b : Z.testbit b (InBits.to_Z k) = false ->
                      Z.testbit x (InBits.to_Z k) = false.
      { move=> Hbf. case Hxf : (Z.testbit x (InBits.to_Z k)) => //.
        have := lt_of_agree_above (InBits.to_Z k) x b Hp Hx0 Hb0 Hagx Hxf Hbf. lia. }
      have Hforce_d : Z.testbit d (InBits.to_Z k) = false ->
                      Z.testbit y (InBits.to_Z k) = false.
      { move=> Hdf. case Hyf : (Z.testbit y (InBits.to_Z k)) => //.
        have := lt_of_agree_above (InBits.to_Z k) y d Hp Hy0 Hd0 Hagy Hyf Hdf. lia. }
      rewrite max_lxor_aux_S.
      case Ebd : (Z.testbit b (InBits.to_Z k) && Z.testbit d (InBits.to_Z k))%bool.
      + (* Both bounds carry a 1 at [p], so the result loses it there. *)
        move: Ebd => /andP [Ebb Edd].
        have HLagree : agree_above (InBits.to_Z k) (lower_at b (2^InBits.to_Z k)) b
          by exact: lower_at_agree.
        have HLbit := testbit_lower_at_at b (InBits.to_Z k) Hp.
        have HLnn := lower_at_nonneg b (InBits.to_Z k) Hp Hb0.
        have HLlt := lower_at_lt b (InBits.to_Z k) Hp Hb0 Ebb.
        have HCnn := clear_below_nonneg d (InBits.to_Z k) Hd0.
        have HCle := clear_below_le d (InBits.to_Z k) Hd0.
        have HCagree := clear_below_agree d (InBits.to_Z k) Hp.
        have HCbit := testbit_clear_below_at d (InBits.to_Z k) Hp.
        have HCx : agree_above (InBits.to_Z k) (clear_below d (InBits.to_Z k)) y.
        { apply: (agree_above_trans _ _ d); first exact: HCagree.
          exact: (agree_above_sym _ _ _ Hagy). }
        have HCge : Z.testbit y (InBits.to_Z k) = false ->
                    c <= clear_below d (InBits.to_Z k).
        { move=> Ey.
          have H1 := le_lower_at y d (InBits.to_Z k) Hp Hy0 Hd0 Ey Edd Hagy.
          have H2 := lower_at_lt_clear_below d (InBits.to_Z k) Hp Hd0 Edd. lia. }
        case Ea : (a <=? lower_at b (2^InBits.to_Z k)).
        * (* [b] can be lowered at [p], which is what recovers the lost bit. *)
          move: Ea => /Z.leb_le Ea.
          have HLx : agree_above (InBits.to_Z k) (lower_at b (2^InBits.to_Z k)) x.
          { apply: (agree_above_trans _ _ b); first exact: HLagree.
            exact: (agree_above_sym _ _ _ Hagx). }
          case Ex : (Z.testbit x (InBits.to_Z k));
            case Ey : (Z.testbit y (InBits.to_Z k)).
          -- (* [x] also carries the 1: move it to the lowered bound. *)
             apply: (Hclose (lower_at b (2^InBits.to_Z k)) y
                            (lower_at b (2^InBits.to_Z k)) d).
             ++ lia.
             ++ lia.
             ++ exact: agree_above_refl.
             ++ exact: Hagy.
             ++ by [].
             ++ by rewrite Ey Edd.
             ++ apply: Hwin.
                ** exact: HLnn.
                ** exact: Hy0.
                ** exact: HLx.
                ** exact: agree_above_refl.
                ** by rewrite HLbit Ey.
                ** by rewrite Ex Ey.
          -- (* [x] carries it and [y] does not. Then [y]'s interval straddles
                bit [p] as well, so it reaches [clear_below d p] — all zeros
                below [p] — and the lowered [b] is all ones there. Together
                they fill every bit from [p] down, the most this prefix can
                hold. This is the case with no [lor] analogue. *)
             apply: (Hclose (lower_at b (2^InBits.to_Z k)) (clear_below d (InBits.to_Z k))
                            (lower_at b (2^InBits.to_Z k)) d).
             ++ lia.
             ++ have := HCge Ey. lia.
             ++ exact: agree_above_refl.
             ++ exact: HCagree.
             ++ by [].
             ++ by rewrite HCbit.
             ++ apply: Hfull.
                ** exact: HLnn.
                ** exact: HCnn.
                ** exact: HLx.
                ** exact: HCx.
                ** move=> i Hi.
                   rewrite (testbit_lower_at b (InBits.to_Z k) i Hp ltac:(lia))
                           (testbit_clear_below d (InBits.to_Z k) i Hp ltac:(lia)).
                   case: (Z.ltb_spec i (InBits.to_Z k)) => Hik //.
                   have Hie : i = InBits.to_Z k by lia.
                   have -> : (i =? InBits.to_Z k) = true by apply/Z.eqb_eq; lia.
                   by rewrite Hie Edd.
          -- (* neither carries it: [y] can still be raised to recover it *)
             apply: (Hclose x y (lower_at b (2^InBits.to_Z k)) d).
             ++ have := le_lower_at x b (InBits.to_Z k) Hp Hx0 Hb0 Ex Ebb Hagx. lia.
             ++ lia.
             ++ exact: (agree_above_sym _ _ _ HLx).
             ++ exact: Hagy.
             ++ by rewrite Ex HLbit.
             ++ by rewrite Ey Edd.
             ++ lia.
          -- apply: (Hclose x (clear_below d (InBits.to_Z k))
                            (lower_at b (2^InBits.to_Z k)) d).
             ++ have := le_lower_at x b (InBits.to_Z k) Hp Hx0 Hb0 Ex Ebb Hagx. lia.
             ++ have := HCge Ey. lia.
             ++ exact: (agree_above_sym _ _ _ HLx).
             ++ exact: HCagree.
             ++ by rewrite Ex HLbit.
             ++ by rewrite HCbit.
             ++ apply: Hwin.
                ** exact: Hx0.
                ** exact: HCnn.
                ** exact: agree_above_refl.
                ** exact: HCx.
                ** by rewrite HCbit Edd Ex.
                ** by rewrite Ex Ey.
        * (* [b] cannot be lowered, so every [x] in range carries the 1. *)
          move: Ea => /Z.leb_gt Ea.
          have Hxt : Z.testbit x (InBits.to_Z k) = true.
          { case Ex : (Z.testbit x (InBits.to_Z k)) => //.
            have := le_lower_at x b (InBits.to_Z k) Hp Hx0 Hb0 Ex Ebb Hagx. lia. }
          have HMagree : agree_above (InBits.to_Z k) (lower_at d (2^InBits.to_Z k)) d
            by exact: lower_at_agree.
          have HMbit := testbit_lower_at_at d (InBits.to_Z k) Hp.
          have HMnn := lower_at_nonneg d (InBits.to_Z k) Hp Hd0.
          have HMlt := lower_at_lt d (InBits.to_Z k) Hp Hd0 Edd.
          have HMy : agree_above (InBits.to_Z k) (lower_at d (2^InBits.to_Z k)) y.
          { apply: (agree_above_trans _ _ d); first exact: HMagree.
            exact: (agree_above_sym _ _ _ Hagy). }
          case Ec : (c <=? lower_at d (2^InBits.to_Z k)).
          -- move: Ec => /Z.leb_le Ec.
             case Ey : (Z.testbit y (InBits.to_Z k)).
             ++ apply: (Hclose x (lower_at d (2^InBits.to_Z k)) b
                               (lower_at d (2^InBits.to_Z k))).
                ** lia.
                ** lia.
                ** exact: Hagx.
                ** exact: agree_above_refl.
                ** by rewrite Hxt Ebb.
                ** by [].
                ** apply: Hwin.
                   --- exact: Hx0.
                   --- exact: HMnn.
                   --- exact: agree_above_refl.
                   --- exact: HMy.
                   --- by rewrite HMbit Hxt.
                   --- by rewrite Hxt Ey.
             ++ apply: (Hclose x y b (lower_at d (2^InBits.to_Z k))).
                ** lia.
                ** have := le_lower_at y d (InBits.to_Z k) Hp Hy0 Hd0 Ey Edd Hagy.
                   lia.
                ** exact: Hagx.
                ** exact: (agree_above_sym _ _ _ HMy).
                ** by rewrite Hxt Ebb.
                ** by rewrite Ey HMbit.
                ** lia.
          -- (* neither bound can be lowered: the lost bit is unavoidable *)
             move: Ec => /Z.leb_gt Ec.
             have Hyt : Z.testbit y (InBits.to_Z k) = true.
             { case Ey : (Z.testbit y (InBits.to_Z k)) => //.
               have := le_lower_at y d (InBits.to_Z k) Hp Hy0 Hd0 Ey Edd Hagy. lia. }
             apply: (Hclose x y b d).
             ++ lia.
             ++ lia.
             ++ exact: Hagx.
             ++ exact: Hagy.
             ++ by rewrite Hxt Ebb.
             ++ by rewrite Hyt Edd.
             ++ lia.
      + (* No shared 1 at [p]: at most one side needs raising, and the bounds
           do not move. *)
        case Ebb : (Z.testbit b (InBits.to_Z k)).
        * have Edd : Z.testbit d (InBits.to_Z k) = false
            by move: Ebd; rewrite Ebb andTb.
          have Eyf := Hforce_d Edd.
          case Ex : (Z.testbit x (InBits.to_Z k)).
          -- apply: (Hclose x y b d).
             ++ lia.
             ++ lia.
             ++ exact: Hagx.
             ++ exact: Hagy.
             ++ by rewrite Ex Ebb.
             ++ by rewrite Eyf Edd.
             ++ lia.
          -- apply: (Hclose b y b d).
             ++ lia.
             ++ lia.
             ++ exact: agree_above_refl.
             ++ exact: Hagy.
             ++ by [].
             ++ by rewrite Eyf Edd.
             ++ apply: Hwin.
                ** exact: Hb0.
                ** exact: Hy0.
                ** exact: (agree_above_sym _ _ _ Hagx).
                ** exact: agree_above_refl.
                ** by rewrite Ebb Eyf.
                ** by rewrite Ex Eyf.
        * have Exf := Hforce_b Ebb.
          case Edd : (Z.testbit d (InBits.to_Z k)).
          -- have HCnn := clear_below_nonneg d (InBits.to_Z k) Hd0.
             have HCle := clear_below_le d (InBits.to_Z k) Hd0.
             have HCagree := clear_below_agree d (InBits.to_Z k) Hp.
             have HCbit := testbit_clear_below_at d (InBits.to_Z k) Hp.
             have HCx : agree_above (InBits.to_Z k) (clear_below d (InBits.to_Z k)) y.
             { apply: (agree_above_trans _ _ d); first exact: HCagree.
               exact: (agree_above_sym _ _ _ Hagy). }
             case Ey : (Z.testbit y (InBits.to_Z k)).
             ++ apply: (Hclose x y b d).
                ** lia.
                ** lia.
                ** exact: Hagx.
                ** exact: Hagy.
                ** by rewrite Exf Ebb.
                ** by rewrite Ey Edd.
                ** lia.
             ++ have HCge : c <= clear_below d (InBits.to_Z k).
                { have H1 := le_lower_at y d (InBits.to_Z k) Hp Hy0 Hd0 Ey Edd Hagy.
                  have H2 := lower_at_lt_clear_below d (InBits.to_Z k) Hp Hd0 Edd.
                  lia. }
                apply: (Hclose x (clear_below d (InBits.to_Z k)) b d).
                ** lia.
                ** lia.
                ** exact: Hagx.
                ** exact: HCagree.
                ** by rewrite Exf Ebb.
                ** by rewrite HCbit.
                ** apply: Hwin.
                   --- exact: Hx0.
                   --- exact: HCnn.
                   --- exact: agree_above_refl.
                   --- exact: HCx.
                   --- by rewrite HCbit Edd Exf.
                   --- by rewrite Exf Ey.
          -- have Eyf := Hforce_d Edd.
             apply: (Hclose x y b d).
             ++ lia.
             ++ lia.
             ++ exact: Hagx.
             ++ exact: Hagy.
             ++ by rewrite Exf Ebb.
             ++ by rewrite Eyf Edd.
             ++ lia.
  Qed.

  (** ** What the rest of the development consumes. *)

  Lemma max_lxor_eq (a b c d : Z) :
    max_lxor a b c d =
      Z.lxor (fst (max_lxor_aux (scan_fuel b d) a b c d))
             (snd (max_lxor_aux (scan_fuel b d) a b c d)).
  Proof. rewrite /max_lxor. by case: (max_lxor_aux _ _ _ _ _). Qed.

  (** Attained by construction — the scan never leaves the box. *)
  Lemma max_lxor_attained (a b c d : Z) :
    0 <= a <= b -> 0 <= c <= d ->
    exists x y, a <= x <= b /\ c <= y <= d /\ Z.lxor x y = max_lxor a b c d.
  Proof.
    move=> Hab Hcd.
    have [H1 H2] := max_lxor_aux_range (scan_fuel b d) a c
                      ltac:(lia) ltac:(lia) b d ltac:(lia) ltac:(lia).
    exists (fst (max_lxor_aux (scan_fuel b d) a b c d)),
           (snd (max_lxor_aux (scan_fuel b d) a b c d)).
    repeat split; try lia. by rewrite max_lxor_eq.
  Qed.

  (** The fuel is enough: [2^(log2 (b|d) + 1)] is above both bounds, so both
      boxes start out agreeing with their bound above the top bit. *)
  Lemma max_lxor_bound (a b c d x y : Z) :
    0 <= a -> 0 <= c -> a <= x <= b -> c <= y <= d ->
    Z.lxor x y <= max_lxor a b c d.
  Proof.
    move=> Ha Hc Hx Hy.
    have Hb0 : 0 <= b by lia.
    have Hd0 : 0 <= d by lia.
    have Hlor : 0 <= Z.lor b d by rewrite Z.lor_nonneg; lia.
    have Hn0 : 0 <= Z.log2 (Z.lor b d) + 1
      by have := Z.log2_nonneg (Z.lor b d); lia.
    have Hlt := lt_pow2_log2_succ (Z.lor b d) Hlor.
    have Hbn : b < 2^(Z.log2 (Z.lor b d) + 1)
      by have := lor_ge_l b d Hb0 Hd0; lia.
    have Hdn : d < 2^(Z.log2 (Z.lor b d) + 1)
      by have := lor_ge_r b d Hb0 Hd0; lia.
    have Hcast : InBits.to_Z (scan_fuel b d)
                 = Z.log2 (Z.lor b d) + 1
      by exact: scan_fuel_E.
    have Hdx : x / 2^(InBits.to_Z (scan_fuel b d))
             = b / 2^(InBits.to_Z (scan_fuel b d)).
    { rewrite Hcast.
      have -> : x / 2^(Z.log2 (Z.lor b d) + 1) = 0 by apply Z.div_small; lia.
      have -> : b / 2^(Z.log2 (Z.lor b d) + 1) = 0 by apply Z.div_small; lia.
      done. }
    have Hdy : y / 2^(InBits.to_Z (scan_fuel b d))
             = d / 2^(InBits.to_Z (scan_fuel b d)).
    { rewrite Hcast.
      have -> : y / 2^(Z.log2 (Z.lor b d) + 1) = 0 by apply Z.div_small; lia.
      have -> : d / 2^(Z.log2 (Z.lor b d) + 1) = 0 by apply Z.div_small; lia.
      done. }
    have := max_lxor_aux_bound (scan_fuel b d) a c Ha Hc
              b d x y Hx Hy Hdx Hdy.
    by rewrite max_lxor_eq.
  Qed.

End Max_lxor.

(** * [min_lxor_z], and [Z.lxor] on non-negative intervals.  *)

Section Min_lxor.

  Lemma wcompl_lxor (n x y : Z) :
    wcompl_z n (Z.lxor x y) = Z.lxor (wcompl_z n x) y.
  Proof.
    rewrite /wcompl_z !Z.lxor_assoc. by rewrite (Z.lxor_comm (Z.ones n) y).
  Qed.

  Lemma min_lxor_attained (n a b c d : Z) :
    0 <= n -> 0 <= a <= b -> b < 2^n -> 0 <= c <= d -> d < 2^n ->
    exists x y, a <= x <= b /\ c <= y <= d /\ Z.lxor x y = min_lxor_z n a b c d.
  Proof.
    move=> Hn Hab Hb Hcd Hd.
    have Hwa := wcompl_value n a Hn ltac:(lia).
    have Hwb := wcompl_value n b Hn ltac:(lia).
    have [u [v [Hu [Hv Heq]]]] :=
      max_lxor_attained (wcompl_z n b) (wcompl_z n a) c d ltac:(lia) ltac:(lia).
    have Hun : 0 <= u < 2^n by lia.
    have Hwu := wcompl_value n u Hn Hun.
    exists (wcompl_z n u), v. repeat split; try lia.
    by rewrite /min_lxor_z -Heq (wcompl_lxor n u v).
  Qed.

  Lemma min_lxor_bound (n a b c d x y : Z) :
    0 <= n -> 0 <= a <= b -> b < 2^n -> 0 <= c <= d -> d < 2^n ->
    a <= x <= b -> c <= y <= d -> min_lxor_z n a b c d <= Z.lxor x y.
  Proof.
    move=> Hn Hab Hb Hcd Hd Hx Hy.
    have Hwa := wcompl_value n a Hn ltac:(lia).
    have Hwb := wcompl_value n b Hn ltac:(lia).
    have Hxn : 0 <= x < 2^n by lia.
    have Hwx := wcompl_value n x Hn Hxn.
    have HMr : 0 <= max_lxor (wcompl_z n b) (wcompl_z n a) c d < 2^n.
    { have [u [v [Hu [Hv Heq]]]] :=
        max_lxor_attained (wcompl_z n b) (wcompl_z n a) c d ltac:(lia) ltac:(lia).
      have := lxor_lt_pow2 n u v Hn ltac:(lia) ltac:(lia). lia. }
    have Hle := max_lxor_bound (wcompl_z n b) (wcompl_z n a) c d (wcompl_z n x) y
                  ltac:(lia) ltac:(lia) ltac:(lia) Hy.
    have Hlxn : 0 <= Z.lxor x y < 2^n by apply: lxor_lt_pow2; lia.
    have Hwl := wcompl_value n (Z.lxor x y) Hn Hlxn.
    move: Hle. rewrite -(wcompl_lxor n x y) Hwl => Hle.
    rewrite /min_lxor_z (wcompl_value n _ Hn HMr). lia.
  Qed.

  (** The payoff at the abstraction level: both extremes are attained and they
      bracket the image, which is exactly [is_alpha_itv_attained]. *)
  Lemma interval_lxor_nonneg_is_alpha (n a b c d : Z) :
    0 <= n -> 0 <= a <= b -> b < 2^n -> 0 <= c <= d -> d < 2^n ->
    IsAlpha (A:=itv)
      (WithTop.NotTop (min_lxor_z n a b c d), WithTop.NotTop (max_lxor a b c d))
      (collecting_binary_forward Z.lxor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hn Hab Hb Hcd Hd.
    have [xm [ym [Hxm [Hym Hmin]]]] :=
      min_lxor_attained n a b c d Hn Hab Hb Hcd Hd.
    have [xM [yM [HxM [HyM Hmax]]]] :=
      max_lxor_attained a b c d ltac:(lia) ltac:(lia).
    apply: is_alpha_itv_attained.
    - unfold_set. exists xm, ym. repeat split; unfold_set; simpl; lia.
    - unfold_set. exists xM, yM. repeat split; unfold_set; simpl; lia.
    - move=> z. unfold_set => -[c2 [c1 [Hc2 [Hc1 Hz]]]].
      unfold_set in Hc2; unfold_set in Hc1; simpl in Hc2, Hc1.
      rewrite -Hz. split.
      + apply min_lxor_bound => //; lia.
      + apply max_lxor_bound; lia.
  Qed.

End Min_lxor.

(** * Signed operands for [Z.lxor].

    The two's-complement bridge carries over verbatim: [lxor_mod_pow2] holds
    for all signs, so [lxor_encb] — the encoding commutes with the operation —
    needs no new bit reasoning, exactly as [lor_encb] did.

    What differs is the *sign of the result*, and hence the quadrant offset:
    [x ^ y] is negative iff **exactly one** of [x], [y] is. Compare [Z.lor],
    negative iff *either* is ([Z.max] of the offsets), and [Z.land], iff *both*
    are ([Z.min]). For [Z.lxor] the offset is neither — it is the [Z.lxor] of
    the two offsets, which is what [xoff] computes. That is the only structural
    novelty; the split at zero and the join are unchanged.

    Note also that [lxor_signed_range] is *tighter* than [lor_signed_range]:
    with both operands negative the result is non-negative. *)

Section Signed_lxor.

  Lemma lxor_signed_range (w : InBits.t) (x y : Z) :
    - ZInBits.pow2 w <= x < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= y < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= Z.lxor x y < ZInBits.pow2 w.
  Proof.
    move=> Hx Hy.
    have Hp1 : 0 < ZInBits.pow2 w := ZInBits.pow2_pos w.
    have Hpe := ZInBits.pow2E w.
    have HW1 : 0 <= InBits.to_Z w by lia.
    case: (Z.lt_ge_cases x 0) => Hx0; case: (Z.lt_ge_cases y 0) => Hy0.
    - (* both negative: complement both and the operation is unchanged *)
      have Hnn := lxor_nonneg_same x y Hx0 Hy0.
      have Hln : Z.lxor x y = Z.lxor (Z.lnot x) (Z.lnot y)
        by rewrite lxor_lnot_lnot.
      have H1 : 0 <= Z.lnot x < 2 ^ InBits.to_Z w by rewrite Zlnot_alt; lia.
      have H2 : 0 <= Z.lnot y < 2 ^ InBits.to_Z w by rewrite Zlnot_alt; lia.
      have := lxor_lt_pow2 (InBits.to_Z w) (Z.lnot x) (Z.lnot y) HW1 H1 H2. lia.
    - have Hs := lxor_neg_mixed x y Hx0 ltac:(lia).
      have := lxor_ge_neg_pow2 (InBits.to_Z w) x y HW1 ltac:(lia) ltac:(lia). lia.
    - have Hs : Z.lxor x y < 0
        by rewrite Z.lxor_comm; apply: lxor_neg_mixed; lia.
      have := lxor_ge_neg_pow2 (InBits.to_Z w) y x HW1 ltac:(lia) ltac:(lia).
      rewrite (Z.lxor_comm y x). lia.
    - have := lxor_lt_pow2 (InBits.to_Z w) x y HW1 ltac:(lia) ltac:(lia). lia.
  Qed.

  Lemma lxor_encb (w : InBits.t) (x y : Z) :
    - ZInBits.pow2 w <= x < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= y < ZInBits.pow2 w ->
    Z.lxor (encb (InBits.succ w) x) (encb (InBits.succ w) y) = encb (InBits.succ w) (Z.lxor x y).
  Proof.
    move=> Hx Hy.
    rewrite (encb_mod w x Hx) (encb_mod w y Hy)
            (encb_mod w _ (lxor_signed_range w x y Hx Hy)).
    by rewrite !ZBitSeq.low_bits_mod (lxor_mod_pow2 (InBits.to_Z (InBits.succ w)) x y ltac:(lia)).
  Qed.

  (** The transport identity. The result's offset is the [Z.lxor] of the
      operands' — on [{0, ZInBits.pow2 (InBits.succ w)}] that is exactly "the signs differ". *)
  Lemma lxor_shift_quadrant (w : InBits.t) (a b c d x y : Z) :
    - ZInBits.pow2 w <= a -> b < ZInBits.pow2 w -> - ZInBits.pow2 w <= c -> d < ZInBits.pow2 w ->
    (0 <= a \/ b < 0) -> (0 <= c \/ d < 0) ->
    a <= x <= b -> c <= y <= d ->
    Z.lxor (x + qoff (InBits.succ w) a) (y + qoff (InBits.succ w) c) = Z.lxor x y + xoff (InBits.succ w) a c.
  Proof.
    move=> Ha1 Hb1 Hc1 Hd1 Ha Hc Hx Hy.
    have Hxr : - ZInBits.pow2 w <= x < ZInBits.pow2 w by lia.
    have Hyr : - ZInBits.pow2 w <= y < ZInBits.pow2 w by lia.
    have Hpw : 0 < ZInBits.pow2 (InBits.succ w) := ZInBits.pow2_pos (InBits.succ w).
    rewrite -(encb_shift (InBits.succ w) a b x Ha Hx) -(encb_shift (InBits.succ w) c d y Hc Hy)
            (lxor_encb w x y Hxr Hyr) /encb /xoff /qoff.
    case: (Z.leb_spec 0 a) => Ha0; case: (Z.leb_spec 0 c) => Hc0.
    - have Hs : 0 <= Z.lxor x y by rewrite Z.lxor_nonneg; lia.
      have -> : (0 <=? Z.lxor x y) = true by apply/Z.leb_le; lia.
      rewrite ?Z.lxor_0_l ?Z.lxor_0_r; lia.
    - have Hs : Z.lxor x y < 0
        by rewrite Z.lxor_comm; apply: lxor_neg_mixed; lia.
      have -> : (0 <=? Z.lxor x y) = false by apply/Z.leb_gt; lia.
      rewrite ?Z.lxor_0_l ?Z.lxor_0_r; lia.
    - have Hs : Z.lxor x y < 0 by apply: lxor_neg_mixed; lia.
      have -> : (0 <=? Z.lxor x y) = false by apply/Z.leb_gt; lia.
      rewrite ?Z.lxor_0_l ?Z.lxor_0_r; lia.
    - have Hs : 0 <= Z.lxor x y by apply: lxor_nonneg_same; lia.
      have -> : (0 <=? Z.lxor x y) = true by apply/Z.leb_le; lia.
      rewrite ?Z.lxor_0_l ?Z.lxor_0_r ?Z.lxor_nilpotent; lia.
  Qed.

  (** One quadrant: encode, use [interval_lxor_nonneg_is_alpha], decode. *)
  Lemma covers_lxor_quadrant (w : InBits.t) (a b c d : Z) :
    - ZInBits.pow2 w <= a <= b -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c <= d -> d < ZInBits.pow2 w ->
    (0 <= a \/ b < 0) -> (0 <= c \/ d < 0) ->
    covers (min_lxor_q (InBits.succ w) a b c d) (max_lxor_q (InBits.succ w) a b c d)
      (collecting_binary_forward Z.lxor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hab Hb Hcd Hd Hsa Hsc.
    have HW0 : 0 <= InBits.to_Z (InBits.succ w) by lia.
    have [HA HB] := qoff_interval w a b Hab Hb Hsa.
    have [HC HD] := qoff_interval w c d Hcd Hd Hsc.
    have [um [vm [Hum [Hvm Hmin]]]] :=
      min_lxor_attained (InBits.to_Z (InBits.succ w)) (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a) (c + qoff (InBits.succ w) c)
        (d + qoff (InBits.succ w) c) HW0 HA HB HC HD.
    have [uM [vM [HuM [HvM Hmax]]]] :=
      max_lxor_attained (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a) (c + qoff (InBits.succ w) c)
        (d + qoff (InBits.succ w) c) ltac:(lia) ltac:(lia).
    rewrite /covers; split; [| split].
    - unfold_set. exists (um - qoff (InBits.succ w) a), (vm - qoff (InBits.succ w) c).
      have Hsh := lxor_shift_quadrant w a b c d (um - qoff (InBits.succ w) a) (vm - qoff (InBits.succ w) c)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hsa Hsc
                    ltac:(lia) ltac:(lia).
      have E1 : um - qoff (InBits.succ w) a + qoff (InBits.succ w) a = um by lia.
      have E2 : vm - qoff (InBits.succ w) c + qoff (InBits.succ w) c = vm by lia.
      rewrite E1 E2 in Hsh.
      repeat split; unfold_set; simpl; rewrite /min_lxor_q ?min_lxorE; lia.
    - unfold_set. exists (uM - qoff (InBits.succ w) a), (vM - qoff (InBits.succ w) c).
      have Hsh := lxor_shift_quadrant w a b c d (uM - qoff (InBits.succ w) a) (vM - qoff (InBits.succ w) c)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hsa Hsc
                    ltac:(lia) ltac:(lia).
      have E1 : uM - qoff (InBits.succ w) a + qoff (InBits.succ w) a = uM by lia.
      have E2 : vM - qoff (InBits.succ w) c + qoff (InBits.succ w) c = vM by lia.
      rewrite E1 E2 in Hsh.
      repeat split; unfold_set; simpl; rewrite /max_lxor_q; lia.
    - move=> z. unfold_set => -[e2 [e1 [He2 [He1 Hz]]]].
      unfold_set in He2; unfold_set in He1; simpl in He2, He1.
      have Hsh := lxor_shift_quadrant w a b c d e2 e1 ltac:(lia) ltac:(lia)
                    ltac:(lia) ltac:(lia) Hsa Hsc ltac:(lia) ltac:(lia).
      have Hlo := min_lxor_bound (InBits.to_Z (InBits.succ w)) (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a)
                    (c + qoff (InBits.succ w) c) (d + qoff (InBits.succ w) c) (e2 + qoff (InBits.succ w) a) (e1 + qoff (InBits.succ w) c)
                    HW0 HA HB HC HD ltac:(lia) ltac:(lia).
      have Hhi := max_lxor_bound (a + qoff (InBits.succ w) a) (b + qoff (InBits.succ w) a) (c + qoff (InBits.succ w) c)
                    (d + qoff (InBits.succ w) c) (e2 + qoff (InBits.succ w) a) (e1 + qoff (InBits.succ w) c)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia).
      rewrite -Hz /min_lxor_q ?min_lxorE /max_lxor_q. lia.
  Qed.

  (** Right operand split, then left: 3+3 branches, joined by [covers_split]. *)
  Lemma covers_lxor_r (w : InBits.t) (a b c d : Z) :
    - ZInBits.pow2 w <= a <= b -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c <= d -> d < ZInBits.pow2 w -> (0 <= a \/ b < 0) ->
    covers (min_lxor_r (InBits.succ w) a b c d) (max_lxor_r (InBits.succ w) a b c d)
      (collecting_binary_forward Z.lxor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hab Hb Hcd Hd Hsa. rewrite /min_lxor_r /max_lxor_r /split_quadrant.
    case: (Z.ltb_spec d 0) => Hd0; first by apply: covers_lxor_quadrant; lia.
    case: (Z.leb_spec 0 c) => Hc0; first by apply: covers_lxor_quadrant; lia.
    apply: (covers_split _ _ _ _ _ _ _
              (collecting_split0_r Z.lxor
                 (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
                 c d ltac:(lia) ltac:(lia)));
      apply: covers_lxor_quadrant; lia.
  Qed.

  Lemma covers_lxor_fin (w : InBits.t) (a b c d : Z) :
    - ZInBits.pow2 w <= a <= b -> b < ZInBits.pow2 w ->
    - ZInBits.pow2 w <= c <= d -> d < ZInBits.pow2 w ->
    covers (min_lxor_fin (InBits.succ w) a b c d) (max_lxor_fin (InBits.succ w) a b c d)
      (collecting_binary_forward Z.lxor
         (γ[itv] (WithTop.NotTop a, WithTop.NotTop b))
         (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))).
  Proof.
    move=> Hab Hb Hcd Hd. rewrite /min_lxor_fin /max_lxor_fin /split_fin.
    case: (Z.ltb_spec b 0) => Hb0; first by apply: covers_lxor_r; lia.
    case: (Z.leb_spec 0 a) => Ha0; first by apply: covers_lxor_r; lia.
    apply: (covers_split _ _ _ _ _ _ _
              (collecting_split0_l Z.lxor a b
                 (γ[itv] (WithTop.NotTop c, WithTop.NotTop d))
                 ltac:(lia) ltac:(lia)));
      apply: covers_lxor_r; lia.
  Qed.

End Signed_lxor.

(** * Infinite bounds for [Z.lxor]: the [Top] side.

    The rule has four disjuncts where [Z.lor]'s had three, and it is a
    different rule, because the sign behaviour is different. [x ^ y] runs to
    [+∞] when the two operands have the *same* sign and one of them runs away,
    and to [-∞] when their signs *differ* — whereas [x | y] is capped at [-1]
    by any negative operand. So [lxor_high_top] and [lxor_low_top] are the same
    table with [itv_nnb] and [itv_negb] exchanged, and each is driven by one of
    two additive bounds. Both rules were brute-forced before any of this was
    written: 0 mismatches over all 1849 pairs of intervals with bounds in
    [[-3,3]] and [Top]. *)

Section Lxor_unbounded.

  Lemma collecting_lxor_comm (S2 S1 : ℘ Z) :
    collecting_binary_forward Z.lxor S2 S1
    ⊆⊇ collecting_binary_forward Z.lxor S1 S2.
  Proof.
    split=> w; unfold_set => -[e2 [e1 [H2 [H1 Hz]]]]; exists e1, e2;
      (split; first exact H1); (split; first exact H2);
      by rewrite Z.lxor_comm.
  Qed.

  Lemma collecting_lxor_mem (S2 S1 : ℘ Z) (x y : Z) :
    x ∈ S2 -> y ∈ S1 -> Z.lxor x y ∈ collecting_binary_forward Z.lxor S2 S1.
  Proof. move=> H2 H1. unfold_set. by exists x, y. Qed.

  (** ** The four additive bounds, one per sign pattern and direction. *)

  (** Same sign, non-negative: complementing nothing, [x - y <= x ^ y]. *)
  Lemma lxor_ge_sub_neg (x y : Z) : x < 0 -> y < 0 -> y - x <= Z.lxor x y.
  Proof.
    move=> Hx Hy.
    have H1 : 0 <= Z.lnot x by rewrite Zlnot_alt; lia.
    have H2 : 0 <= Z.lnot y by rewrite Zlnot_alt; lia.
    have := lxor_ge_sub (Z.lnot x) (Z.lnot y) H1 H2.
    rewrite lxor_lnot_lnot !Zlnot_alt. lia.
  Qed.

  (** Mixed signs, driven from below by the negative operand. *)
  Lemma lxor_le_neg_nonneg (x y : Z) : x < 0 -> 0 <= y -> Z.lxor x y <= x + y.
  Proof.
    move=> Hx Hy.
    have H1 : 0 <= Z.lnot x by rewrite Zlnot_alt; lia.
    have := lxor_ge_sub (Z.lnot x) y H1 Hy.
    have Hb : Z.lxor x y = Z.lnot (Z.lxor (Z.lnot x) y)
      by rewrite lxor_lnot_l Zlnot_involutive.
    move: Hb. rewrite !Zlnot_alt. lia.
  Qed.

  (** Mixed signs, driven from below by the non-negative one. *)
  Lemma lxor_le_nonneg_neg (x y : Z) : 0 <= x -> y < 0 -> Z.lxor x y <= -2 - x - y.
  Proof.
    move=> Hx Hy.
    have H1 : 0 <= Z.lnot y by rewrite Zlnot_alt; lia.
    have := lxor_ge_sub x (Z.lnot y) Hx H1.
    have Hb : Z.lxor x y = Z.lnot (Z.lxor x (Z.lnot y))
      by rewrite lxor_lnot_r Zlnot_involutive.
    move: Hb. rewrite !Zlnot_alt. lia.
  Qed.

  (** ** The four unboundedness witnesses. In each, the *first* interval is the
      one that runs away and the second supplies a value of the right sign. *)

  Lemma lxor_unbounded_above_nn (i1 i2 : interval) :
    (forall M, exists x, x ∈ γ[itv] i1 /\ M < x) ->
    (exists y, y ∈ γ[itv] i2 /\ 0 <= y) ->
    forall M, exists c,
      c ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ M < c.
  Proof.
    move=> H1 [y [Hy Hy0]] M.
    have [x [Hx Hxgt]] := H1 (Z.max (M + y) 0).
    exists (Z.lxor x y). split; first exact: collecting_lxor_mem.
    have := lxor_ge_sub x y ltac:(lia) Hy0. lia.
  Qed.

  Lemma lxor_unbounded_above_neg (i1 i2 : interval) :
    (forall M, exists x, x ∈ γ[itv] i1 /\ x < M) ->
    (exists y, y ∈ γ[itv] i2 /\ y < 0) ->
    forall M, exists c,
      c ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ M < c.
  Proof.
    move=> H1 [y [Hy Hy0]] M.
    have [x [Hx Hxlt]] := H1 (Z.min (y - M) 0).
    exists (Z.lxor x y). split; first exact: collecting_lxor_mem.
    have := lxor_ge_sub_neg x y ltac:(lia) Hy0. lia.
  Qed.

  Lemma lxor_unbounded_below_hi (i1 i2 : interval) :
    (forall M, exists x, x ∈ γ[itv] i1 /\ M < x) ->
    (exists y, y ∈ γ[itv] i2 /\ y < 0) ->
    forall M, exists c,
      c ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ c < M.
  Proof.
    move=> H1 [y [Hy Hy0]] M.
    have [x [Hx Hxgt]] := H1 (Z.max (-2 - y - M) 0).
    exists (Z.lxor x y). split; first exact: collecting_lxor_mem.
    have := lxor_le_nonneg_neg x y ltac:(lia) Hy0. lia.
  Qed.

  Lemma lxor_unbounded_below_lo (i1 i2 : interval) :
    (forall M, exists x, x ∈ γ[itv] i1 /\ x < M) ->
    (exists y, y ∈ γ[itv] i2 /\ 0 <= y) ->
    forall M, exists c,
      c ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ c < M.
  Proof.
    move=> H1 [y [Hy Hy0]] M.
    have [x [Hx Hxlt]] := H1 (Z.min (M - y) 0).
    exists (Z.lxor x y). split; first exact: collecting_lxor_mem.
    have := lxor_le_neg_nonneg x y ltac:(lia) Hy0. lia.
  Qed.

  (** ** Reading the flags. *)

  Lemma itv_neg_witness (i : interval) :
    non_bottom i -> itv_negb i -> exists y, y ∈ γ[itv] i /\ y < 0.
  Proof.
    rewrite /itv_negb. case: i => [[|u] [|v]] /= Hnb Hng.
    - exists (-1). split; last lia. by unfold_set.
    - exists (Z.min v (-1)). split; last lia. unfold_set; simpl; lia.
    - move: Hng => /Z.ltb_lt Hu. exists u. split; last lia.
      unfold_set; simpl; lia.
    - move: Hng => /Z.ltb_lt Hu. exists u. split; last lia.
      unfold_set; simpl; lia.
  Qed.

  Lemma itv_negb_of_neg_mem (i : interval) (x : Z) :
    x ∈ γ[itv] i -> x < 0 -> itv_negb i.
  Proof.
    rewrite /itv_negb. case: i => [[|u] h] //= Hx Hx0.
    apply/Z.ltb_lt. have := gamma_itv_low u h x Hx. lia.
  Qed.

  Lemma lxor_high_unbounded (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 -> lxor_high_top i2 i1 ->
    forall M, exists z,
      z ∈ collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1) /\ M < z.
  Proof.
    rewrite /lxor_high_top => Hnb2 Hnb1 Ht M.
    have Hswap : forall z,
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) ->
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1)
      by move=> z Hz; exact: (proj1 (collecting_lxor_comm _ _) z Hz).
    case/orP: Ht => [/orP [/orP [/andP [Ht2 Hn1] | /andP [Ht1 Hn2]]
                           | /andP [Ht2 Hg1]] | /andP [Ht1 Hg2]].
    - apply: lxor_unbounded_above_nn;
        [by move=> M'; exact: itv_hi_top_unbounded | exact: itv_nn_witness].
    - have [z [Hz HM]] : exists z,
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ M < z.
      { apply: lxor_unbounded_above_nn;
          [by move=> M'; exact: itv_hi_top_unbounded | exact: itv_nn_witness]. }
      exists z. split=> //. exact: Hswap.
    - apply: lxor_unbounded_above_neg;
        [by move=> M'; exact: itv_lo_top_unbounded | exact: itv_neg_witness].
    - have [z [Hz HM]] : exists z,
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ M < z.
      { apply: lxor_unbounded_above_neg;
          [by move=> M'; exact: itv_lo_top_unbounded | exact: itv_neg_witness]. }
      exists z. split=> //. exact: Hswap.
  Qed.

  Lemma lxor_low_unbounded (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 -> lxor_low_top i2 i1 ->
    forall M, exists z,
      z ∈ collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1) /\ z < M.
  Proof.
    rewrite /lxor_low_top => Hnb2 Hnb1 Ht M.
    have Hswap : forall z,
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) ->
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1)
      by move=> z Hz; exact: (proj1 (collecting_lxor_comm _ _) z Hz).
    case/orP: Ht => [/orP [/orP [/andP [Ht2 Hg1] | /andP [Ht1 Hg2]]
                           | /andP [Ht2 Hn1]] | /andP [Ht1 Hn2]].
    - apply: lxor_unbounded_below_hi;
        [by move=> M'; exact: itv_hi_top_unbounded | exact: itv_neg_witness].
    - have [z [Hz HM]] : exists z,
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ z < M.
      { apply: lxor_unbounded_below_hi;
          [by move=> M'; exact: itv_hi_top_unbounded | exact: itv_neg_witness]. }
      exists z. split=> //. exact: Hswap.
    - apply: lxor_unbounded_below_lo;
        [by move=> M'; exact: itv_lo_top_unbounded | exact: itv_nn_witness].
    - have [z [Hz HM]] : exists z,
        z ∈ collecting_binary_forward Z.lxor (γ[itv] i1) (γ[itv] i2) /\ z < M.
      { apply: lxor_unbounded_below_lo;
          [by move=> M'; exact: itv_lo_top_unbounded | exact: itv_nn_witness]. }
      exists z. split=> //. exact: Hswap.
  Qed.

End Lxor_unbounded.

(** * Cofinality of the truncation for [Z.lxor].

    When a component is not [Top], every value the image reaches is matched or
    beaten by one reached inside the truncation, so [lubtop_cofinal] /
    [glbtop_cofinal] transport the finite answer. The witnesses are the new
    part, and the split between them is the opposite of [Z.lor]'s:

    - for the *maximum*, the same-sign pairs are already inside the truncation
      (the flags force the relevant bounds finite) and the mixed ones need
      witnesses — the result is negative there, and the corner
      [(-2^(p+1), 2^(p+1)-1)] reaches the trivial cap [-1];
    - for the *minimum* it is the other way round: the mixed pairs are already
      inside, and the same-sign ones need a witness, which is either the
      opposite corner of the window or a value paired with *itself*, where
      [Z.lxor_nilpotent] gives [0].

    Every value comparison below is one of the window lemmas of
    [Section Lxor_bits], i.e. a comparison of quotients by [2^(p+1)]. *)

Section Lxor_cofinal.

  Lemma itv_negb_false_lo (p : InBits.t) (i : interval) :
    itv_negb i = false ->
    bound_topb (fst i) = false /\ 0 <= trunc_lo p (fst i).
  Proof.
    rewrite /itv_negb /bound_topb /trunc_lo.
    case: (fst i) => [|u] //= /Z.ltb_ge Hu. by split.
  Qed.

  Lemma lxor_window_lt_pow2 (k u v : Z) : 0 <= k ->
    -2^k <= u < 2^k -> 0 <= v < 2^k -> Z.lxor u v < 2^k.
  Proof.
    move=> Hk Hu Hv. have Hp := pow2_pos k Hk.
    case: (Z.lt_ge_cases u 0) => Hu0.
    - have := lxor_neg_mixed u v Hu0 ltac:(lia). lia.
    - have := lxor_lt_pow2 k u v Hk ltac:(lia) Hv. lia.
  Qed.

  (** ** Above: the mixed-sign witnesses. No flag hypothesis is needed — the
      result is negative, and whichever operand escapes the window, the
      corresponding corner of the truncation dominates it. *)
  Lemma lxor_max_cofinal_mixed (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 -> x < 0 -> 0 <= y ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lxor x y <= Z.lxor xw yw.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hx Hy Hx0 Hy0.
    have Hpp := ZInBits.pow2_pos p.
    have Hpp1 := ZInBits.pow2_pos (InBits.succ p).
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    have Hxhi := neg_le_trunc_hi p i2 x Hx Hx0.
    have Hylo := nonneg_ge_trunc_lo p i1 y Hy Hy0.
    have Hmix : Z.lxor x y < 0 by apply: lxor_neg_mixed.
    case: (Z_lt_le_dec x (trunc_lo p (fst i2))) => Hxlo.
    - have Ht2 : bound_topb (fst i2)
        by case E: (bound_topb (fst i2)) => //;
           have := mem_ge_trunc_lo p i2 x E Hx; lia.
      have Hlo2 := trunc_lo_top p i2 Ht2.
      case: (Z_lt_le_dec (trunc_hi p (snd i1)) y) => Hyhi.
      + (* both run past the window: the two corners reach the cap [-1] *)
        have Ht1 : bound_topb (snd i1)
          by case E: (bound_topb (snd i1)) => //;
             have := mem_le_trunc_hi p i1 y E Hy; lia.
        have Hhi1 := trunc_hi_top p i1 Ht1.
        exists (trunc_lo p (fst i2)), (trunc_hi p (snd i1)).
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        rewrite Hlo2 Hhi1 !ZInBits.pow2E (lxor_ones_m1 (InBits.to_Z (InBits.succ p))). lia.
      + (* only [x] escapes, below: it drags the result under [-2^(p+1)] *)
        exists (trunc_lo p (fst i2)), y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        have H1 : Z.lxor x y < - ZInBits.pow2 (InBits.succ p)
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_lt_neg_pow2; [lia | lia | lia].
        have H2 : - ZInBits.pow2 (InBits.succ p) <= Z.lxor (trunc_lo p (fst i2)) y
          by rewrite Hlo2; have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_ge_neg_pow2; lia.
        lia.
    - case: (Z_lt_le_dec (trunc_hi p (snd i1)) y) => Hyhi.
      + (* only [y] escapes, above: same conclusion, other operand *)
        have Ht1 : bound_topb (snd i1)
          by case E: (bound_topb (snd i1)) => //;
             have := mem_le_trunc_hi p i1 y E Hy; lia.
        have Hhi1 := trunc_hi_top p i1 Ht1.
        exists x, (trunc_hi p (snd i1)).
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        have H1 : Z.lxor x y < - ZInBits.pow2 (InBits.succ p)
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_neg_window_ge; [lia | lia | lia].
        have H2 : - ZInBits.pow2 (InBits.succ p) <= Z.lxor x (trunc_hi p (snd i1))
          by rewrite Hhi1; have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_ge_neg_pow2; lia.
        lia.
      + exists x, y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        lia.
  Qed.

  Lemma lxor_max_cofinal (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    lxor_high_top i2 i1 = false ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 ->
    exists z, z ∈ collecting_binary_forward Z.lxor
                   (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
              /\ Z.lxor x y <= z.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hhigh Hx Hy.
    move: Hhigh; rewrite /lxor_high_top => Hhigh.
    have [Hor3 H4] := orb_false_elim _ _ Hhigh.
    have [Hor2 H3] := orb_false_elim _ _ Hor3.
    have [H1 H2] := orb_false_elim _ _ Hor2.
    have Hpair : forall xw yw, xw ∈ γ[itv] (trunc_itv p i2) ->
                 yw ∈ γ[itv] (trunc_itv p i1) -> Z.lxor x y <= Z.lxor xw yw ->
                 exists z, z ∈ collecting_binary_forward Z.lxor
                                (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
                           /\ Z.lxor x y <= z.
    { move=> xw yw Hxw Hyw Hle.
      exists (Z.lxor xw yw). split=> //. exact: collecting_lxor_mem. }
    case: (Z_lt_le_dec x 0) => Hx0; case: (Z_lt_le_dec y 0) => Hy0.
    - (* both negative: bounded above forces both *lower* bounds finite *)
      have Hg2 := itv_negb_of_neg_mem i2 x Hx Hx0.
      have Hg1 := itv_negb_of_neg_mem i1 y Hy Hy0.
      have Ht2 : bound_topb (fst i2) = false
        by move: H3; case: (bound_topb (fst i2)) => //; rewrite Hg1.
      have Ht1 : bound_topb (fst i1) = false
        by move: H4; case: (bound_topb (fst i1)) => //; rewrite Hg2.
      apply: (Hpair x y); last lia.
      + apply: mem_trunc; [exact: mem_ge_trunc_lo | exact: neg_le_trunc_hi].
      + apply: mem_trunc; [exact: mem_ge_trunc_lo | exact: neg_le_trunc_hi].
    - (* [x] negative, [y] not *)
      have [xw [yw [Hxw [Hyw Hle]]]] :=
        lxor_max_cofinal_mixed p i2 i1 x y Hnb2 Hnb1 Hf2 Hf1 Hx Hy Hx0
          ltac:(lia).
      exact: (Hpair xw yw).
    - (* [y] negative, [x] not: the same lemma with the operands swapped *)
      have [yw [xw [Hyw [Hxw Hle]]]] :=
        lxor_max_cofinal_mixed p i1 i2 y x Hnb1 Hnb2 Hf1 Hf2 Hy Hx Hy0
          ltac:(lia).
      apply: (Hpair xw yw) => //.
      by rewrite (Z.lxor_comm x y) (Z.lxor_comm xw yw).
    - (* both non-negative: bounded above forces both upper bounds finite *)
      have Hn2 := itv_nnb_of_nonneg_mem i2 x Hx ltac:(lia).
      have Hn1 := itv_nnb_of_nonneg_mem i1 y Hy ltac:(lia).
      have Ht2 : bound_topb (snd i2) = false
        by move: H1; case: (bound_topb (snd i2)) => //; rewrite Hn1.
      have Ht1 : bound_topb (snd i1) = false
        by move: H2; case: (bound_topb (snd i1)) => //; rewrite Hn2.
      apply: (Hpair x y); last lia.
      + apply: mem_trunc; [exact: nonneg_ge_trunc_lo | exact: mem_le_trunc_hi].
      + apply: mem_trunc; [exact: nonneg_ge_trunc_lo | exact: mem_le_trunc_hi].
  Qed.

  (** ** Below: the same-sign witnesses.

      Here both operands are on the same side, so the result is non-negative
      and an operand running away only pushes it *up*. Anything inside the
      window beats it — and when both run away, a value paired with itself
      gives [0]. *)
  Lemma lxor_min_cofinal_nonneg (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    (bound_topb (fst i2) -> itv_nnb i1 = false) ->
    (bound_topb (fst i1) -> itv_nnb i2 = false) ->
    (bound_topb (snd i2) -> itv_negb i1 = false) ->
    (bound_topb (snd i1) -> itv_negb i2 = false) ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 -> 0 <= x -> 0 <= y ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lxor xw yw <= Z.lxor x y.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hk1 Hk2 Hk3 Hk4 Hx Hy Hx0 Hy0.
    have Hpp := ZInBits.pow2_pos p.
    have Hpp1 := ZInBits.pow2_pos (InBits.succ p).
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    have Hnn2 := itv_nnb_of_nonneg_mem i2 x Hx Hx0.
    have Hnn1 := itv_nnb_of_nonneg_mem i1 y Hy Hy0.
    have Hlo2 : bound_topb (fst i2) = false
      by case E: (bound_topb (fst i2)) => //; move: (Hk1 E); rewrite Hnn1.
    have Hlo1 : bound_topb (fst i1) = false
      by case E: (bound_topb (fst i1)) => //; move: (Hk2 E); rewrite Hnn2.
    have Hxa := mem_ge_trunc_lo p i2 x Hlo2 Hx.
    have Hyc := mem_ge_trunc_lo p i1 y Hlo1 Hy.
    have Hnnx : 0 <= Z.lxor x y by rewrite Z.lxor_nonneg; lia.
    case: (Z_lt_le_dec (trunc_hi p (snd i2)) x) => Hxb.
    - have Ht2 : bound_topb (snd i2)
        by case E: (bound_topb (snd i2)) => //;
           have := mem_le_trunc_hi p i2 x E Hx; lia.
      have [Hf1lo Hf1nn] := itv_negb_false_lo p i1 (Hk3 Ht2).
      have Hhi2 := trunc_hi_top p i2 Ht2.
      case: (Z_lt_le_dec (trunc_hi p (snd i1)) y) => Hyd.
      + (* both escape above: pair a value with itself, and [Z.lxor] is [0] *)
        have Ht1 : bound_topb (snd i1)
          by case E: (bound_topb (snd i1)) => //;
             have := mem_le_trunc_hi p i1 y E Hy; lia.
        have [Hf2lo Hf2nn] := itv_negb_false_lo p i2 (Hk4 Ht1).
        have Hhi1 := trunc_hi_top p i1 Ht1.
        have Hg2 := trunc_lo_fit p i2 Hf2 Hf2lo.
        have Hg1 := trunc_lo_fit p i1 Hf1 Hf1lo.
        exists (Z.max (trunc_lo p (fst i2)) (trunc_lo p (fst i1))),
               (Z.max (trunc_lo p (fst i2)) (trunc_lo p (fst i1))).
        split; first by apply: mem_trunc; rewrite ?Hhi2; lia.
        split; first by apply: mem_trunc; rewrite ?Hhi1; lia.
        rewrite Z.lxor_nilpotent. lia.
      + (* only [x] escapes: the bottom of its truncation stays in the window *)
        exists (trunc_lo p (fst i2)), y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        have H1 : ZInBits.pow2 (InBits.succ p) <= Z.lxor x y
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_ge_pow2; [lia | lia | lia].
        have H2 : Z.lxor (trunc_lo p (fst i2)) y < ZInBits.pow2 (InBits.succ p)
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_window_lt_pow2; lia.
        lia.
    - case: (Z_lt_le_dec (trunc_hi p (snd i1)) y) => Hyd.
      + have Ht1 : bound_topb (snd i1)
          by case E: (bound_topb (snd i1)) => //;
             have := mem_le_trunc_hi p i1 y E Hy; lia.
        have [Hf2lo Hf2nn] := itv_negb_false_lo p i2 (Hk4 Ht1).
        have Hhi1 := trunc_hi_top p i1 Ht1.
        exists x, (trunc_lo p (fst i1)).
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        have H1 : ZInBits.pow2 (InBits.succ p) <= Z.lxor y x
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_ge_pow2; [lia | lia | lia].
        have H2 : Z.lxor (trunc_lo p (fst i1)) x < ZInBits.pow2 (InBits.succ p)
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_window_lt_pow2; lia.
        rewrite (Z.lxor_comm x (trunc_lo p (fst i1))).
        move: H1; rewrite (Z.lxor_comm y x). lia.
      + exists x, y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        lia.
  Qed.

  Lemma lxor_min_cofinal_neg (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    (bound_topb (snd i2) -> itv_negb i1 = false) ->
    (bound_topb (snd i1) -> itv_negb i2 = false) ->
    (bound_topb (fst i2) -> itv_nnb i1 = false) ->
    (bound_topb (fst i1) -> itv_nnb i2 = false) ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 -> x < 0 -> y < 0 ->
    exists xw yw, xw ∈ γ[itv] (trunc_itv p i2) /\ yw ∈ γ[itv] (trunc_itv p i1)
                  /\ Z.lxor xw yw <= Z.lxor x y.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hk1 Hk2 Hk3 Hk4 Hx Hy Hx0 Hy0.
    have Hpp := ZInBits.pow2_pos p.
    have Hpp1 := ZInBits.pow2_pos (InBits.succ p).
    have Hps := pow2S p.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    have Hg2 := itv_negb_of_neg_mem i2 x Hx Hx0.
    have Hg1 := itv_negb_of_neg_mem i1 y Hy Hy0.
    have Hhi2 : bound_topb (snd i2) = false
      by case E: (bound_topb (snd i2)) => //; move: (Hk1 E); rewrite Hg1.
    have Hhi1 : bound_topb (snd i1) = false
      by case E: (bound_topb (snd i1)) => //; move: (Hk2 E); rewrite Hg2.
    have Hxb := mem_le_trunc_hi p i2 x Hhi2 Hx.
    have Hyd := mem_le_trunc_hi p i1 y Hhi1 Hy.
    have Hnnx := lxor_nonneg_same x y Hx0 Hy0.
    case: (Z_lt_le_dec x (trunc_lo p (fst i2))) => Hxa.
    - have Ht2 : bound_topb (fst i2)
        by case E: (bound_topb (fst i2)) => //;
           have := mem_ge_trunc_lo p i2 x E Hx; lia.
      have [Hf1hi Hf1neg] := itv_nnb_false_hi p i1 (Hk3 Ht2).
      have Hlo2 := trunc_lo_top p i2 Ht2.
      case: (Z_lt_le_dec y (trunc_lo p (fst i1))) => Hyc.
      + have Ht1 : bound_topb (fst i1)
          by case E: (bound_topb (fst i1)) => //;
             have := mem_ge_trunc_lo p i1 y E Hy; lia.
        have [Hf2hi Hf2neg] := itv_nnb_false_hi p i2 (Hk4 Ht1).
        have Hlo1 := trunc_lo_top p i1 Ht1.
        have Hj2 := trunc_hi_fit p i2 Hf2 Hf2hi.
        have Hj1 := trunc_hi_fit p i1 Hf1 Hf1hi.
        exists (Z.min (trunc_hi p (snd i2)) (trunc_hi p (snd i1))),
               (Z.min (trunc_hi p (snd i2)) (trunc_hi p (snd i1))).
        split; first by apply: mem_trunc; rewrite ?Hlo2; lia.
        split; first by apply: mem_trunc; rewrite ?Hlo1; lia.
        rewrite Z.lxor_nilpotent. lia.
      + exists (trunc_lo p (fst i2)), y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        have H1 : ZInBits.pow2 (InBits.succ p) <= Z.lxor x y
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_both_neg_ge; [lia | lia | lia].
        have H2 : Z.lxor (trunc_lo p (fst i2)) y < ZInBits.pow2 (InBits.succ p)
          by rewrite Hlo2; have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_neg_window_lt; lia.
        lia.
    - case: (Z_lt_le_dec y (trunc_lo p (fst i1))) => Hyc.
      + have Ht1 : bound_topb (fst i1)
          by case E: (bound_topb (fst i1)) => //;
             have := mem_ge_trunc_lo p i1 y E Hy; lia.
        have [Hf2hi Hf2neg] := itv_nnb_false_hi p i2 (Hk4 Ht1).
        have Hlo1 := trunc_lo_top p i1 Ht1.
        exists x, (trunc_lo p (fst i1)).
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        have H1 : ZInBits.pow2 (InBits.succ p) <= Z.lxor y x
          by have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_both_neg_ge; [lia | lia | lia].
        have H2 : Z.lxor (trunc_lo p (fst i1)) x < ZInBits.pow2 (InBits.succ p)
          by rewrite Hlo1; have Hpe0 := ZInBits.pow2E p; have Hpe1 := ZInBits.pow2E (InBits.succ p); apply: lxor_neg_window_lt; lia.
        rewrite (Z.lxor_comm x (trunc_lo p (fst i1))).
        move: H1; rewrite (Z.lxor_comm y x). lia.
      + exists x, y.
        split; first by apply: mem_trunc; lia.
        split; first by apply: mem_trunc; lia.
        lia.
  Qed.

  Lemma lxor_min_cofinal (p : InBits.t) (i2 i1 : interval) (x y : Z) :
    non_bottom i2 -> non_bottom i1 ->
    bounds_fit p i2 -> bounds_fit p i1 ->
    lxor_low_top i2 i1 = false ->
    x ∈ γ[itv] i2 -> y ∈ γ[itv] i1 ->
    exists z, z ∈ collecting_binary_forward Z.lxor
                   (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
              /\ z <= Z.lxor x y.
  Proof.
    move=> Hnb2 Hnb1 Hf2 Hf1 Hlow Hx Hy.
    move: Hlow; rewrite /lxor_low_top => Hlow.
    have [Hor3 L4] := orb_false_elim _ _ Hlow.
    have [Hor2 L3] := orb_false_elim _ _ Hor3.
    have [L1 L2] := orb_false_elim _ _ Hor2.
    have K1 : bound_topb (snd i2) -> itv_negb i1 = false
      by move=> E; move: L1; rewrite E andTb.
    have K2 : bound_topb (snd i1) -> itv_negb i2 = false
      by move=> E; move: L2; rewrite E andTb.
    have K3 : bound_topb (fst i2) -> itv_nnb i1 = false
      by move=> E; move: L3; rewrite E andTb.
    have K4 : bound_topb (fst i1) -> itv_nnb i2 = false
      by move=> E; move: L4; rewrite E andTb.
    have Hpair : forall xw yw, xw ∈ γ[itv] (trunc_itv p i2) ->
                 yw ∈ γ[itv] (trunc_itv p i1) -> Z.lxor xw yw <= Z.lxor x y ->
                 exists z, z ∈ collecting_binary_forward Z.lxor
                                (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
                           /\ z <= Z.lxor x y.
    { move=> xw yw Hxw Hyw Hle.
      exists (Z.lxor xw yw). split=> //. exact: collecting_lxor_mem. }
    case: (Z_lt_le_dec x 0) => Hx0; case: (Z_lt_le_dec y 0) => Hy0.
    - have [xw [yw [Hxw [Hyw Hle]]]] :=
        lxor_min_cofinal_neg p i2 i1 x y Hnb2 Hnb1 Hf2 Hf1 K1 K2 K3 K4
          Hx Hy Hx0 Hy0.
      exact: (Hpair xw yw).
    - (* mixed signs: bounded below forces exactly the bounds [x] and [y] need *)
      have Hg2 := itv_negb_of_neg_mem i2 x Hx Hx0.
      have Hn1 := itv_nnb_of_nonneg_mem i1 y Hy ltac:(lia).
      have Ht2 : bound_topb (fst i2) = false
        by case E: (bound_topb (fst i2)) => //; move: (K3 E); rewrite Hn1.
      have Ht1 : bound_topb (snd i1) = false
        by case E: (bound_topb (snd i1)) => //; move: (K2 E); rewrite Hg2.
      apply: (Hpair x y); last lia.
      + apply: mem_trunc; [exact: mem_ge_trunc_lo | exact: neg_le_trunc_hi].
      + apply: mem_trunc; [apply: nonneg_ge_trunc_lo => //; lia
                          | exact: mem_le_trunc_hi].
    - have Hn2 := itv_nnb_of_nonneg_mem i2 x Hx ltac:(lia).
      have Hg1 := itv_negb_of_neg_mem i1 y Hy Hy0.
      have Ht1 : bound_topb (fst i1) = false
        by case E: (bound_topb (fst i1)) => //; move: (K4 E); rewrite Hn2.
      have Ht2 : bound_topb (snd i2) = false
        by case E: (bound_topb (snd i2)) => //; move: (K1 E); rewrite Hg1.
      apply: (Hpair x y); last lia.
      + apply: mem_trunc; [apply: nonneg_ge_trunc_lo => //; lia
                          | exact: mem_le_trunc_hi].
      + apply: mem_trunc; [exact: mem_ge_trunc_lo | exact: neg_le_trunc_hi].
    - have [xw [yw [Hxw [Hyw Hle]]]] :=
        lxor_min_cofinal_nonneg p i2 i1 x y Hnb2 Hnb1 Hf2 Hf1 K3 K4 K1 K2
          Hx Hy ltac:(lia) ltac:(lia).
      exact: (Hpair xw yw).
  Qed.

End Lxor_cofinal.

(** * [interval_lxor]: total, and the best abstraction.

    The two components are assembled independently — [Top] where the flags say
    the image is unbounded, the truncated finite answer elsewhere — exactly as
    for [interval_lor]. [bitw_exp], [trunc_itv] and the cofinal transport are
    shared verbatim; only the flags and the witnesses were [lxor]-specific. *)

Section Interval_lxor.

  Theorem interval_lxor_is_alpha (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    IsAlpha (A:=itv) (interval_lxor i2 i1)
      (collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    have Hf2 := bitw_exp_fit_l i2 i1.
    have Hf1 := bitw_exp_fit_r i2 i1.
    set p := bitw_exp i2 i1 in Hf2 Hf1 *.
    have [[Ha2l Hab2] Hb2] := trunc_facts p i2 Hnb2 Hf2.
    have [[Hc1l Hcd1] Hd1] := trunc_facts p i1 Hnb1 Hf1.
    have Hw : InBits.add p InBits.two = InBits.succ (InBits.succ p) by lia.
    have Hfin : covers
        (min_lxor_fin (InBits.add p InBits.two) (trunc_lo p (fst i2)) (trunc_hi p (snd i2))
                            (trunc_lo p (fst i1)) (trunc_hi p (snd i1)))
        (max_lxor_fin (InBits.add p InBits.two) (trunc_lo p (fst i2)) (trunc_hi p (snd i2))
                            (trunc_lo p (fst i1)) (trunc_hi p (snd i1)))
        (collecting_binary_forward Z.lxor
           (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1)))
      by rewrite Hw; apply: covers_lxor_fin; lia.
    have Hsub : collecting_binary_forward Z.lxor
                  (γ[itv] (trunc_itv p i2)) (γ[itv] (trunc_itv p i1))
                ⊆ collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1).
    { apply: collecting_binary_forward_mono; exact: trunc_subset. }
    rewrite /interval_lxor /bitw_interval /=.
    apply: is_alpha_pair_flags.
    - case E: (lxor_low_top i2 i1).
      + apply: glbtop_top_of_unbounded. exact: lxor_low_unbounded.
      + apply: (glbtop_cofinal _ _ _ Hsub _ (covers_alpha_lo _ _ _ Hfin)).
        move=> z; unfold_set => -[e2 [e1 [H2 [H1 Hz]]]].
        have [w [Hw' Hle]] :=
          lxor_min_cofinal p i2 i1 e2 e1 Hnb2 Hnb1 Hf2 Hf1 E H2 H1.
        exists w. split=> //. lia.
    - case E: (lxor_high_top i2 i1).
      + apply: lubtop_top_of_unbounded. exact: lxor_high_unbounded.
      + apply: (lubtop_cofinal _ _ _ Hsub _ (covers_alpha_hi _ _ _ Hfin)).
        move=> z; unfold_set => -[e2 [e1 [H2 [H1 Hz]]]].
        have [w [Hw' Hle]] :=
          lxor_max_cofinal p i2 i1 e2 e1 Hnb2 Hnb1 Hf2 Hf1 E H2 H1.
        exists w. split=> //. lia.
  Qed.

  (** The headline. As for [lor] and [land], [binary_best itv itv itv] is out
      of reach and not for want of precision: a bottom operand makes the image
      empty, and [itv] has no least element. *)
  Theorem interval_lxor_best (i2 i1 : interval) :
    non_bottom i2 -> non_bottom i1 ->
    BestAbstraction (A:=itv) (interval_lxor i2 i1)
      (collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1)).
  Proof.
    move=> Hnb2 Hnb1.
    apply: is_alpha_is_best_abstraction. exact: interval_lxor_is_alpha.
  Qed.

  Lemma interval_lxor_sound :
    binary_overapproximation itv itv itv interval_lxor
      (collecting_binary_forward Z.lxor).
  Proof.
    overapproximation_proof.
    have Hnb2 : non_bottom a2 by apply/non_bottom_non_empty; exists c2.
    have Hnb1 : non_bottom a1 by apply/non_bottom_non_empty; exists c1.
    have HB := interval_lxor_best a2 a1 Hnb2 Hnb1.
    apply: best_abstraction_overapproximates.
    unfold_set. by exists c2, c1.
  Qed.

  Definition nb_interval_lxor :=
    non_bottom_lift_total_binary interval_lxor Z.lxor (Hsound:=interval_lxor_sound).

  Theorem nb_interval_lxor_best :
    binary_best nbitv nbitv nbitv nb_interval_lxor (collecting_binary_forward Z.lxor).
  Proof.
    move=> [j2 P2] [j1 P1].
    have [Hover Hopt] :=
      proj1 (best_abstraction_iff _ _) (interval_lxor_best j2 j1 P2 P1).
    apply/best_abstraction_iff. split; first exact: Hover.
    by move=> [a' Pa'] Ha'; apply: (Hopt a').
  Qed.

End Interval_lxor.

(** * The two notions that are *not* available for [Z.lxor] either.

    Same two obstructions as for [Z.lor], with witnesses found by brute force
    rather than adapted: the arguments carry but the smallest witnesses differ.
    Both are recorded so that no one spends a session chasing a strengthening
    that cannot exist. *)

Section Lxor_notions.

(** ** Exactness. [γ([0,2]) ^ γ([1,1])] is [{0,1,3}] — the [2] is missing. *)

Example lxor_image_not_representable :
  ~ (exists i : interval,
        ExactlyRepresents (A:=itv) i
          (collecting_binary_forward Z.lxor
             (γ[itv] (WithTop.NotTop 0, WithTop.NotTop 2))
             (γ[itv] (WithTop.NotTop 1, WithTop.NotTop 1)))).
Proof.
  move=> [i Hi]. move: Hi; rewrite /ExactlyRepresents => -[Hfwd Hbwd].
  (* [0 = 1^1] and [3 = 2^1] are both in the image, hence in [γ i]. *)
  have H0 : (0:Z) ∈ γ[itv] i
    by apply: Hbwd; unfold_set; exists 1, 1; repeat split; unfold_set; simpl; lia.
  have H3 : (3:Z) ∈ γ[itv] i
    by apply: Hbwd; unfold_set; exists 2, 1; repeat split; unfold_set; simpl; lia.
  (* [γ i] is an interval, so it must also contain [2]. *)
  have H2 : (2:Z) ∈ γ[itv] i
    by apply: (itv_convex i 0 3 2 H0 H3); lia.
  (* But nothing in the image is [2]: [0^1 = 1], [1^1 = 0], [2^1 = 3]. *)
  move: (Hfwd _ H2); unfold_set => -[c2 [c1 [Hc2 [Hc1 Heq]]]].
  move: Hc2 Hc1; unfold_set; simpl => Hc2 Hc1.
  have Hc1' : c1 = 1 by lia.
  rewrite Hc1' in Heq.
  have Hcase : c2 = 0 \/ c2 = 1 \/ c2 = 2 by lia.
  move: Hcase => [Hc|[Hc|Hc]]; rewrite Hc in Heq; compute in Heq; discriminate.
Qed.

(** ** α-completeness. Both operand pairs abstract to [[0,2]] and [[1,1]], but
    [{0,2} ^ {1} = {1,3}] while [γ([0,2]) ^ γ([1,1]) = {0,1,3}]. So [α] of the
    image is not a function of the operands' [α]s, and *no* interval-valued
    transfer function can be α-complete for [Z.lxor]. *)

Local Definition X2 : ℘ Z := {[ z | z = 0 \/ z = 2 ]}.
Local Definition X1 : ℘ Z := {[ z | z = 1 ]}.
Local Definition Jw : interval := (WithTop.NotTop 1, WithTop.NotTop 3).

Local Lemma alpha_X2 : IsAlpha (A:=itv) (WithTop.NotTop 0, WithTop.NotTop 2) X2.
Proof. apply: is_alpha_itv_attained; rewrite /X2; unfold_set; lia. Qed.

Local Lemma alpha_X1 : IsAlpha (A:=itv) (WithTop.NotTop 1, WithTop.NotTop 1) X1.
Proof. apply: is_alpha_itv_attained; rewrite /X1; unfold_set; lia. Qed.

Local Lemma alpha_h2 :
  IsAlpha (A:=itv) (WithTop.NotTop 0, WithTop.NotTop 2)
    (γ[itv] (WithTop.NotTop 0, WithTop.NotTop 2)).
Proof. apply: is_alpha_itv_attained; unfold_set; simpl; lia. Qed.

Local Lemma alpha_h1 :
  IsAlpha (A:=itv) (WithTop.NotTop 1, WithTop.NotTop 1)
    (γ[itv] (WithTop.NotTop 1, WithTop.NotTop 1)).
Proof. apply: is_alpha_itv_attained; unfold_set; simpl; lia. Qed.

Local Lemma image_X_is_13 :
  collecting_binary_forward Z.lxor X2 X1 ⊆⊇ {[ z | z = 1 \/ z = 3 ]}.
Proof.
  unfold_set_equiv => c; unfold_set; split.
  - move=> [c2 [c1 [Hc2 [Hc1 Heq]]]].
    move: Hc2 Hc1; rewrite /X2 /X1; unfold_set => Hc2 Hc1.
    rewrite Hc1 in Heq.
    by move: Hc2 => [Hc2|Hc2]; rewrite Hc2 in Heq; rewrite -Heq; [left|right].
  - move=> [->|->].
    + exists 0, 1. rewrite /X2 /X1; unfold_set.
      split; [by left | by split].
    + exists 2, 1. rewrite /X2 /X1; unfold_set.
      split; [by right | by split].
Qed.

Example interval_lxor_no_alpha_complete_transfer :
  ~ (exists f : interval -> interval -> interval,
        forall (i2 i1 : interval) (S2 S1 : ℘ Z),
          IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) i1 S1 ->
          IsAlpha (A:=itv) (f i2 i1) (collecting_binary_forward Z.lxor S2 S1)).
Proof.
  move=> [f Hf].
  set i2 := (WithTop.NotTop 0, WithTop.NotTop 2).
  set i1 := (WithTop.NotTop 1, WithTop.NotTop 1).
  (* On the finite sets the image is [{1,3}], so [f i2 i1] is its best
     abstraction, hence below [[1,3]]. *)
  have Hsmall : IsAlpha (A:=itv) (f i2 i1) {[ z | z = 1 \/ z = 3 ]}
    by apply: (is_alpha_set_equiv _ _ _ image_X_is_13);
       exact: (Hf i2 i1 X2 X1 alpha_X2 alpha_X1).
  have Hincl : {[ z | z = 1 \/ z = 3 ]} ⊆ γ[itv] Jw.
  { move=> c; unfold_set => Hc. rewrite /Jw; unfold_set; simpl; lia. }
  have Hle := proj1 (Hsmall Jw) Hincl.
  (* On the concretizations of the *same* two intervals, [f i2 i1] must
     over-approximate the image — which would now have to fit in [[1,3]]. *)
  have Hbig := Hf i2 i1 _ _ alpha_h2 alpha_h1.
  have Hsub := proj2 (Hbig Jw) Hle.
  (* It does not: [1 ^ 1 = 0]. *)
  have H0 : (0:Z) ∈ collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1)
    by unfold_set; exists 1, 1; rewrite /i2 /i1;
       repeat split; unfold_set; simpl; lia.
  by move: (Hsub _ H0); rewrite /Jw; unfold_set; simpl; lia.
Qed.

End Lxor_notions.

(** * Behavioural sanity.

    The worked examples of [BitwiseOps.v]'s header, checked by computation.
    Everything above is stated on [max_lor] / [max_land] / [max_lxor], so a
    definition that changed shape but stayed sound would still prove it; these
    pin the answers themselves. *)

(** Lowering at the first feasible bit is not enough for XOR: the answer is
    [3], not [2]. *)
Example max_lxor_box3 : max_lxor 0 3 0 3 = 3.
Proof. by vm_compute. Qed.

(** [max_lor] over [[0,4]] x [[0,4]] is [7], not [4]: the shared bit 2 is
    dropped on one side and its waste fills the low bits. Both lower bounds are
    [0], so this goes through the [max_lor_free] dispatch... *)
Example max_lor_box4_free : max_lor 0 4 0 4 = 7.
Proof. by vm_compute. Qed.

(** ... and this one, with the lower bounds off [0], goes through the scan. *)
Example max_lor_box4_scan : max_lor 1 4 1 4 = 7.
Proof. by vm_compute. Qed.

(** The [max_land] dispatch and the scan must agree on the nose — in
    particular the [D <? B] orientation, which decides *which* bound is
    lowered. [max_land_scan] proves this for all non-negative bounds; these
    check the definitions themselves, in both orders and on the [B = D] edge. *)
Example max_land_free_agrees_5_3 :
  max_land 0 5 0 3 = max_land_aux (scan_fuel 5 3) 0 5 0 3.
Proof. by vm_compute. Qed.
Example max_land_free_agrees_3_5 :
  max_land 0 3 0 5 = max_land_aux (scan_fuel 3 5) 0 3 0 5.
Proof. by vm_compute. Qed.
Example max_land_free_agrees_12_10 :
  max_land 0 12 0 10 = max_land_aux (scan_fuel 12 10) 0 12 0 10.
Proof. by vm_compute. Qed.
Example max_land_free_agrees_7_7 :
  max_land 0 7 0 7 = max_land_aux (scan_fuel 7 7) 0 7 0 7.
Proof. by vm_compute. Qed.
Example max_land_free_agrees_0_0 :
  max_land 0 0 0 0 = max_land_aux (scan_fuel 0 0) 0 0 0 0.
Proof. by vm_compute. Qed.

(** [interval_lor (-3,2) (0,2) = (-3,3)]: the left operand straddles zero, so
    its two quadrants are answered separately and joined. *)
Example interval_lor_straddle :
  interval_lor (WithTop.NotTop (-3), WithTop.NotTop 2)
               (WithTop.NotTop 0, WithTop.NotTop 2)
  = (WithTop.NotTop (-3), WithTop.NotTop 3).
Proof. by vm_compute. Qed.

(** One [Top] component: the other is still the exact finite answer. *)
Example interval_lor_one_sided :
  interval_lor (WithTop.NotTop 0, WithTop.Top)
               (WithTop.NotTop 0, WithTop.NotTop 2)
  = (WithTop.NotTop 0, WithTop.Top).
Proof. by vm_compute. Qed.

(** Both components [Top]: [bitw_interval]'s fast path, no scan at all. *)
Example interval_lxor_both_top :
  interval_lxor (WithTop.Top, WithTop.Top)
                (WithTop.NotTop 0, WithTop.NotTop 0)
  = ZInterval.itv_top.
Proof. by vm_compute. Qed.
