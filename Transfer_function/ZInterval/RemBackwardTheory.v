(* RemBackwardTheory.v - backward (refinement) transfer function for [Z.rem]
   on the ZInterval single-value abstraction.  The computational side is
   [BackwardRemOps.v]; the forward direction is [RemTheory.v].

   [Z.rem] is invertible in neither argument, so the route add, sub and lxor
   take -- meet with the forward image of the inverse -- is closed here.  What
   replaces it is a fact about a *fixed* divisor: the image
   [{c2 rem c1 | c2 in [l2,h2]}] is one or two intervals ([rem_img_pieces],
   [BackwardRemOps.v]), so a single divisor's feasibility is decidable in O(1)
   and *exactly*, holes included.  Both refinements are built on that.  The
   forward scans' [rem_min_c1] / [rem_max_c1] ([RemTheory.v]) are a parallel
   characterization of the same per-divisor image; the two developments rest
   independently on their own.

   STATUS: complete.  The witness at the shipped fuel is the [Example] at the
   end of this file. *)

From Stdlib Require Import ZArith Lia Zquot.
Require Import ssreflect ssrbool ssrfun.
From FastExtraction Require Import Fuel.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice
  BoundAbstraction AbstractionCombination BoundLattice
  autoreflect
  ZTheory
  ZInterval ZIntervalTheory
   Transfer_function.ZInterval.ZIntervalOps
   Transfer_function.ZInterval.RemOps
   Transfer_function.ZInterval.RemTheory
   Transfer_function.ZInterval.OppTheory
   Transfer_function.ZInterval.BackwardRemOps
   Transfer_function.ZInterval.BackwardInterface
   Transfer_function.ZInterval.BackwardInterfaceTheory.

Import BackwardRemOps.Private.

Open Scope Z_scope.
Generalizable All Variables.

Section Rem_backward.

(** * The per-divisor image

    Everything in this file rests on one characterization: for a positive
    divisor [c1] and a *non-negative* dividend range, the set of remainders is
    exactly the one or two intervals [rem_img_pieces] names.  The leaf is
    reached only through the two sign splits, which is what makes the
    non-negativity a fact rather than a hypothesis to carry around. *)

(** Membership in the one or two intervals.  Written as a [match] rather than
    through [fst] / [snd] so that it reduces to a plain conjunction the moment
    [rem_img_pieces] does -- which keeps every proof below a statement about
    [Z], with no projections left to unfold. *)
Definition rem_in_pieces (p : (Z * Z) * option (Z * Z)) (r : Z) : Prop :=
  match p with
  | ((a, b), None) => a <= r <= b
  | ((a, b), Some (c, d)) => (a <= r <= b) \/ (c <= r <= d)
  end.

(** The remainder is the residue: on a non-negative dividend and a positive
    divisor, truncating and flooring division agree. *)
Lemma rem_is_mod (c2 c1 : Z) : 0 <= c2 -> 0 < c1 -> Z.rem c2 c1 = c2 mod c1.
Proof. move=> H1 H2. exact: Z.rem_mod_nonneg. Qed.

(** One step of the residue walk: moving [k] up from [l2], the residue moves
    up by [k] and wraps at most once. *)
Lemma rem_shift_mod (l2 c1 k : Z) :
  0 <= l2 -> 0 < c1 -> 0 <= k < c1 ->
  (l2 + k) mod c1
  = (if (l2 mod c1) + k <? c1 then (l2 mod c1) + k else (l2 mod c1) + k - c1).
Proof.
  move=> Hl2 Hc1 Hk.
  have Ha : 0 <= l2 mod c1 < c1 by apply: Z.mod_pos_bound.
  rewrite -(Zplus_mod_idemp_l l2 k c1).
  case: (Z.ltb_spec (l2 mod c1 + k) c1) => Hlt.
  - by rewrite Z.mod_small //; lia.
  - have -> : l2 mod c1 + k = (l2 mod c1 + k - c1) + 1 * c1 by lia.
    by rewrite Z_mod_plus_full Z.mod_small //; lia.
Qed.

(** Non-emptiness of a range whose low bound is a [Z] -- the shape every leaf
    sees, the sign splits having clamped the low bounds of all three operands.
    Only the *upper* bound can still be [Top] after them, which is what keeps
    the [Top] handling to a rule per operand rather than a cascade. *)
Definition rem_ne (l2 : Z) (h2 : WithTop.with_top Z) : Prop :=
  match h2 with WithTop.Top => True | WithTop.NotTop H2 => l2 <= H2 end.

(** Building a membership at that shape.  [gamma_itv_low] / [gamma_itv_high]
    ([ZIntervalTheory.v]) read the bounds off one; this puts one together,
    with the upper bound left [Top]-tolerant so no proof below has to split on
    a bound it does not use. *)
Lemma gamma_itv_mk (l : Z) (h : WithTop.with_top Z) (c : Z) :
  l <= c -> rem_ne c h -> c ∈ γ[itv] (WithTop.NotTop l, h).
Proof.
  move=> Hl Hh. apply/itv_gammaP.
  case: h Hh => [|H] /= Hh; rewrite /glb_gammab /lub_gammab ?Bool.andb_true_r.
  - by apply/Z.leb_le.
  - by apply/andP; split; apply/Z.leb_le; lia.
Qed.

(** The upper half of a membership, in the [Top]-tolerant form the leaf
    carries it in. *)
Lemma gamma_itv_ne (l : Z) (h : WithTop.with_top Z) (c : Z) :
  c ∈ γ[itv] (WithTop.NotTop l, h) -> rem_ne c h.
Proof. case: h => [|H] Hg //. exact: (gamma_itv_high _ H c Hg). Qed.

(** The residue walk, as a closed form: [k] steps up from [l2] moves the
    residue up by [k], wrapping at most once. *)
Lemma rem_walk (l2 c1 k : Z) :
  0 <= l2 -> 0 < c1 -> 0 <= k < c1 ->
  Z.rem (l2 + k) c1
  = (if Z.rem l2 c1 + k <? c1 then Z.rem l2 c1 + k else Z.rem l2 c1 + k - c1).
Proof.
  move=> Hl2 Hc1 Hk.
  have Hae : Z.rem l2 c1 = l2 mod c1 by apply: rem_is_mod; lia.
  have Hlk : Z.rem (l2 + k) c1 = (l2 + k) mod c1 by apply: rem_is_mod; lia.
  rewrite Hlk Hae. exact: rem_shift_mod.
Qed.

(** * The characterization

    [r] is a remainder of some member of the range exactly when it lies in the
    pieces.  Everything else in this file is a corollary of this. *)
Theorem rem_img_pieces_spec (l2 : Z) (h2 : WithTop.with_top Z) (c1 r : Z)
                           (Hc1 : 0 < c1) :
  0 <= l2 -> rem_ne l2 h2 ->
  ((exists c2, c2 ∈ γ[itv] (WithTop.NotTop l2, h2) /\ Z.rem c2 c1 = r)
   <-> rem_in_pieces (rem_img_pieces l2 h2 c1 Hc1) r).
Proof.
  move=> Hl2 Hok.
  have Ha : 0 <= Z.rem l2 c1 < c1.
  { have -> : Z.rem l2 c1 = l2 mod c1 by apply: rem_is_mod; lia.
    apply: Z.mod_pos_bound; lia. }
  (* every member's remainder is below [c1] *)
  have Hrng : forall c2, l2 <= c2 -> 0 <= Z.rem c2 c1 < c1.
  { move=> c2 Hc2.
    have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
    apply: Z.mod_pos_bound; lia. }
  (* every residue below [c1] is reached within one period above [l2] *)
  have Hwit : forall r', 0 <= r' < c1 ->
    l2 <= l2 + (r' - l2) mod c1 <= l2 + c1 - 1
    /\ Z.rem (l2 + (r' - l2) mod c1) c1 = r'.
  { move=> r' Hr'.
    have Hm : 0 <= (r' - l2) mod c1 < c1 by apply: Z.mod_pos_bound.
    have Hrm : Z.rem (l2 + (r' - l2) mod c1) c1 = (l2 + (r' - l2) mod c1) mod c1
      by apply: rem_is_mod; lia.
    split; first lia.
    rewrite Hrm Zplus_mod_idemp_r.
    have -> : l2 + (r' - l2) = r' by lia.
    exact: Z.mod_small. }
  have Hlow := gamma_itv_low l2 h2.
  have Hmem : forall k, 0 <= k -> rem_ne (l2 + k) h2 ->
    (l2 + k) ∈ γ[itv] (WithTop.NotTop l2, h2)
    by move=> k Hk Hd; apply: gamma_itv_mk => //; lia.
  case: h2 Hok Hmem Hlow => [|H2] Hok Hmem Hlow.
  - (* the dividend is unbounded above: every residue is reachable *)
    rewrite /rem_img_pieces /rem_in_pieces. split.
    + move=> [c2 [Hc2 <-]]. have := Hrng c2 (Hlow _ Hc2). lia.
    + move=> [H3 H4].
      have [Hb Hr] := Hwit r ltac:(lia).
      exists (l2 + (r - l2) mod c1). split=> //.
      by have := Hmem ((r - l2) mod c1) ltac:(lia) I.
  - have Hhigh := gamma_itv_high (WithTop.NotTop l2) H2.
    (* [rem_ne l2 (NotTop H2)] is [l2 <= H2] by conversion; naming it is
       what puts it where [lia] can see it. *)
    have Hok2 : l2 <= H2 := Hok.
    have Hmem2 : forall k, 0 <= k -> l2 + k <= H2 ->
      (l2 + k) ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2)
      by move=> k Hk Hd; apply: Hmem.
    rewrite /rem_img_pieces /ZPrimitives.rem_non_zero.
    case: (Z.leb_spec (c1 - 1) (H2 - l2)) => Hspan.
    + (* the dividend spans a full residue system *)
      rewrite /rem_in_pieces. split.
      * move=> [c2 [Hc2 <-]]. have := Hrng c2 (Hlow _ Hc2). lia.
      * move=> [H3 H4].
        have [Hb Hr] := Hwit r ltac:(lia).
        exists (l2 + (r - l2) mod c1). split=> //.
        by apply: Hmem2; lia.
    + (* the dividend lies within two consecutive multiples *)
      set a := Z.rem l2 c1.
      have Hd : 0 <= H2 - l2 < c1 by lia.
      (* the residue at the range's top, from the walk at [k = H2 - l2] *)
      have Hbv0 := rem_walk l2 c1 (H2 - l2) Hl2 Hc1 Hd.
      have HH2 : l2 + (H2 - l2) = H2 by lia.
      rewrite HH2 -/a in Hbv0.
      (* the definition's dichotomy is the walk's *)
      have Hdich : (a <=? Z.rem H2 c1) = (a + (H2 - l2) <? c1).
      { rewrite Hbv0. case: (Z.ltb_spec (a + (H2 - l2)) c1) => Hc.
        - by apply/Z.leb_le; lia.
        - by apply/Z.leb_gt; lia. }
      rewrite -/a Hdich.
      have Hval : forall c2, l2 <= c2 <= H2 ->
        Z.rem c2 c1 = (if a + (c2 - l2) <? c1 then a + (c2 - l2)
                       else a + (c2 - l2) - c1).
      { move=> c2 Hc2.
        have Hw := rem_walk l2 c1 (c2 - l2) Hl2 Hc1 ltac:(lia).
        have Hc2e : l2 + (c2 - l2) = c2 by lia.
        by rewrite Hc2e -/a in Hw. }
      have Hin : forall k, 0 <= k <= H2 - l2 ->
        exists c2, c2 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2)
                   /\ Z.rem c2 c1 = (if a + k <? c1 then a + k else a + k - c1).
      { move=> k Hk. exists (l2 + k).
        split; first by apply: Hmem2; lia.
        have := Hval (l2 + k) ltac:(lia). by have -> : l2 + k - l2 = k by lia. }
      case: (Z.ltb_spec (a + (H2 - l2)) c1) => Hc.
      * (* no wrap: the image is [[a, b]] *)
        have Hb' : Z.rem H2 c1 = a + (H2 - l2)
          by rewrite Hbv0; case: (Z.ltb_spec (a + (H2 - l2)) c1) => ?; lia.
        rewrite /rem_in_pieces Hb'. split.
        -- move=> [c2 [Hc2 <-]].
           have Hlo := Hlow _ Hc2. have Hhi := Hhigh _ Hc2.
           rewrite (Hval c2 ltac:(lia)).
           case: (Z.ltb_spec (a + (c2 - l2)) c1) => ?; lia.
        -- move=> [H3 H4].
           have := Hin (r - a) ltac:(lia).
           case: (Z.ltb_spec (a + (r - a)) c1) => Hz; last lia.
           by have -> : a + (r - a) = r by lia.
      * (* wrap: the image is [[0, b]] and [[a, c1-1]] *)
        have Hb' : Z.rem H2 c1 = a + (H2 - l2) - c1
          by rewrite Hbv0; case: (Z.ltb_spec (a + (H2 - l2)) c1) => ?; lia.
        rewrite /rem_in_pieces Hb'. split.
        -- move=> [c2 [Hc2 <-]].
           have Hlo := Hlow _ Hc2. have Hhi := Hhigh _ Hc2.
           rewrite (Hval c2 ltac:(lia)).
           case: (Z.ltb_spec (a + (c2 - l2)) c1) => Hz; [right | left]; lia.
        -- move=> [[H3 H4]|[H3 H4]].
           ++ have := Hin (r + c1 - a) ltac:(lia).
              case: (Z.ltb_spec (a + (r + c1 - a)) c1) => Hz; first lia.
              by have -> : a + (r + c1 - a) - c1 = r by lia.
           ++ have := Hin (r - a) ltac:(lia).
              case: (Z.ltb_spec (a + (r - a)) c1) => Hz; last lia.
              by have -> : a + (r - a) = r by lia.
Qed.


(** * Feasibility of a single divisor

    The pieces are non-empty intervals, so "some remainder lands in [[l0,h0]]"
    is four bound comparisons -- which is what makes the scans below cheap
    enough to be worth running at all. *)

Definition rem_pieces_ok (p : (Z * Z) * option (Z * Z)) : Prop :=
  match p with
  | ((a, b), None) => a <= b
  | ((a, b), Some (c, d)) => a <= b /\ c <= d
  end.

Lemma rem_img_pieces_ok (l2 : Z) (h2 : WithTop.with_top Z) (c1 : Z)
                        (Hc1 : 0 < c1) :
  0 <= l2 -> rem_ne l2 h2 -> rem_pieces_ok (rem_img_pieces l2 h2 c1 Hc1).
Proof.
  move=> Hl2 Hok.
  have Hb : forall x, 0 <= x -> 0 <= Z.rem x c1 < c1.
  { move=> x Hx. have -> : Z.rem x c1 = x mod c1 by apply: rem_is_mod; lia.
    apply: Z.mod_pos_bound; lia. }
  rewrite /rem_img_pieces /rem_pieces_ok /ZPrimitives.rem_non_zero.
  case: h2 Hok => [|H2] Hok; first lia.
  have Hok2 : l2 <= H2 := Hok.
  case: (Z.leb_spec (c1 - 1) (H2 - l2)) => Hspan; first lia.
  have Ha := Hb l2 Hl2. have Hbb := Hb H2 ltac:(lia).
  by case: (Z.leb_spec (Z.rem l2 c1) (Z.rem H2 c1)) => Hd; lia.
Qed.

(** A non-empty piece meets a non-empty result interval exactly when the two
    bound comparisons say so.  Both non-emptiness hypotheses are needed: a
    reversed [[l0,h0]] passes the comparisons while denoting nothing. *)
Lemma rem_piece_meetsb_iff (l0 : Z) (h0 : WithTop.with_top Z) (lo hi : Z) :
  lo <= hi -> rem_ne l0 h0 ->
  (rem_piece_meetsb l0 h0 (lo, hi)
   <-> exists r, lo <= r <= hi /\ r ∈ γ[itv] (WithTop.NotTop l0, h0)).
Proof.
  move=> Hp Hne. rewrite /rem_piece_meetsb. split.
  - move=> /andP [/Z.leb_le H1 H2].
    exists (Z.max lo l0). split.
    + case: h0 H2 Hne => [|H0] H2 Hne; first lia.
      by move: H2 => /Z.leb_le H2; lia.
    + apply: gamma_itv_mk; first lia.
      case: h0 H2 Hne => [|H0] H2 Hne //=.
      by move: H2 => /Z.leb_le H2; move: (Hne : l0 <= H0) => ?; lia.
  - move=> [r [[Hr1 Hr2] Hr3]].
    have Hlo := gamma_itv_low l0 h0 r Hr3.
    apply/andP; split; first by apply/Z.leb_le; lia.
    case: h0 Hr3 Hne => [|H0] Hr3 Hne //=.
    by apply/Z.leb_le; have := gamma_itv_high _ H0 r Hr3; lia.
Qed.

(** The scans' step, characterized: [rem_img_meetsb] holds exactly when the
    divisor [c1] is *feasible* -- some dividend in range has a remainder in
    range.  Exact, holes included; that is the whole reason the backward
    direction is not built on the forward one, whose hull cannot see them. *)
Theorem rem_img_meetsb_iff (l2 : Z) (h2 : WithTop.with_top Z)
                           (c1 l0 : Z) (h0 : WithTop.with_top Z)
                           (Hc1 : 0 < c1) :
  0 <= l2 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  (rem_img_meetsb l2 h2 c1 l0 h0 Hc1
   <-> exists c2 c0, c2 ∈ γ[itv] (WithTop.NotTop l2, h2)
                     /\ c0 ∈ γ[itv] (WithTop.NotTop l0, h0)
                     /\ Z.rem c2 c1 = c0).
Proof.
  move=> Hl2 H2ne H0ne.
  have Hspec := rem_img_pieces_spec l2 h2 c1.
  have Hok := rem_img_pieces_ok l2 h2 c1 Hc1 Hl2 H2ne.
  (* both sides are "some [r] in the pieces lands in the result interval" *)
  have Hrhs : (exists c2 c0, c2 ∈ γ[itv] (WithTop.NotTop l2, h2)
                             /\ c0 ∈ γ[itv] (WithTop.NotTop l0, h0)
                             /\ Z.rem c2 c1 = c0)
              <-> (exists r, rem_in_pieces (rem_img_pieces l2 h2 c1 Hc1) r
                             /\ r ∈ γ[itv] (WithTop.NotTop l0, h0)).
  { split.
    - move=> [c2 [c0 [Hc2 [Hc0 Heq]]]]. exists c0. split=> //.
      by apply: (proj1 (Hspec c0 Hc1 Hl2 H2ne)); exists c2.
    - move=> [r [Hr Hr0]].
      have [c2 [Hc2 Heq]] := proj2 (Hspec r Hc1 Hl2 H2ne) Hr.
      by exists c2, r. }
  rewrite Hrhs /rem_img_meetsb.
  move: Hok. case: (rem_img_pieces l2 h2 c1 Hc1) => [[lo hi] [[c d]|]] /=.
  - move=> [Hp1 Hp2]. split.
    + move=> /orP [H|H].
      * have [r [Hr1 Hr2]] := proj1 (rem_piece_meetsb_iff l0 h0 lo hi Hp1 H0ne) H.
        by exists r; split=> //; left.
      * have [r [Hr1 Hr2]] := proj1 (rem_piece_meetsb_iff l0 h0 c d Hp2 H0ne) H.
        by exists r; split=> //; right.
    + move=> [r [[Hr|Hr] Hr0]]; apply/orP; [left | right].
      * by apply/(rem_piece_meetsb_iff l0 h0 lo hi Hp1 H0ne); exists r.
      * by apply/(rem_piece_meetsb_iff l0 h0 c d Hp2 H0ne); exists r.
  - move=> Hp1. rewrite Bool.orb_false_r. split.
    + move=> H. have [r [Hr1 Hr2]] := proj1 (rem_piece_meetsb_iff l0 h0 lo hi Hp1 H0ne) H.
      by exists r.
    + move=> [r [Hr Hr0]].
      by apply/(rem_piece_meetsb_iff l0 h0 lo hi Hp1 H0ne); exists r.
Qed.

(** The divisor's positivity proof is erased by [rem_non_zero], so two proofs
    of it give the same test; only the divisor itself matters.  That is what
    lets a fact proved at one proof be read at another, which every scan does
    when it reaches the candidate it started from. *)
Lemma rem_img_meetsb_at (l2 : Z) (h2 : WithTop.with_top Z) (c c' l0 : Z)
                        (h0 : WithTop.with_top Z) (Hc : 0 < c) (Hc' : 0 < c') :
  c = c' -> rem_img_meetsb l2 h2 c l0 h0 Hc = rem_img_meetsb l2 h2 c' l0 h0 Hc'.
Proof. move=> E. by move: Hc Hc'; rewrite E => Hc Hc'. Qed.


(** * The per-divisor dividend block

    The dividends a *fixed* divisor sends into the result interval form an
    arithmetic progression of intervals, [k*c1 + [l0, H]] with
    [H := rem_window_hi c1 h0].  [rem_block_first] / [rem_block_last] are its
    ends inside the dividend range, and [None] means the progression misses
    the range -- which is exactly the divisor being infeasible. *)

Definition rem_block (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                     (h0 : WithTop.with_top Z) (c2 : Z) : Prop :=
  c2 ∈ γ[itv] (WithTop.NotTop l2, h2)
  /\ Z.rem c2 c1 ∈ γ[itv] (WithTop.NotTop l0, h0).

(** The window is what the result interval amounts to once the divisor is
    fixed: a remainder never reaches [c1], so [h0] is capped there and
    membership is a plain pair of inequalities. *)
Lemma rem_window_iff (c1 l0 : Z) (h0 : WithTop.with_top Z) (r : Z) :
  0 < c1 -> 0 <= r < c1 ->
  (r ∈ γ[itv] (WithTop.NotTop l0, h0) <-> l0 <= r <= rem_window_hi c1 h0).
Proof.
  move=> Hc1 Hr. rewrite /rem_window_hi. split.
  - move=> Hg. have Hlo := gamma_itv_low l0 h0 r Hg.
    case: h0 Hg => [|H0] Hg; first lia.
    have := gamma_itv_high _ H0 r Hg. lia.
  - move=> Hb. apply: gamma_itv_mk; first lia.
    case: h0 Hb => [|H0] Hb //=. lia.
Qed.

(** Membership in the block, as arithmetic. *)
Lemma rem_block_iff (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                    (h0 : WithTop.with_top Z) (c2 : Z) :
  0 <= l2 -> 0 < c1 ->
  (rem_block l2 h2 c1 l0 h0 c2
   <-> (l2 <= c2 /\ rem_ne c2 h2
        /\ l0 <= Z.rem c2 c1 <= rem_window_hi c1 h0)).
Proof.
  move=> Hl2 Hc1. rewrite /rem_block. split.
  - move=> [Hg Hr].
    have Hlo := gamma_itv_low l2 h2 c2 Hg.
    have Hb : 0 <= Z.rem c2 c1 < c1.
    { have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
      apply: Z.mod_pos_bound; lia. }
    split=> //. split.
    + case: h2 Hg => [|H2] Hg //=. exact: (gamma_itv_high _ H2 _ Hg).
    + exact: (proj1 (rem_window_iff c1 l0 h0 _ Hc1 Hb)).
  - move=> [Hlo [Hne Hw]].
    have Hb : 0 <= Z.rem c2 c1 < c1.
    { have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
      apply: Z.mod_pos_bound; lia. }
    split; first exact: gamma_itv_mk.
    exact: (proj2 (rem_window_iff c1 l0 h0 _ Hc1 Hb)).
Qed.

(** The remainder of a member of the progression, from its index. *)
Lemma rem_of_block (c1 l0 t k : Z) :
  0 < c1 -> 0 <= l0 -> 0 <= t < c1 -> 0 <= k * c1 + t ->
  Z.rem (k * c1 + t) c1 = t.
Proof.
  move=> Hc1 Hl0 Ht Hnn.
  have -> : Z.rem (k * c1 + t) c1 = (k * c1 + t) mod c1 by apply: rem_is_mod; lia.
  by rewrite Z.add_comm Z_mod_plus_full Z.mod_small.
Qed.

(** Division is unique: a dividend pinned inside one block of [c1] has that
    block's offset as its remainder.  This is what turns every minimality
    argument below into a linear one. *)
Lemma rem_unique (x c1 k : Z) :
  0 < c1 -> 0 <= x -> k * c1 <= x < k * c1 + c1 -> Z.rem x c1 = x - k * c1.
Proof.
  move=> Hc1 Hx Hb.
  have Ht : 0 <= x - k * c1 < c1 by lia.
  have Hx' : k * c1 + (x - k * c1) = x by lia.
  have := rem_of_block c1 0 (x - k * c1) k Hc1 ltac:(lia) Ht ltac:(lia).
  by rewrite Hx'.
Qed.

(** Decomposition of a non-negative dividend, in the form both block proofs
    walk on. *)
Lemma rem_decomp (x c1 : Z) :
  0 <= x -> 0 < c1 ->
  x = Z.quot x c1 * c1 + Z.rem x c1 /\ 0 <= Z.rem x c1 < c1 /\ 0 <= Z.quot x c1.
Proof.
  move=> Hx Hc1.
  have Hr : Z.rem x c1 = x mod c1 by apply: rem_is_mod.
  have Hq : Z.quot x c1 = x / c1 by apply: Z.quot_div_nonneg.
  have Hb : 0 <= x mod c1 < c1 by apply: Z.mod_pos_bound.
  split; first by rewrite {1}(Z.quot_rem' x c1) Z.mul_comm.
  rewrite Hr Hq. split=> //. apply: Z.div_pos; lia.
Qed.

(** Any member of the block, written on its index. *)
Lemma rem_block_index (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                      (h0 : WithTop.with_top Z) (c2 : Z) :
  0 <= l2 -> 0 < c1 -> 0 <= l0 -> rem_block l2 h2 c1 l0 h0 c2 ->
  exists k t, c2 = k * c1 + t /\ l0 <= t <= rem_window_hi c1 h0
              /\ 0 <= t < c1 /\ 0 <= k.
Proof.
  move=> Hl2 Hc1 Hl0 Hbl.
  have [Hlo [Hne Hw]] := proj1 (rem_block_iff l2 h2 c1 l0 h0 c2 Hl2 Hc1) Hbl.
  have [Hd [Hr Hq]] := rem_decomp c2 c1 ltac:(lia) Hc1.
  by exists (Z.quot c2 c1), (Z.rem c2 c1).
Qed.

(** The window's top is a legal remainder whenever the window is inhabited. *)
Lemma rem_window_hi_lt (c1 l0 : Z) (h0 : WithTop.with_top Z) :
  0 < c1 -> l0 <= rem_window_hi c1 h0 -> rem_window_hi c1 h0 < c1.
Proof. rewrite /rem_window_hi. case: h0 => [|H0] *; lia. Qed.

Theorem rem_block_first_spec (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                             (h0 : WithTop.with_top Z) (Hc1 : 0 < c1) :
  0 <= l2 -> 0 <= l0 ->
  match rem_block_first l2 h2 c1 l0 h0 Hc1 with
  | Some v => rem_block l2 h2 c1 l0 h0 v
              /\ forall c2, rem_block l2 h2 c1 l0 h0 c2 -> v <= c2
  | None => forall c2, ~ rem_block l2 h2 c1 l0 h0 c2
  end.
Proof.
  move=> Hl2 Hl0.
  rewrite /rem_block_first.
  set H := rem_window_hi c1 h0.
  have HHc0 : l0 <= H -> H < c1 by rewrite /H; exact: (rem_window_hi_lt c1 l0 h0 Hc1).
  case: (Z.ltb_spec H l0) => HW.
  { (* the window is empty: no remainder can land in it *)
    move=> c2 Hbl.
    by have [_ [_ Hw]] := proj1 (rem_block_iff l2 h2 c1 l0 h0 c2 Hl2 Hc1) Hbl; lia. }
  have HHc := HHc0 HW.
  have [Hd [Hr Hq]] := rem_decomp l2 c1 Hl2 Hc1.
  set q := Z.quot l2 c1. set r := Z.rem l2 c1.
  (* the candidate, and the two facts that pin it down *)
  set v := (if r <? l0 then q * c1 + l0
            else if H <? r then (q + 1) * c1 + l0 else l2).
  have Hv1 : l2 <= v /\ Z.rem v c1 = (if r <? l0 then l0
                                      else if H <? r then l0 else r).
  { rewrite /v. case: (Z.ltb_spec r l0) => Hrl.
    - split; first lia.
      by rewrite (rem_of_block c1 l0 l0 q) //; lia.
    - case: (Z.ltb_spec H r) => HrH.
      + split; first lia.
        by rewrite (rem_of_block c1 l0 l0 (q + 1)) //; lia.
      + by split; [lia | rewrite {1}Hd (rem_of_block c1 l0 r q) //; lia]. }
  have Hvw : l0 <= Z.rem v c1 <= H.
  { have [_ ->] := Hv1. case: (Z.ltb_spec r l0) => Hrl; first lia.
    case: (Z.ltb_spec H r) => HrH; lia. }
  (* [v] is the least dividend at or above [l2] whose remainder is in range *)
  have Hmin : forall c2, l2 <= c2 -> l0 <= Z.rem c2 c1 <= H -> v <= c2.
  { move=> c2 Hc2 Hw.
    rewrite /v. case: (Z.ltb_spec r l0) => Hrl.
    - (* [v = q*c1 + l0]: anything below it sits in [q]'s block, under [l0] *)
      case: (Z.leb_spec (q * c1 + l0) c2) => Hle //. exfalso.
      have Hb : q * c1 <= c2 < q * c1 + c1 by lia.
      have := rem_unique c2 c1 q Hc1 ltac:(lia) Hb. lia.
    - case: (Z.ltb_spec H r) => HrH.
      + (* [v = (q+1)*c1 + l0]: [q]'s block is exhausted above [H] *)
        case: (Z.leb_spec ((q + 1) * c1 + l0) c2) => Hle //. exfalso.
        case: (Z.leb_spec ((q + 1) * c1) c2) => Hq1.
        * have Hb : (q + 1) * c1 <= c2 < (q + 1) * c1 + c1 by lia.
          have := rem_unique c2 c1 (q + 1) Hc1 ltac:(lia) Hb. lia.
        * have Hb : q * c1 <= c2 < q * c1 + c1 by lia.
          have := rem_unique c2 c1 q Hc1 ltac:(lia) Hb. lia.
      + lia. }
  case: h2 => [|H2].
  - split; first by apply/(rem_block_iff _ _ _ _ _ _ Hl2 Hc1);
      split; [exact: (proj1 Hv1) | split=> //].
    move=> c2 Hbl.
    have [Hlo [_ Hw]] := proj1 (rem_block_iff l2 WithTop.Top c1 l0 h0 c2 Hl2 Hc1) Hbl.
    exact: Hmin.
  - case: (Z.leb_spec v H2) => Hvh.
    + split; first by apply/(rem_block_iff _ _ _ _ _ _ Hl2 Hc1);
        split; [exact: (proj1 Hv1) | split=> //].
      move=> c2 Hbl.
      have [Hlo [_ Hw]] :=
        proj1 (rem_block_iff l2 (WithTop.NotTop H2) c1 l0 h0 c2 Hl2 Hc1) Hbl.
      exact: Hmin.
    + move=> c2 Hbl.
      have [Hlo [Hne Hw]] :=
        proj1 (rem_block_iff l2 (WithTop.NotTop H2) c1 l0 h0 c2 Hl2 Hc1) Hbl.
      have := Hmin c2 Hlo Hw. move: Hne => /=. lia.
Qed.

(** The mirror, on a finite dividend top.  There is no [Top] version: with the
    dividend unbounded above the blocks run forever and there is no last one,
    which is why [rem_block_last] returns [None] there and the leaf answers
    [Top] outright instead of scanning. *)
Theorem rem_block_last_spec (l2 H2 c1 l0 : Z) (h0 : WithTop.with_top Z)
                            (Hc1 : 0 < c1) :
  0 <= l2 -> 0 <= l0 -> l2 <= H2 ->
  match rem_block_last l2 (WithTop.NotTop H2) c1 l0 h0 Hc1 with
  | Some v => rem_block l2 (WithTop.NotTop H2) c1 l0 h0 v
              /\ forall c2, rem_block l2 (WithTop.NotTop H2) c1 l0 h0 c2 -> c2 <= v
  | None => forall c2, ~ rem_block l2 (WithTop.NotTop H2) c1 l0 h0 c2
  end.
Proof.
  move=> Hl2 Hl0 Hne.
  rewrite /rem_block_last.
  set H := rem_window_hi c1 h0.
  have HHc0 : l0 <= H -> H < c1 by rewrite /H; exact: (rem_window_hi_lt c1 l0 h0 Hc1).
  case: (Z.ltb_spec H l0) => HW.
  { move=> c2 Hbl.
    by have [_ [_ Hw]] :=
      proj1 (rem_block_iff l2 (WithTop.NotTop H2) c1 l0 h0 c2 Hl2 Hc1) Hbl; lia. }
  have HHc := HHc0 HW.
  have [Hd [Hr Hq]] := rem_decomp H2 c1 ltac:(lia) Hc1.
  set q := Z.quot H2 c1. set r := Z.rem H2 c1.
  set v := (if H <? r then q * c1 + H
            else if r <? l0 then (q - 1) * c1 + H else H2).
  (* [v] never exceeds the range's top *)
  have Hvle : v <= H2.
  { rewrite /v. case: (Z.ltb_spec H r) => HrH; first lia.
    case: (Z.ltb_spec r l0) => Hrl; lia. }
  (* nothing in range exceeds [v] *)
  have Hmax : forall c2, 0 <= c2 <= H2 -> l0 <= Z.rem c2 c1 <= H -> c2 <= v.
  { move=> c2 Hc2 Hw.
    rewrite /v. case: (Z.ltb_spec H r) => HrH.
    - case: (Z.leb_spec c2 (q * c1 + H)) => Hle //. exfalso.
      have Hb : q * c1 <= c2 < q * c1 + c1 by lia.
      have := rem_unique c2 c1 q Hc1 ltac:(lia) Hb. lia.
    - case: (Z.ltb_spec r l0) => Hrl; last lia.
      case: (Z.leb_spec c2 ((q - 1) * c1 + H)) => Hle //. exfalso.
      case: (Z.leb_spec (q * c1) c2) => Hq0.
      + have Hb : q * c1 <= c2 < q * c1 + c1 by lia.
        have := rem_unique c2 c1 q Hc1 ltac:(lia) Hb. lia.
      + have Hb : (q - 1) * c1 <= c2 < (q - 1) * c1 + c1 by lia.
        have := rem_unique c2 c1 (q - 1) Hc1 ltac:(lia) Hb. lia. }
  case: (Z.leb_spec l2 v) => Hlv; last first.
  { (* the last candidate sits below the range: the block is empty *)
    move=> c2 Hbl.
    have [Hlo [Hhi Hw]] :=
      proj1 (rem_block_iff l2 (WithTop.NotTop H2) c1 l0 h0 c2 Hl2 Hc1) Hbl.
    have Hhi' : c2 <= H2 := Hhi.
    have := Hmax c2 ltac:(lia) Hw. lia. }
  (* [v] is in range and is the greatest such *)
  (* the guard is what makes the candidate non-negative: with [q = 0] and
     [r < l0] the formula would land below zero, and that is exactly the case
     the guard rejects. *)
  have Hv0 : 0 <= v by lia.
  have Hvr : Z.rem v c1 = (if H <? r then H else if r <? l0 then H else r).
  { move: Hv0. rewrite /v. case: (Z.ltb_spec H r) => HrH.
    - move=> _. by rewrite (rem_of_block c1 0 H q) //; lia.
    - case: (Z.ltb_spec r l0) => Hrl.
      + move=> Hv0'. by rewrite (rem_of_block c1 0 H (q - 1)) //; lia.
      + move=> _. by rewrite {1}Hd (rem_of_block c1 0 r q) //; lia. }
  have Hvw : l0 <= Z.rem v c1 <= H.
  { rewrite Hvr. case: (Z.ltb_spec H r) => HrH; first lia.
    case: (Z.ltb_spec r l0) => Hrl; lia. }
  split.
  - apply/(rem_block_iff _ _ _ _ _ _ Hl2 Hc1).
    split; first exact: Hlv.
    split; last exact: Hvw.
    rewrite /rem_ne. lia.
  - move=> c2 Hbl.
    have [Hlo [Hhi Hw]] :=
      proj1 (rem_block_iff l2 (WithTop.NotTop H2) c1 l0 h0 c2 Hl2 Hc1) Hbl.
    have Hhi' : c2 <= H2 := Hhi.
    apply: Hmax => //. lia.
Qed.

(** The block ends, like the feasibility test, do not read the positivity
    proof; see [rem_img_meetsb_at]. *)
Lemma rem_block_first_at (l2 : Z) (h2 : WithTop.with_top Z) (c c' l0 : Z)
                         (h0 : WithTop.with_top Z) (Hc : 0 < c) (Hc' : 0 < c') :
  c = c' ->
  rem_block_first l2 h2 c l0 h0 Hc = rem_block_first l2 h2 c' l0 h0 Hc'.
Proof. move=> E. by move: Hc Hc'; rewrite E => Hc Hc'. Qed.

Lemma rem_block_last_at (l2 : Z) (h2 : WithTop.with_top Z) (c c' l0 : Z)
                        (h0 : WithTop.with_top Z) (Hc : 0 < c) (Hc' : 0 < c') :
  c = c' ->
  rem_block_last l2 h2 c l0 h0 Hc = rem_block_last l2 h2 c' l0 h0 Hc'.
Proof. move=> E. by move: Hc Hc'; rewrite E => Hc Hc'. Qed.

(** * The divisor scans

    Each walks one step per fuel unit and stops at the first feasible divisor.
    Two facts carry them: the result never precedes the start, and everything
    strictly between the start and the result has been *verified* infeasible.
    The second is what makes exhaustion sound -- a scan that stops early stops
    at a position it has earned, so the bound it reports is still an
    over-approximation. *)

Lemma rem_div_scan_lo_lb (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c1 hi : Z)
                         (Hc1 : 0 < c1) :
  c1 <= rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1.
Proof.
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 /=; first lia.
  case: (Z.ltb_spec hi c1) => Hh; first lia.
  case: (rem_img_meetsb l2 h2 c1 l0 h0 Hc1); first lia.
  have := IH (c1 + 1) (BackwardRemOps.Private.rem_div_scan_lo_obligation_1 c1 Hc1). lia.
Qed.

Lemma rem_div_scan_lo_skipped (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                              (l0 : Z) (h0 : WithTop.with_top Z) (c1 hi x : Z)
                              (Hc1 : 0 < c1) :
  c1 <= x < rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1 ->
  forall Hpos : 0 < x, rem_img_meetsb l2 h2 x l0 h0 Hpos = false.
Proof.
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 /=; first lia.
  case: (Z.ltb_spec hi c1) => Hh; first lia.
  case E : (rem_img_meetsb l2 h2 c1 l0 h0 Hc1); first lia.
  move=> Hx. case: (Z.eqb_spec x c1) => Hxc; first by rewrite Hxc => Hpos; exact: E.
  apply: (IH (c1 + 1) (BackwardRemOps.Private.rem_div_scan_lo_obligation_1 c1 Hc1)). lia.
Qed.

(** With enough fuel the scan is *complete*: it either lands on a feasible
    divisor or reports [hi + 1], which makes the divisor interval γ-empty and
    is turned into [Bot] once, by [hoist_itv]. *)
Lemma rem_div_scan_lo_complete (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                               (l0 : Z) (h0 : WithTop.with_top Z) (c1 hi : Z)
                               (Hc1 : 0 < c1) :
  c1 <= hi + 1 -> (Z.to_nat (hi - c1 + 1) <= fuel)%nat ->
  rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1 <= hi + 1
  /\ (rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1 <= hi ->
      forall Hpos : 0 < rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1,
      rem_img_meetsb l2 h2 (rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1) l0 h0 Hpos).
Proof.
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 Hc Hf /=.
  - split; first lia. move=> Hle. exfalso. move: Hf. lia.
  - case: (Z.ltb_spec hi c1) => Hh.
    + split; first lia. move=> Hle. exfalso. lia.
    + case E : (rem_img_meetsb l2 h2 c1 l0 h0 Hc1).
      * by split; [lia | move=> _ Hpos; exact: E].
      * apply: (IH (c1 + 1) (BackwardRemOps.Private.rem_div_scan_lo_obligation_1 c1 Hc1));
          first lia.
        move: Hf. lia.
Qed.

Lemma rem_div_scan_hi_ub (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c1 lo : Z)
                         (Hlo : 0 < lo) :
  rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo Hlo <= c1.
Proof.
  elim: fuel c1 => [|k IH] c1 /=; first lia.
  case: (Z_lt_dec c1 lo) => Hh; first lia.
  case: ifP => E; first lia.
  have := IH (c1 - 1). lia.
Qed.

Lemma rem_div_scan_hi_skipped (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                              (l0 : Z) (h0 : WithTop.with_top Z) (c1 lo x : Z)
                              (Hlo : 0 < lo) :
  rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo Hlo < x <= c1 ->
  forall Hpos : 0 < x, rem_img_meetsb l2 h2 x l0 h0 Hpos = false.
Proof.
  elim: fuel c1 => [|k IH] c1 /=; first lia.
  case: (Z_lt_dec c1 lo) => Hh; first lia.
  case: ifP => E; first lia.
  move=> Hx. case: (Z.eqb_spec x c1) => Hxc; first by rewrite Hxc => Hpos; exact: E.
  apply: (IH (c1 - 1)). lia.
Qed.

Lemma rem_div_scan_hi_complete (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                               (l0 : Z) (h0 : WithTop.with_top Z) (c1 lo : Z)
                               (Hlo : 0 < lo) :
  lo - 1 <= c1 -> (Z.to_nat (c1 - lo + 1) <= fuel)%nat ->
  lo - 1 <= rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo Hlo
  /\ (lo <= rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo Hlo ->
      forall Hpos : 0 < rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo Hlo,
      rem_img_meetsb l2 h2 (rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo Hlo) l0 h0 Hpos).
Proof.
  elim: fuel c1 => [|k IH] c1 Hc Hf /=.
  - split; first lia. move=> Hle. exfalso. move: Hf. lia.
  - case: (Z_lt_dec c1 lo) => Hh.
    + split; first lia. move=> Hle. exfalso. lia.
    + case: ifP => E.
      * by split; [lia | move=> _ Hpos; exact: E].
      * apply: IH; first lia. move: Hf. lia.
Qed.

(** ** Exhaustion: what a divisor scan returns when the budget runs out.

    [_skipped] above says the scan only ever walks past candidates it has
    verified infeasible.  This is the converse: with the whole window
    infeasible and the limit out of reach, the scan walks *exactly* [fuel]
    steps and stops there, whatever the six bounds are.

    This is what lets a statement about the *shipped*
    [rem_backward_fuel = 65536] be proved rather than computed -- see
    [backward_interval_rem_not_best_at_default_fuel] at the end of this file,
    whose witness would otherwise put four 65 536-step [vm_compute]s on every
    build. *)
Lemma rem_div_scan_lo_exhausted (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                (l0 : Z) (h0 : WithTop.with_top Z) (c1 hi : Z)
                                (Hc1 : 0 < c1) :
  c1 + Z.of_nat fuel <= hi + 1 ->
  (forall x (Hpos : 0 < x), c1 <= x < c1 + Z.of_nat fuel ->
             rem_img_meetsb l2 h2 x l0 h0 Hpos = false) ->
  rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1 = c1 + Z.of_nat fuel.
Proof.
  (* [/=] here would push [Z.of_nat (S k)] into [Pos.of_succ_nat] on the right
     and lose it for [lia]; unfold only the fixpoint. *)
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 Hf Hinf; cbn [rem_div_scan_lo]; first lia.
  case: (Z.ltb_spec hi c1) => Hh; first by move: Hf; lia.
  case E : (rem_img_meetsb l2 h2 c1 l0 h0 Hc1).
  - by move: E; rewrite (Hinf c1 Hc1 ltac:(lia)).
  - have -> : rem_div_scan_lo k l2 h2 l0 h0 (c1 + 1) hi
                (BackwardRemOps.Private.rem_div_scan_lo_obligation_1 c1 Hc1)
              = c1 + 1 + Z.of_nat k
      by apply: IH; [lia | move=> x Hpos Hx; apply: Hinf; lia].
    lia.
Qed.

Lemma rem_div_scan_hi_exhausted (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                (l0 : Z) (h0 : WithTop.with_top Z) (c1 lo : Z)
                                (Hlo : 0 < lo) :
  lo - 1 <= c1 - Z.of_nat fuel ->
  (forall x (Hpos : 0 < x), c1 - Z.of_nat fuel < x <= c1 ->
             rem_img_meetsb l2 h2 x l0 h0 Hpos = false) ->
  rem_div_scan_hi fuel l2 h2 l0 h0 c1 lo Hlo = c1 - Z.of_nat fuel.
Proof.
  elim: fuel c1 => [|k IH] c1 Hf Hinf; cbn [rem_div_scan_hi]; first lia.
  case: (Z_lt_dec c1 lo) => Hh; first by move: Hf; lia.
  case E : (rem_img_meetsb l2 h2 c1 l0 h0
              (BackwardRemOps.Private.rem_div_scan_hi_obligation_1 c1 lo Hlo Hh)).
  - by move: E;
      rewrite (Hinf c1 (BackwardRemOps.Private.rem_div_scan_hi_obligation_1 c1 lo Hlo Hh)
                 ltac:(lia)).
  - have -> : rem_div_scan_hi k l2 h2 l0 h0 (c1 - 1) lo Hlo = c1 - 1 - Z.of_nat k
      by apply: IH; [lia | move=> x Hpos Hx; apply: Hinf; lia].
    lia.
Qed.

(** * The dividend scans

    These accumulate an extremum *over* the divisors, which is why they cannot
    degrade the way the divisor scans do: stopping early would report the
    extremum of a subset, and for the low bound that is too *high* -- unsound.
    They fall back to the floor (resp. the ceiling) instead, which no block can
    undercut (resp. exceed).  Both facts below are stated so that the fallback
    is visibly the sound answer. *)

(** [<> None] as an inhabitant.  Used wherever a scan has been shown to find
    something and the caller needs the value it found. *)
Lemma option_not_none {A : Type} (o : option A) : o <> None -> exists a, o = Some a.
Proof. case: o => [a|] H; [by exists a | by case: H]. Qed.

Definition rem_acc_le (o : option Z) (x : Z) : Prop :=
  match o with None => True | Some w => w <= x end.

Definition rem_acc_ge (o : option Z) (x : Z) : Prop :=
  match o with None => True | Some w => x <= w end.

(** The accumulator steps, in the three facts each scan needs of them. *)
Lemma rem_acc_min_lb (acc v : option Z) (f : Z) :
  (forall w, acc = Some w -> f <= w) -> (forall w, v = Some w -> f <= w) ->
  forall w, rem_acc_min acc v = Some w -> f <= w.
Proof.
  move=> Ha Hv w. rewrite /rem_acc_min.
  case Ev : v => [x|]; last exact: Ha.
  have Hx := Hv x Ev.
  case Ea : acc => [w0|].
  - have Hw0 := Ha w0 Ea. move=> [<-]. lia.
  - move=> [<-]. lia.
Qed.

Lemma rem_acc_min_le_acc (acc v : option Z) (w : Z) :
  acc = Some w -> rem_acc_le (rem_acc_min acc v) w.
Proof. rewrite /rem_acc_le => ->. rewrite /rem_acc_min. case: v => [x|]; lia. Qed.

Lemma rem_acc_min_le_new (acc v : option Z) (w : Z) :
  v = Some w -> rem_acc_le (rem_acc_min acc v) w.
Proof. rewrite /rem_acc_le /rem_acc_min => ->. case: acc => [w0|]; lia. Qed.

(** Monotonicity of the two accumulator relations, which is what lets a chain
    of scan steps be composed without ever destructing the accumulator. *)
Lemma rem_acc_le_mono (o : option Z) (a x : Z) :
  rem_acc_le o a -> a <= x -> rem_acc_le o x.
Proof. rewrite /rem_acc_le. case: o => [b|]; lia. Qed.

Lemma rem_acc_ge_mono (o : option Z) (a x : Z) :
  rem_acc_ge o a -> x <= a -> rem_acc_ge o x.
Proof. rewrite /rem_acc_ge. case: o => [b|]; lia. Qed.

(** A [min] step keeps the accumulator inhabited, and never above what went
    into it. *)
Lemma rem_acc_min_some_acc (acc v : option Z) (w : Z) :
  acc = Some w -> exists a, rem_acc_min acc v = Some a /\ a <= w.
Proof.
  rewrite /rem_acc_min => ->. case: v => [x|].
  - exists (Z.min w x). split=> //. lia.
  - exists w. split=> //. lia.
Qed.

Lemma rem_acc_min_some_new (acc v : option Z) (w : Z) :
  v = Some w -> exists a, rem_acc_min acc v = Some a /\ a <= w.
Proof.
  rewrite /rem_acc_min => ->. case: acc => [w0|].
  - exists (Z.min w0 w). split=> //. lia.
  - exists w. split=> //. lia.
Qed.

Lemma rem_acc_max_some_acc (acc v : option Z) (w : Z) :
  acc = Some w -> exists a, rem_acc_max acc v = Some a /\ w <= a.
Proof.
  rewrite /rem_acc_max => ->. case: v => [x|].
  - exists (Z.max w x). split=> //. lia.
  - exists w. split=> //. lia.
Qed.

Lemma rem_acc_max_some_new (acc v : option Z) (w : Z) :
  v = Some w -> exists a, rem_acc_max acc v = Some a /\ w <= a.
Proof.
  rewrite /rem_acc_max => ->. case: acc => [w0|].
  - exists (Z.max w0 w). split=> //. lia.
  - exists w. split=> //. lia.
Qed.

(** The early exit, read back: the accumulator has reached the floor (resp.
    the ceiling), so it is already below (resp. above) everything. *)
Lemma rem_acc_at_floor (o : option Z) (f y : Z) :
  (match o with Some a => a =? f | None => false end) = true ->
  f <= y -> rem_acc_le o y.
Proof. case: o => [a|] // /Z.eqb_eq ->. rewrite /rem_acc_le. lia. Qed.

Lemma rem_acc_at_ceil (o : option Z) (f y : Z) :
  (match o with Some a => a =? f | None => false end) = true ->
  y <= f -> rem_acc_ge o y.
Proof. case: o => [a|] // /Z.eqb_eq ->. rewrite /rem_acc_ge. lia. Qed.

Lemma rem_acc_max_ub (acc v : option Z) (f : Z) :
  (forall w, acc = Some w -> w <= f) -> (forall w, v = Some w -> w <= f) ->
  forall w, rem_acc_max acc v = Some w -> w <= f.
Proof.
  move=> Ha Hv w. rewrite /rem_acc_max.
  case Ev : v => [x|]; last exact: Ha.
  have Hx := Hv x Ev.
  case Ea : acc => [w0|].
  - have Hw0 := Ha w0 Ea. move=> [<-]. lia.
  - move=> [<-]. lia.
Qed.

Lemma rem_acc_max_ge_acc (acc v : option Z) (w : Z) :
  acc = Some w -> rem_acc_ge (rem_acc_max acc v) w.
Proof. rewrite /rem_acc_ge => ->. rewrite /rem_acc_max. case: v => [x|]; lia. Qed.

Lemma rem_acc_max_ge_new (acc v : option Z) (w : Z) :
  v = Some w -> rem_acc_ge (rem_acc_max acc v) w.
Proof. rewrite /rem_acc_ge /rem_acc_max => ->. case: acc => [w0|]; lia. Qed.

(** No block start undercuts the floor: a remainder never exceeds a
    non-negative dividend, so a dividend in the block is at least [l0], and it
    is at least [l2] by being in range. *)
Lemma rem_block_first_floor (l2 : Z) (h2 : WithTop.with_top Z) (c1 l0 : Z)
                            (h0 : WithTop.with_top Z) (Hc1 : 0 < c1) (y : Z) :
  0 <= l2 -> 0 <= l0 ->
  rem_block_first l2 h2 c1 l0 h0 Hc1 = Some y -> Z.max l2 l0 <= y.
Proof.
  move=> Hl2 Hl0 HE.
  have := rem_block_first_spec l2 h2 c1 l0 h0 Hc1 Hl2 Hl0.
  rewrite HE => -[Hbl _].
  have [Hlo [_ Hw]] := proj1 (rem_block_iff l2 h2 c1 l0 h0 y Hl2 Hc1) Hbl.
  have Hle : Z.rem y c1 <= y.
  { have -> : Z.rem y c1 = y mod c1 by apply: rem_is_mod; lia.
    have := Z.mod_le y c1 ltac:(lia) Hc1. lia. }
  lia.
Qed.

(** No block end exceeds the ceiling, which is the dividend range's top. *)
Lemma rem_block_last_ceil (l2 H2 c1 l0 : Z) (h0 : WithTop.with_top Z)
                          (Hc1 : 0 < c1) (y : Z) :
  0 <= l2 -> 0 <= l0 -> l2 <= H2 ->
  rem_block_last l2 (WithTop.NotTop H2) c1 l0 h0 Hc1 = Some y -> y <= H2.
Proof.
  move=> Hl2 Hl0 Hne HE.
  have := rem_block_last_spec l2 H2 c1 l0 h0 Hc1 Hl2 Hl0 Hne.
  rewrite HE => -[Hbl _].
  by have [_ [Hhi _]] :=
    proj1 (rem_block_iff l2 (WithTop.NotTop H2) c1 l0 h0 y Hl2 Hc1) Hbl.
Qed.

(** The two floor/ceiling facts at every divisor the scans can reach, which is
    the shape the scans' hypotheses want.  There is no non-positive case to
    cover: a block is only ever asked for at a divisor whose positivity the
    type already carries. *)
Lemma rem_block_first_floor_all (l2 : Z) (h2 : WithTop.with_top Z)
                                (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 <= l0 ->
  forall c (Hc : 0 < c) y,
    rem_block_first l2 h2 c l0 h0 Hc = Some y -> Z.max l2 l0 <= y.
Proof.
  move=> Hl2 Hl0 c Hc y HE.
  exact: (rem_block_first_floor l2 h2 c l0 h0 Hc y Hl2 Hl0 HE).
Qed.

Lemma rem_block_last_ceil_all (l2 H2 l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 <= l0 -> l2 <= H2 ->
  forall c (Hc : 0 < c) y,
    rem_block_last l2 (WithTop.NotTop H2) c l0 h0 Hc = Some y -> y <= H2.
Proof.
  move=> Hl2 Hl0 Hne c Hc y HE.
  exact: (rem_block_last_ceil l2 H2 c l0 h0 Hc y Hl2 Hl0 Hne HE).
Qed.

Lemma rem_dvd_scan_lo_sound (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z)
                            (c1 hi floor : Z) (Hc1 : 0 < c1) (acc : option Z) :
  (forall c (Hc : 0 < c) y,
      rem_block_first l2 h2 c l0 h0 Hc = Some y -> floor <= y) ->
  (forall w, acc = Some w -> floor <= w) ->
  let v := rem_dvd_scan_lo fuel l2 h2 l0 h0 c1 hi floor Hc1 acc in
  (forall w, v = Some w -> floor <= w)
  /\ (forall w, acc = Some w -> rem_acc_le v w)
  /\ (forall c (Hc : 0 < c) y, c1 <= c <= hi ->
      rem_block_first l2 h2 c l0 h0 Hc = Some y -> rem_acc_le v y).
Proof.
  move=> Hfl. elim: fuel c1 Hc1 acc => [|k IH] c1 Hc1 acc Hac /=.
  - split; first by move=> w [<-]; lia.
    split.
    + move=> w Hw. rewrite /rem_acc_le. exact: (Hac w Hw).
    + move=> c Hc y Hr HE. rewrite /rem_acc_le. exact: (Hfl c Hc y HE).
  - case: (Z.ltb_spec hi c1) => Hh.
    + split; first exact: Hac.
      split; first by move=> w ->; rewrite /rem_acc_le; lia.
      move=> c Hc y Hr HE. lia.
    + set acc' := rem_acc_min acc (rem_block_first l2 h2 c1 l0 h0 Hc1).
      have Hacc'1 : forall w, acc' = Some w -> floor <= w
        by apply: rem_acc_min_lb => // w; exact: (Hfl c1 Hc1 w).
      have Hacc'2 : forall w, acc = Some w -> rem_acc_le acc' w
        by move=> w; exact: rem_acc_min_le_acc.
      have Hacc'3 : forall y, rem_block_first l2 h2 c1 l0 h0 Hc1 = Some y ->
                    rem_acc_le acc' y
        by move=> y; exact: rem_acc_min_le_new.
      case Hex : (match acc' with Some a => a =? floor | None => false end).
      * (* the floor is reached: nothing below it exists, so the scan is done *)
        split; first exact: Hacc'1.
        split; first exact: Hacc'2.
        move=> c Hc y Hr HE.
        exact: (rem_acc_at_floor acc' floor y Hex (Hfl c Hc y HE)).
      * have [J1 [J2 J3]] :=
          IH (c1 + 1) (BackwardRemOps.Private.rem_dvd_scan_lo_obligation_1 c1 Hc1)
             acc' Hacc'1.
        split; first exact: J1.
        split.
        -- move=> w Hw.
           have [a [Ea Haw]] :=
             rem_acc_min_some_acc acc (rem_block_first l2 h2 c1 l0 h0 Hc1) w Hw.
           exact: (rem_acc_le_mono _ a w (J2 a Ea) Haw).
        -- move=> c Hc y Hr HE.
           case: (Z.eqb_spec c c1) => Hcc; last by apply: (J3 c Hc y) => //; lia.
           move: Hc HE; rewrite Hcc => Hc HE.
           have [a [Ea Hay]] :=
             rem_acc_min_some_new acc (rem_block_first l2 h2 c1 l0 h0 Hc) y HE.
           exact: (rem_acc_le_mono _ a y (J2 a Ea) Hay).
Qed.

Lemma rem_dvd_scan_hi_sound (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z)
                            (c1 lo ceil : Z) (Hlo : 0 < lo) (acc : option Z) :
  (forall c (Hc : 0 < c) y,
      rem_block_last l2 h2 c l0 h0 Hc = Some y -> y <= ceil) ->
  (forall w, acc = Some w -> w <= ceil) ->
  let v := rem_dvd_scan_hi fuel l2 h2 l0 h0 c1 lo ceil Hlo acc in
  (forall w, v = Some w -> w <= ceil)
  /\ (forall w, acc = Some w -> rem_acc_ge v w)
  /\ (forall c (Hc : 0 < c) y, lo <= c <= c1 ->
      rem_block_last l2 h2 c l0 h0 Hc = Some y -> rem_acc_ge v y).
Proof.
  move=> Hcl. elim: fuel c1 acc => [|k IH] c1 acc Hac /=.
  - split; first by move=> w [<-]; lia.
    split.
    + move=> w Hw. rewrite /rem_acc_ge. exact: (Hac w Hw).
    + move=> c Hc y Hr HE. rewrite /rem_acc_ge. exact: (Hcl c Hc y HE).
  - case: (Z_lt_dec c1 lo) => Hh.
    + split; first exact: Hac.
      split; first by move=> w ->; rewrite /rem_acc_ge; lia.
      move=> c Hc y Hr HE. lia.
    + set Hpos := BackwardRemOps.Private.rem_dvd_scan_hi_obligation_1 c1 lo Hlo Hh.
      set acc' := rem_acc_max acc (rem_block_last l2 h2 c1 l0 h0 Hpos).
      have Hacc'1 : forall w, acc' = Some w -> w <= ceil
        by apply: rem_acc_max_ub => // w; exact: (Hcl c1 Hpos w).
      have Hacc'2 : forall w, acc = Some w -> rem_acc_ge acc' w
        by move=> w; exact: rem_acc_max_ge_acc.
      case Hex : (match acc' with Some a => a =? ceil | None => false end).
      * split; first exact: Hacc'1.
        split; first exact: Hacc'2.
        move=> c Hc y Hr HE.
        exact: (rem_acc_at_ceil acc' ceil y Hex (Hcl c Hc y HE)).
      * have [J1 [J2 J3]] := IH (c1 - 1) acc' Hacc'1.
        split; first exact: J1.
        split.
        -- move=> w Hw.
           have [a [Ea Haw]] :=
             rem_acc_max_some_acc acc (rem_block_last l2 h2 c1 l0 h0 Hpos) w Hw.
           exact: (rem_acc_ge_mono _ a w (J2 a Ea) Haw).
        -- move=> c Hc y Hr HE.
           case: (Z.eqb_spec c c1) => Hcc; last by apply: (J3 c Hc y) => //; lia.
           move: Hc HE; rewrite Hcc => Hc HE.
           have [a [Ea Hay]] :=
             rem_acc_max_some_new acc (rem_block_last l2 h2 c1 l0 h0 Hc) y HE.
           exact: (rem_acc_ge_mono _ a y (J2 a Ea) Hay).
Qed.

(** * Attainment

    Soundness above says the scans never overshoot.  These say that with
    enough fuel they never *undershoot* either: the value they report is one
    they actually saw -- the incoming accumulator, or a genuine block end.
    That is what turns the refinement into a hull rather than a bound, and so
    into [best]. *)

Lemma rem_acc_min_cases (acc v : option Z) (w : Z) :
  rem_acc_min acc v = Some w -> acc = Some w \/ v = Some w.
Proof.
  rewrite /rem_acc_min. case: v => [x|]; last by left.
  case: acc => [w0|] [<-]; last by right.
  case: (Z.leb_spec w0 x) => H; [left | right]; f_equal; lia.
Qed.

Lemma rem_acc_max_cases (acc v : option Z) (w : Z) :
  rem_acc_max acc v = Some w -> acc = Some w \/ v = Some w.
Proof.
  rewrite /rem_acc_max. case: v => [x|]; last by left.
  case: acc => [w0|] [<-]; last by right.
  case: (Z.leb_spec w0 x) => H; [right | left]; f_equal; lia.
Qed.

Lemma rem_dvd_scan_lo_attained (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                               (l0 : Z) (h0 : WithTop.with_top Z)
                               (c1 hi floor : Z) (Hc1 : 0 < c1) (acc : option Z) :
  (S (Z.to_nat (hi - c1 + 1)) <= fuel)%nat ->
  forall w, rem_dvd_scan_lo fuel l2 h2 l0 h0 c1 hi floor Hc1 acc = Some w ->
    acc = Some w
    \/ exists c (Hc : 0 < c),
         c1 <= c <= hi /\ rem_block_first l2 h2 c l0 h0 Hc = Some w.
Proof.
  elim: fuel c1 Hc1 acc => [|k IH] c1 Hc1 acc Hf /=; first by move: Hf; lia.
  case: (Z.ltb_spec hi c1) => Hh; first by move=> w Hw; left.
  set acc' := rem_acc_min acc (rem_block_first l2 h2 c1 l0 h0 Hc1).
  have Hstep : forall w, acc' = Some w ->
    acc = Some w \/ exists c (Hc : 0 < c),
      c1 <= c <= hi /\ rem_block_first l2 h2 c l0 h0 Hc = Some w.
  { move=> w /rem_acc_min_cases [Ha|Hb]; first by left.
    right. exists c1, Hc1. split=> //. lia. }
  case Hex : (match acc' with Some a => a =? floor | None => false end);
    first exact: Hstep.
  move=> w Hw.
  have [Ha|[c [Hc [Hr HE]]]] :=
    IH (c1 + 1) (BackwardRemOps.Private.rem_dvd_scan_lo_obligation_1 c1 Hc1) acc'
       ltac:(move: Hf; lia) w Hw.
  - exact: Hstep.
  - right. exists c, Hc. split=> //. lia.
Qed.

Lemma rem_dvd_scan_hi_attained (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                               (l0 : Z) (h0 : WithTop.with_top Z)
                               (c1 lo ceil : Z) (Hlo : 0 < lo) (acc : option Z) :
  (S (Z.to_nat (c1 - lo + 1)) <= fuel)%nat ->
  forall w, rem_dvd_scan_hi fuel l2 h2 l0 h0 c1 lo ceil Hlo acc = Some w ->
    acc = Some w
    \/ exists c (Hc : 0 < c),
         lo <= c <= c1 /\ rem_block_last l2 h2 c l0 h0 Hc = Some w.
Proof.
  elim: fuel c1 acc => [|k IH] c1 acc Hf /=; first by move: Hf; lia.
  case: (Z_lt_dec c1 lo) => Hh; first by move=> w Hw; left.
  set Hpos := BackwardRemOps.Private.rem_dvd_scan_hi_obligation_1 c1 lo Hlo Hh.
  set acc' := rem_acc_max acc (rem_block_last l2 h2 c1 l0 h0 Hpos).
  have Hstep : forall w, acc' = Some w ->
    acc = Some w \/ exists c (Hc : 0 < c),
      lo <= c <= c1 /\ rem_block_last l2 h2 c l0 h0 Hc = Some w.
  { move=> w /rem_acc_max_cases [Ha|Hb]; first by left.
    right. exists c1, Hpos. split=> //. lia. }
  case Hex : (match acc' with Some a => a =? ceil | None => false end);
    first exact: Hstep.
  move=> w Hw.
  have [Ha|[c [Hc [Hr HE]]]] := IH (c1 - 1) acc' ltac:(move: Hf; lia) w Hw.
  - exact: Hstep.
  - right. exists c, Hc. split=> //. lia.
Qed.

(** ** Exhaustion, for the dividend scans.

    The divisor twins ([rem_div_scan_lo_exhausted] and its mate) say the scan
    stops [fuel] steps in.  These say what the *dividend* scans return there,
    and it is not a position but the fallback: with no block anywhere in the
    window there is nothing to accumulate, so the accumulator is still [None]
    when the budget runs out and the answer is the safe floor (resp. ceiling)
    the [O] case installs.

    The [None] accumulator is what rules the early exit out -- a scan that had
    already reached [floor] would have stopped -- so these are stated on the
    initial accumulator only, which is how [rem_bwd_dvd] calls them. *)
Lemma rem_dvd_scan_lo_exhausted (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                (l0 : Z) (h0 : WithTop.with_top Z)
                                (c1 hi floor : Z) (Hc1 : 0 < c1) :
  c1 + Z.of_nat fuel <= hi + 1 ->
  (forall x (Hx : 0 < x), c1 <= x < c1 + Z.of_nat fuel ->
             rem_block_first l2 h2 x l0 h0 Hx = None) ->
  rem_dvd_scan_lo fuel l2 h2 l0 h0 c1 hi floor Hc1 None = Some floor.
Proof.
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 Hf Hnone; cbn [rem_dvd_scan_lo] => //.
  case: (Z.ltb_spec hi c1) => Hh; first by move: Hf; lia.
  rewrite (Hnone c1 Hc1 ltac:(lia)) /rem_acc_min /=.
  apply: IH; [lia | move=> x Hx Hr; apply: Hnone; lia].
Qed.

Lemma rem_dvd_scan_hi_exhausted (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                (l0 : Z) (h0 : WithTop.with_top Z)
                                (c1 lo ceil : Z) (Hlo : 0 < lo) :
  lo - 1 <= c1 - Z.of_nat fuel ->
  (forall x (Hx : 0 < x), c1 - Z.of_nat fuel < x <= c1 ->
             rem_block_last l2 h2 x l0 h0 Hx = None) ->
  rem_dvd_scan_hi fuel l2 h2 l0 h0 c1 lo ceil Hlo None = Some ceil.
Proof.
  elim: fuel c1 => [|k IH] c1 Hf Hnone; cbn [rem_dvd_scan_hi] => //.
  case: (Z_lt_dec c1 lo) => Hh; first by move: Hf; lia.
  rewrite (Hnone c1 (BackwardRemOps.Private.rem_dvd_scan_hi_obligation_1 c1 lo Hlo Hh)
             ltac:(lia)) /rem_acc_max /=.
  apply: IH; [lia | move=> x Hx Hr; apply: Hnone; lia].
Qed.

(** * The leaf's collecting sets

    The leaf solves a non-negative dividend against a positive divisor and a
    non-negative result.  Its two answers over-approximate these. *)

Definition rem_leaf_sol (l2 : Z) (h2 : WithTop.with_top Z)
                        (l1 : Z) (h1 : WithTop.with_top Z)
                        (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) : Prop :=
  c2 ∈ γ[itv] (WithTop.NotTop l2, h2)
  /\ c1 ∈ γ[itv] (WithTop.NotTop l1, h1)
  /\ Z.rem c2 c1 ∈ γ[itv] (WithTop.NotTop l0, h0).

(** ** Facts every branch uses *)

(** A remainder never reaches the divisor, so a divisor at or below [l0]
    cannot produce a result at or above [l0]. *)
Lemma rem_leaf_divisor_lb (l2 : Z) (h2 : WithTop.with_top Z)
                          (l1 : Z) (h1 : WithTop.with_top Z)
                          (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 -> l0 + 1 <= c1.
Proof.
  move=> Hl2 Hl1 [Hc2 [Hc1 Hr]].
  have Hlo2 := gamma_itv_low l2 h2 c2 Hc2.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hc1.
  have Hlo0 := gamma_itv_low l0 h0 _ Hr.
  have Hb : 0 <= Z.rem c2 c1 < c1.
  { have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
    apply: Z.mod_pos_bound; lia. }
  lia.
Qed.

(** A remainder never exceeds a non-negative dividend, so the same holds of
    the dividend's own top. *)
Lemma rem_leaf_dividend_lb (l2 : Z) (h2 : WithTop.with_top Z)
                           (l1 : Z) (h1 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 -> l0 <= c2.
Proof.
  move=> Hl2 Hl1 [Hc2 [Hc1 Hr]].
  have Hlo2 := gamma_itv_low l2 h2 c2 Hc2.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hc1.
  have Hlo0 := gamma_itv_low l0 h0 _ Hr.
  have Hle : Z.rem c2 c1 <= c2.
  { have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
    have := Z.mod_le c2 c1 ltac:(lia) ltac:(lia). lia. }
  lia.
Qed.

(** A divisor strictly above the dividend leaves it alone. *)
Lemma rem_leaf_above (c2 c1 : Z) : 0 <= c2 -> c2 < c1 -> Z.rem c2 c1 = c2.
Proof.
  move=> H1 H2. have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
  exact: Z.mod_small.
Qed.

(** A solution is a feasible divisor, in the sense the scans test for. *)
Lemma rem_leaf_sol_meetsb (l2 : Z) (h2 : WithTop.with_top Z)
                          (l1 : Z) (h1 : WithTop.with_top Z)
                          (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  forall Hc1 : 0 < c1, rem_img_meetsb l2 h2 c1 l0 h0 Hc1.
Proof.
  move=> Hl2 Hl1 H2ne H0ne Hsol Hc1.
  apply/(rem_img_meetsb_iff l2 h2 c1 l0 h0 Hc1 Hl2 H2ne H0ne).
  have [Ha [_ Hc]] := Hsol. by exists c2, (Z.rem c2 c1).
Qed.

(** ...and a member of its own divisor's block. *)
Lemma rem_leaf_sol_block (l2 : Z) (h2 : WithTop.with_top Z)
                         (l1 : Z) (h1 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 -> rem_block l2 h2 c1 l0 h0 c2.
Proof. by move=> [Ha [_ Hc]]. Qed.

(** ** Reading the leaf's boolean tests *)

Lemma rem_bwd_hi_ltb_true (h : WithTop.with_top Z) (v x : Z) :
  rem_bwd_hi_ltb h v = true -> rem_ne x h -> x < v.
Proof. rewrite /rem_bwd_hi_ltb /rem_ne. case: h => [|H] // /Z.ltb_lt. lia. Qed.

Lemma rem_bwd_hi_ltb_false (h : WithTop.with_top Z) (v : Z) :
  rem_bwd_hi_ltb h v = false -> rem_ne v h.
Proof. rewrite /rem_bwd_hi_ltb /rem_ne. case: h => [|H] // /Z.ltb_ge. lia. Qed.

(** [rem_bwd_hi_ltb h v = true] means [h] is finite and below [v]. *)
Lemma rem_bwd_hi_ltb_finite (h : WithTop.with_top Z) (v : Z) :
  rem_bwd_hi_ltb h v = true ->
  exists H, h = WithTop.NotTop H /\ H < v.
Proof. rewrite /rem_bwd_hi_ltb. case: h => [|H] // /Z.ltb_lt. by exists H. Qed.

(** A value in both the dividend range and the result range witnesses the
    test. *)
Lemma rem_bwd_meets_witness (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) (x : Z) :
  l2 <= x -> rem_ne x h2 -> l0 <= x -> rem_ne x h0 ->
  rem_bwd_meets l2 h2 l0 h0 = true.
Proof.
  rewrite /rem_bwd_meets /rem_ne.
  case: h2 => [|H2]; case: h0 => [|H0] //= H1 H2' H3 H4;
    apply/Z.leb_le; lia.
Qed.

(** A divisor above the dividend is feasible only if the two ranges meet, so a
    failing test caps every solution's divisor at the dividend's top. *)
Lemma rem_bwd_not_meets_bound (l2 H2 l1 : Z) (h1 : WithTop.with_top Z)
                              (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 ->
  rem_leaf_sol l2 (WithTop.NotTop H2) l1 h1 l0 h0 c2 c1 ->
  rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0 = false -> c1 <= H2.
Proof.
  move=> Hl2 Hl1 Hsol Hm.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hlo2 := gamma_itv_low l2 (WithTop.NotTop H2) c2 Hg2.
  have Hhi2 := gamma_itv_high _ H2 c2 Hg2.
  case: (Z.leb_spec c1 H2) => // Hgt. exfalso.
  have Heq : Z.rem c2 c1 = c2 by apply: rem_leaf_above; lia.
  rewrite Heq in Hg0.
  have Hlo0 := gamma_itv_low l0 h0 c2 Hg0.
  have Hne0 := gamma_itv_ne l0 h0 c2 Hg0.
  by rewrite (rem_bwd_meets_witness l2 (WithTop.NotTop H2) l0 h0 c2) in Hm.
Qed.

(** ** The divisor's two bounds are sound *)

Lemma rem_bwd_d1lo_sound (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l1 : Z) (h1 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 <= c1.
Proof.
  move=> Hl2 Hl1 H2ne H0ne Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hg1.
  have Hdlb := rem_leaf_divisor_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  (* the two facts that survive the case split: the band's bottom is below
     [c1], and [c1] passes the scans' feasibility test *)
  have Hc1 : 0 < c1 by lia.
  have Hband : Z.max 1 (Z.max l1 (l0 + 1)) <= c1 by lia.
  have Hmb := rem_leaf_sol_meetsb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne
                Hsol Hc1.
  clear Hsol Hg2 Hg1 Hg0 Hdlb Hlo1 H2ne H0ne.
  rewrite /rem_bwd_d1lo.
  case: h2 Hmb => [|H2] Hmb.
  - (* an unbounded dividend makes every divisor span, so the band always
       fires -- and the unreachable branch returns the same value anyway *)
    by case: (match h1 with
              | WithTop.Top => true
              | WithTop.NotTop v => Z.max 1 (Z.max l1 (l0 + 1)) <=? v
              end); lia.
  - case: (match ZInterval.meet_ub h1 (WithTop.NotTop (H2 - l2 + 1)) with
           | WithTop.Top => true
           | WithTop.NotTop v => Z.max 1 (Z.max l1 (l0 + 1)) <=? v
           end); first lia.
    set cap := match h1 with
               | WithTop.Top => H2 + 1
               | WithTop.NotTop H1 => Z.min H1 (H2 + 1)
               end.
    case: (Z.leb_spec (rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0
                         (Z.max 1 (Z.max l1 (l0 + 1))) cap
                         (BackwardRemOps.Private.rem_bwd_d1lo_obligation_1 l1 l0)) c1)
      => // Hgt.
    exfalso.
    have := rem_div_scan_lo_skipped fuel l2 (WithTop.NotTop H2) l0 h0
              (Z.max 1 (Z.max l1 (l0 + 1))) cap c1
              (BackwardRemOps.Private.rem_bwd_d1lo_obligation_1 l1 l0) ltac:(lia) Hc1.
    by rewrite Hmb.
Qed.

(** A feasible divisor at or below where a downward scan starts is never
    passed: the scan only steps over candidates it has verified infeasible. *)
Lemma rem_div_scan_hi_bound (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) (start lo c1 : Z)
                            (Hlo : 0 < lo) (Hc1 : 0 < c1) :
  rem_img_meetsb l2 h2 c1 l0 h0 Hc1 -> c1 <= start ->
  c1 <= rem_div_scan_hi fuel l2 h2 l0 h0 start lo Hlo.
Proof.
  move=> Hmb Hle.
  case: (Z.leb_spec c1 (rem_div_scan_hi fuel l2 h2 l0 h0 start lo Hlo)) => // Hgt.
  exfalso.
  have := rem_div_scan_hi_skipped fuel l2 h2 l0 h0 start lo c1 Hlo
            ltac:(lia) Hc1.
  by rewrite Hmb.
Qed.

Lemma rem_bwd_d1hi_sound (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l1 : Z) (h1 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  rem_ne c1 (rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 H2ne H0ne Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hc1 : 0 < c1.
  { have := gamma_itv_low l1 h1 c1 Hg1. lia. }
  have Hmb := rem_leaf_sol_meetsb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne
                Hsol Hc1.
  rewrite /rem_bwd_d1hi /rem_bwd_d1hi_at; cbv zeta.
  case: h2 Hsol H2ne Hmb Hg2 => [|H2] Hsol H2ne Hmb Hg2; first exact: Hne1.
  case Em : (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0).
  - clear Hsol Hg2 H2ne.
    case: h1 Hne1 Hg1 => [|H1] Hne1 Hg1 //.
    case: (Z.leb_spec H1 (H2 - l2 + 1)) => Hw; first exact: Hne1.
    rewrite /=. case: (Z.ltb_spec H2 H1) => Hlt; first exact: Hne1.
    rewrite /rem_ne. by apply: rem_div_scan_hi_bound.
  - (* the ranges do not meet, so no divisor exceeds the dividend's top *)
    have Hc1H2 := rem_bwd_not_meets_bound l2 H2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol Em.
    clear Hsol Hg2 H2ne.
    case: h1 Hne1 Hg1 => [|H1] Hne1 Hg1.
    + rewrite /rem_ne. by apply: rem_div_scan_hi_bound.
    + case: (Z.leb_spec H1 (H2 - l2 + 1)) => Hw; first exact: Hne1.
      have Hne1' : c1 <= H1 := Hne1.
      rewrite /=. rewrite /rem_ne. apply: rem_div_scan_hi_bound => //. lia.
Qed.

(** ** The dividend's refinement is sound *)

(** A scan whose accumulator is already inhabited never returns [None]:
    [rem_acc_min] / [rem_acc_max] of a [Some] stays [Some]. *)
Lemma rem_dvd_scan_lo_acc_some (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                               (l0 : Z) (h0 : WithTop.with_top Z)
                               (c1 hi floor : Z) (Hc1 : 0 < c1) :
  forall w, rem_dvd_scan_lo fuel l2 h2 l0 h0 c1 hi floor Hc1 (Some w) <> None.
Proof.
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 /= w.
  - done.
  - case: (Z.ltb_spec hi c1) => Hh.
    + done.
    + case: (rem_block_first l2 h2 c1 l0 h0 Hc1) => [v|].
      * rewrite /rem_acc_min /=.
        case: (Z.min w v =? floor) => /=; first done.
        exact: (IH (c1 + 1) (BackwardRemOps.Private.rem_dvd_scan_lo_obligation_1 c1 Hc1)
                  (Z.min w v)).
      * rewrite /rem_acc_min /=.
        case: (w =? floor) => /=; first done.
        exact: (IH (c1 + 1) (BackwardRemOps.Private.rem_dvd_scan_lo_obligation_1 c1 Hc1) w).
Qed.

Lemma rem_dvd_scan_hi_acc_some (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                               (l0 : Z) (h0 : WithTop.with_top Z)
                               (c1 lo ceil : Z) (Hlo : 0 < lo) :
  forall w, rem_dvd_scan_hi fuel l2 h2 l0 h0 c1 lo ceil Hlo (Some w) <> None.
Proof.
  elim: fuel c1 => [|k IH] c1 /= w; first done.
  case: (Z_lt_dec c1 lo) => Hh.
  - done.
  - case: (rem_block_last l2 h2 c1 l0 h0
             (BackwardRemOps.Private.rem_dvd_scan_hi_obligation_1 c1 lo Hlo Hh)) => [v|].
    + rewrite /rem_acc_max /=.
      case: (Z.max w v =? ceil) => /=; first done.
      exact: (IH (c1 - 1) (Z.max w v)).
    + rewrite /rem_acc_max /=.
      case: (w =? ceil) => /=; first done.
      exact: (IH (c1 - 1) w).
Qed.

(** A scan that passes a feasible divisor returns [Some]. *)
Lemma rem_dvd_scan_lo_some (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z)
                           (c1 hi floor c : Z) (Hc1 : 0 < c1) (Hc : 0 < c) :
  c1 <= c <= hi -> rem_block_first l2 h2 c l0 h0 Hc <> None ->
  rem_dvd_scan_lo fuel l2 h2 l0 h0 c1 hi floor Hc1 None <> None.
Proof.
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 Hr Hbl /=; first done.
  case: (Z.ltb_spec hi c1) => Hh.
  - exfalso. lia.
  - set Hs := BackwardRemOps.Private.rem_dvd_scan_lo_obligation_1 c1 Hc1.
    case: (Z.eqb_spec c1 c) => Hce.
    + have Hcbl : rem_block_first l2 h2 c1 l0 h0 Hc1 <> None
        by rewrite (rem_block_first_at l2 h2 c1 c l0 h0 Hc1 Hc Hce); exact: Hbl.
      case: (rem_block_first l2 h2 c1 l0 h0 Hc1) Hcbl => [v|] Hcbl //.
      rewrite /rem_acc_min /=.
      case: (v =? floor) => /=; first done.
      exact: (rem_dvd_scan_lo_acc_some k l2 h2 l0 h0 (c1 + 1) hi floor Hs v).
    + case: (rem_block_first l2 h2 c1 l0 h0 Hc1) => [v|].
      * rewrite /rem_acc_min /=.
        case: (v =? floor) => /=; first done.
        exact: (rem_dvd_scan_lo_acc_some k l2 h2 l0 h0 (c1 + 1) hi floor Hs v).
      * rewrite /rem_acc_min /=.
        have Hr' : c1 + 1 <= c <= hi by lia.
        exact: (IH (c1 + 1) Hs Hr' Hbl).
Qed.

Lemma rem_dvd_scan_hi_some (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z)
                           (c1 lo ceil c : Z) (Hlo : 0 < lo) (Hc : 0 < c) :
  lo <= c <= c1 -> rem_block_last l2 h2 c l0 h0 Hc <> None ->
  rem_dvd_scan_hi fuel l2 h2 l0 h0 c1 lo ceil Hlo None <> None.
Proof.
  elim: fuel c1 => [|k IH] c1 Hr Hbl /=.
  - done.
  - case: (Z_lt_dec c1 lo) => Hh.
    + exfalso. lia.
    + set Hp := BackwardRemOps.Private.rem_dvd_scan_hi_obligation_1 c1 lo Hlo Hh.
      case: (Z.eqb_spec c1 c) => Hce.
      * have Hcbl : rem_block_last l2 h2 c1 l0 h0 Hp <> None
          by rewrite (rem_block_last_at l2 h2 c1 c l0 h0 Hp Hc Hce); exact: Hbl.
        case: (rem_block_last l2 h2 c1 l0 h0 Hp) Hcbl => [v|] Hcbl //.
        rewrite /rem_acc_max /=.
        case: (v =? ceil) => /=; first done.
        exact: (rem_dvd_scan_hi_acc_some k l2 h2 l0 h0 (c1 - 1) lo ceil Hlo v).
      * case: (rem_block_last l2 h2 c1 l0 h0 Hp) => [v|].
        -- rewrite /rem_acc_max /=.
           case: (v =? ceil) => /=; first done.
           exact: (rem_dvd_scan_hi_acc_some k l2 h2 l0 h0 (c1 - 1) lo ceil Hlo v).
        -- rewrite /rem_acc_max /=.
           have Hr' : lo <= c <= c1 - 1 by lia.
           exact: (IH (c1 - 1) Hr' Hbl).
Qed.

(** The representative divisor [r = min(c1, H2+1)] keeps [c2]'s remainder in the
    window: if [c1 > H2] the remainder is [c2] (which is in the window), else it
    is [c2 rem c1] (which is). *)
Lemma rem_bwd_rep_blk (l2 H2 c1 l0 : Z) (h0 : WithTop.with_top Z) (c2 c1' : Z) :
  0 <= l2 -> 0 < c1' -> 0 <= l0 -> l2 <= H2 -> 0 <= c2 -> l2 <= c2 -> c2 <= H2 ->
  l0 <= Z.rem c2 c1' -> rem_ne (Z.rem c2 c1') h0 ->
  Z.rem c2 (Z.min c1' (H2+1)) ∈ γ[itv] (WithTop.NotTop l0, h0).
Proof.
  move=> Hl2 Hc1 Hl0 H2ne Hc2 Hl2c2 Hc2H2 Hrlo Hrh0.
  set r := Z.min c1' (H2+1).
  case: (Z.leb_spec H2 c1') => Hle.
  - case: (Z.leb_spec c1' (H2+1)) => Hc1p.
    + have Hr : r = c1' by rewrite /r; lia.
      rewrite Hr. apply: gamma_itv_mk.
      * exact: Hrlo.
      * exact: Hrh0.
    + have Hr : r = H2+1 by rewrite /r; lia.
      rewrite Hr.
      have Heq : Z.rem c2 (H2+1) = c2 by apply: rem_leaf_above; lia.
      rewrite Heq.
      have Heq2 : Z.rem c2 c1' = c2 by apply: rem_leaf_above; lia.
      have Hlo : l0 <= c2 by rewrite -Heq2; exact: Hrlo.
      have Hhi : rem_ne c2 h0 by rewrite -Heq2; exact: Hrh0.
      apply: gamma_itv_mk; [exact Hlo | exact Hhi].
  - have Hr : r = c1' by rewrite /r; lia.
    rewrite Hr. apply: gamma_itv_mk.
    * exact: Hrlo.
    * exact: Hrh0.
Qed.

(** The representative divisor lies in the scan window, given it is nonempty. *)
Lemma rem_bwd_rep_in (d1lo c1 : Z) (d1hi : WithTop.with_top Z) (H2 scap : Z) :
  d1lo <= c1 -> rem_ne c1 d1hi -> d1lo <= scap ->
  scap = match d1hi with WithTop.Top => H2+1 | WithTop.NotTop v => Z.min v (H2+1) end ->
  d1lo <= Z.min c1 (H2+1) <= scap.
Proof.
  move=> Hd1lo Hc1d1hi Hd1scap Hscap.
  case: d1hi Hc1d1hi Hscap Hd1scap => [|v] Hc1d1hi Hscap Hd1scap.
  - rewrite Hscap in Hd1scap. split.
    + apply: (Z.min_glb c1 (H2+1) d1lo). exact: Hd1lo. exact: Hd1scap.
    + rewrite Hscap. exact: (Z.le_min_r c1 (H2+1)).
  - have Hc1v : c1 <= v := Hc1d1hi.
    rewrite Hscap in Hd1scap. split.
    + apply: (Z.min_glb c1 (H2+1) d1lo). exact: Hd1lo.
      apply: (Z.le_trans _ (Z.min v (H2+1)) _). exact: Hd1scap. apply: Z.le_min_r.
    + rewrite Hscap. apply: (Z.min_le_compat c1 v (H2+1) (H2+1) Hc1v (Z.le_refl (H2+1))).
Qed.

(** On an empty range the divisor [c1] must sit above [H2], and [d1hi]'s
    "above" test fires. *)
Lemma rem_bwd_above_of (d1lo c1 : Z) (d1hi : WithTop.with_top Z) (H2 scap : Z) :
  d1lo <= c1 -> rem_ne c1 d1hi ->
  scap = match d1hi with WithTop.Top => H2+1 | WithTop.NotTop v => Z.min v (H2+1) end ->
  scap < d1lo ->
  H2 < c1
  /\ (match d1hi with WithTop.Top => true | WithTop.NotTop v => Z.ltb H2 v end)
     = true.
Proof.
  (* Stated as a boolean *equation*, not as [is_true] of the match: the caller
     rewrites the fallback's guard with it, and a [match] whose branches are
     [is_true …] is not a rewritable relation. *)
  move=> Hd1lo Hc1d1hi Hscap Hempty.
  rewrite Hscap in Hempty.
  clear Hscap.
  case: d1hi Hc1d1hi Hempty => [|v] Hc1d1hi Hempty.
  - (* d1hi = Top: H2+1 < c1 *)
    split.
    + have : H2 + 1 < c1 by lia. lia.
    + done.
  - have Hc1v : c1 <= v := Hc1d1hi.
    case: (Z.leb_spec v (H2+1)) => Hv.
    + (* min = v < c1 <= v, contra *)
      have : v < c1 by lia. exfalso. lia.
    + (* min = H2+1 < c1 *)
      split.
      * have : H2 + 1 < c1 by lia. lia.
      * apply/Z.ltb_lt. have : H2 + 1 < c1 by lia. lia.
Qed.

(** On an empty range ([hi < c1]) the low scan returns [Some floor] when the
    fuel is [O], and [None] otherwise. *)
Lemma rem_dvd_scan_lo_empty (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z)
                            (c1 hi floor : Z) (Hc1 : 0 < c1) :
  hi < c1 ->
  rem_dvd_scan_lo fuel l2 h2 l0 h0 c1 hi floor Hc1 None =
  match fuel with Fuel.Stop => Some floor | Fuel.More _ => None end.
Proof.
  move=> Hlt. elim: fuel => [|k IH] /=; first by rewrite /rem_dvd_scan_lo.
  rewrite /rem_dvd_scan_lo (proj2 (Z.ltb_lt hi c1) Hlt). done.
Qed.

Lemma rem_dvd_scan_hi_empty (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z)
                            (c1 lo ceil : Z) (Hlo : 0 < lo) :
  c1 < lo ->
  rem_dvd_scan_hi fuel l2 h2 l0 h0 c1 lo ceil Hlo None =
  match fuel with Fuel.Stop => Some ceil | Fuel.More _ => None end.
Proof.
  move=> Hlt. elim: fuel => [|k IH] /=; first by rewrite /rem_dvd_scan_hi.
  by case: (Z_lt_dec c1 lo) => Hd; [|lia].
Qed.

(** Past the cap, an unbounded dividend's blocks stop being distinguishable.

    For [c] beyond [max(l2, h0)] every divisor sees the whole of [[l0,h0]] as
    its window, and the block's first element is then either [max(l2,l0)] --
    the same for all of them -- or [c + l0], which only grows.  Either way a
    solution at a *larger* divisor is matched, at or below, by a block at [c]
    itself.  That is what makes the unbounded branch's cap exact; without it
    the branch could only return the floor, which is not attained
    ([[10,+inf) rem [7,7] = [0,0]] starts at 14). *)
Lemma rem_block_first_tail (l2 l0 : Z) (h0 : WithTop.with_top Z) (c c' y : Z)
                           (Hc : 0 < c) :
  0 <= l2 -> 0 <= l0 -> rem_ne l0 h0 ->
  (match h0 with
   | WithTop.Top => Z.max l2 l0
   | WithTop.NotTop H0 => Z.max l2 H0
   end) + 1 <= c -> c <= c' ->
  rem_block l2 WithTop.Top c' l0 h0 y ->
  exists y', rem_block_first l2 WithTop.Top c l0 h0 Hc = Some y' /\ y' <= y.
Proof.
  move=> Hl2 Hl0 H0ne Hcap Hcc' Hblk.
  have Hc' : 0 < c' by lia.
  have [Hyl2 [_ Hyw]] :=
    proj1 (rem_block_iff l2 WithTop.Top c' l0 h0 y Hl2 Hc') Hblk.
  have Hy0 : 0 <= y by lia.
  have Hyrem : Z.rem y c' = y mod c' by apply: rem_is_mod; lia.
  have [m [Hm Hmy]] : exists m, rem_block l2 WithTop.Top c l0 h0 m /\ m <= y.
  { have Hmod : 0 <= y mod c' <= y.
    { have := Z.mod_pos_bound y c' Hc'. have := Z.mod_le y c' Hy0 Hc'. lia. }
    clear Hblk.
    move: Hcap Hyw H0ne. case: h0 => [|H0] Hcap Hyw H0ne.
    - (* an unbounded result range: the window is all of [[l0, c-1]] *)
      exists (Z.max l2 l0). split;
        last by move: Hyw; rewrite /rem_window_hi; lia.
      apply/(rem_block_iff l2 WithTop.Top c l0 WithTop.Top (Z.max l2 l0) Hl2 Hc).
      have Hr : Z.rem (Z.max l2 l0) c = Z.max l2 l0
        by apply: rem_leaf_above; lia.
      by rewrite Hr /rem_window_hi; split; [lia | split; [exact I | lia]].
    - have H0ne' : l0 <= H0 := H0ne.
      case: (Z.le_gt_cases l2 H0) => Hcase.
      + (* the dividend range reaches into the result range: the smallest
           dividend of all, [max(l2,l0)], is in this block *)
        exists (Z.max l2 l0). split; last by move: Hyw; rewrite /rem_window_hi; lia.
        apply/(rem_block_iff l2 WithTop.Top c l0 (WithTop.NotTop H0)
                 (Z.max l2 l0) Hl2 Hc).
        have Hr : Z.rem (Z.max l2 l0) c = Z.max l2 l0
          by apply: rem_leaf_above; lia.
        by rewrite Hr /rem_window_hi; split; [lia | split; [exact I | lia]].
      + (* the dividend starts above the result range: the block begins at
           [c + l0], and a larger divisor only pushes it further out *)
        exists (c + l0). split.
        * apply/(rem_block_iff l2 WithTop.Top c l0 (WithTop.NotTop H0)
                   (c + l0) Hl2 Hc).
          have Hr : Z.rem (c + l0) c = l0.
          { have -> : Z.rem (c + l0) c = (c + l0) mod c by apply: rem_is_mod; lia.
            have -> : c + l0 = l0 + 1 * c by lia.
            by rewrite Z_mod_plus_full Z.mod_small; lia. }
          by rewrite Hr /rem_window_hi; split; [lia | split; [exact I | lia]].
        * have Hq : y = c' * (y / c') + y mod c'
            by have := Z.div_mod y c' ltac:(lia); lia.
          have Hqp : 0 <= y / c' by apply: Z.div_pos; lia.
          have Hq1 : 1 <= y / c'.
          { case: (Z.eq_dec (y / c') 0) => [E|E]; last lia.
            exfalso. move: Hq Hyw. rewrite E /rem_window_hi. lia. }
          have Hmul : c' <= c' * (y / c') by nia.
          move: Hyw. rewrite /rem_window_hi. lia. }
  have := rem_block_first_spec l2 WithTop.Top c l0 h0 Hc Hl2 Hl0.
  case E : (rem_block_first l2 WithTop.Top c l0 h0 Hc) => [v|];
    last by move=> Hnone; exfalso; exact: (Hnone m Hm).
  move=> [_ Hmin]. exists v. split=> //. have := Hmin m Hm. lia.
Qed.

(** The unbounded-dividend branch: one scan, over the divisors up to a cap the
    lemma above makes exact.  [scap] is abstract here, with the two properties
    the caller establishes: it is at or above [d1lo], and whenever it falls
    short of a solution's divisor it is at least the cap. *)
Lemma rem_bwd_dvd_top_scan (fuel : Fuel.t) (l2 l1 : Z) (h1' : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z)
                           (d1lo scap : Z) (Hd1lo : 0 < d1lo) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l0 h0 ->
  d1lo <= c1 -> d1lo <= scap ->
  (scap < c1 ->
   (match h0 with
    | WithTop.Top => Z.max l2 l0
    | WithTop.NotTop H0 => Z.max l2 H0
    end) + 1 <= scap) ->
  rem_leaf_sol l2 WithTop.Top l1 h1' l0 h0 c2 c1 ->
  c2 ∈ γ[itv]
    match rem_dvd_scan_lo fuel l2 WithTop.Top l0 h0 d1lo scap (Z.max l2 l0)
                          Hd1lo None with
    | Some lov => (WithTop.NotTop lov, WithTop.Top)
    | None => ZInterval.bottom
    end.
Proof.
  move=> Hl2 Hl1 Hl0 H0ne Hd1lo' Hscap Hcap Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hc1 : 0 < c1 by have := gamma_itv_low l1 h1' c1 Hg1; lia.
  have Hl2c2 : l2 <= c2 := gamma_itv_low l2 WithTop.Top c2 Hg2.
  have Hblk : rem_block l2 WithTop.Top c1 l0 h0 c2
    := rem_leaf_sol_block l2 WithTop.Top l1 h1' l0 h0 c2 c1 Hsol.
  (* a divisor inside the scan range whose block reaches at or below [c2] *)
  have [c [Hc [Hcr [y [Hy Hyc2]]]]] :
    exists c (Hc : 0 < c),
      d1lo <= c <= scap
      /\ exists y, rem_block_first l2 WithTop.Top c l0 h0 Hc = Some y
                   /\ y <= c2.
  { case: (Z.le_gt_cases c1 scap) => Hcs.
    - exists c1, Hc1. split; first lia.
      have := rem_block_first_spec l2 WithTop.Top c1 l0 h0 Hc1 Hl2 Hl0.
      case E : (rem_block_first l2 WithTop.Top c1 l0 h0 Hc1) => [v|];
        last by move=> Hnone; exfalso; exact: (Hnone c2 Hblk).
      move=> [_ Hmin]. exists v. split=> //. exact: Hmin c2 Hblk.
    - have Hsc : 0 < scap by lia.
      exists scap, Hsc. split; first lia.
      have [y [Hy Hyc2]] := rem_block_first_tail l2 l0 h0 scap c1 c2 Hsc
                              Hl2 Hl0 H0ne (Hcap Hcs) ltac:(lia) Hblk.
      by exists y. }
  have Hfl := rem_block_first_floor_all l2 WithTop.Top l0 h0 Hl2 Hl0.
  case Ev : (rem_dvd_scan_lo fuel l2 WithTop.Top l0 h0 d1lo scap
               (Z.max l2 l0) Hd1lo None) => [lov|].
  - have [_ [_ J3]] := rem_dvd_scan_lo_sound fuel l2 WithTop.Top l0 h0
                         d1lo scap (Z.max l2 l0) Hd1lo None Hfl ltac:(done).
    have H := J3 c Hc y Hcr Hy. rewrite Ev in H.
    have Hlov : lov <= y := H.
    apply: gamma_itv_mk; [lia | done].
  - exfalso.
    exact: (rem_dvd_scan_lo_some fuel l2 WithTop.Top l0 h0 d1lo scap
              (Z.max l2 l0) c Hd1lo Hc Hcr ltac:(by rewrite Hy) Ev).
Qed.

(** The finite ([h2 = NotTop H2]) case of the dividend refinement: the two
    scans over the divisor range [[d1lo, scap]], with the fallback when the
    range is empty.  [d1lo] / [d1hi] are the divisor range's bounds already
    computed, [scap] caps the dividend scan at [d1hi] and [H2 + 1]. *)
Lemma rem_bwd_dvd_finite (fuel : Fuel.t) (l2 H2 l1 : Z) (h1' : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z)
                         (d1lo : Z) (Hd1lo : 0 < d1lo)
                         (d1hi : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> l2 <= H2 ->
  d1lo <= c1 -> rem_ne c1 d1hi ->
  rem_leaf_sol l2 (WithTop.NotTop H2) l1 h1' l0 h0 c2 c1 ->
  c2 ∈ γ[itv]
    (let scap := match d1hi with
                 | WithTop.Top => H2 + 1
                 | WithTop.NotTop v => Z.min v (H2 + 1)
                 end in
     let lov := rem_dvd_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0
                                d1lo scap (Z.max l2 l0) Hd1lo None in
     let hiv := rem_dvd_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0
                                scap d1lo H2 Hd1lo None in
     match lov, hiv with
     | Some lov, Some hiv => (WithTop.NotTop lov, WithTop.NotTop hiv)
     | _, _ =>
         if andb (match d1hi with
                  | WithTop.Top => true
                  | WithTop.NotTop v => Z.ltb H2 v
                  end) (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0)
         then (WithTop.NotTop (Z.max l2 l0), ZInterval.meet_ub (WithTop.NotTop H2) h0)
         else ZInterval.bottom
     end).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne' Hd1lo' Hd1hi' Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hc1 : 0 < c1.
  { have [_ [Hg _]] := Hsol. have := gamma_itv_low l1 h1' c1 Hg. lia. }
  have Hc2 : 0 <= c2.
  { have H := gamma_itv_low l2 (WithTop.NotTop H2) c2 Hg2. lia. }
  have Hl2c2 : l2 <= c2 by have := gamma_itv_low l2 (WithTop.NotTop H2) c2 Hg2.
  have Hc2H2 : c2 <= H2 by have := gamma_itv_high (WithTop.NotTop l2) H2 c2 Hg2.
  have Hrlo : l0 <= Z.rem c2 c1 by have := gamma_itv_low l0 h0 _ Hg0.
  have Hr_h0 : rem_ne (Z.rem c2 c1) h0 by exact: (gamma_itv_ne l0 h0 _ Hg0).
  have Hrle : Z.rem c2 c1 <= c2.
  { have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
    have := Z.mod_le c2 c1 ltac:(lia) Hc1. lia. }
  have Hfloor : Z.max l2 l0 <= c2 by lia.
  set scap := match d1hi with
              | WithTop.Top => H2 + 1
              | WithTop.NotTop v => Z.min v (H2 + 1)
              end.
  set r := Z.min c1 (H2 + 1).
  have Hscap : scap = match d1hi with
                      | WithTop.Top => H2+1
                      | WithTop.NotTop v => Z.min v (H2+1)
                      end by rewrite /scap.
  have Hrpos : 0 < r by rewrite /r; lia.
  have Hr_blk : Z.rem c2 r ∈ γ[itv] (WithTop.NotTop l0, h0).
  { exact: (rem_bwd_rep_blk l2 H2 c1 l0 h0 c2 c1 Hl2 Hc1 Hl0 H2ne' Hc2 Hl2c2 Hc2H2
              Hrlo Hr_h0). }
  have Hc2_blk : rem_block l2 (WithTop.NotTop H2) r l0 h0 c2.
  { rewrite /rem_block. split; [exact: Hg2 | exact: Hr_blk]. }
  have Hr_bf : rem_block_first l2 (WithTop.NotTop H2) r l0 h0 Hrpos <> None.
  { have Hspec := rem_block_first_spec l2 (WithTop.NotTop H2) r l0 h0 Hrpos Hl2 Hl0.
    case E : (rem_block_first l2 (WithTop.NotTop H2) r l0 h0 Hrpos) => [v|] //.
    exfalso. move: Hspec; rewrite E => Hnone. exact: (Hnone c2 Hc2_blk). }
  have Hr_bl : rem_block_last l2 (WithTop.NotTop H2) r l0 h0 Hrpos <> None.
  { have Hspec := rem_block_last_spec l2 H2 r l0 h0 Hrpos Hl2 Hl0 H2ne'.
    case E : (rem_block_last l2 (WithTop.NotTop H2) r l0 h0 Hrpos) => [v|] //.
    exfalso. move: Hspec; rewrite E => Hnone. exact: (Hnone c2 Hc2_blk). }
  (* case on whether the scan range is empty *)
  case: (Z.ltb_spec scap d1lo) => Hempty.
  - (* empty range: every feasible divisor lies above H2 (rem c2 c1 = c2),
       and the scans' [None]/[Some floor] both land in the fallback *)
    have Hlov := rem_dvd_scan_lo_empty fuel l2 (WithTop.NotTop H2) l0 h0
                                      d1lo scap (Z.max l2 l0) Hd1lo Hempty.
    have Hhiv := rem_dvd_scan_hi_empty fuel l2 (WithTop.NotTop H2) l0 h0
                                      scap d1lo H2 Hd1lo Hempty.
    (* c1 > H2 and the "above" test fires *)
    have [Hc1gt Habove] := rem_bwd_above_of d1lo c1 d1hi H2 scap
                              Hd1lo' Hd1hi' Hscap Hempty.
    have Heq : Z.rem c2 c1 = c2 by apply: rem_leaf_above; lia.
    have Hc2h0 : rem_ne c2 h0.
    { have : Z.rem c2 c1 ∈ γ[itv] (WithTop.NotTop l0, h0) := Hg0.
      rewrite Heq => Hg0'. exact: (gamma_itv_ne l0 h0 c2 Hg0'). }
    have Hmeets : rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0 = true.
    { have Hg0'' : c2 ∈ γ[itv] (WithTop.NotTop l0, h0).
      { have : Z.rem c2 c1 ∈ γ[itv] (WithTop.NotTop l0, h0) := Hg0.
        rewrite Heq => Hg0''. exact: Hg0''. }
      have Hlo : l0 <= c2 by have := gamma_itv_low l0 h0 c2 Hg0''.
      have Hne : rem_ne c2 h0 by exact: (gamma_itv_ne l0 h0 c2 Hg0'').
      exact: (rem_bwd_meets_witness l2 (WithTop.NotTop H2) l0 h0 c2
                Hl2c2 (gamma_itv_ne l2 (WithTop.NotTop H2) c2 Hg2) Hlo Hne). }
    (* the scans both return the empty-range fallback ([Some floor]/[Some H2]
       at fuel 0, [None] above), so the match gives [floor, H2] at fuel 0 and
       the fallback branch above fuel 0 *)
    cbv zeta.
    (* [fuel] occurs in [Hlov] / [Hhiv] -- the scans' value on an empty range
       is stated as a [match] on it -- so it has to be generalized here. *)
    case: fuel Hlov Hhiv => [|k] Hlov Hhiv.
    (* No [/=] anywhere below: it would unfold γ past [gamma_itv_mk].  The
       matches on [O] / on the [option] constructors reduce by conversion, so
       [apply:] sees through them unaided. *)
    + (* fuel = 0: the match gives [floor, H2], which contains c2 *)
      rewrite Hlov Hhiv.
      apply: gamma_itv_mk; [exact: Hfloor | exact: Hc2H2].
    + (* fuel = S k: both scans are [None], hitting the fallback, whose guard
         [above && meets] holds by [Habove] and [Hmeets] *)
      (* [Hhiv] is not needed: the nested match scrutinises [lov] first, so a
         [None] there reduces to the fallback without evaluating [hiv]. *)
      rewrite Hlov Habove Hmeets.
      (* everything else in scope mentions [h0]; only these three survive the
         split, so clear rather than generalize *)
      clear - Hfloor Hc2H2 Hc2h0.
      case: h0 Hc2h0 => [|H0] Hc2h0.
      -- apply: gamma_itv_mk; [exact: Hfloor | exact: Hc2H2].
      -- apply: gamma_itv_mk; first exact: Hfloor.
         rewrite /rem_ne /ZInterval.meet_ub. move: Hc2h0. rewrite /rem_ne. lia.
  - (* nonempty range: r in range, both scans Some -> [lov, hiv] *)
    cbv zeta.
    have Hd1scap : d1lo <= scap by lia.
    have Hr_in : d1lo <= r <= scap := rem_bwd_rep_in d1lo c1 d1hi H2 scap
                                                Hd1lo' Hd1hi' Hd1scap Hscap.
    have Hlov : rem_dvd_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 d1lo scap
                                (Z.max l2 l0) Hd1lo None <> None.
    { exact: (rem_dvd_scan_lo_some fuel l2 (WithTop.NotTop H2) l0 h0
                d1lo scap (Z.max l2 l0) r Hd1lo Hrpos Hr_in Hr_bf). }
    have Hhiv : rem_dvd_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0 scap d1lo H2
                                Hd1lo None <> None.
    { exact: (rem_dvd_scan_hi_some fuel l2 (WithTop.NotTop H2) l0 h0
                scap d1lo H2 r Hd1lo Hrpos Hr_in Hr_bl). }
    have [lov Hlov'] := option_not_none _ Hlov.
    have [hiv Hhiv'] := option_not_none _ Hhiv.
    rewrite Hlov' Hhiv'.
    (* lov <= c2 <= hiv, via the representative r's block *)
    have Hfl := rem_block_first_floor_all l2 (WithTop.NotTop H2) l0 h0 Hl2 Hl0.
    have [Js1 [Js2 Js3]] :=
      rem_dvd_scan_lo_sound fuel l2 (WithTop.NotTop H2) l0 h0 d1lo scap
                            (Z.max l2 l0) Hd1lo None Hfl ltac:(done).
    have Hcl := rem_block_last_ceil_all l2 H2 l0 h0 Hl2 Hl0 H2ne'.
    have [T1 [T2 T3]] :=
      rem_dvd_scan_hi_sound fuel l2 (WithTop.NotTop H2) l0 h0 scap d1lo H2 Hd1lo
                            None Hcl ltac:(done).
    (* Both bounds come from the representative [r]'s own block: [lov] is below
       its first element and [hiv] above its last, and [c2] lies between them
       because [c2] is *in* that block. The spec is kept on the goal stack and
       introduced after the [case], which is what lets its shape be read off
       the branch instead of restated with holes. *)
    have := rem_block_first_spec l2 (WithTop.NotTop H2) r l0 h0 Hrpos Hl2 Hl0.
    case Er : (rem_block_first l2 (WithTop.NotTop H2) r l0 h0 Hrpos) => [v|];
      last by move=> Hnone; exfalso; exact: (Hnone c2 Hc2_blk).
    move=> [Hbl Hmin].
    have Hvc2 : v <= c2 := Hmin c2 Hc2_blk.
    (* [Js3] gives [rem_acc_le <scan> v]; rewriting the scan to [Some lov]
       makes that convertible with [lov <= v]. *)
    have Hlov_v : lov <= v.
    { have H := Js3 r Hrpos v Hr_in Er. rewrite Hlov' in H. exact: H. }
    have := rem_block_last_spec l2 H2 r l0 h0 Hrpos Hl2 Hl0 H2ne'.
    case Elr : (rem_block_last l2 (WithTop.NotTop H2) r l0 h0 Hrpos) => [w|];
      last by move=> Hnone; exfalso; exact: (Hnone c2 Hc2_blk).
    move=> [Hblw Hmax].
    have Hc2_w : c2 <= w := Hmax c2 Hc2_blk.
    have Hw_hiv : w <= hiv.
    { have H := T3 r Hrpos w Hr_in Elr. rewrite Hhiv' in H. exact: H. }
    apply: gamma_itv_mk; rewrite /rem_ne; lia.
Qed.

Lemma rem_bwd_dvd_sound (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                        (l1 : Z) (h1 : WithTop.with_top Z)
                        (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  c2 ∈ γ[itv] (rem_bwd_dvd fuel l2 h2 l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hc1 : 0 < c1.
  { have [_ [Hg _]] := Hsol. have := gamma_itv_low l1 h1 c1 Hg. lia. }
  have Hc2 : 0 <= c2.
  { have H := gamma_itv_low l2 h2 c2 Hg2. lia. }
  have Hl2c2 : l2 <= c2 by have := gamma_itv_low l2 h2 c2 Hg2.
  have Hc2_h2 : rem_ne c2 h2 by exact: (gamma_itv_ne l2 h2 c2 Hg2).
  have Hrlo : l0 <= Z.rem c2 c1 by have := gamma_itv_low l0 h0 _ Hg0.
  have Hr_h0 : rem_ne (Z.rem c2 c1) h0 by exact: (gamma_itv_ne l0 h0 _ Hg0).
  have Hrle : Z.rem c2 c1 <= c2.
  { have -> : Z.rem c2 c1 = c2 mod c1 by apply: rem_is_mod; lia.
    have := Z.mod_le c2 c1 ltac:(lia) Hc1. lia. }
  have Hfloor : Z.max l2 l0 <= c2 by lia.
  have Hd1lo : rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 <= c1.
  { exact: (rem_bwd_d1lo_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
             Hl2 Hl1 H2ne H0ne Hsol). }
  have Hd1hi : rem_ne c1 (rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0).
  { exact: (rem_bwd_d1hi_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
             Hl2 Hl1 H2ne H0ne Hsol). }
  rewrite /rem_bwd_dvd /rem_bwd_dvd_at; cbv zeta.
  set d1lo := rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0.
  set d1hi := rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0.
  set Hpos := rem_bwd_d1lo_pos fuel l2 h2 l1 h1 l0 h0.
  have Hd1lo' : d1lo <= c1 by rewrite /d1lo; exact: Hd1lo.
  have Hd1hi' : rem_ne c1 d1hi by rewrite /d1hi; exact: Hd1hi.
  (* The O(1) rule's branch returns the dividend unrefined, so it needs no
     analysis of [h0] at all -- just as well, since [h0] occurs in [Hsol] and
     inside both divisor bounds.  Split on the guard itself. *)
  case: (andb (l0 =? 0) (match h0 with
                         | WithTop.Top => true
                         | WithTop.NotTop v => d1lo <=? v + 1
                         end)); first exact: Hg2.
  (* [d1lo] / [d1hi] have served their purpose as *values*; making them opaque
     is what unblocks the case on [h2], which their bodies mention.  The scans
     take [Hpos] as an argument, so it has to be sealed too -- and its type
     re-read through [d1lo] first, or it would still name the body. *)
  change (0 < d1lo) in (type of Hpos).
  clearbody Hpos. clearbody d1lo d1hi.
  (* [Hd1lo] / [Hd1hi] are the unfolded twins of [Hd1lo'] / [Hd1hi'] and still
     name [h2]; the primed ones survive [clearbody], so drop the originals. *)
  clear Hd1lo Hd1hi Hrle Hrlo Hr_h0.
  case: h2 Hg2 Hc2_h2 H2ne Hsol => [|H2] Hg2 Hc2_h2 H2ne Hsol.
  - (* the unbounded dividend: one scan, capped where all larger divisors stop
       being distinguishable *)
    apply: (rem_bwd_dvd_top_scan fuel l2 l1 h1 l0 h0 c2 c1 d1lo _ Hpos
              Hl2 Hl1 Hl0 H0ne Hd1lo' _ _ Hsol).
    + lia.
    + move=> Hlt. move: Hd1hi' Hlt. case: d1hi => [|v] Hd1hi' Hlt; first lia.
      have Hv : c1 <= v := Hd1hi'. lia.
  - have H2ne' : l2 <= H2 := H2ne.
    exact: (rem_bwd_dvd_finite fuel l2 H2 l1 h1 l0 h0 c2 c1 d1lo Hpos d1hi
              Hl2 Hl1 Hl0 H2ne' Hd1lo' Hd1hi' Hsol).
Qed.

(** * The leaf is sound

    Three branches answer in O(1) before either refinement runs: two
    contradictions -- a divisor that cannot reach the result, a dividend that
    cannot either -- and the divisor-above-dividend rule, which is *exact*.
    Everything else goes to [rem_bwd_div] and [rem_bwd_dvd], already proved
    sound; the [non_bottomb] guards in front of them are true because the
    intervals they test have [c1] / [c2] in them. *)

(** Membership hands back the non-emptiness the leaf's operands are assumed to
    have, so the three [rem_ne] hypotheses below the leaf need not be carried
    into it. *)
Lemma rem_ne_of_mem (l : Z) (h : WithTop.with_top Z) (c : Z) :
  c ∈ γ[itv] (WithTop.NotTop l, h) -> rem_ne l h.
Proof.
  move=> Hc.
  have Hlo := gamma_itv_low l h c Hc.
  have Hne := gamma_itv_ne l h c Hc.
  clear Hc. by move: Hne; rewrite /rem_ne; case: h => [|H] //; lia.
Qed.

(** [meet_ub] keeps whatever both bounds admit. *)
Lemma rem_ne_meet_ub (c : Z) (a b : WithTop.with_top Z) :
  rem_ne c a -> rem_ne c b -> rem_ne c (ZInterval.meet_ub a b).
Proof. rewrite /rem_ne. by case: a => [|A]; case: b => [|B] //=; lia. Qed.

(** A witness passes the boolean emptiness test. *)
Lemma itv_mem_non_bottomb (i : interval) (c : Z) :
  c ∈ γ[itv] i -> ZInterval.non_bottomb i = true.
Proof.
  move=> Hc. apply/(non_bottombP i). apply/non_bottom_non_empty. by exists c.
Qed.

Lemma rem_bwd_leaf_sound (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l1 : Z) (h1 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  c2 ∈ γ[itv] (fst (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0))
  /\ c1 ∈ γ[itv] (snd (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0)).
Proof.
  move=> Hl2 Hl1 Hl0 Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have H2ne := rem_ne_of_mem l2 h2 c2 Hg2.
  have H0ne := rem_ne_of_mem l0 h0 _ Hg0.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hg1.
  have Hlo2 := gamma_itv_low l2 h2 c2 Hg2.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hne2 := gamma_itv_ne l2 h2 c2 Hg2.
  have Hdiv_lb := rem_leaf_divisor_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hdvd_lb := rem_leaf_dividend_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  rewrite /rem_bwd_leaf; cbv zeta.
  (* every remainder is below the divisor... *)
  case E1 : (rem_bwd_hi_ltb h1 (l0 + 1)).
  { exfalso. have := rem_bwd_hi_ltb_true h1 (l0 + 1) c1 E1 Hne1. lia. }
  (* ...and at most the dividend *)
  case E2 : (rem_bwd_hi_ltb h2 l0).
  { exfalso. have := rem_bwd_hi_ltb_true h2 l0 c2 E2 Hne2. lia. }
  (* a divisor strictly above the dividend leaves it alone, so the solutions
     are exactly the dividends that already lie in the result range *)
  case E3 : (rem_bwd_hi_ltb h2 l1).
  { have Hc2lt : c2 < l1 := rem_bwd_hi_ltb_true h2 l1 c2 E3 Hne2.
    have Heq : Z.rem c2 c1 = c2 by apply: rem_leaf_above; lia.
    rewrite Heq in Hg0.
    have Hlo0 := gamma_itv_low l0 h0 c2 Hg0.
    have Hne0 := gamma_itv_ne l0 h0 c2 Hg0.
    rewrite (rem_bwd_meets_witness l2 h2 l0 h0 c2 Hlo2 Hne2 Hlo0 Hne0).
    split.
    - apply: gamma_itv_mk; first lia.
      exact: rem_ne_meet_ub.
    - by apply: gamma_itv_mk. }
  (* the general case: both refinements, each non-empty because it has its own
     component of the solution in it *)
  have Hgdiv : c1 ∈ γ[itv] (rem_bwd_div fuel l2 h2 l1 h1 l0 h0).
  { rewrite /rem_bwd_div /rem_bwd_div_at. apply: gamma_itv_mk.
    - exact: (rem_bwd_d1lo_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
                Hl2 Hl1 H2ne H0ne Hsol).
    - exact: (rem_bwd_d1hi_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
                Hl2 Hl1 H2ne H0ne Hsol). }
  have Hgdvd : c2 ∈ γ[itv] (rem_bwd_dvd fuel l2 h2 l1 h1 l0 h0).
  { exact: (rem_bwd_dvd_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
              Hl2 Hl1 Hl0 H2ne H0ne Hsol). }
  rewrite (itv_mem_non_bottomb _ c1 Hgdiv) (itv_mem_non_bottomb _ c2 Hgdvd).
  by split.
Qed.

(** * The two sign splits

    The leaf assumes what the splits establish: a non-negative dividend, a
    positive divisor, a non-negative result.  Each split cuts one operand,
    solves each half on its magnitude and negates the answer back, then joins
    with [join_possibly_bottom], which drops a γ-empty half rather than
    letting its stray bounds into the join. *)

(** The one thing the leaf needs of an interval besides membership: that its
    low bound is finite and at least [k].  Every operand reaching a leaf has
    been through a clamp, and [clamp_lower_bound] / [clamp_upper_bound] never
    yield [Top], so this is a computation rather than a hypothesis at each
    call site. *)
Definition rem_lb_ge (k : Z) (i : interval) : Prop :=
  match fst i with WithTop.Top => False | WithTop.NotTop l => k <= l end.

Lemma rem_lb_ge_positive_or_zero_part (i : interval) :
  rem_lb_ge 0 (ZInterval.itv_positive_or_zero_part i).
Proof. by move: i => [[|l] h]; rewrite /rem_lb_ge /=; lia. Qed.

Lemma rem_lb_ge_opp_negative_or_zero_part (i : interval) :
  rem_lb_ge 0 (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i)).
Proof. by move: i => [l [|h]]; rewrite /rem_lb_ge /=; lia. Qed.

Lemma rem_lb_ge_strictly_positive_part (i : interval) :
  rem_lb_ge 1 (ZInterval.itv_strictly_positive_part i).
Proof. by move: i => [[|l] h]; rewrite /rem_lb_ge /=; lia. Qed.

Lemma rem_lb_ge_opp_strictly_negative_part (i : interval) :
  rem_lb_ge 1 (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i)).
Proof. by move: i => [l [|h]]; rewrite /rem_lb_ge /=; lia. Qed.

(** The leaf on intervals.  Where a low bound is [Top] the operands come back
    unrefined, which is sound whatever reaches it -- and unreachable through
    the splits, by the four lemmas above. *)
Lemma rem_bwd_leaf_itv_sound (fuel : Fuel.t) (i2 M i0 : interval) (c2 c1 : Z) :
  rem_lb_ge 0 i2 -> rem_lb_ge 1 M -> rem_lb_ge 0 i0 ->
  c2 ∈ γ[itv] i2 -> c1 ∈ γ[itv] M -> Z.rem c2 c1 ∈ γ[itv] i0 ->
  c2 ∈ γ[itv] (fst (rem_bwd_leaf_itv fuel i2 M i0))
  /\ c1 ∈ γ[itv] (snd (rem_bwd_leaf_itv fuel i2 M i0)).
Proof.
  move: i2 M i0 => [l2 h2] [l1 h1] [l0 h0].
  rewrite /rem_lb_ge /rem_bwd_leaf_itv /=.
  case: l2 => [|l2]; case: l1 => [|l1]; case: l0 => [|l0] //=;
    move=> H2 H1 H0 Hg2 Hg1 Hg0; try by split.
  exact: (rem_bwd_leaf_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
            H2 ltac:(lia) H0 (conj Hg2 (conj Hg1 Hg0))).
Qed.

(** ** The dividend cut, at [0].

    [Z.rem (-c) d = -(Z.rem c d)], so the remainder carries the dividend's
    sign and each half sees only the part of [i0] with that sign -- negated in
    on the negative half, along with the dividend itself, and the refinement
    negated back out. *)
Lemma rem_bwd_dividend_split_sound (fuel : Fuel.t) (i2 M i0 : interval) (c2 c1 : Z) :
  rem_lb_ge 1 M ->
  c2 ∈ γ[itv] i2 -> c1 ∈ γ[itv] M -> Z.rem c2 c1 ∈ γ[itv] i0 ->
  c2 ∈ γ[itv] (fst (rem_bwd_dividend_split fuel i2 M i0))
  /\ c1 ∈ γ[itv] (snd (rem_bwd_dividend_split fuel i2 M i0)).
Proof.
  move=> HM Hg2 Hg1 Hg0.
  have Hc1 : 0 < c1.
  { move: HM Hg1; rewrite /rem_lb_ge; case: M => [[|l1] h1] /=; first by move=> [].
    move=> HM Hg1. have := gamma_itv_low l1 h1 c1 Hg1. lia. }
  rewrite /rem_bwd_dividend_split; cbv zeta.
  case: (Z.le_gt_cases c2 0) => Hs.
  - (* the non-positive half, solved on [-c2] *)
    have Hrpos : 0 <= Z.rem (- c2) c1.
    { rewrite (rem_is_mod (- c2) c1 ltac:(lia) Hc1).
      have := Z.mod_pos_bound (- c2) c1 Hc1. lia. }
    (* [Z.rem_opp_l] carries a [c1 <> 0] side condition, so it is discharged
       once here rather than inside each rewrite. *)
    have Hro : Z.rem (- c2) c1 = - Z.rem c2 c1 by rewrite Z.rem_opp_l; lia.
    have Hrle : Z.rem c2 c1 <= 0 by lia.
    have Hn : c2 ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i2)
      by apply/itv_negative_or_zero_partE; split.
    have Hn' : - c2 ∈ γ[itv] (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i2)).
    { apply/gamma_interval_opp. by rewrite Z.opp_involutive. }
    have Hjn : Z.rem (- c2) c1
               ∈ γ[itv] (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i0)).
    { apply/gamma_interval_opp.
      rewrite Hro Z.opp_involutive.
      by apply/itv_negative_or_zero_partE; split. }
    rewrite (itv_mem_non_bottomb _ _ Hn) (itv_mem_non_bottomb _ _ Hjn).
    have [Hf Hs'] := rem_bwd_leaf_itv_sound fuel
      (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i2)) M
      (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i0)) (- c2) c1
      (rem_lb_ge_opp_negative_or_zero_part i2) HM (rem_lb_ge_opp_negative_or_zero_part i0)
      Hn' Hg1 Hjn.
    split; apply: join_possibly_bottom_sound_l => //.
    apply/gamma_interval_opp. exact: Hf.
  - (* the non-negative half, on the operands as they stand *)
    have Hrge : 0 <= Z.rem c2 c1.
    { rewrite (rem_is_mod c2 c1 ltac:(lia) Hc1).
      have := Z.mod_pos_bound c2 c1 Hc1. lia. }
    have Hp : c2 ∈ γ[itv] (ZInterval.itv_positive_or_zero_part i2)
      by apply/itv_positive_or_zero_partE; split=> //; lia.
    have Hjp : Z.rem c2 c1 ∈ γ[itv] (ZInterval.itv_positive_or_zero_part i0)
      by apply/itv_positive_or_zero_partE; split.
    rewrite (itv_mem_non_bottomb _ _ Hp) (itv_mem_non_bottomb _ _ Hjp).
    have [Hf Hs'] := rem_bwd_leaf_itv_sound fuel
      (ZInterval.itv_positive_or_zero_part i2) M (ZInterval.itv_positive_or_zero_part i0) c2 c1
      (rem_lb_ge_positive_or_zero_part i2) HM (rem_lb_ge_positive_or_zero_part i0) Hp Hg1 Hjp.
    by split; apply: join_possibly_bottom_sound_r.
Qed.

(** ** The divisor cut, at ∓1.

    [Z.rem c (-d) = Z.rem c d], so a negative divisor is solved on its
    magnitude; unlike the forward direction, the *refinement* that comes back
    is about the magnitude and has to be negated out.  The cut is also what
    removes the zero divisors [collecting_rem] discards. *)
Lemma rem_bwd_divisor_split_sound (fuel : Fuel.t) (i2 i1 i0 : interval) (c2 c1 : Z) :
  c2 ∈ γ[itv] i2 -> c1 ∈ γ[itv] i1 -> c1 <> 0 -> Z.rem c2 c1 ∈ γ[itv] i0 ->
  c2 ∈ γ[itv] (fst (rem_bwd_divisor_split fuel i2 i1 i0))
  /\ c1 ∈ γ[itv] (snd (rem_bwd_divisor_split fuel i2 i1 i0)).
Proof.
  move=> Hg2 Hg1 Hne Hg0.
  rewrite /rem_bwd_divisor_split; cbv zeta.
  case: (Z.lt_ge_cases c1 0) => Hs.
  - have Hn : c1 ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1)
      by apply/itv_strictly_negative_partE; split=> //; lia.
    have Hn' : - c1
               ∈ γ[itv] (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)).
    { apply/gamma_interval_opp. by rewrite Z.opp_involutive. }
    have Hr : Z.rem c2 (- c1) ∈ γ[itv] i0
      by rewrite (Z.rem_opp_r c2 c1 Hne).
    rewrite (itv_mem_non_bottomb _ _ Hn).
    have [Hf Hs'] := rem_bwd_dividend_split_sound fuel i2
      (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)) i0 c2 (- c1)
      (rem_lb_ge_opp_strictly_negative_part i1) Hg2 Hn' Hr.
    split; apply: join_possibly_bottom_sound_l => //.
    apply/gamma_interval_opp. exact: Hs'.
  - have Hp : c1 ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1)
      by apply/itv_strictly_positive_partE; split=> //; lia.
    rewrite (itv_mem_non_bottomb _ _ Hp).
    have [Hf Hs'] := rem_bwd_dividend_split_sound fuel i2
      (ZInterval.itv_strictly_positive_part i1) i0 c2 c1
      (rem_lb_ge_strictly_positive_part i1) Hg2 Hp Hg0.
    by split; apply: join_possibly_bottom_sound_r.
Qed.

(** * The two refinements, and the interface

    [rem_bwd_pair_at] meets each half of the split with its own operand, which
    is what makes [_lower_bound] hold on the nose and costs nothing in
    precision. *)
Lemma rem_bwd_pair_at_sound (fuel : Fuel.t) (i2 i1 i0 : nb_interval) (c2 c1 : Z) :
  c2 ∈ γ[itv] (`i2) -> c1 ∈ γ[itv] (`i1) -> c1 <> 0 ->
  Z.rem c2 c1 ∈ γ[itv] (`i0) ->
  c2 ∈ γ[itv] (fst (rem_bwd_pair_at fuel i2 i1 i0))
  /\ c1 ∈ γ[itv] (snd (rem_bwd_pair_at fuel i2 i1 i0)).
Proof.
  move=> Hg2 Hg1 Hne Hg0.
  have [Hf Hs] := rem_bwd_divisor_split_sound fuel (`i2) (`i1) (`i0) c2 c1
                    Hg2 Hg1 Hne Hg0.
  by rewrite /rem_bwd_pair_at; split; apply/itv_meetE.
Qed.

Theorem backward_interval_rem_dividend_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_rem_dividend
    collecting_rem_backward_left.
Proof.
  (* [γ[nbitv]] only reduces to [γ[itv]] on an explicit pair. *)
  move=> [i2 H2] [i1 H1] [i0 H0] c2 Hc2.
  move: Hc2; unfold_set => -[c1 [c0 [Hg2 [Hg1 [Hg0 [Hne Heq]]]]]].
  rewrite /backward_interval_rem_dividend /rem_bwd_pair.
  have [Hf _] := rem_bwd_pair_at_sound rem_backward_fuel
                   (exist _ i2 H2) (exist _ i1 H1) (exist _ i0 H0) c2 c1
                   Hg2 Hg1 Hne ltac:(rewrite Heq; exact: Hg0).
  exact: Hf.
Qed.

Theorem backward_interval_rem_divisor_sound :
  ternary_overapproximation nbitv nbitv nbitv itv backward_interval_rem_divisor
    collecting_rem_backward_right.
Proof.
  move=> [i2 H2] [i1 H1] [i0 H0] c1 Hc1.
  move: Hc1; unfold_set => -[c2 [c0 [Hg2 [Hg1 [Hg0 [Hne Heq]]]]]].
  rewrite /backward_interval_rem_divisor /rem_bwd_pair.
  have [_ Hs] := rem_bwd_pair_at_sound rem_backward_fuel
                   (exist _ i2 H2) (exist _ i1 H1) (exist _ i0 H0) c2 c1
                   Hg2 Hg1 Hne ltac:(rewrite Heq; exact: Hg0).
  exact: Hs.
Qed.

(** Both components are a meet with their operand, so "never grows the
    operand" is immediate -- and it has to be read off the meet rather than
    off γ, since [⊑[itv]] is the pointwise bound order and does not see
    γ-emptiness. *)
Lemma backward_interval_rem_dividend_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_rem_dividend i2 i1 i0 ⊑[itv] (`i2).
Proof. exact: itv_meet_lower_bound_l. Qed.

Lemma backward_interval_rem_divisor_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_rem_divisor i2 i1 i0 ⊑[itv] (`i1).
Proof. exact: itv_meet_lower_bound_l. Qed.

(** The packaged pair.  The guard is the partial one: [Z.rem] is undefined at
    [0], so the two backward sets are the [is_nonzero]-guarded ones and it is
    [collecting_binary_backward_partial_empty_iff] that says they are empty
    together. *)
Theorem impl_backward_interval_rem_overapproximation :
  backward_itv_overapproximation
    collecting_rem_backward_left collecting_rem_backward_right
    impl_backward_interval_rem.
Proof.
  exact: (impl_backward_itv_overapproximation nbitv
            backward_interval_rem_dividend backward_interval_rem_divisor
            collecting_rem_backward_left collecting_rem_backward_right
            (@collecting_binary_backward_partial_empty_iff _ _ _ is_nonzero Z.rem)
            backward_interval_rem_dividend_lower_bound
            backward_interval_rem_divisor_lower_bound
            backward_interval_rem_dividend_sound
            backward_interval_rem_divisor_sound).
Qed.

(** * Bestness: the feasible divisors, exactly

    Soundness needed only that a solution's divisor is *inside* the reported
    range.  Bestness needs the two ends to be feasible themselves, which is
    where the O(1) detectors have to be exact rather than merely sound.  Two
    facts do most of it: a divisor no wider than the dividend range spans a
    full residue system, and a divisor above the dividend leaves it alone. *)

(** The spanning band.  No arithmetic on the dividend at all: the image is
    [[0, c1-1]], so feasibility is [l0 <= c1 - 1] and nothing else. *)
Lemma rem_img_meetsb_band (l2 : Z) (h2 : WithTop.with_top Z)
                          (c1 l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 <= l0 -> l0 + 1 <= c1 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  match h2 with
  | WithTop.Top => True
  | WithTop.NotTop H2 => c1 - 1 <= H2 - l2
  end ->
  forall Hc1pos : 0 < c1, rem_img_meetsb l2 h2 c1 l0 h0 Hc1pos.
Proof.
  move=> Hl2 Hl0 Hc1 H2ne H0ne Hspan Hc1pos.
  apply/(rem_img_meetsb_iff l2 h2 c1 l0 h0 Hc1pos Hl2 H2ne H0ne).
  (* [l0] itself is in the image, the band being a full residue system *)
  have Hin : rem_in_pieces (rem_img_pieces l2 h2 c1 Hc1pos) l0.
  { rewrite /rem_img_pieces.
    case: h2 Hspan {H2ne} => [|H2] Hspan; first by rewrite /=; lia.
    have E : (c1 - 1 <=? H2 - l2) = true by apply/Z.leb_le; lia.
    by rewrite E /=; lia. }
  have [c2 [Hc2 Hr]] :=
    proj2 (rem_img_pieces_spec l2 h2 c1 l0 Hc1pos Hl2 H2ne) Hin.
  exists c2, l0. split=> //. split=> //.
  apply: gamma_itv_mk; [lia | exact: H0ne].
Qed.

(** A divisor above the dividend leaves it alone, so all such divisors are
    feasible together -- and exactly when the dividend range meets the result
    range.  [rem_bwd_not_meets_bound] is the converse, on solutions. *)
Lemma rem_img_meetsb_above (l2 H2 c1 l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> l2 <= H2 -> H2 < c1 -> 0 <= l0 ->
  rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0 ->
  forall Hc1 : 0 < c1, rem_img_meetsb l2 (WithTop.NotTop H2) c1 l0 h0 Hc1.
Proof.
  move=> Hl2 H2ne Habove Hl0 Hm Hc1.
  (* the test says the two ranges share a point; that point is its own
     remainder here *)
  set x := Z.max l2 l0.
  have Hx : l2 <= x /\ l0 <= x /\ rem_ne x (WithTop.NotTop H2) /\ rem_ne x h0.
  { move: Hm; rewrite /rem_bwd_meets /rem_ne /x.
    case: h0 => [|H0] /=; first by move=> /Z.leb_le; lia.
    by move=> /Z.leb_le; lia. }
  move: Hx => [Hxl2 [Hxl0 [Hxh2 Hxh0]]].
  have Hxh2' : x <= H2 := Hxh2.
  apply/(rem_img_meetsb_iff l2 (WithTop.NotTop H2) c1 l0 h0 Hc1 Hl2 H2ne
           ltac:(move: Hm; rewrite /rem_bwd_meets /rem_ne;
                 case: h0 Hxh0 => [|H0] //= Hxh0 /Z.leb_le; lia)).
  exists x, x. split; first by apply: gamma_itv_mk.
  split; first by apply: gamma_itv_mk.
  apply: rem_leaf_above; lia.
Qed.

(** A feasible divisor inside the divisor range *is* a solution's divisor:
    [rem_img_meetsb] says a dividend and a result exist, and that is the whole
    of [rem_leaf_sol]. *)
Lemma rem_leaf_sol_of_meetsb (l2 : Z) (h2 : WithTop.with_top Z)
                             (l1 : Z) (h1 : WithTop.with_top Z)
                             (l0 : Z) (h0 : WithTop.with_top Z) (v : Z)
                             (Hv : 0 < v) :
  0 <= l2 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  l1 <= v -> rem_ne v h1 ->
  rem_img_meetsb l2 h2 v l0 h0 Hv ->
  exists c2, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 v.
Proof.
  move=> Hl2 H2ne H0ne Hl1v Hvh1 Hmb.
  have [c2 [c0 [Hg2 [Hg0 Hr]]]] :=
    proj1 (rem_img_meetsb_iff l2 h2 v l0 h0 Hv Hl2 H2ne H0ne) Hmb.
  exists c2. split=> //. split; first exact: gamma_itv_mk.
  by rewrite Hr.
Qed.

(** How much fuel covers every scan a leaf can run.  All four stay inside
    [[l0 + 1, H2 + 1]] -- the divisor scans because a feasible divisor is at
    least [l0 + 1] and divisors above [H2] are indistinguishable, the dividend
    scans because they run over the same divisors -- so one bound serves all
    of them.  An unbounded dividend runs one scan, over the divisors up to
    [max(l2,h0) + 1], where they stop being distinguishable. *)
Definition rem_bwd_fuel_ok (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) : Prop :=
  match h2 with
  | WithTop.Top =>
      (S (Z.to_nat (Z.max 0 ((match h0 with
                              | WithTop.Top => Z.max l2 l0
                              | WithTop.NotTop H0 => Z.max l2 H0
                              end) - l0) + 1)) <= fuel)%nat
  | WithTop.NotTop H2 => (S (Z.to_nat (H2 - l0 + 1)) <= fuel)%nat
  end.

(** With a feasible divisor inside its range and fuel to reach it, the upward
    scan returns a feasible divisor inside its range.  Stated once because
    both shapes of cap -- capped by the divisor range or by the dividend --
    need it. *)
Lemma rem_div_scan_lo_finds (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z)
                            (start cap w : Z)
                            (Hs : 0 < start) (Hwp : 0 < w) :
  start <= w <= cap -> rem_img_meetsb l2 h2 w l0 h0 Hwp ->
  (Z.to_nat (cap - start + 1) <= fuel)%nat ->
  start <= rem_div_scan_lo fuel l2 h2 l0 h0 start cap Hs <= cap
  /\ forall Hp : 0 < rem_div_scan_lo fuel l2 h2 l0 h0 start cap Hs,
       rem_img_meetsb l2 h2 (rem_div_scan_lo fuel l2 h2 l0 h0 start cap Hs)
                      l0 h0 Hp.
Proof.
  move=> Hw Hwmb Hfuel.
  have Hlb := rem_div_scan_lo_lb fuel l2 h2 l0 h0 start cap Hs.
  have [Hle Hfe] :=
    rem_div_scan_lo_complete fuel l2 h2 l0 h0 start cap Hs ltac:(lia) Hfuel.
  have Hres : rem_div_scan_lo fuel l2 h2 l0 h0 start cap Hs <= cap.
  { case: (Z.leb_spec (rem_div_scan_lo fuel l2 h2 l0 h0 start cap Hs) cap)
      => // Hgt.
    exfalso.
    have := rem_div_scan_lo_skipped fuel l2 h2 l0 h0 start cap w Hs
              ltac:(lia) Hwp.
    by rewrite Hwmb. }
  split; [lia | exact: Hfe Hres].
Qed.

(** Where a solution's divisor is above the dividend, [H2 + 1] is feasible --
    every divisor above the dividend leaves it alone, so they stand or fall
    together.  This is what makes the scans' cap exact rather than merely
    sound. *)
Lemma rem_bwd_cap_feasible (l2 H2 l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> l2 <= H2 -> 0 <= l0 -> H2 < c1 ->
  c2 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2) ->
  Z.rem c2 c1 ∈ γ[itv] (WithTop.NotTop l0, h0) ->
  forall Hp : 0 < H2 + 1,
    rem_img_meetsb l2 (WithTop.NotTop H2) (H2 + 1) l0 h0 Hp.
Proof.
  move=> Hl2 H2ne Hl0 Habove Hg2 Hg0.
  have Hlo2 := gamma_itv_low l2 (WithTop.NotTop H2) c2 Hg2.
  have Hhi2 : c2 <= H2 := gamma_itv_ne l2 (WithTop.NotTop H2) c2 Hg2.
  have Heq : Z.rem c2 c1 = c2 by apply: rem_leaf_above; lia.
  rewrite Heq in Hg0.
  have Hm : rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0.
  { apply: (rem_bwd_meets_witness l2 (WithTop.NotTop H2) l0 h0 c2).
    - exact: Hlo2.
    - exact: Hhi2.
    - exact: gamma_itv_low l0 h0 c2 Hg0.
    - exact: gamma_itv_ne l0 h0 c2 Hg0. }
  exact: (rem_img_meetsb_above l2 H2 (H2 + 1) l0 h0 Hl2 H2ne ltac:(lia) Hl0 Hm).
Qed.

(** The divisor's low bound is *attained*: it is itself a feasible divisor
    whenever any is.  The band answers it outright; the scan reaches it
    because its cap is exact. *)
Lemma rem_bwd_d1lo_attained (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l1 : Z) (h1 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_ne l1 h2 -> rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  exists c2', rem_leaf_sol l2 h2 l1 h1 l0 h0 c2'
                (rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hg1.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hlo2 := gamma_itv_low l2 h2 c2 Hg2.
  have Hne2 := gamma_itv_ne l2 h2 c2 Hg2.
  have Hdlb := rem_leaf_divisor_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hdvlb := rem_leaf_dividend_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hc1 : 0 < c1 by lia.
  have Hmb := rem_leaf_sol_meetsb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne
                Hsol Hc1.
  clear Hsol Hg1.
  rewrite /rem_bwd_d1lo; cbv zeta.
  (* the band bottom and the positivity the definition hands the scan.  The
     clamp to [1] is a no-op here -- [0 < l1] -- which is what [Hloeq] says,
     and what every arithmetic step below reads it through. *)
  set lo := Z.max 1 (Z.max l1 (l0 + 1)).
  set Plo := BackwardRemOps.Private.rem_bwd_d1lo_obligation_1 l1 l0.
  have Hloeq : lo = Z.max l1 (l0 + 1) by rewrite /lo; lia.
  (* [Plo] is the scan's proof argument, and the proofs are *not*
     interchangeable under a [fix] on a variable [fuel], so it has to be this
     one throughout.  Sealing it only hides [lia]'s witness. *)
  change (0 < lo) in (type of Plo). clearbody Plo.
  case: h2 H2ne H12 Hmb Hfuel Hg2 Hne2 => [|H2] H2ne H12 Hmb Hfuel Hg2 Hne2.
  - (* an unbounded dividend spans every divisor: the band answers, or there
       is no solution at all and the guard cannot have failed *)
    case E : (match h1 with
              | WithTop.Top => true
              | WithTop.NotTop v => lo <=? v
              end).
    + apply: (rem_leaf_sol_of_meetsb l2 WithTop.Top l1 h1 l0 h0 lo
                Plo Hl2 H2ne H0ne ltac:(lia)).
      * by move: E; case: h1 {Hne1} => [|H1] //= /Z.leb_le; rewrite /rem_ne; lia.
      * by apply: rem_img_meetsb_band => //; lia.
    + exfalso. move: E Hne1. case: h1 => [|H1] //= /Z.leb_gt.
      rewrite /rem_ne. lia.
  - have HcH2 : c2 <= H2 := Hne2.
    (* [rem_bwd_fuel_ok] is convertible with this, and [lia] does not see
       through a definition. *)
    have Hfuel' : (S (Z.to_nat (H2 - l0 + 1)) <= fuel)%nat := Hfuel.
    have Hl0H2 : l0 <= H2 by lia.
    have H12' : l1 <= H2 := H12.
    case E : (match ZInterval.meet_ub h1 (WithTop.NotTop (H2 - l2 + 1)) with
              | WithTop.Top => true
              | WithTop.NotTop v => lo <=? v
              end).
    + (* the band fires: its bottom is spanning and above [l0] *)
      have Hv : lo <= H2 - l2 + 1 /\ rem_ne lo h1.
      { move: E. rewrite /ZInterval.meet_ub /rem_ne.
        case: h1 {Hne1} => [|H1] //= /Z.leb_le; lia. }
      apply: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1 h1 l0 h0 lo
                Plo Hl2 H2ne H0ne ltac:(lia) (proj2 Hv)).
      apply: rem_img_meetsb_band => //; first lia.
      have := proj1 Hv. lia.
    + (* the residual scan, on a range whose cap is exact.  Split on [h1]
         rather than naming the cap: it appears in the goal, and a [set]-bound
         name would block this very case. *)
      clear E.
      case: h1 Hne1 Hlo1 => [|H1] Hne1 Hlo1.
      * have [Hin Hfe] :
          lo <= rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo (H2 + 1) Plo
             <= H2 + 1
          /\ forall Hp : 0 < rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo
                                             (H2 + 1) Plo,
               rem_img_meetsb l2 (WithTop.NotTop H2)
                 (rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo (H2 + 1) Plo)
                 l0 h0 Hp.
        { case: (Z.le_gt_cases c1 (H2 + 1)) => Hc.
          - apply: (rem_div_scan_lo_finds _ _ _ _ _ _ _ c1 Plo Hc1) => //;
              first lia.
            lia.
          - apply: (rem_div_scan_lo_finds _ _ _ _ _ _ _ (H2 + 1) Plo ltac:(lia));
              [lia | | lia].
            exact: (rem_bwd_cap_feasible l2 H2 l0 h0 c2 c1
                      Hl2 ltac:(lia) Hl0 ltac:(lia) Hg2 Hg0). }
        apply: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1 WithTop.Top l0 h0
                  (rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo (H2 + 1) Plo)
                  ltac:(lia) Hl2 H2ne H0ne ltac:(lia) I).
        exact: Hfe.
      * have Hcap : lo <= Z.min H1 (H2 + 1)
          by move: Hne1; rewrite /rem_ne; lia.
        have [Hin Hfe] :
          lo <= rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo
                                (Z.min H1 (H2 + 1)) Plo <= Z.min H1 (H2 + 1)
          /\ forall Hp : 0 < rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo
                                             (Z.min H1 (H2 + 1)) Plo,
               rem_img_meetsb l2 (WithTop.NotTop H2)
                 (rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo
                                  (Z.min H1 (H2 + 1)) Plo) l0 h0 Hp.
        { have Hne1' : c1 <= H1 := Hne1.
          case: (Z.le_gt_cases c1 (Z.min H1 (H2 + 1))) => Hc.
          - apply: (rem_div_scan_lo_finds _ _ _ _ _ _ _ c1 Plo Hc1) => //;
              first lia.
            lia.
          - (* past the cap: it can only be [H2 + 1], where every divisor
               above the dividend already sits *)
            have Hmin : Z.min H1 (H2 + 1) = H2 + 1 by lia.
            rewrite Hmin.
            apply: (rem_div_scan_lo_finds _ _ _ _ _ _ _ (H2 + 1) Plo ltac:(lia));
              [lia | | lia].
            exact: (rem_bwd_cap_feasible l2 H2 l0 h0 c2 c1
                      Hl2 ltac:(lia) Hl0 ltac:(lia) Hg2 Hg0). }
        apply: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1
                  (WithTop.NotTop H1) l0 h0
                  (rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo
                     (Z.min H1 (H2 + 1)) Plo)
                  ltac:(lia) Hl2 H2ne H0ne ltac:(lia)); last exact: Hfe.
        rewrite /rem_ne. lia.
Qed.

(** The downward twin of [rem_div_scan_lo_finds]. *)
Lemma rem_div_scan_hi_finds (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z)
                            (start lo w : Z)
                            (Hlo : 0 < lo) (Hwp : 0 < w) :
  lo <= w <= start -> rem_img_meetsb l2 h2 w l0 h0 Hwp ->
  (Z.to_nat (start - lo + 1) <= fuel)%nat ->
  lo <= rem_div_scan_hi fuel l2 h2 l0 h0 start lo Hlo <= start
  /\ forall Hp : 0 < rem_div_scan_hi fuel l2 h2 l0 h0 start lo Hlo,
       rem_img_meetsb l2 h2 (rem_div_scan_hi fuel l2 h2 l0 h0 start lo Hlo)
                      l0 h0 Hp.
Proof.
  move=> Hw Hwmb Hfuel.
  have Hub := rem_div_scan_hi_ub fuel l2 h2 l0 h0 start lo Hlo.
  have [Hge Hfe] :=
    rem_div_scan_hi_complete fuel l2 h2 l0 h0 start lo Hlo ltac:(lia) Hfuel.
  have Hres : lo <= rem_div_scan_hi fuel l2 h2 l0 h0 start lo Hlo.
  { case: (Z.leb_spec lo (rem_div_scan_hi fuel l2 h2 l0 h0 start lo Hlo))
      => // Hgt.
    exfalso.
    have := rem_div_scan_hi_skipped fuel l2 h2 l0 h0 start lo w Hlo
              ltac:(lia) Hwp.
    by rewrite Hwmb. }
  split; [lia | exact: Hfe Hres].
Qed.

(** The divisor's low bound never undercuts the band's bottom, whichever
    branch produced it.  Both the fuel accounting and the [γ i1] membership of
    the *high* bound's scan rest on this. *)
Lemma rem_bwd_d1lo_lb (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                      (l1 : Z) (h1 : WithTop.with_top Z)
                      (l0 : Z) (h0 : WithTop.with_top Z) :
  Z.max 1 (Z.max l1 (l0 + 1)) <= rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0.
Proof.
  rewrite /rem_bwd_d1lo; cbv zeta.
  case: h2 => [|H2];
    [case: (match h1 with
            | WithTop.Top => true
            | WithTop.NotTop v => Z.max 1 (Z.max l1 (l0 + 1)) <=? v
            end)
    |case: (match ZInterval.meet_ub h1 (WithTop.NotTop (H2 - l2 + 1)) with
            | WithTop.Top => true
            | WithTop.NotTop v => Z.max 1 (Z.max l1 (l0 + 1)) <=? v
            end)]; try lia.
  exact: rem_div_scan_lo_lb.
Qed.

(** The divisor's high bound is attained too -- as a feasible divisor when it
    is finite, and as an unbounded family of them when it is [Top].  The three
    O(1) answers are each exact: a spanning divisor range, a divisor range
    above the dividend where the two ranges meet, and an unbounded dividend,
    which makes every divisor span. *)
Lemma rem_bwd_d1hi_attained (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l1 : Z) (h1 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_ne l1 h2 -> rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  match rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0 with
  | WithTop.NotTop v => exists c2', rem_leaf_sol l2 h2 l1 h1 l0 h0 c2' v
  | WithTop.Top =>
      forall N, exists c2' c1', N < c1' /\ rem_leaf_sol l2 h2 l1 h1 l0 h0 c2' c1'
  end.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hg1.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hlo2 := gamma_itv_low l2 h2 c2 Hg2.
  have Hne2 := gamma_itv_ne l2 h2 c2 Hg2.
  have Hdlb := rem_leaf_divisor_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hdvlb := rem_leaf_dividend_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hc1 : 0 < c1 by lia.
  have Hmb := rem_leaf_sol_meetsb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne
                Hsol Hc1.
  have Hd1lo := rem_bwd_d1lo_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
                  Hl2 Hl1 H2ne H0ne Hsol.
  have Hd1lb := rem_bwd_d1lo_lb fuel l2 h2 l1 h1 l0 h0.
  rewrite /rem_bwd_d1hi /rem_bwd_d1hi_at; cbv zeta.
  (* the low bound has served its purpose as a value; making it opaque is what
     lets the cases on [h2] and [h1] below go through.  It goes with the
     positivity proof the scan takes: abstracting the value alone would leave
     a proof whose type still names the definition. *)
  move: Hd1lo Hd1lb (rem_bwd_d1lo_pos fuel l2 h2 l1 h1 l0 h0).
  move: (rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0) => d1lo Hd1lo Hd1lb Hd1pos.
  case: h2 H2ne H12 Hmb Hfuel Hg2 Hne2 Hsol
    => [|H2] H2ne H12 Hmb Hfuel Hg2 Hne2 Hsol.
  - (* an unbounded dividend makes every divisor span *)
    case: h1 Hne1 Hlo1 Hg1 Hsol => [|H1] Hne1 Hlo1 Hg1 Hsol.
    + move=> N.
      have [c2' Hs] := rem_leaf_sol_of_meetsb l2 WithTop.Top l1 WithTop.Top l0 h0
        (Z.max (N + 1) (Z.max l1 (l0 + 1))) ltac:(lia) Hl2 H2ne H0ne ltac:(lia) I
        ltac:(apply: rem_img_meetsb_band => //; lia).
      exists c2', (Z.max (N + 1) (Z.max l1 (l0 + 1))). split=> //. lia.
    + have Hne1' : c1 <= H1 := Hne1.
      exact: (rem_leaf_sol_of_meetsb l2 WithTop.Top l1 (WithTop.NotTop H1) l0 h0
                H1 ltac:(lia) Hl2 H2ne H0ne ltac:(lia) ltac:(rewrite /rem_ne; lia)
                ltac:(apply: rem_img_meetsb_band => //; lia)).
  - have Hfuel' : (S (Z.to_nat (H2 - l0 + 1)) <= fuel)%nat := Hfuel.
    have HcH2 : c2 <= H2 := Hne2.
    have Hl0H2 : l0 <= H2 by lia.
    have H12' : l1 <= H2 := H12.
    case Em : (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0).
    + (* the two ranges meet, so every divisor above the dividend is feasible *)
      case: h1 Hne1 Hlo1 Hg1 Hd1lo Hd1lb Hsol
        => [|H1] Hne1 Hlo1 Hg1 Hd1lo Hd1lb Hsol.
      * move=> N.
        have [c2' Hs] := rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1
          WithTop.Top l0 h0 (Z.max (N + 1) (H2 + 1)) ltac:(lia) Hl2 H2ne H0ne
          ltac:(lia) I ltac:(apply: rem_img_meetsb_above => //; lia).
        exists c2', (Z.max (N + 1) (H2 + 1)). split=> //. lia.
      * have Hne1' : c1 <= H1 := Hne1.
        case: (Z.leb_spec H1 (H2 - l2 + 1)) => Hw1.
        -- exact: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1
                     (WithTop.NotTop H1) l0 h0 H1 ltac:(lia) Hl2 H2ne H0ne
                     ltac:(lia) ltac:(rewrite /rem_ne; lia)
                     ltac:(apply: rem_img_meetsb_band => //; lia)).
        -- case: (Z.ltb_spec H2 H1) => Hlt.
           ++ exact: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1
                        (WithTop.NotTop H1) l0 h0 H1 ltac:(lia) Hl2 H2ne H0ne
                        ltac:(lia) ltac:(rewrite /rem_ne; lia)
                        ltac:(apply: rem_img_meetsb_above => //; lia)).
           ++ (* the scan, from [H1] down: [c1] is inside its range *)
              have [Hin Hfe] := rem_div_scan_hi_finds fuel l2 (WithTop.NotTop H2)
                l0 h0 H1 d1lo c1 Hd1pos Hc1 ltac:(lia) Hmb ltac:(lia).
              apply: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1
                        (WithTop.NotTop H1) l0 h0
                        (rem_div_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0 H1 d1lo Hd1pos)
                        ltac:(lia) Hl2 H2ne H0ne ltac:(lia)); last exact: Hfe.
              rewrite /rem_ne. lia.
    + (* the ranges do not meet, so no divisor exceeds the dividend's top *)
      have Hc1H2 := rem_bwd_not_meets_bound l2 H2 l1 h1 l0 h0 c2 c1
                      Hl2 Hl1 Hsol Em.
      case: h1 Hne1 Hlo1 Hg1 Hd1lo Hd1lb Hsol
        => [|H1] Hne1 Hlo1 Hg1 Hd1lo Hd1lb Hsol.
      * have [Hin Hfe] := rem_div_scan_hi_finds fuel l2 (WithTop.NotTop H2)
          l0 h0 H2 d1lo c1 Hd1pos Hc1 ltac:(lia) Hmb ltac:(lia).
        exact: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1 WithTop.Top
                  l0 h0 (rem_div_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0 H2 d1lo Hd1pos)
                  ltac:(lia) Hl2 H2ne H0ne ltac:(lia) I (Hfe _)).
      * have Hne1' : c1 <= H1 := Hne1.
        case: (Z.leb_spec H1 (H2 - l2 + 1)) => Hw1.
        -- exact: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1
                     (WithTop.NotTop H1) l0 h0 H1 ltac:(lia) Hl2 H2ne H0ne
                     ltac:(lia) ltac:(rewrite /rem_ne; lia)
                     ltac:(apply: rem_img_meetsb_band => //; lia)).
        -- have [Hin Hfe] := rem_div_scan_hi_finds fuel l2 (WithTop.NotTop H2)
             l0 h0 (Z.min H1 H2) d1lo c1 Hd1pos Hc1 ltac:(lia) Hmb ltac:(lia).
           apply: (rem_leaf_sol_of_meetsb l2 (WithTop.NotTop H2) l1
                     (WithTop.NotTop H1) l0 h0
                     (rem_div_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0
                        (Z.min H1 H2) d1lo Hd1pos)
                     ltac:(lia) Hl2 H2ne H0ne ltac:(lia)); last exact: Hfe.
           rewrite /rem_ne. lia.
Qed.

(** * The leaf, best

    The two solve sets the leaf answers, and the answers as *best*
    abstractions of them.  Soundness put every solution inside the answer;
    what is added here is that each finite bound is itself a solution, so
    nothing narrower is sound. *)
Definition rem_leaf_div_set (l2 : Z) (h2 : WithTop.with_top Z)
                            (l1 : Z) (h1 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) : ℘ Z :=
  {[ c1 | exists c2, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ]}.

Definition rem_leaf_dvd_set (l2 : Z) (h2 : WithTop.with_top Z)
                            (l1 : Z) (h1 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) : ℘ Z :=
  {[ c2 | exists c1, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ]}.

Lemma rem_bwd_div_is_alpha (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                           (l1 : Z) (h1 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_ne l1 h2 -> rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  IsAlpha (A:=itv) (rem_bwd_div fuel l2 h2 l1 h1 l0 h0)
    (rem_leaf_div_set l2 h2 l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol.
  have Hat := rem_bwd_d1hi_attained fuel l2 h2 l1 h1 l0 h0 c2 c1
                Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol.
  rewrite /rem_bwd_div /rem_bwd_div_at. apply/Conjunction.is_alpha_pair_iff. split.
  - apply: glbtop_of_min.
    + exact: (rem_bwd_d1lo_attained fuel l2 h2 l1 h1 l0 h0 c2 c1
                Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol).
    + move=> z [c2' Hz].
      exact: (rem_bwd_d1lo_sound fuel l2 h2 l1 h1 l0 h0 c2' z
                Hl2 Hl1 H2ne H0ne Hz).
  - case E : (rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0) => [|v]; rewrite E in Hat.
    + apply: lubtop_top_of_unbounded => M.
      have [c2' [c1' [Hlt Hs]]] := Hat M.
      by exists c1'; split; [exists c2' | ].
    + apply: lubtop_of_max; first exact: Hat.
      move=> z [c2' Hz].
      have := rem_bwd_d1hi_sound fuel l2 h2 l1 h1 l0 h0 c2' z
                Hl2 Hl1 H2ne H0ne Hz.
      by rewrite E.
Qed.

(** * Towards the dividend, best

    Four small facts the dividend's answer needs and the divisor's did not:
    where the low bound sits relative to the dividend's top, that the high
    bound never escapes the incoming divisor range, that an unbounded dividend
    has arbitrarily large solutions, and that a block's first element is a
    solution in its own right. *)

(** The upward scan never runs past its own limit by more than one, whatever
    the fuel. *)
Lemma rem_div_scan_lo_ub (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (c1 hi : Z)
                         (Hc1 : 0 < c1) :
  rem_div_scan_lo fuel l2 h2 l0 h0 c1 hi Hc1 <= Z.max c1 (hi + 1).
Proof.
  elim: fuel c1 Hc1 => [|k IH] c1 Hc1 /=; first lia.
  case: (Z.ltb_spec hi c1) => Hh; first lia.
  case: (rem_img_meetsb l2 h2 c1 l0 h0 Hc1); first lia.
  have := IH (c1 + 1) (BackwardRemOps.Private.rem_div_scan_lo_obligation_1 c1 Hc1). lia.
Qed.

(** With a solution in hand the divisor's low bound stays at or below
    [H2 + 1]: everything above the dividend behaves alike, so if the scan had
    walked past [H2 + 1] it would have walked past a divisor it had verified
    infeasible while one just like it is feasible. *)
Lemma rem_bwd_d1lo_cap (fuel : Fuel.t) (l2 H2 l1 : Z) (h1 : WithTop.with_top Z)
                       (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> l2 <= H2 -> rem_ne l0 h0 -> l1 <= H2 ->
  rem_leaf_sol l2 (WithTop.NotTop H2) l1 h1 l0 h0 c2 c1 ->
  rem_bwd_d1lo fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0 <= H2 + 1.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne H12 Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hg1.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hdlb := rem_leaf_divisor_lb l2 (WithTop.NotTop H2) l1 h1 l0 h0 c2 c1
                 Hl2 Hl1 Hsol.
  have Hdvlb := rem_leaf_dividend_lb l2 (WithTop.NotTop H2) l1 h1 l0 h0 c2 c1
                  Hl2 Hl1 Hsol.
  have HcH2 : c2 <= H2 := gamma_itv_ne l2 (WithTop.NotTop H2) c2 Hg2.
  have Hc1 : 0 < c1 by lia.
  have Hmb := rem_leaf_sol_meetsb l2 (WithTop.NotTop H2) l1 h1 l0 h0 c2 c1
                Hl2 Hl1 H2ne H0ne Hsol Hc1.
  rewrite /rem_bwd_d1lo; cbv zeta.
  set lo := Z.max 1 (Z.max l1 (l0 + 1)).
  set Plo := BackwardRemOps.Private.rem_bwd_d1lo_obligation_1 l1 l0.
  have Hloeq : lo = Z.max l1 (l0 + 1) by rewrite /lo; lia.
  change (0 < lo) in (type of Plo). clearbody Plo.
  case: (match ZInterval.meet_ub h1 (WithTop.NotTop (H2 - l2 + 1)) with
         | WithTop.Top => true
         | WithTop.NotTop v => lo <=? v
         end); first lia.
  (* a feasible divisor at or below both the cap and [H2 + 1] *)
  have [w [Hw [Hwlo [Hwhi Hwmb]]]] :
    exists w (Hw : 0 < w),
      lo <= w
      /\ w <= Z.min (match h1 with
                     | WithTop.Top => H2 + 1
                     | WithTop.NotTop H1 => Z.min H1 (H2 + 1)
                     end) (H2 + 1)
      /\ rem_img_meetsb l2 (WithTop.NotTop H2) w l0 h0 Hw.
  { case: (Z.le_gt_cases c1 (H2 + 1)) => Hc.
    - exists c1, Hc1. split; first lia. split; last exact: Hmb.
      move: Hne1. case: h1 {Hlo1 Hg1 Hsol} => [|H1] Hne1 /=;
        rewrite /rem_ne in Hne1; lia.
    - have Hp : 0 < H2 + 1 by lia.
      exists (H2 + 1), Hp. split; first lia. split.
      + move: Hne1. case: h1 {Hlo1 Hg1 Hsol} => [|H1] Hne1 /=;
          rewrite /rem_ne in Hne1; lia.
      + exact: (rem_bwd_cap_feasible l2 H2 l0 h0 c2 c1
                  Hl2 H2ne Hl0 ltac:(lia) Hg2 Hg0). }
  case: (Z.leb_spec (rem_div_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 lo
                       (match h1 with
                        | WithTop.Top => H2 + 1
                        | WithTop.NotTop H1 => Z.min H1 (H2 + 1)
                        end) Plo) (H2 + 1)) => // Hgt.
  exfalso.
  have := rem_div_scan_lo_skipped fuel l2 (WithTop.NotTop H2) l0 h0 lo
            (match h1 with
             | WithTop.Top => H2 + 1
             | WithTop.NotTop H1 => Z.min H1 (H2 + 1)
             end) w Plo ltac:(lia) Hw.
  by rewrite Hwmb.
Qed.

(** The divisor's high bound never escapes the incoming divisor range: each
    branch either returns [h1] itself, or a value the downward scan produced
    at or below a start that is already at or below [h1]. *)
Lemma rem_bwd_d1hi_le_h1 (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                         (l1 : Z) (h1 : WithTop.with_top Z)
                         (l0 : Z) (h0 : WithTop.with_top Z) (v : Z) :
  rem_ne v (rem_bwd_d1hi fuel l2 h2 l1 h1 l0 h0) -> rem_ne v h1.
Proof.
  rewrite /rem_bwd_d1hi /rem_bwd_d1hi_at; cbv zeta.
  case: h2 => [|H2] //.
  case: h1 => [|H1] //.
  case: (Z.leb_spec H1 (H2 - l2 + 1)) => Hw //.
  case: (andb (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0) (Z.ltb H2 H1)) => //.
  rewrite /rem_ne => Hle.
  (* both the hypothesis and the bound mention the [meets] test, so revert
     them before splitting on it *)
  move: Hle (rem_div_scan_hi_ub fuel l2 (WithTop.NotTop H2) l0 h0
               (if rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0
                then H1 else Z.min H1 H2)
               (rem_bwd_d1lo fuel l2 (WithTop.NotTop H2) l1
                  (WithTop.NotTop H1) l0 h0)
               (rem_bwd_d1lo_pos fuel l2 (WithTop.NotTop H2) l1
                  (WithTop.NotTop H1) l0 h0)).
  case: (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0) => Hub Hle; lia.
Qed.

(** An unbounded dividend has arbitrarily large solutions: a block runs upward
    forever, one period at a time. *)
Lemma rem_block_shift (l2 l0 : Z) (h0 : WithTop.with_top Z) (c y k : Z) :
  0 <= l2 -> 0 < c -> 0 <= k ->
  rem_block l2 WithTop.Top c l0 h0 y ->
  rem_block l2 WithTop.Top c l0 h0 (y + k * c).
Proof.
  move=> Hl2 Hc Hk Hblk.
  have [Hyl2 [_ Hyw]] := proj1 (rem_block_iff l2 WithTop.Top c l0 h0 y Hl2 Hc) Hblk.
  have Hr : Z.rem (y + k * c) c = Z.rem y c.
  { have -> : Z.rem (y + k * c) c = (y + k * c) mod c by apply: rem_is_mod; nia.
    have -> : Z.rem y c = y mod c by apply: rem_is_mod; lia.
    exact: Z_mod_plus_full. }
  apply/(rem_block_iff l2 WithTop.Top c l0 h0 (y + k * c) Hl2 Hc).
  rewrite Hr. split; [nia | split; [exact I | exact: Hyw]].
Qed.

(** A block's first element is a solution in its own right, provided its
    divisor is one the divisor range admits. *)
Lemma rem_leaf_sol_of_first (l2 : Z) (h2 : WithTop.with_top Z)
                            (l1 : Z) (h1 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) (c y : Z)
                            (Hc : 0 < c) :
  0 <= l2 -> 0 <= l0 -> l1 <= c -> rem_ne c h1 ->
  rem_block_first l2 h2 c l0 h0 Hc = Some y ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 y c.
Proof.
  move=> Hl2 Hl0 Hl1c Hch1 HE.
  have := rem_block_first_spec l2 h2 c l0 h0 Hc Hl2 Hl0.
  rewrite HE => -[[Hg2 Hg0] _].
  split=> //. split=> //. exact: gamma_itv_mk.
Qed.

(** An interval is the best abstraction of a set it contains as soon as each
    of its bounds is *witnessed*: a finite bound by a member of the set at it,
    an infinite one by members running past every candidate.  This is
    [is_alpha_itv_attained] with the two [Top] cases folded in, which the
    dividend needs and the divisor did not. *)
Lemma is_alpha_itv_of_bounds (l h : WithTop.with_top Z) (S : ℘ Z) :
  S ⊆ γ[itv] (l, h) ->
  (match l with
   | WithTop.Top => forall M, exists c, c ∈ S /\ c < M
   | WithTop.NotTop L => L ∈ S
   end) ->
  (match h with
   | WithTop.Top => forall M, exists c, c ∈ S /\ M < c
   | WithTop.NotTop H => H ∈ S
   end) ->
  IsAlpha (A:=itv) (l, h) S.
Proof.
  move=> Hsub Hl Hh.
  apply/Conjunction.is_alpha_pair_iff; split.
  - move: Hl. case: l Hsub => [|L] Hsub Hl; first exact: glbtop_top_of_unbounded.
    apply: glbtop_of_min => // z Hz. exact: gamma_itv_low L h z (Hsub z Hz).
  - move: Hh. case: h Hsub Hl => [|H] Hsub Hl Hh;
      first exact: lubtop_top_of_unbounded.
    apply: lubtop_of_max => // z Hz. exact: gamma_itv_high l H z (Hsub z Hz).
Qed.

Lemma rem_ne_le (x y : Z) (h : WithTop.with_top Z) :
  x <= y -> rem_ne y h -> rem_ne x h.
Proof. rewrite /rem_ne. by case: h => [|H] //; lia. Qed.

(** A block member is a solution once its divisor is one the divisor range
    admits: [rem_block] is exactly the first and third conjuncts. *)
Lemma rem_leaf_sol_of_block (l2 : Z) (h2 : WithTop.with_top Z)
                            (l1 : Z) (h1 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) (c1 z : Z) :
  c1 ∈ γ[itv] (WithTop.NotTop l1, h1) ->
  rem_block l2 h2 c1 l0 h0 z -> rem_leaf_sol l2 h2 l1 h1 l0 h0 z c1.
Proof. by move=> Hg1 [Hg2 Hg0]. Qed.

(** ** The O(1) rule, exactly

    A divisor whose residue window is the whole of [[0, c1-1]] admits *every*
    dividend, so the answer is the incoming range unrefined -- and that is
    best, not merely sound. *)
Lemma rem_bwd_dvd_rule_all (l2 : Z) (h2 : WithTop.with_top Z)
                           (l1 : Z) (h1 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) (d1lo z : Z) :
  0 <= l2 -> l0 = 0 -> 0 < d1lo -> l1 <= d1lo -> rem_ne d1lo h1 ->
  (match h0 with
   | WithTop.Top => true
   | WithTop.NotTop v => d1lo <=? v + 1
   end) = true ->
  l2 <= z -> rem_ne z h2 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 z d1lo.
Proof.
  move=> Hl2 Hl0 Hd0 Hl1 Hdh1 Hwin Hz Hzh2.
  split; first exact: gamma_itv_mk.
  split; first exact: gamma_itv_mk.
  have Hr : 0 <= Z.rem z d1lo < d1lo.
  { have -> : Z.rem z d1lo = z mod d1lo by apply: rem_is_mod; lia.
    apply: Z.mod_pos_bound; lia. }
  apply: gamma_itv_mk; first lia.
  move: Hwin. rewrite /rem_ne. case: h0 => [|H0] //= /Z.leb_le. lia.
Qed.

(** …and both bounds of the unrefined range are then witnessed. *)
Lemma rem_bwd_dvd_rule_bounds (l2 : Z) (h2 : WithTop.with_top Z) (S : ℘ Z) :
  rem_ne l2 h2 ->
  (forall z, l2 <= z -> rem_ne z h2 -> z ∈ S) ->
  l2 ∈ S
  /\ match h2 with
     | WithTop.Top => forall M, exists c, c ∈ S /\ M < c
     | WithTop.NotTop H => H ∈ S
     end.
Proof.
  move=> H2ne Hall.
  split; first by apply: Hall; [lia | exact: H2ne].
  case: h2 H2ne Hall => [|H] H2ne Hall.
  - move=> M. exists (Z.max l2 (M + 1)). split; last lia.
    apply: Hall; [lia | done].
  - apply: Hall; [exact: H2ne | rewrite /rem_ne; lia].
Qed.

(** ** The unbounded-dividend branch, best

    The low bound is whatever block the scan found, and a found block is a
    solution; upward the block runs forever, one period at a time, so [Top] is
    witnessed too. *)
Lemma rem_bwd_dvd_top_is_alpha (fuel : Fuel.t) (l2 l1 : Z)
                               (h1 : WithTop.with_top Z)
                               (l0 : Z) (h0 : WithTop.with_top Z)
                               (d1lo scap c2 c1 y : Z) (Hd1lo : 0 < d1lo) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 ->
  l1 <= d1lo -> l0 + 1 <= d1lo -> d1lo <= scap ->
  (forall v, d1lo <= v <= scap -> rem_ne v h1) ->
  (S (Z.to_nat (scap - d1lo + 1)) <= fuel)%nat ->
  rem_leaf_sol l2 WithTop.Top l1 h1 l0 h0 y d1lo ->
  rem_leaf_sol l2 WithTop.Top l1 h1 l0 h0 c2 c1 ->
  (rem_leaf_dvd_set l2 WithTop.Top l1 h1 l0 h0
   ⊆ γ[itv] match rem_dvd_scan_lo fuel l2 WithTop.Top l0 h0 d1lo scap
                    (Z.max l2 l0) Hd1lo None with
            | Some lov => (WithTop.NotTop lov, WithTop.Top)
            | None => ZInterval.bottom
            end) ->
  IsAlpha (A:=itv)
    match rem_dvd_scan_lo fuel l2 WithTop.Top l0 h0 d1lo scap
            (Z.max l2 l0) Hd1lo None with
    | Some lov => (WithTop.NotTop lov, WithTop.Top)
    | None => ZInterval.bottom
    end
    (rem_leaf_dvd_set l2 WithTop.Top l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 Hl1d Hl0d Hds Hvh1 Hfuel Hsoly Hsol Hsub.
  have Hblky : rem_block l2 WithTop.Top d1lo l0 h0 y
    := rem_leaf_sol_block l2 WithTop.Top l1 h1 l0 h0 y d1lo Hsoly.
  have Hfirst : rem_block_first l2 WithTop.Top d1lo l0 h0 Hd1lo <> None.
  { have := rem_block_first_spec l2 WithTop.Top d1lo l0 h0 Hd1lo Hl2 Hl0.
    case: (rem_block_first l2 WithTop.Top d1lo l0 h0 Hd1lo) => [v|] // Hnone.
    by case: (Hnone y Hblky). }
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hc1 : 0 < c1 by have := gamma_itv_low l1 h1 c1 Hg1; lia.
  have Hblk2 : rem_block l2 WithTop.Top c1 l0 h0 c2
    := rem_leaf_sol_block l2 WithTop.Top l1 h1 l0 h0 c2 c1 Hsol.
  move: Hsub.
  case Ev : (rem_dvd_scan_lo fuel l2 WithTop.Top l0 h0 d1lo scap
               (Z.max l2 l0) Hd1lo None) => [lov|] Hsub; last first.
  - exfalso. exact: (rem_dvd_scan_lo_some fuel l2 WithTop.Top l0 h0 d1lo scap
                       (Z.max l2 l0) d1lo Hd1lo Hd1lo ltac:(lia) Hfirst Ev).
  - apply: (is_alpha_itv_of_bounds (WithTop.NotTop lov) WithTop.Top) => //.
    + have := rem_dvd_scan_lo_attained fuel l2 WithTop.Top l0 h0 d1lo scap
                (Z.max l2 l0) Hd1lo None Hfuel lov Ev.
      move=> [Hbad|[c [Hcp [Hc HE]]]]; first by [].
      exists c.
      apply: (rem_leaf_sol_of_first l2 WithTop.Top l1 h1 l0 h0 c lov Hcp) => //;
        [lia | exact: Hvh1].
    + move=> M. exists (c2 + Z.max 0 (M - c2 + 1) * c1). split; last first.
      * have := Z.le_max_l 0 (M - c2 + 1). have := Z.le_max_r 0 (M - c2 + 1). nia.
      * exists c1. apply: (rem_leaf_sol_of_block l2 WithTop.Top l1 h1 l0 h0) => //.
        apply: rem_block_shift => //. exact: Z.le_max_l.
Qed.

(** The block's last element, the twin of [rem_leaf_sol_of_first]. *)
Lemma rem_leaf_sol_of_last (l2 H2 : Z) (l1 : Z) (h1 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) (c y : Z)
                           (Hc : 0 < c) :
  0 <= l2 -> 0 <= l0 -> l2 <= H2 -> l1 <= c -> rem_ne c h1 ->
  rem_block_last l2 (WithTop.NotTop H2) c l0 h0 Hc = Some y ->
  rem_leaf_sol l2 (WithTop.NotTop H2) l1 h1 l0 h0 y c.
Proof.
  move=> Hl2 Hl0 H2ne Hl1c Hch1 HE.
  have := rem_block_last_spec l2 H2 c l0 h0 Hc Hl2 Hl0 H2ne.
  rewrite HE => -[[Hg2 Hg0] _].
  split=> //. split=> //. exact: gamma_itv_mk.
Qed.

(** ** The bounded-dividend branch, best

    With a feasible divisor at the bottom of the scan range and fuel to reach
    it, both scans return, so the fallback -- the branch that stands in for an
    empty scan range -- is dead here, and the two bounds are the extremes of
    blocks that exist. *)
Lemma rem_bwd_dvd_finite_is_alpha (fuel : Fuel.t) (l2 H2 l1 : Z)
                                  (h1 : WithTop.with_top Z)
                                  (l0 : Z) (h0 : WithTop.with_top Z)
                                  (d1lo scap y : Z) (Hd1lo : 0 < d1lo)
                                  (fallback : interval) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> l2 <= H2 ->
  l1 <= d1lo -> l0 + 1 <= d1lo -> d1lo <= scap ->
  (forall v, d1lo <= v <= scap -> rem_ne v h1) ->
  (S (Z.to_nat (scap - d1lo + 1)) <= fuel)%nat ->
  rem_leaf_sol l2 (WithTop.NotTop H2) l1 h1 l0 h0 y d1lo ->
  (rem_leaf_dvd_set l2 (WithTop.NotTop H2) l1 h1 l0 h0
   ⊆ γ[itv] match rem_dvd_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 d1lo scap
                    (Z.max l2 l0) Hd1lo None,
                  rem_dvd_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0 scap d1lo
                    H2 Hd1lo None with
            | Some lov, Some hiv => (WithTop.NotTop lov, WithTop.NotTop hiv)
            | _, _ => fallback
            end) ->
  IsAlpha (A:=itv)
    match rem_dvd_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 d1lo scap
            (Z.max l2 l0) Hd1lo None,
          rem_dvd_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0 scap d1lo H2 Hd1lo None with
    | Some lov, Some hiv => (WithTop.NotTop lov, WithTop.NotTop hiv)
    | _, _ => fallback
    end
    (rem_leaf_dvd_set l2 (WithTop.NotTop H2) l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne Hl1d Hl0d Hds Hvh1 Hfuel Hsoly Hsub.
  have Hblky : rem_block l2 (WithTop.NotTop H2) d1lo l0 h0 y
    := rem_leaf_sol_block l2 (WithTop.NotTop H2) l1 h1 l0 h0 y d1lo Hsoly.
  have Hfirst : rem_block_first l2 (WithTop.NotTop H2) d1lo l0 h0 Hd1lo <> None.
  { have := rem_block_first_spec l2 (WithTop.NotTop H2) d1lo l0 h0
              Hd1lo Hl2 Hl0.
    case: (rem_block_first l2 (WithTop.NotTop H2) d1lo l0 h0 Hd1lo) => [v|] // Hnone.
    by case: (Hnone y Hblky). }
  have Hlast : rem_block_last l2 (WithTop.NotTop H2) d1lo l0 h0 Hd1lo <> None.
  { have := rem_block_last_spec l2 H2 d1lo l0 h0 Hd1lo Hl2 Hl0 H2ne.
    case: (rem_block_last l2 (WithTop.NotTop H2) d1lo l0 h0 Hd1lo) => [v|] // Hnone.
    by case: (Hnone y Hblky). }
  move: Hsub.
  case Elo : (rem_dvd_scan_lo fuel l2 (WithTop.NotTop H2) l0 h0 d1lo scap
                (Z.max l2 l0) Hd1lo None) => [lov|]; last first.
  { by move=> _; exfalso;
      exact: (rem_dvd_scan_lo_some fuel l2 (WithTop.NotTop H2) l0 h0 d1lo scap
                (Z.max l2 l0) d1lo Hd1lo Hd1lo ltac:(lia) Hfirst Elo). }
  case Ehi : (rem_dvd_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0 scap d1lo
                H2 Hd1lo None) => [hiv|]; last first.
  { by move=> _; exfalso;
      exact: (rem_dvd_scan_hi_some fuel l2 (WithTop.NotTop H2) l0 h0 scap d1lo
                H2 d1lo Hd1lo Hd1lo ltac:(lia) Hlast Ehi). }
  move=> Hsub.
  apply: is_alpha_itv_attained.
  - have := rem_dvd_scan_lo_attained fuel l2 (WithTop.NotTop H2) l0 h0 d1lo scap
              (Z.max l2 l0) Hd1lo None Hfuel lov Elo.
    move=> [Hbad|[c [Hcp [Hc HE]]]]; first by [].
    exists c.
    apply: (rem_leaf_sol_of_first l2 (WithTop.NotTop H2) l1 h1 l0 h0 c lov Hcp) => //;
      [lia | exact: Hvh1].
  - have := rem_dvd_scan_hi_attained fuel l2 (WithTop.NotTop H2) l0 h0 scap d1lo
              H2 Hd1lo None Hfuel hiv Ehi.
    move=> [Hbad|[c [Hcp [Hc HE]]]]; first by [].
    exists c.
    apply: (rem_leaf_sol_of_last l2 H2 l1 h1 l0 h0 c hiv Hcp) => //;
      [lia | exact: Hvh1].
  - move=> z Hz. have := Hsub z Hz.
    move=> Hg. split; first exact: (gamma_itv_low lov (WithTop.NotTop hiv) z Hg).
    exact: (gamma_itv_high (WithTop.NotTop lov) hiv z Hg).
Qed.

(** ** The dividend's answer is best

    Three branches, each exact for its own reason: the O(1) rule returns the
    incoming range and every member of it is a solution; the unbounded
    dividend runs one capped scan; the bounded one runs two.  In the last two
    the fallback for an empty scan range is dead, because the divisor's own
    low bound is feasible and sits at the bottom of the range. *)
Lemma rem_bwd_dvd_is_alpha (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                           (l1 : Z) (h1 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_ne l1 h2 -> rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  IsAlpha (A:=itv) (rem_bwd_dvd fuel l2 h2 l1 h1 l0 h0)
    (rem_leaf_dvd_set l2 h2 l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hlo1 := gamma_itv_low l1 h1 c1 Hg1.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hlo2 := gamma_itv_low l2 h2 c2 Hg2.
  have Hne2 := gamma_itv_ne l2 h2 c2 Hg2.
  have Hdlb := rem_leaf_divisor_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hdvlb := rem_leaf_dividend_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hsub : rem_leaf_dvd_set l2 h2 l1 h1 l0 h0
              ⊆ γ[itv] (rem_bwd_dvd fuel l2 h2 l1 h1 l0 h0).
  { move=> z [c1' Hz].
    exact: (rem_bwd_dvd_sound fuel l2 h2 l1 h1 l0 h0 z c1'
              Hl2 Hl1 Hl0 H2ne H0ne Hz). }
  have Hd1lo := rem_bwd_d1lo_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
                  Hl2 Hl1 H2ne H0ne Hsol.
  have Hd1lb := rem_bwd_d1lo_lb fuel l2 h2 l1 h1 l0 h0.
  have [yy Hd1at] := rem_bwd_d1lo_attained fuel l2 h2 l1 h1 l0 h0 c2 c1
                       Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol.
  have Hd1hi := rem_bwd_d1hi_sound fuel l2 h2 l1 h1 l0 h0 c2 c1
                  Hl2 Hl1 H2ne H0ne Hsol.
  have Hd1h1 := rem_bwd_d1hi_le_h1 fuel l2 h2 l1 h1 l0 h0.
  have Hdh1 : rem_ne (rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0) h1
    by apply: (rem_ne_le _ c1).
  (* the guard must be split in the hypothesis as well as the goal, so the
     soundness fact is reverted first *)
  move: Hsub. rewrite /rem_bwd_dvd /rem_bwd_dvd_at; cbv zeta.
  case Eg : (andb (l0 =? 0)
                  match h0 with
                  | WithTop.Top => true
                  | WithTop.NotTop v => rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 <=? v + 1
                  end) => Hsub.
  - (* the O(1) rule: this divisor admits every dividend *)
    move: Eg => /andP [/Z.eqb_eq Hl00 Hwin].
    have Hall : forall z, l2 <= z -> rem_ne z h2 ->
                z ∈ rem_leaf_dvd_set l2 h2 l1 h1 l0 h0.
    { move=> z Hz Hzh2. exists (rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0).
      apply: (rem_bwd_dvd_rule_all l2 h2 l1 h1 l0 h0 _ z) => //; lia. }
    have [Hlow Hhigh] := rem_bwd_dvd_rule_bounds l2 h2 _ H2ne Hall.
    apply: (is_alpha_itv_of_bounds (WithTop.NotTop l2) h2
              (rem_leaf_dvd_set l2 h2 l1 h1 l0 h0));
      [exact: Hsub | exact: Hlow | exact: Hhigh].
  - (* the scans *)
    clear Eg.
    case: h2 H2ne H12 Hg2 Hne2 Hlo2 Hsol Hfuel Hsub Hd1lo Hd1lb Hd1at Hd1hi
            Hd1h1 Hdh1
      => [|H2] H2ne H12 Hg2 Hne2 Hlo2 Hsol Hfuel Hsub Hd1lo Hd1lb Hd1at Hd1hi
            Hd1h1 Hdh1.
    + (* an unbounded dividend: one scan, capped where divisors stop being
         distinguishable *)
      have Hsc : rem_ne (Z.max (rem_bwd_d1lo fuel l2 WithTop.Top l1 h1 l0 h0)
                           match rem_bwd_d1hi fuel l2 WithTop.Top l1 h1 l0 h0 with
                           | WithTop.Top =>
                               (match h0 with
                                | WithTop.Top => Z.max l2 l0
                                | WithTop.NotTop H0 => Z.max l2 H0
                                end) + 1
                           | WithTop.NotTop v =>
                               Z.min v ((match h0 with
                                         | WithTop.Top => Z.max l2 l0
                                         | WithTop.NotTop H0 => Z.max l2 H0
                                         end) + 1)
                           end)
                        (rem_bwd_d1hi fuel l2 WithTop.Top l1 h1 l0 h0).
      { move: Hd1hi Hd1lo. rewrite /rem_ne.
        case: (rem_bwd_d1hi fuel l2 WithTop.Top l1 h1 l0 h0) => [|w] //= Hw Hd;
          lia. }
      apply: (rem_bwd_dvd_top_is_alpha fuel l2 l1 h1 l0 h0
                (rem_bwd_d1lo fuel l2 WithTop.Top l1 h1 l0 h0) _ c2 c1 yy
                (rem_bwd_d1lo_pos fuel l2 WithTop.Top l1 h1 l0 h0))
        => //; try lia.
      * move=> v Hv. apply: (rem_ne_le _ _ h1 (proj2 Hv)).
        exact: (Hd1h1 _ Hsc).
      * move: Hfuel Hd1lb. rewrite /rem_bwd_fuel_ok => Hf Hlb.
        case: (rem_bwd_d1hi fuel l2 WithTop.Top l1 h1 l0 h0) => [|w]; lia.
    + (* a bounded dividend: two scans *)
      have H2ne' : l2 <= H2 := H2ne.
      have HcH2 : c2 <= H2 := Hne2.
      have Hcap := rem_bwd_d1lo_cap fuel l2 H2 l1 h1 l0 h0 c2 c1
                     Hl2 Hl1 Hl0 H2ne' H0ne H12 Hsol.
      have Hsc : rem_ne (match rem_bwd_d1hi fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0 with
                         | WithTop.Top => H2 + 1
                         | WithTop.NotTop v => Z.min v (H2 + 1)
                         end)
                        (rem_bwd_d1hi fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0).
      { move: Hd1hi. rewrite /rem_ne.
        case: (rem_bwd_d1hi fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0)
          => [|w] //= Hw; lia. }
      apply: (rem_bwd_dvd_finite_is_alpha fuel l2 H2 l1 h1 l0 h0
                (rem_bwd_d1lo fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0) _ yy
                (rem_bwd_d1lo_pos fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0))
        => //; try lia.
      * move: Hd1hi Hd1lb Hcap. rewrite /rem_ne.
        case: (rem_bwd_d1hi fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0)
          => [|w] Hw Hlb Hc; lia.
      * move=> v Hv. apply: (rem_ne_le _ _ h1 (proj2 Hv)).
        exact: (Hd1h1 _ Hsc).
      * move: Hfuel Hd1lb. rewrite /rem_bwd_fuel_ok => Hf Hlb.
        case: (rem_bwd_d1hi fuel l2 (WithTop.NotTop H2) l1 h1 l0 h0)
          => [|w]; lia.
Qed.

(** ** Bestness: the leaf's O(1) branches

    The two scans' branches are best by [rem_bwd_div_is_alpha] and
    [rem_bwd_dvd_is_alpha].  The remaining leaf branches are the two
    contradictions and the divisor-above-dividend rule, each best for its own
    reason. *)

(** The divisor-above-dividend rule returns the intersection of the dividend
    range with the result range for the dividend, and leaves the divisor
    untouched.  Both are exact. *)

(** [rem_bwd_meets] is decidable reflection of "the two ranges intersect". *)
Lemma rem_bwd_meets_iff (l2 : Z) (h2 : WithTop.with_top Z)
                        (l0 : Z) (h0 : WithTop.with_top Z) :
  rem_bwd_meets l2 h2 l0 h0 = true <->
  exists x, l2 <= x /\ rem_ne x h2 /\ l0 <= x /\ rem_ne x h0.
Proof.
  split.
  - move=> Hm. rewrite /rem_bwd_meets in Hm.
    case: h2 Hm => [|H2] /=; case: h0 => [|H0] /= Hm.
    + exists (Z.max l2 l0). rewrite /rem_ne.
      split; [exact: Z.le_max_l | split; [done | split; [exact: Z.le_max_r | done]]].
    + move: Hm => /Z.leb_le H. exists (Z.max l2 l0). rewrite /rem_ne.
      split; [exact: Z.le_max_l | split; [done | split; [exact: Z.le_max_r | lia]]].
    + move: Hm => /Z.leb_le H. exists (Z.max l2 l0). rewrite /rem_ne.
      split; [exact: Z.le_max_l | split; [lia | split; [exact: Z.le_max_r | done]]].
    + move: Hm => /Z.leb_le H. exists (Z.max l2 l0). rewrite /rem_ne.
      split; [exact: Z.le_max_l | split; [lia | split; [exact: Z.le_max_r | lia]]].
  - move=> [x [Hx2 [Hxh2 [Hx0 Hxh0]]]].
    exact: (rem_bwd_meets_witness l2 h2 l0 h0 x Hx2 Hxh2 Hx0 Hxh0).
Qed.

(** ** The leaf's O(1) branches are best.

    [rem_bwd_leaf] returns, in order: two contradictions (when a bound makes
    every remainder impossible), the divisor-above-dividend rule, and the two
    scans.  The contradictions and the above-rule are exact; the scans are
    best by [rem_bwd_div_is_alpha] / [rem_bwd_dvd_is_alpha] under
    [rem_bwd_fuel_ok].  The following is the full leaf, on the canonical
    domain, stated per projection.  A solution witness keeps the non-empty
    branches inhabited; the contradictions then cannot fire. *)

(** The hull of the intersection of the dividend range with the result range,
    which the divisor-above-dividend branch returns for the dividend. *)
Lemma rem_above_dvd_hull_is_alpha (l2 H2 : Z) (h0 : WithTop.with_top Z)
                                  (l0 : Z) :
  0 <= l2 -> 0 <= l0 -> l2 <= H2 -> rem_ne l0 h0 ->
  (exists x, l2 <= x /\ x <= H2 /\ l0 <= x /\ rem_ne x h0) ->
  IsAlpha (A:=itv) (WithTop.NotTop (Z.max l2 l0), ZInterval.meet_ub (WithTop.NotTop H2) h0)
    {[ c | c ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2) /\ c ∈ γ[itv] (WithTop.NotTop l0, h0) ]}.
Proof.
  move=> Hl2 Hl0 H2ne H0ne [x [Hx2 [HxH [Hx0 Hxh0]]]].
  have Hmaxx : Z.max l2 l0 <= x by apply: Z.max_lub.
  have Hlow2 : Z.max l2 l0 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2).
  { apply: gamma_itv_mk; [exact: Z.le_max_l | exact: (Z.le_trans (Z.max l2 l0) x H2 Hmaxx HxH)]. }
  case: h0 H0ne Hxh0 => [|H0] H0ne' Hxh0'.
  - (* [h0 = Top]: top [meet_ub (NotTop H2) Top = NotTop H2] is in both ranges *)
    set S : ℘ Z := {[ c | c ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2) /\ c ∈ γ[itv] (WithTop.NotTop l0, WithTop.Top) ]}.
    have Htop2 : H2 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2).
    { apply: gamma_itv_mk; [exact: H2ne | exact: Z.le_refl]. }
    have Htop0 : H2 ∈ γ[itv] (WithTop.NotTop l0, WithTop.Top).
    { apply: gamma_itv_mk; [lia | done]. }
    have Htop_mem : H2 ∈ S by rewrite /S /propset; simpl; exact: (conj Htop2 Htop0).
    have Hlow0 : Z.max l2 l0 ∈ γ[itv] (WithTop.NotTop l0, WithTop.Top).
    { apply: gamma_itv_mk; [exact: Z.le_max_r | done]. }
    have Hlow_mem : Z.max l2 l0 ∈ S by rewrite /S /propset; simpl; exact: (conj Hlow2 Hlow0).
    have Hsub : S ⊆ γ[itv] (WithTop.NotTop (Z.max l2 l0), WithTop.NotTop H2).
    { move=> c Hc. rewrite /S in Hc. unfold_set in Hc. move: Hc => -[Hc2 Hc0].
      apply: gamma_itv_mk; [exact: (Z.max_lub _ _ _ (gamma_itv_low l2 (WithTop.NotTop H2) c Hc2) (gamma_itv_low l0 WithTop.Top c Hc0)) | exact: (gamma_itv_ne l2 (WithTop.NotTop H2) c Hc2)]. }
    exact: (is_alpha_itv_of_bounds (WithTop.NotTop (Z.max l2 l0)) (WithTop.NotTop H2) S Hsub Hlow_mem Htop_mem).
  - (* h0 = NotTop H0 *)
    set S : ℘ Z := {[ c | c ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2) /\ c ∈ γ[itv] (WithTop.NotTop l0, WithTop.NotTop H0) ]}.
    have Hxmin : x <= Z.min H2 H0 by apply: Z.min_glb.
    have Htop2 : Z.min H2 H0 ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2).
    { apply: gamma_itv_mk; [exact: (Z.le_trans l2 x (Z.min H2 H0) Hx2 Hxmin) | exact: Z.le_min_l]. }
    have Htop0 : Z.min H2 H0 ∈ γ[itv] (WithTop.NotTop l0, WithTop.NotTop H0).
    { apply: gamma_itv_mk; [exact: (Z.le_trans l0 x (Z.min H2 H0) Hx0 Hxmin) | exact: Z.le_min_r]. }
    have Htop_mem : Z.min H2 H0 ∈ S by rewrite /S /propset; simpl; exact: (conj Htop2 Htop0).
    have Hlow0 : Z.max l2 l0 ∈ γ[itv] (WithTop.NotTop l0, WithTop.NotTop H0).
    { apply: gamma_itv_mk; [exact: Z.le_max_r | exact: (rem_ne_le (Z.max l2 l0) x (WithTop.NotTop H0) Hmaxx Hxh0')]. }
    have Hlow_mem : Z.max l2 l0 ∈ S by rewrite /S /propset; simpl; exact: (conj Hlow2 Hlow0).
    have Hsub : S ⊆ γ[itv] (WithTop.NotTop (Z.max l2 l0), WithTop.NotTop (Z.min H2 H0)).
    { move=> c Hc. rewrite /S in Hc. unfold_set in Hc. move: Hc => -[Hc2 Hc0].
      move: Hc2 => [Hc2l Hc2h]. move: Hc0 => [Hc0l Hc0h].
      have Hl : Z.max l2 l0 <= c by apply: Z.max_lub.
      have Hh : c <= Z.min H2 H0 by apply: Z.min_glb.
      by apply: gamma_itv_mk; [exact Hl | exact Hh]. }
    exact: (is_alpha_itv_of_bounds (WithTop.NotTop (Z.max l2 l0)) (WithTop.NotTop (Z.min H2 H0)) S Hsub Hlow_mem Htop_mem).
Qed.

(** Under the divisor-above-dividend rule ([rem_bwd_hi_ltb h2 l1 = true]) the
    dividend solve set is exactly the intersection of the dividend range with
    the result range: [rem c2 c1 = c2] there. *)
Lemma rem_branch_above_dvd_set_equiv (l2 : Z) (h2 : WithTop.with_top Z)
  (l1 : Z) (h1 : WithTop.with_top Z) (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 -> rem_ne l1 h1 ->
  rem_bwd_hi_ltb h2 l1 = true ->
  rem_leaf_dvd_set l2 h2 l1 h1 l0 h0 ⊆⊇
    {[ c | c ∈ γ[itv] (WithTop.NotTop l2, h2) /\ c ∈ γ[itv] (WithTop.NotTop l0, h0) ]}.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne H1ne Habove.
  split=> z.
  - move=> Hz. rewrite /rem_leaf_dvd_set in Hz.
    move: Hz => [c1' [Hz2 [Hc1' Hr']]].
    rewrite /propset; simpl. split; [exact: Hz2 |].
    have Hzhi := gamma_itv_ne l2 h2 z Hz2.
    have Hc1'lo := gamma_itv_low l1 h1 c1' Hc1'.
    have Hzl1 : z < l1 := rem_bwd_hi_ltb_true h2 l1 z Habove Hzhi.
    have Hz0 : 0 <= z.
    { have := gamma_itv_low l2 h2 z Hz2. lia. }
    have Hr'eq : Z.rem z c1' = z by apply: rem_leaf_above; [exact Hz0 | lia].
    by rewrite Hr'eq in Hr'.
  - move=> Hz. rewrite /propset in Hz; simpl in Hz.
    rewrite /rem_leaf_dvd_set.
    move: Hz => [Hz2 Hz0].
    (* pick the divisor [l1] itself: it is above the dividend and a member of
       its own range (by [H1ne]), and leaves [z] alone *)
    exists l1. split; [exact: Hz2 | split].
    + apply: gamma_itv_mk; [lia | exact H1ne].
    + have Hzhi := gamma_itv_ne l2 h2 z Hz2.
      have Hzl1 : z < l1 := rem_bwd_hi_ltb_true h2 l1 z Habove Hzhi.
      have Hz0' : 0 <= z.
      { have := gamma_itv_low l2 h2 z Hz2. lia. }
      have Hr : Z.rem z l1 = z by apply: rem_leaf_above; [exact Hz0' | exact Hzl1].
      by rewrite Hr.
Qed.

(** The divisor-above-dividend rule leaves the divisor untouched, and the
    divisor solve set there is all of [γ i1]: every divisor above the dividend
    admits *some* dividend (the one the ranges share). *)
Lemma rem_branch_above_div_set_equiv (l2 : Z) (h2 : WithTop.with_top Z)
  (l1 : Z) (h1 : WithTop.with_top Z) (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_bwd_hi_ltb h2 l1 = true ->
  rem_bwd_meets l2 h2 l0 h0 = true ->
  rem_leaf_div_set l2 h2 l1 h1 l0 h0 ⊆⊇
    {[ c | c ∈ γ[itv] (WithTop.NotTop l1, h1) ]}.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne Habove Hm.
  split=> c1.
  - move=> Hc1. rewrite /rem_leaf_div_set in Hc1.
    move: Hc1 => [c2 [Hc2 [Hc1' Hr]]]. exact: Hc1'.
  - move=> Hc1. rewrite /rem_leaf_div_set.
    (* [rem_bwd_meets] gives a dividend [x] in both ranges, which the divisor
       [c1] (being above the dividend top) leaves alone *)
    have [x [Hx2 [Hxh2 [Hx0 Hxh0]]]] := proj1 (rem_bwd_meets_iff l2 h2 l0 h0) Hm.
    have Hxhi : rem_ne x h2 := Hxh2.
    have Hxlt : x < l1 := rem_bwd_hi_ltb_true h2 l1 x Habove Hxhi.
    have Hx0' : 0 <= x by lia.
    have Hc1lo : l1 <= c1 := gamma_itv_low l1 h1 c1 Hc1.
    have Hr : Z.rem x c1 = x by apply: rem_leaf_above; [exact Hx0' | lia].
    exists x. split; [exact: (gamma_itv_mk l2 h2 x Hx2 Hxh2) | split; [exact: Hc1 |]].
    rewrite Hr. exact: (gamma_itv_mk l0 h0 x Hx0 Hxh0).
Qed.

(** ** The leaf, best — dividend projection.

    [rem_bwd_leaf]'s dividend projection answers the leaf solve set
    ([rem_leaf_dvd_set]) on the canonical domain.  The two contradiction
    branches cannot fire under a witness; the divisor-above-dividend rule
    returns the hull of the range intersection, which the branch's solve set
    is; the general case is [rem_bwd_dvd_is_alpha]. *)
Lemma rem_bwd_leaf_dvd_is_alpha (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                (l1 : Z) (h1 : WithTop.with_top Z)
                                (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  IsAlpha (A:=itv_canon_ad) (fst (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0))
    (rem_leaf_dvd_set l2 h2 l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hne2 := gamma_itv_ne l2 h2 c2 Hg2.
  have Hdiv_lb := rem_leaf_divisor_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hdvd_lb := rem_leaf_dividend_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  rewrite /rem_bwd_leaf; cbv zeta.
  case E1 : (rem_bwd_hi_ltb h1 (l0 + 1)).
  { exfalso. have := rem_bwd_hi_ltb_true h1 (l0 + 1) c1 E1 Hne1. lia. }
  case E2 : (rem_bwd_hi_ltb h2 l0).
  { exfalso. have := rem_bwd_hi_ltb_true h2 l0 c2 E2 Hne2. lia. }
  case E3 : (rem_bwd_hi_ltb h2 l1).
  { have H1ne : rem_ne l1 h1.
    { apply: (rem_ne_le _ c1 h1 (gamma_itv_low l1 h1 c1 Hg1) Hne1). }
    have Hc2lt : c2 < l1 := rem_bwd_hi_ltb_true h2 l1 c2 E3 Hne2.
    have Hc2_0 : 0 <= c2.
    { have := gamma_itv_low l2 h2 c2 Hg2. lia. }
    have Hc2c1 : c2 < c1.
    { have := gamma_itv_low l1 h1 c1 Hg1. lia. }
    have Heq : Z.rem c2 c1 = c2 by apply: rem_leaf_above; [exact Hc2_0 | exact Hc2c1].
    have Hg0' : c2 ∈ γ[itv] (WithTop.NotTop l0, h0).
    { have Hg0r := Hg0. rewrite Heq in Hg0r. exact: Hg0r. }
    rewrite (rem_bwd_meets_witness l2 h2 l0 h0 c2 (gamma_itv_low l2 h2 c2 Hg2)
              Hne2 (gamma_itv_low l0 h0 c2 Hg0') (gamma_itv_ne l0 h0 c2 Hg0')).
    (* [h2] is finite, by [E3]; rewrite it to [NotTop H2] *)
    have [H2 [Hh2 H2lt]] := rem_bwd_hi_ltb_finite h2 l1 E3.
    have H2le : l2 <= H2.
    { move: H2ne. rewrite Hh2. by rewrite /rem_ne. }
    rewrite Hh2 in Hg2 Hne2 E3 H2ne.
    rewrite Hh2.
    have Hw : exists x, l2 <= x /\ x <= H2 /\ l0 <= x /\ rem_ne x h0.
    { exists c2. split; [exact: (gamma_itv_low l2 (WithTop.NotTop H2) c2 Hg2) | split].
      - exact: (gamma_itv_high (WithTop.NotTop l2) H2 c2 Hg2).
      - split; first exact: (gamma_itv_low l0 h0 c2 Hg0').
        exact: (gamma_itv_ne l0 h0 c2 Hg0'). }
    have Hhull : IsAlpha (A:=itv_canon_ad) (WithTop.NotTop (Z.max l2 l0), ZInterval.meet_ub (WithTop.NotTop H2) h0)
        {[ c | c ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2) /\ c ∈ γ[itv] (WithTop.NotTop l0, h0) ]}.
    { apply: is_alpha_itv_to_canon.
      exact: (rem_above_dvd_hull_is_alpha l2 H2 h0 l0 Hl2 Hl0 H2le H0ne Hw). }
    have Hset : {[ c | c ∈ γ[itv] (WithTop.NotTop l2, WithTop.NotTop H2) /\ c ∈ γ[itv] (WithTop.NotTop l0, h0) ]}
              ⊆⊇ (rem_leaf_dvd_set l2 (WithTop.NotTop H2) l1 h1 l0 h0).
    { symmetry. exact: (rem_branch_above_dvd_set_equiv l2 (WithTop.NotTop H2) l1 h1 l0 h0 Hl2 Hl1 Hl0 H2le H0ne H1ne E3). }
    exact: (is_alpha_set_equiv (A:=itv_canon_ad) _ _ _ Hset Hhull). }
  (* [E3] false is exactly [rem_ne l1 h2]; the general branch is the only
     one that needs it, and the splits cannot supply it. *)
  have H12 : rem_ne l1 h2 := rem_bwd_hi_ltb_false h2 l1 E3.
  have Hgdiv : c1 ∈ γ[itv] (rem_bwd_div fuel l2 h2 l1 h1 l0 h0).
  { rewrite /rem_bwd_div /rem_bwd_div_at. apply: gamma_itv_mk.
    - exact: (rem_bwd_d1lo_sound fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne Hsol).
    - exact: (rem_bwd_d1hi_sound fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne Hsol). }
  have Hgdvd : c2 ∈ γ[itv] (rem_bwd_dvd fuel l2 h2 l1 h1 l0 h0).
  { exact: (rem_bwd_dvd_sound fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hl0 H2ne H0ne Hsol). }
  rewrite (itv_mem_non_bottomb _ c1 Hgdiv) (itv_mem_non_bottomb _ c2 Hgdvd).
  apply: is_alpha_itv_to_canon.
  exact: (rem_bwd_dvd_is_alpha fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol).
Qed.

(** ** The leaf, best — divisor projection. *)
Lemma rem_bwd_leaf_div_is_alpha (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                (l1 : Z) (h1 : WithTop.with_top Z)
                                (l0 : Z) (h0 : WithTop.with_top Z) (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  IsAlpha (A:=itv_canon_ad) (snd (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0))
    (rem_leaf_div_set l2 h2 l1 h1 l0 h0).
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol.
  have [Hg2 [Hg1 Hg0]] := Hsol.
  have Hne1 := gamma_itv_ne l1 h1 c1 Hg1.
  have Hne2 := gamma_itv_ne l2 h2 c2 Hg2.
  have Hdiv_lb := rem_leaf_divisor_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  have Hdvd_lb := rem_leaf_dividend_lb l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hsol.
  rewrite /rem_bwd_leaf; cbv zeta.
  case E1 : (rem_bwd_hi_ltb h1 (l0 + 1)).
  { exfalso. have := rem_bwd_hi_ltb_true h1 (l0 + 1) c1 E1 Hne1. lia. }
  case E2 : (rem_bwd_hi_ltb h2 l0).
  { exfalso. have := rem_bwd_hi_ltb_true h2 l0 c2 E2 Hne2. lia. }
  case E3 : (rem_bwd_hi_ltb h2 l1).
  { have Hc2lt : c2 < l1 := rem_bwd_hi_ltb_true h2 l1 c2 E3 Hne2.
    have Hc2_0 : 0 <= c2.
    { have := gamma_itv_low l2 h2 c2 Hg2. lia. }
    have Hc2c1 : c2 < c1.
    { have := gamma_itv_low l1 h1 c1 Hg1. lia. }
    have Heq : Z.rem c2 c1 = c2 by apply: rem_leaf_above; [exact Hc2_0 | exact Hc2c1].
    have Hg0' : c2 ∈ γ[itv] (WithTop.NotTop l0, h0).
    { have Hg0r := Hg0. rewrite Heq in Hg0r. exact: Hg0r. }
    have Hmeets : rem_bwd_meets l2 h2 l0 h0 = true
      := rem_bwd_meets_witness l2 h2 l0 h0 c2 (gamma_itv_low l2 h2 c2 Hg2) Hne2
           (gamma_itv_low l0 h0 c2 Hg0') (gamma_itv_ne l0 h0 c2 Hg0').
    rewrite Hmeets.
    have Hnb : non_bottom (WithTop.NotTop l1, h1)
      by apply/non_bottom_non_empty; exists c1.
    have Hgb : IsAlpha (A:=itv_canon_ad) (WithTop.NotTop l1, h1)
                 {[ c | c ∈ γ[itv] (WithTop.NotTop l1, h1) ]}.
    { apply: is_alpha_itv_to_canon. exact: non_bottom_is_alpha_gamma. }
    have Hsv : {[ c | c ∈ γ[itv] (WithTop.NotTop l1, h1) ]} ⊆⊇ (rem_leaf_div_set l2 h2 l1 h1 l0 h0).
    { symmetry. exact: (rem_branch_above_div_set_equiv l2 h2 l1 h1 l0 h0 Hl2 Hl1 Hl0 H2ne H0ne E3 Hmeets). }
    exact: (is_alpha_set_equiv (A:=itv_canon_ad)
              (WithTop.NotTop l1, h1)
              {[ c | c ∈ γ[itv] (WithTop.NotTop l1, h1) ]}
              (rem_leaf_div_set l2 h2 l1 h1 l0 h0)
              Hsv Hgb). }
  (* [E3] false is exactly [rem_ne l1 h2]; the general branch is the only
     one that needs it, and the splits cannot supply it. *)
  have H12 : rem_ne l1 h2 := rem_bwd_hi_ltb_false h2 l1 E3.
  have Hgdiv : c1 ∈ γ[itv] (rem_bwd_div fuel l2 h2 l1 h1 l0 h0).
  { rewrite /rem_bwd_div /rem_bwd_div_at. apply: gamma_itv_mk.
    - exact: (rem_bwd_d1lo_sound fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne Hsol).
    - exact: (rem_bwd_d1hi_sound fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 H2ne H0ne Hsol). }
  have Hgdvd : c2 ∈ γ[itv] (rem_bwd_dvd fuel l2 h2 l1 h1 l0 h0).
  { exact: (rem_bwd_dvd_sound fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hl0 H2ne H0ne Hsol). }
  rewrite (itv_mem_non_bottomb _ c1 Hgdiv) (itv_mem_non_bottomb _ c2 Hgdvd).
  apply: is_alpha_itv_to_canon.
  exact: (rem_bwd_div_is_alpha fuel l2 h2 l1 h1 l0 h0 c2 c1 Hl2 Hl1 Hl0 H2ne H0ne H12 Hfuel Hsol).
Qed.

(** On the finite-low operands the interval-level leaf is the integer-level
    leaf. *)
Lemma rem_bwd_leaf_itv_leaf (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                            (l1 : Z) (h1 : WithTop.with_top Z)
                            (l0 : Z) (h0 : WithTop.with_top Z) :
  rem_bwd_leaf_itv fuel (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1)
                   (WithTop.NotTop l0, h0) = rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0.
Proof. reflexivity. Qed.

(** The leaf, on intervals with finite lows — dividend projection.  This is
    what the dividend sign split feeds; the [Top]-low cases are unreachable
    through the splits (the four [rem_lb_ge_*] lemmas), so they are excluded
    here. *)
Lemma rem_bwd_leaf_itv_dvd_is_alpha (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                    (l1 : Z) (h1 : WithTop.with_top Z)
                                    (l0 : Z) (h0 : WithTop.with_top Z)
                                    (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  IsAlpha (A:=itv_canon_ad) (fst (rem_bwd_leaf_itv fuel
     (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1) (WithTop.NotTop l0, h0)))
    {[ c | c ∈ γ[itv] (WithTop.NotTop l2, h2) /\ exists c1, c1 ∈ γ[itv] (WithTop.NotTop l1, h1) /\
             Z.rem c c1 ∈ γ[itv] (WithTop.NotTop l0, h0) ]}.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol.
  rewrite rem_bwd_leaf_itv_leaf.
  apply: (is_alpha_set_equiv (A:=itv_canon_ad)
            (fst (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0))
            (rem_leaf_dvd_set l2 h2 l1 h1 l0 h0)
            {[ c | c ∈ γ[itv] (WithTop.NotTop l2, h2) /\ exists c1, c1 ∈ γ[itv] (WithTop.NotTop l1, h1) /\
                     Z.rem c c1 ∈ γ[itv] (WithTop.NotTop l0, h0) ]}).
  - apply/propset_equiv_iff. move=> c. rewrite /rem_leaf_dvd_set /rem_leaf_sol /propset; simpl.
    split.
    + move=> Hc. move: Hc => [c1' [Hc2 [Hc1 Hr]]]. split; [exact Hc2 | exists c1'; split; [exact Hc1 | exact Hr]].
    + move=> Hc. move: Hc => [Hc2 [c1' [Hc1 Hr]]]. exists c1'; split; [exact Hc2 | split; [exact Hc1 | exact Hr]].
  - exact: (rem_bwd_leaf_dvd_is_alpha fuel l2 h2 l1 h1 l0 h0 c2 c1
              Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol).
Qed.

(** The leaf, on the finite-low operands — divisor projection.  Twin of
    [rem_bwd_leaf_itv_dvd_is_alpha]. *)
Lemma rem_bwd_leaf_itv_div_is_alpha (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                    (l1 : Z) (h1 : WithTop.with_top Z)
                                    (l0 : Z) (h0 : WithTop.with_top Z)
                                    (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  IsAlpha (A:=itv_canon_ad) (snd (rem_bwd_leaf_itv fuel
     (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1) (WithTop.NotTop l0, h0)))
    {[ c | c ∈ γ[itv] (WithTop.NotTop l1, h1) /\ exists c2, c2 ∈ γ[itv] (WithTop.NotTop l2, h2) /\
             Z.rem c2 c ∈ γ[itv] (WithTop.NotTop l0, h0) ]}.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol.
  rewrite rem_bwd_leaf_itv_leaf.
  apply: (is_alpha_set_equiv (A:=itv_canon_ad)
            (snd (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0))
            (rem_leaf_div_set l2 h2 l1 h1 l0 h0)
            {[ c | c ∈ γ[itv] (WithTop.NotTop l1, h1) /\ exists c2, c2 ∈ γ[itv] (WithTop.NotTop l2, h2) /\
                     Z.rem c2 c ∈ γ[itv] (WithTop.NotTop l0, h0) ]}).
  - apply/propset_equiv_iff. move=> c. rewrite /rem_leaf_div_set /rem_leaf_sol /propset; simpl.
    split.
    + move=> Hc. move: Hc => [c2' [Hc2' [Hc1 Hr]]]. split; [exact Hc1 | exists c2'; split; [exact Hc2' | exact Hr]].
    + move=> Hc. move: Hc => [Hc1 [c2' [Hc2' Hr]]]. exists c2'; split; [exact Hc2' | split; [exact Hc1 | exact Hr]].
  - exact: (rem_bwd_leaf_div_is_alpha fuel l2 h2 l1 h1 l0 h0 c2 c1
               Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol).
Qed.

(** ** The dividend cut, best.

    Each sign half of [rem_bwd_dividend_split] is [rem_bwd_leaf_itv] on the
    sign-clamped operands.  The non-negative half's operands are the
    non-negative parts of [i2] and [i0]; the negative half's are their
    negations.  Both reduce to finite-low operands, so the leaf bestness
    lemmas ([rem_bwd_leaf_itv_dvd_is_alpha] /
    [rem_bwd_leaf_itv_div_is_alpha]) apply, and the dividend solve set is the
    union of the two sign halves. *)

(** A non-negative low makes the [itv_positive_or_zero_part] clamp a no-op. *)
Lemma itv_positive_or_zero_part_of_nonneg_low (l : Z) (h : WithTop.with_top Z) :
  0 <= l -> ZInterval.itv_positive_or_zero_part (WithTop.NotTop l, h) = (WithTop.NotTop l, h).
Proof.
  move=> Hl. rewrite /ZInterval.itv_positive_or_zero_part /clamp_lower_bound. by rewrite Z.max_l.
Qed.

(** The non-negative dividend half, best.  The leaf runs on the non-negative
    parts of the dividend and result, which by [0 <= l2], [0 <= l0] are the
    operands themselves, so this is [rem_bwd_leaf_itv_dvd_is_alpha] on the raw
    operands. *)
Lemma rem_dvd_split_pos_dvd_is_alpha (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                                     (l1 : Z) (h1 : WithTop.with_top Z)
                                     (l0 : Z) (h0 : WithTop.with_top Z)
                                     (c2 c1 : Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 ->
  IsAlpha (A:=itv_canon_ad) (fst (rem_bwd_leaf_itv fuel
     (ZInterval.itv_positive_or_zero_part (WithTop.NotTop l2, h2)) (WithTop.NotTop l1, h1)
     (ZInterval.itv_positive_or_zero_part (WithTop.NotTop l0, h0))))
    {[ c | c ∈ γ[itv] (ZInterval.itv_positive_or_zero_part (WithTop.NotTop l2, h2)) /\
            exists c1, c1 ∈ γ[itv] (WithTop.NotTop l1, h1) /\
            Z.rem c c1 ∈ γ[itv] (ZInterval.itv_positive_or_zero_part (WithTop.NotTop l0, h0)) ]}.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol.
  have Hleaf := rem_bwd_leaf_itv_dvd_is_alpha fuel l2 h2 l1 h1 l0 h0 c2 c1
                  Hl2 Hl1 Hl0 H2ne H0ne Hfuel Hsol.
  rewrite !itv_positive_or_zero_part_of_nonneg_low.
  by [].
  by [].
  exact: Hleaf.
Qed.

(** ** ⊥-detection at the leaf

    Bestness through the sign splits needs the *converse* of soundness at each
    half: a half whose solve set is empty has to answer γ-empty, or the join
    would widen past it.  The splits' guards do not give that -- [i2 = [2,3]],
    [i1 = [3,3]], [i0 = [1,1]] passes both of them and has no solution -- so it
    is proved here, out of the scans' completeness.

    All the content is on the divisor.  A non-bottom divisor answer *exhibits*
    a feasible divisor inside the divisor range, and [rem_leaf_sol_of_meetsb]
    turns that into a solution.  Which divisor it exhibits depends on the
    branch -- the band low bound, [H2 + 1] where the two ranges meet, or the
    downward scan's result -- but in every branch one of the three is. *)
Lemma rem_bwd_div_nonbottom_feasible
      (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
      (l1 : Z) (h1 : WithTop.with_top Z)
      (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 -> rem_ne l2 h2 -> rem_ne l0 h0 ->
  rem_bwd_hi_ltb h2 l0 = false -> rem_bwd_hi_ltb h2 l1 = false ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  ZInterval.non_bottomb (rem_bwd_div fuel l2 h2 l1 h1 l0 h0) = true ->
  exists w (Hw : 0 < w),
    l1 <= w /\ rem_ne w h1 /\ rem_img_meetsb l2 h2 w l0 h0 Hw.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H0ne E2 E3 Hfuel.
  have Hl0h2 : rem_ne l0 h2 := rem_bwd_hi_ltb_false h2 l0 E2.
  have Hl1h2 : rem_ne l1 h2 := rem_bwd_hi_ltb_false h2 l1 E3.
  have Hbl0 : l0 + 1 <= Z.max 1 (Z.max l1 (l0 + 1)) by lia.
  have Hbl1 : l1 <= Z.max 1 (Z.max l1 (l0 + 1)) by lia.
  have Hdlb := rem_bwd_d1lo_lb fuel l2 h2 l1 h1 l0 h0.
  (* [E2] / [E3] mention [h2]; clear them before the case split. *)
  clear E2 E3.
  rewrite /rem_bwd_div /rem_bwd_div_at /ZInterval.non_bottomb
          /rem_bwd_d1hi /rem_bwd_d1hi_at; cbv zeta.
  (* The divisor's low bound is sealed *together with* the positivity proof
     the high bound's scan takes: unfolding the value while that proof sits in
     the term leaves it ill-typed, since the proof's type names the definition
     and not the branch.  [Ed] keeps the definition for the case analysis, and
     it is unfolded there instead. *)
  set d1lo := rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0.
  set Pd := rem_bwd_d1lo_pos fuel l2 h2 l1 h1 l0 h0.
  have Ed : d1lo = rem_bwd_d1lo fuel l2 h2 l1 h1 l0 h0 by [].
  have Hdlb' : Z.max 1 (Z.max l1 (l0 + 1)) <= d1lo := Hdlb.
  clear Hdlb.
  change (0 < d1lo) in (type of Pd).
  clearbody Pd. clearbody d1lo.
  move: H2ne Hl0h2 Hl1h2 Hfuel Ed.
  case: h2 => [|H2] H2ne Hl0h2 Hl1h2 Hfuel Ed.
  - (* An unbounded dividend spans every residue system, so the band low
       bound is feasible, and both sides of [rem_bwd_d1lo]'s test return it. *)
    have Ed' : d1lo = Z.max 1 (Z.max l1 (l0 + 1)).
    { rewrite Ed /rem_bwd_d1lo; cbv zeta.
      by case: (match h1 with
                | WithTop.Top => true
                | WithTop.NotTop v => Z.max 1 (Z.max l1 (l0 + 1)) <=? v
                end). }
    clear Ed.
    move=> Hnb.
    exists d1lo, Pd. split; first lia. split.
    + move: Hnb. case: h1 => [|H1] //=. by rewrite /rem_ne => /Z.leb_le.
    + exact: (rem_img_meetsb_band l2 WithTop.Top d1lo l0 h0
                Hl2 Hl0 ltac:(lia) H2ne H0ne I).
  - have HH2 : l2 <= H2 := H2ne.
    have Hl0H2 : l0 <= H2 := Hl0h2.
    have Hl1H2 : l1 <= H2 := Hl1h2.
    (* Every scan below runs inside [[l0 + 1, H2]], which is what the fuel
       covers. *)
    have Hfl : forall a b : Z, l0 + 1 <= b -> a <= H2 ->
                               (Z.to_nat (a - b + 1) <= fuel)%nat.
    { move=> a b Hb Ha. move: Hfuel. rewrite /rem_bwd_fuel_ok. lia. }
    move: Ed. rewrite /rem_bwd_d1lo /ZInterval.meet_ub; cbv zeta.
    case: h1 => [|H1]; cbv beta iota.
    + (* Unbounded divisor range. *)
      case Eb : (Z.max 1 (Z.max l1 (l0 + 1)) <=? H2 - l2 + 1);
        cbv beta iota => Ed.
      * (* the band answers: the low bound spans a full residue system *)
        move=> _.
        exists d1lo, Pd. split; first lia. split; first by [].
        apply: (rem_img_meetsb_band l2 (WithTop.NotTop H2) d1lo l0 h0
                  Hl2 Hl0 ltac:(lia) H2ne H0ne).
        move: Eb => /Z.leb_le. lia.
      * case Em : (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0); cbv beta iota.
        -- (* the two ranges meet: every divisor above the dividend is
              feasible, and [H2 + 1] is one of them *)
           move=> _.
           have Hpos : 0 < H2 + 1 by lia.
           exists (H2 + 1), Hpos. split; first lia. split; first by [].
           exact: (rem_img_meetsb_above l2 H2 (H2 + 1) l0 h0 Hl2 HH2
                     ltac:(lia) Hl0 Em).
        -- (* the downward scan: reaching its answer at all makes it
              feasible *)
           move=> /Z.leb_le Hnb.
           have Hub := rem_div_scan_hi_ub fuel l2 (WithTop.NotTop H2) l0 h0
                         H2 d1lo Pd.
           have [_ Hfe] := rem_div_scan_hi_complete fuel l2 (WithTop.NotTop H2)
                             l0 h0 H2 d1lo Pd ltac:(lia)
                             (Hfl H2 d1lo ltac:(lia) ltac:(lia)).
           have Hpos : 0 < rem_div_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0
                             H2 d1lo Pd by lia.
           exists (rem_div_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0 H2 d1lo Pd),
                  Hpos.
           split; first lia. split; first by []. exact: Hfe.
    + (* Bounded divisor range. *)
      case Eb : (Z.max 1 (Z.max l1 (l0 + 1)) <=? Z.min H1 (H2 - l2 + 1));
        cbv beta iota => Ed.
      * (* the band answers, and it is inside the divisor range *)
        move: Eb => /Z.leb_le Eb. move=> _.
        exists d1lo, Pd. split; first lia. split; first by rewrite /rem_ne; lia.
        apply: (rem_img_meetsb_band l2 (WithTop.NotTop H2) d1lo l0 h0
                  Hl2 Hl0 ltac:(lia) H2ne H0ne). lia.
      * move: Eb => /Z.leb_gt Eb.
        case Ew : (H1 <=? H2 - l2 + 1); cbv beta iota.
        -- (* the band was capped by [H1] itself, so the low bound is already
              past the divisor range: the answer is γ-empty and this case is
              vacuous *)
           move: Ew => /Z.leb_le Ew.
           move=> /Z.leb_le Hnb. exfalso.
           have := rem_div_scan_lo_lb fuel l2 (WithTop.NotTop H2) l0 h0
                     (Z.max 1 (Z.max l1 (l0 + 1))) (Z.min H1 (H2 + 1))
                     (BackwardRemOps.Private.rem_bwd_d1lo_obligation_1 l1 l0).
           rewrite -Ed. lia.
        -- move: Ew => /Z.leb_gt Ew.
           case Em2 : (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0 && (H2 <? H1));
             cbv beta iota.
           ++ (* the ranges meet and the divisor range reaches above the
                 dividend: [H2 + 1] is feasible and in range *)
              move: Em2 => /andP [Em /Z.ltb_lt Hlt]. move=> _.
              have Hpos : 0 < H2 + 1 by lia.
              exists (H2 + 1), Hpos. split; first lia.
              split; first by rewrite /rem_ne; lia.
              exact: (rem_img_meetsb_above l2 H2 (H2 + 1) l0 h0 Hl2 HH2
                        ltac:(lia) Hl0 Em).
           ++ (* the downward scan again; its start is at or below [H2] *)
              have Hst : (if rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0
                          then H1 else Z.min H1 H2) <= H2
                         /\ (if rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0
                             then H1 else Z.min H1 H2) <= H1.
              { move: Em2. case: (rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0);
                  last by move=> _; split; lia.
                rewrite /= => /Z.ltb_ge Hge. split; lia. }
              move: Hst => [Hst1 Hst2].
              set st := (if rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0
                         then H1 else Z.min H1 H2).
              move=> /Z.leb_le Hnb.
              have Hub := rem_div_scan_hi_ub fuel l2 (WithTop.NotTop H2) l0 h0
                            st d1lo Pd.
              have [_ Hfe] := rem_div_scan_hi_complete fuel l2 (WithTop.NotTop H2)
                                l0 h0 st d1lo Pd ltac:(lia)
                                (Hfl st d1lo ltac:(lia) ltac:(lia)).
              have Hpos : 0 < rem_div_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0
                                st d1lo Pd by lia.
              exists (rem_div_scan_hi fuel l2 (WithTop.NotTop H2) l0 h0
                        st d1lo Pd), Hpos.
              split; first lia. split; first by rewrite /rem_ne; lia.
              exact: Hfe.
Qed.

(** The leaf detects unsatisfiability *exactly*: a non-bottom answer, on
    either projection, *exhibits* a solution.  The two O(1) contradictions and
    the empty-meet branch report [bottom] outright, so a non-bottom answer can
    only come from the divisor-above-dividend rule -- where [l1], which its
    own range admits, is a solution's divisor -- or from the general branch,
    where it is [rem_bwd_div_nonbottom_feasible].

    Stated with the witness on the right, not as "no solution gives bottom":
    the two are contrapositives, but only this direction is constructive, and
    the sign-split lifts need the witness.

    [rem_ne l1 h1] is what the divisor cut's guard supplies -- a leaf is only
    ever reached on a non-empty divisor half. *)
Lemma rem_bwd_leaf_nonbottom_sol
      (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
      (l1 : Z) (h1 : WithTop.with_top Z)
      (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 ->
  rem_ne l2 h2 -> rem_ne l1 h1 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  ZInterval.non_bottomb (fst (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0)) = true
  \/ ZInterval.non_bottomb (snd (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0)) = true ->
  exists c2 c1, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H1ne H0ne Hfuel.
  rewrite /rem_bwd_leaf; cbv zeta.
  case E1 : (rem_bwd_hi_ltb h1 (l0 + 1)); first by move=> [H|H]; discriminate.
  case E2 : (rem_bwd_hi_ltb h2 l0); first by move=> [H|H]; discriminate.
  case E3 : (rem_bwd_hi_ltb h2 l1).
  { case Em : (rem_bwd_meets l2 h2 l0 h0); last by move=> [H|H]; discriminate.
    move=> _.
    have [H2 [Hh2 Hlt]] := rem_bwd_hi_ltb_finite h2 l1 E3.
    have H2ne' : rem_ne l2 (WithTop.NotTop H2) by rewrite -Hh2.
    have H2le : l2 <= H2 := H2ne'.
    have Em' : rem_bwd_meets l2 (WithTop.NotTop H2) l0 h0.
    { rewrite -Hh2. by rewrite Em. }
    have Hl1w : 0 < l1 by lia.
    have Hmb : rem_img_meetsb l2 h2 l1 l0 h0 Hl1w.
    { rewrite Hh2.
      exact: (rem_img_meetsb_above l2 H2 l1 l0 h0 Hl2 H2le Hlt Hl0 Em' Hl1w). }
    have [c2 Hsol] := rem_leaf_sol_of_meetsb l2 h2 l1 h1 l0 h0 l1 Hl1w
                        Hl2 H2ne H0ne (ltac:(lia)) H1ne Hmb.
    by exists c2, l1. }
  case Ediv : (ZInterval.non_bottomb (rem_bwd_div fuel l2 h2 l1 h1 l0 h0));
    last by move=> [H|H]; discriminate.
  move=> _.
  have [w [Hw [Hw1 [Hwh1 Hwmb]]]] :=
    rem_bwd_div_nonbottom_feasible fuel l2 h2 l1 h1 l0 h0
      Hl2 Hl1 Hl0 H2ne H0ne E2 E3 Hfuel Ediv.
  have [c2 Hsol] := rem_leaf_sol_of_meetsb l2 h2 l1 h1 l0 h0 w Hw
                      Hl2 H2ne H0ne Hw1 Hwh1 Hwmb.
  by exists c2, w.
Qed.

(** The contrapositive, in the shape [is_alpha_canon_of_bottom] consumes. *)
Lemma rem_bwd_leaf_bottom_of_no_sol
      (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
      (l1 : Z) (h1 : WithTop.with_top Z)
      (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 ->
  rem_ne l2 h2 -> rem_ne l1 h1 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  (forall c2 c1, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 -> False) ->
  ZInterval.non_bottomb (fst (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0)) = false
  /\ ZInterval.non_bottomb (snd (rem_bwd_leaf fuel l2 h2 l1 h1 l0 h0)) = false.
Proof.
  move=> Hl2 Hl1 Hl0 H2ne H1ne H0ne Hfuel Hno.
  have Hkey : forall b : bool, (b = true -> exists c2 c1, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1) ->
                               b = false.
  { move=> [|] // Hb. by have [c2 [c1 Hsol]] := Hb erefl; exfalso; exact: (Hno c2 c1 Hsol). }
  split; apply: Hkey => Hb;
    apply: (rem_bwd_leaf_nonbottom_sol fuel l2 h2 l1 h1 l0 h0
              Hl2 Hl1 Hl0 H2ne H1ne H0ne Hfuel); by [left|right].
Qed.

Lemma rem_bwd_leaf_itv_bottom_of_no_sol
      (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
      (l1 : Z) (h1 : WithTop.with_top Z)
      (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 ->
  rem_ne l2 h2 -> rem_ne l1 h1 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  (forall c2 c1, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1 -> False) ->
  ZInterval.non_bottomb (fst (rem_bwd_leaf_itv fuel
     (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1) (WithTop.NotTop l0, h0))) = false
  /\ ZInterval.non_bottomb (snd (rem_bwd_leaf_itv fuel
     (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1) (WithTop.NotTop l0, h0))) = false.
Proof.
  rewrite rem_bwd_leaf_itv_leaf. exact: rem_bwd_leaf_bottom_of_no_sol.
Qed.

(** ** Lifting the leaf through the dividend cut

    Each half's operands are finite-low by construction --
    [clamp_lower_bound] and [clamp_upper_bound] never yield [Top] -- so the
    leaf's bestness lemmas apply verbatim once that low bound is named as the
    integer it is. *)
Definition rem_nn_lb (b : WithTop.with_top Z) : Z :=
  match b with WithTop.Top => 0 | WithTop.NotTop z => Z.max z 0 end.

Definition rem_np_lb (b : WithTop.with_top Z) : Z :=
  match b with WithTop.Top => 0 | WithTop.NotTop z => - Z.min z 0 end.

Lemma rem_nn_lb_nonneg (b : WithTop.with_top Z) : 0 <= rem_nn_lb b.
Proof. by case: b => [|z] /=; lia. Qed.

Lemma rem_np_lb_nonneg (b : WithTop.with_top Z) : 0 <= rem_np_lb b.
Proof. by case: b => [|z] /=; lia. Qed.

Lemma itv_positive_or_zero_part_pair (i : interval) :
  ZInterval.itv_positive_or_zero_part i = (WithTop.NotTop (rem_nn_lb (fst i)), snd i).
Proof. by move: i => [[|l] h]. Qed.

Lemma itv_opp_negative_or_zero_part_pair (i : interval) :
  ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i)
  = (WithTop.NotTop (rem_np_lb (snd i)), ZIntervalOps.bound_opp (fst i)).
Proof. by move: i => [l [|h]]. Qed.

Lemma itv_opp_non_bottomb (i : interval) :
  ZInterval.non_bottomb (ZIntervalOps.interval_opp i) = ZInterval.non_bottomb i.
Proof.
  move: i => [[|l] [|h]] //=.
  apply/Bool.eq_true_iff_eq; split=> /Z.leb_le H; apply/Z.leb_le; lia.
Qed.

(** Membership through the negation, in the shape the transports consume. *)
Lemma rem_gamma_opp (i : interval) (z : Z) :
  (- z) ∈ γ[itv] (ZIntervalOps.interval_opp i) <-> z ∈ γ[itv] i.
Proof.
  rewrite -gamma_interval_opp.
  rewrite interval_opp_involutive.
  reflexivity.
Qed.

(** The fuel a whole dividend cut needs: what each of its two halves needs.
    The divisor does not enter [rem_bwd_fuel_ok], so these two cover all four
    leaves the two cuts together reach. *)
Definition rem_bwd_fuel_ok_itv (fuel : Fuel.t) (i2 i0 : interval) : Prop :=
  rem_bwd_fuel_ok fuel (rem_nn_lb (fst i2)) (snd i2) (rem_nn_lb (fst i0)) (snd i0)
  /\ rem_bwd_fuel_ok fuel (rem_np_lb (snd i2)) (ZIntervalOps.bound_opp (fst i2))
                          (rem_np_lb (snd i0)) (ZIntervalOps.bound_opp (fst i0)).

(** [non_bottomb] on a finite-low interval is exactly [rem_ne]. *)
Lemma rem_ne_non_bottombE (l : Z) (h : WithTop.with_top Z) :
  ZInterval.non_bottomb (WithTop.NotTop l, h) = true <-> rem_ne l h.
Proof.
  case: h => [|H] /=; first by split.
  by split; [move/Z.leb_le | move=> H'; apply/Z.leb_le].
Qed.

(** A γ-empty interval has no members. *)
Lemma rem_non_bottomb_false_empty (i : interval) (c : Z) :
  ZInterval.non_bottomb i = false -> c ∈ γ[itv] i -> False.
Proof.
  move=> Hi Hc.
  have : ZInterval.non_bottomb i by apply/non_bottombP; apply/non_bottom_non_empty; exists c.
  by rewrite Hi.
Qed.

(** The interval-level leaf, in the two shapes the halves use. *)
Lemma rem_bwd_leaf_itv_nonbottom_sol
      (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
      (l1 : Z) (h1 : WithTop.with_top Z)
      (l0 : Z) (h0 : WithTop.with_top Z) :
  0 <= l2 -> 0 < l1 -> 0 <= l0 ->
  rem_ne l2 h2 -> rem_ne l1 h1 -> rem_ne l0 h0 ->
  rem_bwd_fuel_ok fuel l2 h2 l0 h0 ->
  ZInterval.non_bottomb (fst (rem_bwd_leaf_itv fuel
     (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1) (WithTop.NotTop l0, h0))) = true
  \/ ZInterval.non_bottomb (snd (rem_bwd_leaf_itv fuel
     (WithTop.NotTop l2, h2) (WithTop.NotTop l1, h1) (WithTop.NotTop l0, h0))) = true ->
  exists c2 c1, rem_leaf_sol l2 h2 l1 h1 l0 h0 c2 c1.
Proof.
  rewrite rem_bwd_leaf_itv_leaf. exact: rem_bwd_leaf_nonbottom_sol.
Qed.

(** *** The non-negative dividend half, both projections.

    The leaf runs on [itv_positive_or_zero_part i2] and [itv_positive_or_zero_part i0], whose low
    bounds are the non-negative integers [rem_nn_lb] names, so the leaf's
    bestness lemmas apply on the nose.  The three cases are the guard, a
    non-bottom answer (which exhibits the witness those lemmas want), and a
    bottom answer (which is α of the empty set on the canonical domain). *)
Lemma rem_dvd_half_pos_is_alpha (fuel : Fuel.t) (i2 i0 : interval)
                                (m1 : Z) (mh : WithTop.with_top Z) :
  0 < m1 -> rem_ne m1 mh -> rem_bwd_fuel_ok_itv fuel i2 i0 ->
  IsAlpha (A:=itv_canon_ad)
    (fst (if andb (ZInterval.non_bottomb (ZInterval.itv_positive_or_zero_part i2))
                  (ZInterval.non_bottomb (ZInterval.itv_positive_or_zero_part i0))
          then rem_bwd_leaf_itv fuel (ZInterval.itv_positive_or_zero_part i2)
                 (WithTop.NotTop m1, mh) (ZInterval.itv_positive_or_zero_part i0)
          else rem_bwd_bot))
    {[ c | c ∈ γ[itv] (ZInterval.itv_positive_or_zero_part i2) /\
           exists c1, c1 ∈ γ[itv] (WithTop.NotTop m1, mh) /\
                      Z.rem c c1 ∈ γ[itv] (ZInterval.itv_positive_or_zero_part i0) ]}
  /\ IsAlpha (A:=itv_canon_ad)
    (snd (if andb (ZInterval.non_bottomb (ZInterval.itv_positive_or_zero_part i2))
                  (ZInterval.non_bottomb (ZInterval.itv_positive_or_zero_part i0))
          then rem_bwd_leaf_itv fuel (ZInterval.itv_positive_or_zero_part i2)
                 (WithTop.NotTop m1, mh) (ZInterval.itv_positive_or_zero_part i0)
          else rem_bwd_bot))
    {[ c | c ∈ γ[itv] (WithTop.NotTop m1, mh) /\
           exists c2, c2 ∈ γ[itv] (ZInterval.itv_positive_or_zero_part i2) /\
                      Z.rem c2 c ∈ γ[itv] (ZInterval.itv_positive_or_zero_part i0) ]}.
Proof.
  move=> Hm1 Hmne [Hfp _].
  rewrite (itv_positive_or_zero_part_pair i2) (itv_positive_or_zero_part_pair i0).
  set L2 := rem_nn_lb (fst i2). set b2 := snd i2.
  set L0 := rem_nn_lb (fst i0). set b0 := snd i0.
  have HL2 : 0 <= L2 := rem_nn_lb_nonneg _.
  have HL0 : 0 <= L0 := rem_nn_lb_nonneg _.
  case Eg : (andb (ZInterval.non_bottomb (WithTop.NotTop L2, b2))
                  (ZInterval.non_bottomb (WithTop.NotTop L0, b0))).
  - move: Eg => /andP [Eg2 Eg0].
    have H2ne : rem_ne L2 b2 by apply/rem_ne_non_bottombE.
    have H0ne : rem_ne L0 b0 by apply/rem_ne_non_bottombE.
    case Enb : (orb (ZInterval.non_bottomb (fst (rem_bwd_leaf_itv fuel
                       (WithTop.NotTop L2, b2) (WithTop.NotTop m1, mh)
                       (WithTop.NotTop L0, b0))))
                    (ZInterval.non_bottomb (snd (rem_bwd_leaf_itv fuel
                       (WithTop.NotTop L2, b2) (WithTop.NotTop m1, mh)
                       (WithTop.NotTop L0, b0))))).
    + (* a non-bottom answer exhibits the solution the leaf lemmas want *)
      have [c2 [c1 Hsol]] := rem_bwd_leaf_itv_nonbottom_sol fuel L2 b2 m1 mh L0 b0
        HL2 Hm1 HL0 H2ne Hmne H0ne Hfp (proj1 (Bool.orb_true_iff _ _) Enb).
      split.
      * exact: (rem_bwd_leaf_itv_dvd_is_alpha fuel L2 b2 m1 mh L0 b0 c2 c1
                  HL2 Hm1 HL0 H2ne H0ne Hfp Hsol).
      * exact: (rem_bwd_leaf_itv_div_is_alpha fuel L2 b2 m1 mh L0 b0 c2 c1
                  HL2 Hm1 HL0 H2ne H0ne Hfp Hsol).
    + (* both components γ-empty, and then so is the solve set *)
      move: Enb => /Bool.orb_false_iff [Enf Ens].
      have Hno : forall c2 c1, rem_leaf_sol L2 b2 m1 mh L0 b0 c2 c1 -> False.
      { move=> c2 c1 Hsol.
        have [Hg2 [Hg1 Hg0]] := Hsol.
        have [Hf _] := rem_bwd_leaf_itv_sound fuel (WithTop.NotTop L2, b2)
                         (WithTop.NotTop m1, mh) (WithTop.NotTop L0, b0) c2 c1
                         HL2 ltac:(rewrite /rem_lb_ge /=; lia) HL0 Hg2 Hg1 Hg0.
        exact: (rem_non_bottomb_false_empty _ c2 Enf Hf). }
      split; apply: is_alpha_canon_of_bottom => // c [Hc1 [c' [Hc2 Hr]]].
      * exact: (Hno c c' (conj Hc1 (conj Hc2 Hr))).
      * exact: (Hno c' c (conj Hc2 (conj Hc1 Hr))).
  - (* the guard: one of the two clamps is γ-empty, and so is the solve set *)
    split; apply: is_alpha_canon_of_bottom => // c [Hc1 [c' [Hc2 Hr]]].
    + move: Eg => /Bool.andb_false_iff [Eg|Eg];
        [exact: (rem_non_bottomb_false_empty _ c Eg Hc1)
        |exact: (rem_non_bottomb_false_empty _ _ Eg Hr)].
    + move: Eg => /Bool.andb_false_iff [Eg|Eg];
        [exact: (rem_non_bottomb_false_empty _ _ Eg Hc2)
        |exact: (rem_non_bottomb_false_empty _ _ Eg Hr)].
Qed.

(** *** The non-positive dividend half, both projections.

    [Z.rem (-c) d = -(Z.rem c d)], so this half is the leaf on the *negated*
    dividend and result, with the dividend refinement negated back out.  The
    transport is [is_alpha_itv_canon_opp_iff] ([OppTheory.v]), which was
    written for exactly this; the divisor refinement is not negated, the
    divisor being untouched by the dividend's sign. *)
Lemma rem_dvd_half_neg_is_alpha (fuel : Fuel.t) (i2 i0 : interval)
                                (m1 : Z) (mh : WithTop.with_top Z) :
  0 < m1 -> rem_ne m1 mh -> rem_bwd_fuel_ok_itv fuel i2 i0 ->
  IsAlpha (A:=itv_canon_ad)
    (fst (if andb (ZInterval.non_bottomb (ZInterval.itv_negative_or_zero_part i2))
                  (ZInterval.non_bottomb
                     (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i0)))
          then (let r := rem_bwd_leaf_itv fuel
                           (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i2))
                           (WithTop.NotTop m1, mh)
                           (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i0)) in
                (ZIntervalOps.interval_opp (fst r), snd r))
          else rem_bwd_bot))
    {[ c | c ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i2) /\
           exists c1, c1 ∈ γ[itv] (WithTop.NotTop m1, mh) /\
                      Z.rem c c1 ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i0) ]}
  /\ IsAlpha (A:=itv_canon_ad)
    (snd (if andb (ZInterval.non_bottomb (ZInterval.itv_negative_or_zero_part i2))
                  (ZInterval.non_bottomb
                     (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i0)))
          then (let r := rem_bwd_leaf_itv fuel
                           (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i2))
                           (WithTop.NotTop m1, mh)
                           (ZIntervalOps.interval_opp (ZInterval.itv_negative_or_zero_part i0)) in
                (ZIntervalOps.interval_opp (fst r), snd r))
          else rem_bwd_bot))
    {[ c | c ∈ γ[itv] (WithTop.NotTop m1, mh) /\
           exists c2, c2 ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i2) /\
                      Z.rem c2 c ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i0) ]}.
Proof.
  move=> Hm1 Hmne [_ Hfn].
  (* membership on the negated operands, both ways *)
  have Hbr2 : forall z,
      (- z) ∈ γ[itv] (WithTop.NotTop (rem_np_lb (snd i2)), ZIntervalOps.bound_opp (fst i2))
      <-> z ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i2).
  { move=> z. rewrite -(itv_opp_negative_or_zero_part_pair i2). exact: rem_gamma_opp. }
  have Hbr0 : forall z,
      (- z) ∈ γ[itv] (WithTop.NotTop (rem_np_lb (snd i0)), ZIntervalOps.bound_opp (fst i0))
      <-> z ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i0).
  { move=> z. rewrite -(itv_opp_negative_or_zero_part_pair i0). exact: rem_gamma_opp. }
  (* a divisor from [M] is positive, which is what [Z.rem_opp_l] needs *)
  have Hpos : forall c, c ∈ γ[itv] (WithTop.NotTop m1, mh) -> 0 < c.
  { move=> c Hc. have := gamma_itv_low m1 mh c Hc. lia. }
  rewrite -(itv_opp_non_bottomb (ZInterval.itv_negative_or_zero_part i2)).
  rewrite (itv_opp_negative_or_zero_part_pair i2) (itv_opp_negative_or_zero_part_pair i0).
  have HN2 : 0 <= rem_np_lb (snd i2) := rem_np_lb_nonneg _.
  have HN0 : 0 <= rem_np_lb (snd i0) := rem_np_lb_nonneg _.
  move: Hfn. rewrite /rem_bwd_fuel_ok_itv => Hfn.
  case Eg : (andb (ZInterval.non_bottomb
                     (WithTop.NotTop (rem_np_lb (snd i2)), ZIntervalOps.bound_opp (fst i2)))
                  (ZInterval.non_bottomb
                     (WithTop.NotTop (rem_np_lb (snd i0)), ZIntervalOps.bound_opp (fst i0)))).
  - move: Eg => /andP [Eg2 Eg0].
    have H2ne : rem_ne (rem_np_lb (snd i2)) (ZIntervalOps.bound_opp (fst i2))
      by apply/rem_ne_non_bottombE.
    have H0ne : rem_ne (rem_np_lb (snd i0)) (ZIntervalOps.bound_opp (fst i0))
      by apply/rem_ne_non_bottombE.
    (* expose [interval_opp (fst leaf)] for the transport below *)
    cbv beta iota zeta.
    (* the two set bridges, in the ⊆⊇ shape [is_alpha_set_equiv] wants *)
    have Hdvd : {[ z | (- z) ∈ {[ x | x ∈ γ[itv] (WithTop.NotTop (rem_np_lb (snd i2)),
                                                  ZIntervalOps.bound_opp (fst i2)) /\
                          exists c1, c1 ∈ γ[itv] (WithTop.NotTop m1, mh) /\
                            Z.rem x c1 ∈ γ[itv] (WithTop.NotTop (rem_np_lb (snd i0)),
                                                 ZIntervalOps.bound_opp (fst i0)) ]} ]}
              ⊆⊇ {[ c | c ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i2) /\
                     exists c1, c1 ∈ γ[itv] (WithTop.NotTop m1, mh) /\
                       Z.rem c c1 ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i0) ]}.
    { apply/propset_equiv_iff => z. rewrite /propset /=. split.
      - move=> [Hz [c1 [Hc1 Hr]]]. split; first by apply/Hbr2.
        exists c1; split=> //. apply/Hbr0.
        by rewrite -(Z.rem_opp_l z c1 ltac:(have := Hpos c1 Hc1; lia)).
      - move=> [Hz [c1 [Hc1 Hr]]]. split; first by apply/Hbr2.
        exists c1; split=> //.
        rewrite (Z.rem_opp_l z c1 ltac:(have := Hpos c1 Hc1; lia)).
        by apply/Hbr0. }
    have Hdiv : {[ c | c ∈ γ[itv] (WithTop.NotTop m1, mh) /\
                    exists c2, c2 ∈ γ[itv] (WithTop.NotTop (rem_np_lb (snd i2)),
                                            ZIntervalOps.bound_opp (fst i2)) /\
                      Z.rem c2 c ∈ γ[itv] (WithTop.NotTop (rem_np_lb (snd i0)),
                                           ZIntervalOps.bound_opp (fst i0)) ]}
              ⊆⊇ {[ c | c ∈ γ[itv] (WithTop.NotTop m1, mh) /\
                     exists c2, c2 ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i2) /\
                       Z.rem c2 c ∈ γ[itv] (ZInterval.itv_negative_or_zero_part i0) ]}.
    { apply/propset_equiv_iff => c. rewrite /propset /=. split.
      - move=> [Hc [x [Hx Hr]]]. split=> //. exists (- x); split.
        + by apply/Hbr2; rewrite Z.opp_involutive.
        + apply/Hbr0.
          rewrite (Z.rem_opp_l x c ltac:(have := Hpos c Hc; lia)) Z.opp_involutive.
          exact: Hr.
      - move=> [Hc [c2 [Hc2 Hr]]]. split=> //. exists (- c2); split.
        + by apply/Hbr2.
        + rewrite (Z.rem_opp_l c2 c ltac:(have := Hpos c Hc; lia)).
          by apply/Hbr0. }
    case Enb : (orb (ZInterval.non_bottomb (fst (rem_bwd_leaf_itv fuel
                       (WithTop.NotTop (rem_np_lb (snd i2)), ZIntervalOps.bound_opp (fst i2))
                       (WithTop.NotTop m1, mh)
                       (WithTop.NotTop (rem_np_lb (snd i0)), ZIntervalOps.bound_opp (fst i0)))))
                    (ZInterval.non_bottomb (snd (rem_bwd_leaf_itv fuel
                       (WithTop.NotTop (rem_np_lb (snd i2)), ZIntervalOps.bound_opp (fst i2))
                       (WithTop.NotTop m1, mh)
                       (WithTop.NotTop (rem_np_lb (snd i0)), ZIntervalOps.bound_opp (fst i0)))))).
    + have [c2 [c1 Hsol]] := rem_bwd_leaf_itv_nonbottom_sol fuel
        (rem_np_lb (snd i2)) (ZIntervalOps.bound_opp (fst i2)) m1 mh
        (rem_np_lb (snd i0)) (ZIntervalOps.bound_opp (fst i0))
        HN2 Hm1 HN0 H2ne Hmne H0ne Hfn (proj1 (Bool.orb_true_iff _ _) Enb).
      split.
      * (* [is_alpha_itv_canon_opp_iff] matches on either side, so the
           direction is pinned by hand *)
        have Hleaf := rem_bwd_leaf_itv_dvd_is_alpha fuel
          (rem_np_lb (snd i2)) (ZIntervalOps.bound_opp (fst i2)) m1 mh
          (rem_np_lb (snd i0)) (ZIntervalOps.bound_opp (fst i0)) c2 c1
          HN2 Hm1 HN0 H2ne H0ne Hfn Hsol.
        exact: (is_alpha_set_equiv (A:=itv_canon_ad) _ _ _ Hdvd
                  ((is_alpha_itv_canon_opp_iff _ _).1 Hleaf)).
      * have Hleaf := rem_bwd_leaf_itv_div_is_alpha fuel
          (rem_np_lb (snd i2)) (ZIntervalOps.bound_opp (fst i2)) m1 mh
          (rem_np_lb (snd i0)) (ZIntervalOps.bound_opp (fst i0)) c2 c1
          HN2 Hm1 HN0 H2ne H0ne Hfn Hsol.
        exact: (is_alpha_set_equiv (A:=itv_canon_ad) _ _ _ Hdiv Hleaf).
    + move: Enb => /Bool.orb_false_iff [Enf Ens].
      have Hno : forall c2 c1,
          rem_leaf_sol (rem_np_lb (snd i2)) (ZIntervalOps.bound_opp (fst i2)) m1 mh
                       (rem_np_lb (snd i0)) (ZIntervalOps.bound_opp (fst i0)) c2 c1 -> False.
      { move=> c2 c1 Hsol.
        have [Hg2 [Hg1 Hg0]] := Hsol.
        have [Hf _] := rem_bwd_leaf_itv_sound fuel
                         (WithTop.NotTop (rem_np_lb (snd i2)), ZIntervalOps.bound_opp (fst i2))
                         (WithTop.NotTop m1, mh)
                         (WithTop.NotTop (rem_np_lb (snd i0)), ZIntervalOps.bound_opp (fst i0))
                         c2 c1 HN2 ltac:(rewrite /rem_lb_ge /=; lia) HN0 Hg2 Hg1 Hg0.
        exact: (rem_non_bottomb_false_empty _ c2 Enf Hf). }
      split; apply: is_alpha_canon_of_bottom.
      * by rewrite /= itv_opp_non_bottomb Enf.
      * move=> c [Hc1 [c' [Hc2 Hr]]].
        apply: (Hno (- c) c'). split; first by apply/Hbr2.
        split=> //. rewrite (Z.rem_opp_l c c' ltac:(have := Hpos c' Hc2; lia)).
        by apply/Hbr0.
      * by rewrite /= Ens.
      * move=> c [Hc1 [c' [Hc2 Hr]]].
        apply: (Hno (- c') c). split; first by apply/Hbr2.
        split=> //. rewrite (Z.rem_opp_l c' c ltac:(have := Hpos c Hc1; lia)).
        by apply/Hbr0.
  - split; apply: is_alpha_canon_of_bottom => // c [Hc1 [c' [Hc2 Hr]]].
    + move: Eg => /Bool.andb_false_iff [Eg|Eg].
      * apply: (rem_non_bottomb_false_empty _ (- c) Eg). by apply/Hbr2.
      * apply: (rem_non_bottomb_false_empty _ (- (Z.rem c c')) Eg). by apply/Hbr0.
    + move: Eg => /Bool.andb_false_iff [Eg|Eg].
      * apply: (rem_non_bottomb_false_empty _ (- c') Eg). by apply/Hbr2.
      * apply: (rem_non_bottomb_false_empty _ (- (Z.rem c' c)) Eg). by apply/Hbr0.
Qed.

(** *** The dividend cut, best.

    The remainder carries the dividend's sign, so the two halves partition the
    solve set exactly -- which is the [S ⊆⊇ Sa ∪ Sb] side condition of
    [join_possibly_bottom_is_alpha_canon_gen]. *)
Lemma rem_bwd_dividend_split_is_alpha (fuel : Fuel.t) (i2 i0 : interval)
                                      (m1 : Z) (mh : WithTop.with_top Z) :
  0 < m1 -> rem_ne m1 mh -> rem_bwd_fuel_ok_itv fuel i2 i0 ->
  IsAlpha (A:=itv_canon_ad)
    (fst (rem_bwd_dividend_split fuel i2 (WithTop.NotTop m1, mh) i0))
    {[ c | c ∈ γ[itv] i2 /\ exists c1, c1 ∈ γ[itv] (WithTop.NotTop m1, mh) /\
             Z.rem c c1 ∈ γ[itv] i0 ]}
  /\ IsAlpha (A:=itv_canon_ad)
    (snd (rem_bwd_dividend_split fuel i2 (WithTop.NotTop m1, mh) i0))
    {[ c | c ∈ γ[itv] (WithTop.NotTop m1, mh) /\ exists c2, c2 ∈ γ[itv] i2 /\
             Z.rem c2 c ∈ γ[itv] i0 ]}.
Proof.
  move=> Hm1 Hmne Hfuel.
  have [Hnf Hnd] := rem_dvd_half_neg_is_alpha fuel i2 i0 m1 mh Hm1 Hmne Hfuel.
  have [Hpf Hpd] := rem_dvd_half_pos_is_alpha fuel i2 i0 m1 mh Hm1 Hmne Hfuel.
  have Hpos : forall c, c ∈ γ[itv] (WithTop.NotTop m1, mh) -> 0 < c.
  { move=> c Hc. have := gamma_itv_low m1 mh c Hc. lia. }
  (* the remainder's sign is the dividend's *)
  have Hrpos : forall c c1, 0 <= c -> 0 < c1 -> 0 <= Z.rem c c1.
  { move=> c c1 Hc Hc1. rewrite (rem_is_mod c c1 Hc Hc1).
    have := Z.mod_pos_bound c c1 Hc1. lia. }
  have Hrneg : forall c c1, c <= 0 -> 0 < c1 -> Z.rem c c1 <= 0.
  { move=> c c1 Hc Hc1.
    have Hro : Z.rem (- c) c1 = - Z.rem c c1 by rewrite Z.rem_opp_l; lia.
    have := Hrpos (- c) c1 ltac:(lia) Hc1. lia. }
  rewrite /rem_bwd_dividend_split; cbv zeta.
  split.
  - apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ _ _ _ Hnf Hpf).
    apply/propset_equiv_iff => c. rewrite /propset /=. split.
    + move=> [Hc2 [c1 [Hc1 Hr]]]. have Hc1p := Hpos c1 Hc1.
      case: (Z.le_gt_cases c 0) => Hs; [left|right].
      * split; first by apply/itv_negative_or_zero_partE.
        exists c1; split=> //. apply/itv_negative_or_zero_partE; split=> //.
        exact: Hrneg.
      * split; first by apply/itv_positive_or_zero_partE; split=> //; lia.
        exists c1; split=> //. apply/itv_positive_or_zero_partE; split=> //.
        apply: Hrpos=> //. lia.
    + move=> [[Hc2 [c1 [Hc1 Hr]]]|[Hc2 [c1 [Hc1 Hr]]]].
      * move: Hc2 => /itv_negative_or_zero_partE [Hc2 _]. move: Hr => /itv_negative_or_zero_partE [Hr _].
        by split=> //; exists c1.
      * move: Hc2 => /itv_positive_or_zero_partE [Hc2 _]. move: Hr => /itv_positive_or_zero_partE [Hr _].
        by split=> //; exists c1.
  - apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ _ _ _ Hnd Hpd).
    apply/propset_equiv_iff => c. rewrite /propset /=. split.
    + move=> [Hc1 [c2 [Hc2 Hr]]]. have Hc1p := Hpos c Hc1.
      case: (Z.le_gt_cases c2 0) => Hs; [left|right].
      * split=> //. exists c2; split; first by apply/itv_negative_or_zero_partE.
        apply/itv_negative_or_zero_partE; split=> //. exact: Hrneg.
      * split=> //. exists c2; split;
          first by apply/itv_positive_or_zero_partE; split=> //; lia.
        apply/itv_positive_or_zero_partE; split=> //. apply: Hrpos=> //. lia.
    + move=> [[Hc1 [c2 [Hc2 Hr]]]|[Hc1 [c2 [Hc2 Hr]]]].
      * move: Hc2 => /itv_negative_or_zero_partE [Hc2 _]. move: Hr => /itv_negative_or_zero_partE [Hr _].
        by split=> //; exists c2.
      * move: Hc2 => /itv_positive_or_zero_partE [Hc2 _]. move: Hr => /itv_positive_or_zero_partE [Hr _].
        by split=> //; exists c2.
Qed.

(** ** Lifting through the divisor cut

    The ∓1 cut, whose two halves are [γ i1] minus [0] -- which is exactly the
    [is_nonzero] guard [collecting_rem_backward_*] carries.  [Z.rem c (-d) =
    Z.rem c d], so the negative half runs on the magnitude and only its
    *divisor* refinement is negated back out. *)
Definition rem_sp_lb (b : WithTop.with_top Z) : Z :=
  match b with WithTop.Top => 1 | WithTop.NotTop z => Z.max z 1 end.

Definition rem_sn_lb (b : WithTop.with_top Z) : Z :=
  match b with WithTop.Top => 1 | WithTop.NotTop z => - Z.min z (-1) end.

Lemma rem_sp_lb_pos (b : WithTop.with_top Z) : 0 < rem_sp_lb b.
Proof. by case: b => [|z] /=; lia. Qed.

Lemma rem_sn_lb_pos (b : WithTop.with_top Z) : 0 < rem_sn_lb b.
Proof. by case: b => [|z] /=; lia. Qed.

Lemma itv_spos_part_pair (i : interval) :
  ZInterval.itv_strictly_positive_part i
  = (WithTop.NotTop (rem_sp_lb (fst i)), snd i).
Proof. by move: i => [[|l] h]. Qed.

Lemma itv_opp_sneg_part_pair (i : interval) :
  ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i)
  = (WithTop.NotTop (rem_sn_lb (snd i)), ZIntervalOps.bound_opp (fst i)).
Proof. by move: i => [l [|h]]. Qed.

(** The other orientation of [rem_gamma_opp], for reading a member of a
    negated interval back. *)
Lemma rem_gamma_opp' (i : interval) (z : Z) :
  z ∈ γ[itv] (ZIntervalOps.interval_opp i) <-> (- z) ∈ γ[itv] i.
Proof. have := rem_gamma_opp i (- z). by rewrite Z.opp_involutive. Qed.

(** *** The divisor cut, best. *)
Lemma rem_bwd_divisor_split_is_alpha (fuel : Fuel.t) (i2 i1 i0 : interval) :
  rem_bwd_fuel_ok_itv fuel i2 i0 ->
  IsAlpha (A:=itv_canon_ad) (fst (rem_bwd_divisor_split fuel i2 i1 i0))
    {[ c | c ∈ γ[itv] i2 /\ exists c1, c1 ∈ γ[itv] i1 /\ c1 <> 0 /\
             Z.rem c c1 ∈ γ[itv] i0 ]}
  /\ IsAlpha (A:=itv_canon_ad) (snd (rem_bwd_divisor_split fuel i2 i1 i0))
    {[ c | c ∈ γ[itv] i1 /\ c <> 0 /\ exists c2, c2 ∈ γ[itv] i2 /\
             Z.rem c2 c ∈ γ[itv] i0 ]}.
Proof.
  move=> Hfuel.
  have HP := rem_sp_lb_pos (fst i1).
  have HN := rem_sn_lb_pos (snd i1).
  have Hnz : forall c, c ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) -> c <= -1.
  { by move=> c /itv_strictly_negative_partE []. }
  have Hpz : forall c, c ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1) -> 1 <= c.
  { by move=> c /itv_strictly_positive_partE []. }
  pose Sn_dvd : ℘ Z := {[ c | c ∈ γ[itv] i2 /\
      exists c1, c1 ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) /\
                 Z.rem c c1 ∈ γ[itv] i0 ]}.
  pose Sp_dvd : ℘ Z := {[ c | c ∈ γ[itv] i2 /\
      exists c1, c1 ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1) /\
                 Z.rem c c1 ∈ γ[itv] i0 ]}.
  pose Sn_div : ℘ Z := {[ c | c ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1) /\
      exists c2, c2 ∈ γ[itv] i2 /\ Z.rem c2 c ∈ γ[itv] i0 ]}.
  pose Sp_div : ℘ Z := {[ c | c ∈ γ[itv] (ZInterval.itv_strictly_positive_part i1) /\
      exists c2, c2 ∈ γ[itv] i2 /\ Z.rem c2 c ∈ γ[itv] i0 ]}.
  (* --- the negative half: solved on the magnitude, divisor negated back --- *)
  have [Hnf Hnd] :
    IsAlpha (A:=itv_canon_ad)
      (fst (if ZInterval.non_bottomb (ZInterval.itv_strictly_negative_part i1)
            then (let r := rem_bwd_dividend_split fuel i2
                    (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)) i0 in
                  (fst r, ZIntervalOps.interval_opp (snd r)))
            else rem_bwd_bot)) Sn_dvd
    /\ IsAlpha (A:=itv_canon_ad)
      (snd (if ZInterval.non_bottomb (ZInterval.itv_strictly_negative_part i1)
            then (let r := rem_bwd_dividend_split fuel i2
                    (ZIntervalOps.interval_opp (ZInterval.itv_strictly_negative_part i1)) i0 in
                  (fst r, ZIntervalOps.interval_opp (snd r)))
            else rem_bwd_bot)) Sn_div.
  { rewrite /Sn_dvd /Sn_div
            -(itv_opp_non_bottomb (ZInterval.itv_strictly_negative_part i1))
            (itv_opp_sneg_part_pair i1).
    have Hbr : forall z, z ∈ γ[itv] (WithTop.NotTop (rem_sn_lb (snd i1)),
                                     ZIntervalOps.bound_opp (fst i1))
                         <-> (- z) ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1).
    { move=> z. rewrite -(itv_opp_sneg_part_pair i1). exact: rem_gamma_opp'. }
    have Hbr2 : forall z, (- z) ∈ γ[itv] (WithTop.NotTop (rem_sn_lb (snd i1)),
                                          ZIntervalOps.bound_opp (fst i1))
                          <-> z ∈ γ[itv] (ZInterval.itv_strictly_negative_part i1).
    { move=> z. rewrite -(itv_opp_sneg_part_pair i1). exact: rem_gamma_opp. }
    case Eg : (ZInterval.non_bottomb
                 (WithTop.NotTop (rem_sn_lb (snd i1)), ZIntervalOps.bound_opp (fst i1))).
    - have Hmne : rem_ne (rem_sn_lb (snd i1)) (ZIntervalOps.bound_opp (fst i1))
        by apply/rem_ne_non_bottombE.
      have [Hf Hs] := rem_bwd_dividend_split_is_alpha fuel i2 i0
                        (rem_sn_lb (snd i1)) (ZIntervalOps.bound_opp (fst i1)) HN Hmne Hfuel.
      have Hmpos : forall z, z ∈ γ[itv] (WithTop.NotTop (rem_sn_lb (snd i1)),
                                         ZIntervalOps.bound_opp (fst i1)) -> 0 < z.
      { move=> z Hz. have := gamma_itv_low _ _ z Hz. lia. }
      cbv beta iota zeta.
      split.
      + apply: (is_alpha_set_equiv (A:=itv_canon_ad) _ _ _ _ Hf).
        apply/propset_equiv_iff => c. rewrite /propset /=. split.
        * move=> [Hc2 [x [Hx Hr]]]. split=> //. exists (- x).
          split; first by apply/Hbr.
          by rewrite (Z.rem_opp_r c x ltac:(have := Hmpos x Hx; lia)).
        * move=> [Hc2 [c1 [Hc1 Hr]]]. split=> //. exists (- c1). split.
          -- by apply/Hbr2.
          -- rewrite (Z.rem_opp_r c c1 ltac:(have := Hnz c1 Hc1; lia)). exact: Hr.
      + apply: (is_alpha_set_equiv (A:=itv_canon_ad) _ _ _ _
                  ((is_alpha_itv_canon_opp_iff _ _).1 Hs)).
        apply/propset_equiv_iff => c. rewrite /propset /=. split.
        * move=> [Hc1 [c2 [Hc2 Hr]]].
          have Hcpos : 0 < - c := Hmpos _ Hc1.
          split; first by apply/Hbr2.
          exists c2; split=> //. by rewrite -(Z.rem_opp_r c2 c ltac:(lia)).
        * move=> [Hc1 [c2 [Hc2 Hr]]].
          have Hcneg : c <= -1 := Hnz c Hc1.
          split; first by apply/Hbr2.
          exists c2; split=> //. by rewrite (Z.rem_opp_r c2 c ltac:(lia)).
    - split; apply: is_alpha_canon_of_bottom => // c.
      + move=> [_ [c1 [Hc1 _]]]. apply: (rem_non_bottomb_false_empty _ (- c1) Eg).
        by apply/Hbr2.
      + move=> [Hc1 _]. apply: (rem_non_bottomb_false_empty _ (- c) Eg).
        by apply/Hbr2. }
  (* --- the positive half: the dividend cut on the operands as they stand --- *)
  have [Hpf Hpd] :
    IsAlpha (A:=itv_canon_ad)
      (fst (if ZInterval.non_bottomb (ZInterval.itv_strictly_positive_part i1)
            then rem_bwd_dividend_split fuel i2
                   (ZInterval.itv_strictly_positive_part i1) i0
            else rem_bwd_bot)) Sp_dvd
    /\ IsAlpha (A:=itv_canon_ad)
      (snd (if ZInterval.non_bottomb (ZInterval.itv_strictly_positive_part i1)
            then rem_bwd_dividend_split fuel i2
                   (ZInterval.itv_strictly_positive_part i1) i0
            else rem_bwd_bot)) Sp_div.
  { rewrite /Sp_dvd /Sp_div (itv_spos_part_pair i1).
    case Eg : (ZInterval.non_bottomb (WithTop.NotTop (rem_sp_lb (fst i1)), snd i1)).
    - have Hmne : rem_ne (rem_sp_lb (fst i1)) (snd i1) by apply/rem_ne_non_bottombE.
      have [Hf Hs] := rem_bwd_dividend_split_is_alpha fuel i2 i0
                        (rem_sp_lb (fst i1)) (snd i1) HP Hmne Hfuel.
      cbv beta iota zeta. by split.
    - split; apply: is_alpha_canon_of_bottom => // c.
      + move=> [_ [c1 [Hc1 _]]]. exact: (rem_non_bottomb_false_empty _ c1 Eg Hc1).
      + move=> [Hc1 _]. exact: (rem_non_bottomb_false_empty _ c Eg Hc1). }
  (* --- the join --- *)
  rewrite /rem_bwd_divisor_split; cbv beta iota zeta.
  split.
  - apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ _ _ _ Hnf Hpf).
    apply/propset_equiv_iff => c. rewrite /Sn_dvd /Sp_dvd /propset /=. split.
    + move=> [Hc2 [c1 [Hc1 [Hne Hr]]]].
      case: (Z.le_gt_cases c1 0) => Hs; [left|right]; split=> //; exists c1; split=> //.
      * by apply/itv_strictly_negative_partE; split=> //; lia.
      * by apply/itv_strictly_positive_partE; split=> //; lia.
    + move=> [[Hc2 [c1 [Hc1 Hr]]]|[Hc2 [c1 [Hc1 Hr]]]].
      * have := Hnz c1 Hc1. move: Hc1 => /itv_strictly_negative_partE [Hc1 _] Hs.
        by split=> //; exists c1; split=> //; split=> //; lia.
      * have := Hpz c1 Hc1. move: Hc1 => /itv_strictly_positive_partE [Hc1 _] Hs.
        by split=> //; exists c1; split=> //; split=> //; lia.
  - apply: (join_possibly_bottom_is_alpha_canon_gen _ _ _ _ _ _ Hnd Hpd).
    apply/propset_equiv_iff => c. rewrite /Sn_div /Sp_div /propset /=. split.
    + move=> [Hc1 [Hne [c2 [Hc2 Hr]]]].
      case: (Z.le_gt_cases c 0) => Hs; [left|right]; split; last by exists c2.
      * by apply/itv_strictly_negative_partE; split=> //; lia.
      * by exists c2.
      * by apply/itv_strictly_positive_partE; split=> //; lia.
    + move=> [[Hc1 [c2 [Hc2 Hr]]]|[Hc1 [c2 [Hc2 Hr]]]].
      * have := Hnz c Hc1. move: Hc1 => /itv_strictly_negative_partE [Hc1 _] Hs.
        by split=> //; split; [lia | exists c2].
      * have := Hpz c Hc1. move: Hc1 => /itv_strictly_positive_partE [Hc1 _] Hs.
        by split=> //; split; [lia | exists c2].
Qed.

(** ** Meeting with the operand

    [collecting_rem_backward_left] already carries the [c2 ∈ γ i2] conjunct,
    and so does every solve set above, so the final meet needs no covering
    argument ([itv_meet_is_alpha_covered]): [is_alpha_meet_of_subset_canon]
    ([ZIntervalTheory.v]) says that meeting with an operand whose γ already
    contains the set changes nothing. *)

(** The two backward sets, in the shape the split lemmas produce. *)
Lemma rem_backward_left_memE (S2 S1 S0 : ℘ Z) (c2 : Z) :
  c2 ∈ collecting_rem_backward_left S2 S1 S0 <->
  c2 ∈ S2 /\ exists c1, c1 ∈ S1 /\ c1 <> 0 /\ Z.rem c2 c1 ∈ S0.
Proof.
  split.
  - move=> H; unfold_set in H.
    move: H => [c1 [c0 [Hg2 [Hg1 [Hg0 [Hne Heq]]]]]].
    rewrite /is_nonzero in Hne.
    by split=> //; exists c1; split=> //; split=> //; rewrite Heq.
  - move=> [Hg2 [c1 [Hg1 [Hne Hr]]]]. unfold_set.
    by exists c1, (Z.rem c2 c1); do 4 (split=> //).
Qed.

Lemma rem_backward_right_memE (S2 S1 S0 : ℘ Z) (c1 : Z) :
  c1 ∈ collecting_rem_backward_right S2 S1 S0 <->
  c1 ∈ S1 /\ c1 <> 0 /\ exists c2, c2 ∈ S2 /\ Z.rem c2 c1 ∈ S0.
Proof.
  split.
  - move=> H; unfold_set in H.
    move: H => [c2 [c0 [Hg2 [Hg1 [Hg0 [Hne Heq]]]]]].
    rewrite /is_nonzero in Hne.
    by split=> //; split=> //; exists c2; split=> //; rewrite Heq.
  - move=> [Hg1 [Hne [c2 [Hg2 Hr]]]]. unfold_set.
    by exists c2, (Z.rem c2 c1); do 4 (split=> //).
Qed.

(** Both refinements, met with their operands, best. *)
Lemma rem_bwd_pair_at_is_alpha (fuel : Fuel.t) (i2 i1 i0 : nb_interval) :
  rem_bwd_fuel_ok_itv fuel (`i2) (`i0) ->
  IsAlpha (A:=itv_canon_ad) (fst (rem_bwd_pair_at fuel i2 i1 i0))
    (collecting_rem_backward_left (γ[itv] (`i2)) (γ[itv] (`i1)) (γ[itv] (`i0)))
  /\ IsAlpha (A:=itv_canon_ad) (snd (rem_bwd_pair_at fuel i2 i1 i0))
    (collecting_rem_backward_right (γ[itv] (`i2)) (γ[itv] (`i1)) (γ[itv] (`i0))).
Proof.
  move=> Hfuel.
  have [Hf Hs] := rem_bwd_divisor_split_is_alpha fuel (`i2) (`i1) (`i0) Hfuel.
  rewrite /rem_bwd_pair_at; cbv beta iota zeta.
  split; apply: is_alpha_meet_of_subset_canon.
  - by move=> c /rem_backward_left_memE [].
  - apply: (is_alpha_set_equiv (A:=itv_canon_ad) _ _ _ _ Hf).
    apply/propset_equiv_iff => c. rewrite /propset /=.
    by split; [move=> [Hc2 [c1 [Hc1 [Hne Hr]]]];
                 apply/rem_backward_left_memE; split=> //; exists c1
              |move=> /rem_backward_left_memE [Hc2 [c1 [Hc1 [Hne Hr]]]];
                 split=> //; exists c1].
  - by move=> c /rem_backward_right_memE [].
  - apply: (is_alpha_set_equiv (A:=itv_canon_ad) _ _ _ _ Hs).
    apply/propset_equiv_iff => c. rewrite /propset /=.
    by split; [move=> [Hc1 [Hne [c2 [Hc2 Hr]]]];
                 apply/rem_backward_right_memE; split=> //; split=> //; exists c2
              |move=> /rem_backward_right_memE [Hc1 [Hne [c2 [Hc2 Hr]]]];
                 split=> //; split=> //; exists c2].
Qed.

(** * Best

    The fuel is a policy constant ([rem_backward_fuel]) and there are boxes
    beyond it -- a best backward [Z.rem] decides primality -- so bestness is
    stated the way
    backward [Z.mul] states it: unconditionally on an *exhaustive* form whose
    fuel is computed from the operands, and conditionally on the shipped one.

    [_exhaustive] is theorem-land only and **must not be extracted**:
    [rem_bwd_fuel_for] is a [Z.to_nat] of an operand magnitude, which is
    exactly the value position [vendor/fast-extraction/ExtrOcamlNatProofOnly.v] keeps
    [nat = int] out of. *)

(** The fuel one leaf needs, as a number rather than a proposition. *)
Definition rem_bwd_fuel_need (l2 : Z) (h2 : WithTop.with_top Z)
                             (l0 : Z) (h0 : WithTop.with_top Z) : nat :=
  match h2 with
  | WithTop.Top =>
      S (Z.to_nat (Z.max 0 ((match h0 with
                             | WithTop.Top => Z.max l2 l0
                             | WithTop.NotTop H0 => Z.max l2 H0
                             end) - l0) + 1))
  | WithTop.NotTop H2 => S (Z.to_nat (H2 - l0 + 1))
  end.

Lemma rem_bwd_fuel_need_ok (fuel : Fuel.t) (l2 : Z) (h2 : WithTop.with_top Z)
                           (l0 : Z) (h0 : WithTop.with_top Z) :
  (rem_bwd_fuel_need l2 h2 l0 h0 <= fuel)%nat -> rem_bwd_fuel_ok fuel l2 h2 l0 h0.
Proof. by rewrite /rem_bwd_fuel_need /rem_bwd_fuel_ok; case: h2. Qed.

(** The fuel a whole backward step needs: the larger of what its two dividend
    halves need.  The divisor does not enter [rem_bwd_fuel_ok], so this covers
    all four leaves the two cuts together reach. *)
Definition rem_bwd_fuel_for (i2 i0 : interval) : nat :=
  Nat.max
    (rem_bwd_fuel_need (rem_nn_lb (fst i2)) (snd i2) (rem_nn_lb (fst i0)) (snd i0))
    (rem_bwd_fuel_need (rem_np_lb (snd i2)) (ZIntervalOps.bound_opp (fst i2))
                       (rem_np_lb (snd i0)) (ZIntervalOps.bound_opp (fst i0))).

Lemma rem_bwd_fuel_for_ok (fuel : Fuel.t) (i2 i0 : interval) :
  (rem_bwd_fuel_for i2 i0 <= fuel)%nat -> rem_bwd_fuel_ok_itv fuel i2 i0.
Proof.
  rewrite /rem_bwd_fuel_for /rem_bwd_fuel_ok_itv => H.
  by split; apply: rem_bwd_fuel_need_ok; lia.
Qed.

(** Both refinements are most precise at any covering fuel. *)
Lemma rem_bwd_pair_at_most_precise (fuel : Fuel.t) (i2 i1 i0 : nb_interval) :
  (rem_bwd_fuel_for (`i2) (`i0) <= fuel)%nat ->
  MostPrecise (A:=itv) (fst (rem_bwd_pair_at fuel i2 i1 i0))
    (collecting_rem_backward_left (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0))
  /\ MostPrecise (A:=itv) (snd (rem_bwd_pair_at fuel i2 i1 i0))
    (collecting_rem_backward_right (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)).
Proof.
  move: i2 i1 i0 => [i2 H2] [i1 H1] [i0 H0] Hfuel.
  cbn [proj1_sig] in Hfuel. cbn [proj1_sig].
  have [Hf Hs] := rem_bwd_pair_at_is_alpha fuel (exist _ i2 H2) (exist _ i1 H1)
                    (exist _ i0 H0) (rem_bwd_fuel_for_ok fuel i2 i0 Hfuel).
  by split; apply: (is_alpha_is_most_precise (A:=itv_canon_ad)).
Qed.

Definition backward_interval_rem_dividend_exhaustive (i2 i1 i0 : nb_interval) : interval :=
  fst (rem_bwd_pair_at (Fuel.of_N_unchecked (N.of_nat (rem_bwd_fuel_for (`i2) (`i0)))) i2 i1 i0).

Definition backward_interval_rem_divisor_exhaustive (i2 i1 i0 : nb_interval) : interval :=
  snd (rem_bwd_pair_at (Fuel.of_N_unchecked (N.of_nat (rem_bwd_fuel_for (`i2) (`i0)))) i2 i1 i0).

Theorem backward_interval_rem_dividend_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_rem_dividend_exhaustive
    collecting_rem_backward_left.
Proof.
  move=> i2 i1 i0.
  have Hf : (rem_bwd_fuel_for (`i2) (`i0)
              <= Fuel.of_N_unchecked (N.of_nat (rem_bwd_fuel_for (`i2) (`i0))))%nat by lia.
  exact: (proj1 (rem_bwd_pair_at_most_precise _ i2 i1 i0 Hf)).
Qed.

Theorem backward_interval_rem_divisor_best :
  ternary_best nbitv nbitv nbitv itv backward_interval_rem_divisor_exhaustive
    collecting_rem_backward_right.
Proof.
  move=> i2 i1 i0.
  have Hf : (rem_bwd_fuel_for (`i2) (`i0)
              <= Fuel.of_N_unchecked (N.of_nat (rem_bwd_fuel_for (`i2) (`i0))))%nat by lia.
  exact: (proj2 (rem_bwd_pair_at_most_precise _ i2 i1 i0 Hf)).
Qed.

(** ...and the shipped function, whenever its budget happens to cover.  The
    side condition is not vacuous -- the primality family violates it -- but it
    holds on everything the [[-6,6]³] sweep measures. *)
Corollary backward_interval_rem_dividend_most_precise_at_default_fuel
      (i2 i1 i0 : nb_interval) :
  (rem_bwd_fuel_for (`i2) (`i0) <= rem_backward_fuel)%nat ->
  MostPrecise (A:=itv) (backward_interval_rem_dividend i2 i1 i0)
    (collecting_rem_backward_left (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)).
Proof.
  move=> Hfuel.
  exact: (proj1 (rem_bwd_pair_at_most_precise rem_backward_fuel i2 i1 i0 Hfuel)).
Qed.

Corollary backward_interval_rem_divisor_most_precise_at_default_fuel
      (i2 i1 i0 : nb_interval) :
  (rem_bwd_fuel_for (`i2) (`i0) <= rem_backward_fuel)%nat ->
  MostPrecise (A:=itv) (backward_interval_rem_divisor i2 i1 i0)
    (collecting_rem_backward_right (γ[nbitv] i2) (γ[nbitv] i1) (γ[nbitv] i0)).
Proof.
  move=> Hfuel.
  exact: (proj2 (rem_bwd_pair_at_most_precise rem_backward_fuel i2 i1 i0 Hfuel)).
Qed.

(** The exhaustive pair, packaged against the shared backward interface.
    Both sides are [ternary_best], so this is [most_precise2] -- the statement
    that pins ⊥-detection down exactly, which is what
    [rem_bwd_leaf_nonbottom_sol] bought. *)
Lemma backward_interval_rem_dividend_exhaustive_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_rem_dividend_exhaustive i2 i1 i0 ⊑[itv] (`i2).
Proof. exact: itv_meet_lower_bound_l. Qed.

Lemma backward_interval_rem_divisor_exhaustive_lower_bound (i2 i1 i0 : nb_interval) :
  backward_interval_rem_divisor_exhaustive i2 i1 i0 ⊑[itv] (`i1).
Proof. exact: itv_meet_lower_bound_l. Qed.

Definition impl_backward_interval_rem_exhaustive :=
  impl_backward_itv backward_interval_rem_dividend_exhaustive
                    backward_interval_rem_divisor_exhaustive.

Lemma impl_backward_interval_rem_exhaustive_most_precise :
  backward_itv_most_precise
    collecting_rem_backward_left collecting_rem_backward_right
    impl_backward_interval_rem_exhaustive.
Proof.
  apply: (impl_backward_itv_most_precise nbitv
            backward_interval_rem_dividend_exhaustive
            backward_interval_rem_divisor_exhaustive
            _ _ (@collecting_binary_backward_partial_empty_iff _ _ _ is_nonzero Z.rem)).
  - exact: backward_interval_rem_dividend_exhaustive_lower_bound.
  - exact: backward_interval_rem_divisor_exhaustive_lower_bound.
  - exact: backward_interval_rem_dividend_best.
  - exact: backward_interval_rem_divisor_best.
Qed.

(** ** The fuel is a policy, and this box is why the side condition above is
    not vacuous.

    Stated against [backward_interval_rem_dividend_exhaustive], which
    [backward_interval_rem_dividend_best] says *is* the best abstraction, so
    "not best at this budget" costs no argument of its own: were the budgeted
    answer best too, its own optimality would force γ-inclusion, and one point
    refutes that.

    [i2 = [2,3]], [i1 = [3,3]], [i0 = [1,1]] is the box: the image [{2,0}] of
    [[2,3] rem 3] misses [[1,1]], so there is no
    solution at all and the exhaustive answer is γ-empty, while at fuel [0]
    the divisor scan reports its own starting point and the dividend scans
    their fallbacks.

    A witness at the *shipped* [rem_backward_fuel] follows this one, at the
    end of the file.  It is *not* the primality family
    ([i2 = [N,N]], [i1 = [2,N-1]], [i0 = [0,0]]) an earlier note here
    proposed, on two counts.  That note's side condition was wrong --
    [N - 2 > rem_backward_fuel] is not enough, because the up-scan and the
    down-scan approach from opposite ends and *cross*: at [N = 65539] and at
    [N = 131101] both the budgeted and the exhaustive answers collapse to the
    same γ-empty interval and nothing is witnessed.  And its infeasibility
    argument is primality, which is a fact about [N] no [lia] will supply.
    [rem_nbf_*] below replaces it with a family whose infeasibility is one
    line of arithmetic, and proves the scans' answers from
    [rem_div_scan_lo_exhausted] and its three mates rather than evaluating
    them -- which is what keeps four 65 536-step [vm_compute]s off every
    build. *)
Local Definition nbI (i : interval) (H : non_bottom i) : nb_interval := exist _ i H.
Local Notation nb i := (nbI i ltac:(by simpl; try lia)) (only parsing).

Local Lemma rem_not_most_precise_of_point (a b : interval) (S : ℘ Z) (k : Z) :
  MostPrecise (A:=itv) b S -> k ∈ γ[itv] a -> ~ (k ∈ γ[itv] b) ->
  ~ MostPrecise (A:=itv) a S.
Proof.
  move=> [HbO _] Hka Hkb [_ HaU].
  apply: Hkb. exact: (HaU b HbO k Hka).
Qed.

Local Definition rem_nb_i2 : nb_interval := nb (WithTop.NotTop 2, WithTop.NotTop 3).
Local Definition rem_nb_i1 : nb_interval := nb (WithTop.NotTop 3, WithTop.NotTop 3).
Local Definition rem_nb_i0 : nb_interval := nb (WithTop.NotTop 1, WithTop.NotTop 1).

(** Evaluate into named facts and let the proof [rewrite] them, as backward
    [Z.mul] does: asking *unification* to reconcile a computed scan with a
    literal is the slow way round. *)
Local Fact rem_nb_budgeted :
  fst (rem_bwd_pair_at Fuel.Stop rem_nb_i2 rem_nb_i1 rem_nb_i0)
  = (WithTop.NotTop 2, WithTop.NotTop 3).
Proof. vm_compute. reflexivity. Qed.

Local Fact rem_nb_exhaustive :
  backward_interval_rem_dividend_exhaustive rem_nb_i2 rem_nb_i1 rem_nb_i0
  = (WithTop.NotTop 2, WithTop.NotTop 0).
Proof. vm_compute. reflexivity. Qed.

Example backward_interval_rem_not_best_at_fuel_0 :
  ~ MostPrecise (A:=itv) (fst (rem_bwd_pair_at Fuel.Stop rem_nb_i2 rem_nb_i1 rem_nb_i0))
      (collecting_rem_backward_left
         (γ[nbitv] rem_nb_i2) (γ[nbitv] rem_nb_i1) (γ[nbitv] rem_nb_i0)).
Proof.
  apply: (rem_not_most_precise_of_point _
            (backward_interval_rem_dividend_exhaustive rem_nb_i2 rem_nb_i1 rem_nb_i0)
            _ 2).
  - exact: (backward_interval_rem_dividend_best rem_nb_i2 rem_nb_i1 rem_nb_i0).
  - rewrite rem_nb_budgeted. by apply/itv_gammaP.
  - rewrite rem_nb_exhaustive. by move=> /itv_gammaP.
Qed.


(** ** ...and at the *shipped* fuel, without evaluating a single scan.

    The witness is [i2 = [400000,400000]], [i1 = [200001,399999]],
    [i0 = [0,0]].  No divisor in range is feasible, and that is arithmetic
    rather than number theory: for [200001 <= c1 <= 399999] we have
    [c1 <= 400000 < 2*c1], so [Z.rem 400000 c1 = 400000 - c1], which lands in
    [[1,199999]] and misses [[0,0]].  There is therefore no solution at all,
    the best answer is γ-empty, and the budgeted one is [[265537, 334463]] --
    visibly the scans running out, [200001 + 65536] and [399999 - 65536].

    The window has to exceed *twice* the fuel, not once: [rem_bwd_d1lo] walks
    up from [l1] while [rem_bwd_d1hi] walks down from [h1], so a narrower box
    lets the two cross and report γ-empty by accident, witnessing nothing.

    **Everything below is proved with [fuel] abstract, and that is the whole
    trick.**  Blacklisting the scans in [cbn] is not enough: [cbn]'s blacklist
    binds the tactic, not the kernel, so [Qed] re-checks the conversion with
    no blacklist at all, unfolds [rem_backward_fuel] and runs the four scans
    in the kernel's own reducer -- measured at 252 s, against 19 s for the
    [vm_compute] this was meant to avoid.  With [fuel] a section variable
    every scan application is stuck on it, for the tactic *and* for the
    kernel, and the whole file below costs under a second.  The shipped
    constant enters exactly once, at [rem_nbf_fuel], and only through
    [Z.of_nat]. *)

Local Definition rem_nbf_i2 : nb_interval :=
  nb (WithTop.NotTop 400000, WithTop.NotTop 400000).
Local Definition rem_nbf_i1 : nb_interval :=
  nb (WithTop.NotTop 200001, WithTop.NotTop 399999).
Local Definition rem_nbf_i0 : nb_interval :=
  nb (WithTop.NotTop 0, WithTop.NotTop 0).

Local Lemma rem_nbf_quot (x : Z) : 200001 <= x <= 399999 -> Z.quot 400000 x = 1.
Proof. move=> Hx. by rewrite -(Z.quot_unique 400000 x 1 (400000 - x)); lia. Qed.

Local Lemma rem_nbf_rem (x : Z) :
  200001 <= x <= 399999 -> Z.rem 400000 x = 400000 - x.
Proof. move=> Hx. by rewrite -(Z.rem_unique 400000 x 1 (400000 - x)); lia. Qed.

Local Lemma rem_nbf_window (x : Z) :
  200001 <= x <= 399999 -> rem_window_hi x (WithTop.NotTop 0) = 0.
Proof. move=> Hx. rewrite /rem_window_hi. lia. Qed.

(** No divisor in the range is feasible... *)
Local Lemma rem_nbf_meetsb (x : Z) : 200001 <= x <= 399999 -> forall Hpos : 0 < x,
  rem_img_meetsb 400000 (WithTop.NotTop 400000) x 0 (WithTop.NotTop 0) Hpos = false.
Proof.
  move=> Hx Hpos. rewrite /rem_img_meetsb /rem_img_pieces.
  have -> : (x - 1 <=? 400000 - 400000) = false by apply/Z.leb_gt; lia.
  rewrite /ZPrimitives.rem_non_zero. cbn beta. rewrite (rem_nbf_rem x Hx).
  have -> : (400000 - x <=? 400000 - x) = true by apply/Z.leb_le; lia.
  rewrite /rem_piece_meetsb. cbn beta.
  have -> : (0 <=? 400000 - x) = true by apply/Z.leb_le; lia.
  have -> : (400000 - x <=? 0) = false by apply/Z.leb_gt; lia.
  by rewrite orbF.
Qed.

(** ...so none of them contributes a block either, which is the form the
    dividend scans read feasibility in. *)
Local Lemma rem_nbf_first (x : Z) : 200001 <= x <= 399999 -> forall Hpos : 0 < x,
  rem_block_first 400000 (WithTop.NotTop 400000) x 0 (WithTop.NotTop 0) Hpos = None.
Proof.
  move=> Hx Hpos. rewrite /rem_block_first (rem_nbf_window x Hx)
                   /ZPrimitives.quot_non_zero /ZPrimitives.rem_non_zero. cbn beta.
  have -> : (0 <? 0) = false by [].
  rewrite (rem_nbf_quot x Hx) (rem_nbf_rem x Hx).
  have -> : (400000 - x <? 0) = false by apply/Z.ltb_ge; lia.
  have -> : (0 <? 400000 - x) = true by apply/Z.ltb_lt; lia.
  have -> : ((1 + 1) * x + 0 <=? 400000) = false by apply/Z.leb_gt; lia.
  by [].
Qed.

Local Lemma rem_nbf_last (x : Z) : 200001 <= x <= 399999 -> forall Hpos : 0 < x,
  rem_block_last 400000 (WithTop.NotTop 400000) x 0 (WithTop.NotTop 0) Hpos = None.
Proof.
  move=> Hx Hpos. rewrite /rem_block_last (rem_nbf_window x Hx)
                  /ZPrimitives.quot_non_zero /ZPrimitives.rem_non_zero. cbn beta.
  have -> : (0 <? 0) = false by [].
  rewrite (rem_nbf_quot x Hx) (rem_nbf_rem x Hx).
  have -> : (0 <? 400000 - x) = true by apply/Z.ltb_lt; lia.
  have -> : (400000 <=? 1 * x + 0) = false by apply/Z.leb_gt; lia.
  by [].
Qed.

(** The composite, at an abstract budget of [65536]. *)
Section Rem_nbf.
Variable fuel : Fuel.t.
Hypothesis Hfuel : Z.of_nat fuel = 65536.

Local Fact rem_nbf_div_lo (Hc1 : 0 < 200001) :
  rem_div_scan_lo fuel 400000 (WithTop.NotTop 400000) 0 (WithTop.NotTop 0)
                  200001 399999 Hc1 = 265537.
Proof using Hfuel fuel.
  have -> : 265537 = 200001 + Z.of_nat fuel by rewrite Hfuel; lia.
  apply: rem_div_scan_lo_exhausted; rewrite Hfuel; first lia.
  move=> x Hx Hpos. apply: rem_nbf_meetsb; lia.
Qed.

Local Fact rem_nbf_div_hi (Hc1 : 0 < 265537) :
  rem_div_scan_hi fuel 400000 (WithTop.NotTop 400000) 0 (WithTop.NotTop 0)
                  399999 265537 Hc1 = 334463.
Proof using Hfuel fuel.
  have -> : 334463 = 399999 - Z.of_nat fuel by rewrite Hfuel; lia.
  apply: rem_div_scan_hi_exhausted; rewrite Hfuel; first lia.
  move=> x Hx Hpos. apply: rem_nbf_meetsb; lia.
Qed.

Local Fact rem_nbf_dvd_lo (Hc1 : 0 < 265537) :
  rem_dvd_scan_lo fuel 400000 (WithTop.NotTop 400000) 0 (WithTop.NotTop 0)
                  265537 334463 400000 Hc1 None = Some 400000.
Proof using Hfuel fuel.
  apply: rem_dvd_scan_lo_exhausted; rewrite Hfuel; first lia.
  move=> x Hx Hpos. apply: rem_nbf_first; lia.
Qed.

Local Fact rem_nbf_dvd_hi (Hc1 : 0 < 334463) :
  rem_dvd_scan_hi fuel 400000 (WithTop.NotTop 400000) 0 (WithTop.NotTop 0)
                  334463 265537 400000 Hc1 None = Some 400000.
Proof using Hfuel fuel.
  apply: rem_dvd_scan_hi_exhausted; rewrite Hfuel; first lia.
  move=> x Hx Hpos. apply: rem_nbf_last; lia.
Qed.

Local Fact rem_nbf_d1lo :
  rem_bwd_d1lo fuel 400000 (WithTop.NotTop 400000)
               200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0) = 265537.
Proof using Hfuel fuel.
  rewrite /rem_bwd_d1lo. cbn -[rem_div_scan_lo].
  exact: (rem_nbf_div_lo (BackwardRemOps.Private.rem_bwd_d1lo_obligation_1 200001 0)).
Qed.

(** The [_at] forms carry the shared divisor bounds as literals, which is the
    shape [rem_bwd_leaf] builds; the plain forms below are those applied to the
    recomputed bounds. Both are needed here: the leaf proof matches the [_at]
    ones, the [_sound] / [_is_alpha] lemmas the plain ones. *)
Local Fact rem_nbf_d1hi_at (Hd1lo : 0 < 265537) :
  rem_bwd_d1hi_at fuel 400000 (WithTop.NotTop 400000)
                  (WithTop.NotTop 399999) 0 (WithTop.NotTop 0) 265537 Hd1lo
  = WithTop.NotTop 334463.
Proof using Hfuel fuel.
  rewrite /rem_bwd_d1hi_at. cbn -[rem_div_scan_hi].
  f_equal. apply: (rem_nbf_div_hi Hd1lo).
Qed.

Local Fact rem_nbf_d1hi :
  rem_bwd_d1hi fuel 400000 (WithTop.NotTop 400000)
               200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0)
  = WithTop.NotTop 334463.
Proof using Hfuel fuel.
  rewrite /rem_bwd_d1hi.
  move: (rem_bwd_d1lo_pos fuel 400000 (WithTop.NotTop 400000)
           200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0)).
  rewrite rem_nbf_d1lo. move=> HP.
  rewrite /rem_bwd_d1hi_at. cbn -[rem_div_scan_hi]. f_equal.
  exact: (rem_nbf_div_hi HP).
Qed.

Local Fact rem_nbf_div :
  rem_bwd_div fuel 400000 (WithTop.NotTop 400000)
              200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0)
  = (WithTop.NotTop 265537, WithTop.NotTop 334463).
Proof using Hfuel fuel. by rewrite /rem_bwd_div /rem_bwd_div_at rem_nbf_d1lo rem_nbf_d1hi. Qed.

Local Fact rem_nbf_dvd_at (Hd1lo : 0 < 265537) :
  rem_bwd_dvd_at fuel 400000 (WithTop.NotTop 400000) 0 (WithTop.NotTop 0)
                 265537 Hd1lo (WithTop.NotTop 334463)
  = (WithTop.NotTop 400000, WithTop.NotTop 400000).
Proof using Hfuel fuel.
  rewrite /rem_bwd_dvd_at.
  cbn -[rem_dvd_scan_lo rem_dvd_scan_hi].
  by rewrite (rem_nbf_dvd_lo Hd1lo) (rem_nbf_dvd_hi Hd1lo).
Qed.

Local Fact rem_nbf_dvd :
  rem_bwd_dvd fuel 400000 (WithTop.NotTop 400000)
              200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0)
  = (WithTop.NotTop 400000, WithTop.NotTop 400000).
Proof using Hfuel fuel.
  rewrite /rem_bwd_dvd. cbv zeta.
  move: (rem_bwd_d1lo_pos fuel 400000 (WithTop.NotTop 400000)
           200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0)).
  rewrite rem_nbf_d1lo. move=> HP.
  rewrite rem_nbf_d1hi. exact: (rem_nbf_dvd_at HP).
Qed.

Local Fact rem_nbf_leaf :
  rem_bwd_leaf fuel 400000 (WithTop.NotTop 400000)
               200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0)
  = ((WithTop.NotTop 400000, WithTop.NotTop 400000),
     (WithTop.NotTop 265537, WithTop.NotTop 334463)).
Proof using Hfuel fuel.
  rewrite /rem_bwd_leaf; cbv zeta.
  move: (rem_bwd_d1lo_pos fuel 400000 (WithTop.NotTop 400000)
           200001 (WithTop.NotTop 399999) 0 (WithTop.NotTop 0)).
  rewrite rem_nbf_d1lo. move=> HP.
  rewrite (rem_nbf_d1hi_at HP) (rem_nbf_dvd_at HP).
  by cbn -[rem_bwd_d1hi_at rem_bwd_dvd_at].
Qed.

Local Fact rem_nbf_leaf_itv :
  rem_bwd_leaf_itv fuel
    (WithTop.NotTop 400000, WithTop.NotTop 400000)
    (WithTop.NotTop 200001, WithTop.NotTop 399999)
    (WithTop.NotTop 0, WithTop.NotTop 0)
  = ((WithTop.NotTop 400000, WithTop.NotTop 400000),
     (WithTop.NotTop 265537, WithTop.NotTop 334463)).
Proof using Hfuel fuel. by rewrite /rem_bwd_leaf_itv rem_nbf_leaf. Qed.

Local Fact rem_nbf_dividend_split :
  rem_bwd_dividend_split fuel
    (WithTop.NotTop 400000, WithTop.NotTop 400000)
    (WithTop.NotTop 200001, WithTop.NotTop 399999)
    (WithTop.NotTop 0, WithTop.NotTop 0)
  = ((WithTop.NotTop 400000, WithTop.NotTop 400000),
     (WithTop.NotTop 265537, WithTop.NotTop 334463)).
Proof using Hfuel fuel.
  rewrite /rem_bwd_dividend_split. cbn -[rem_bwd_leaf_itv].
  by rewrite rem_nbf_leaf_itv.
Qed.

Local Fact rem_nbf_budgeted_at :
  snd (rem_bwd_pair_at fuel rem_nbf_i2 rem_nbf_i1 rem_nbf_i0)
  = (WithTop.NotTop 265537, WithTop.NotTop 334463).
Proof using Hfuel fuel.
  rewrite /rem_bwd_pair_at /rem_nbf_i2 /rem_nbf_i1 /rem_nbf_i0 /nbI
          /rem_bwd_divisor_split.
  cbn -[rem_bwd_dividend_split].
  by rewrite rem_nbf_dividend_split.
Qed.

End Rem_nbf.

(** The only place the shipped constant is looked at, and it is looked at
    through [Z.of_nat] rather than unfolded. *)
Local Lemma rem_nbf_fuel : Z.of_nat rem_backward_fuel = 65536.
Proof.
  rewrite /rem_backward_fuel /RemOps.rem_min_fuel /RemOps.Private.rem_min_fuel; lia.
Qed.

Local Fact rem_nbf_budgeted :
  backward_interval_rem_divisor rem_nbf_i2 rem_nbf_i1 rem_nbf_i0
  = (WithTop.NotTop 265537, WithTop.NotTop 334463).
Proof. exact: (rem_nbf_budgeted_at rem_backward_fuel rem_nbf_fuel). Qed.

(** There is no solution at all, which is what makes the exhaustive answer
    γ-empty -- and saying it this way means that answer never has to be
    computed either. *)
Local Lemma rem_nbf_empty :
  collecting_rem_backward_right
    (γ[nbitv] rem_nbf_i2) (γ[nbitv] rem_nbf_i1) (γ[nbitv] rem_nbf_i0) ⊆⊇ ∅.
Proof.
  rewrite propset_equiv_empty_iff => -[c1 Hc1].
  move: Hc1; unfold_set => -[c2 [c0 [Hg2 [Hg1 [Hg0 [_ Heq]]]]]].
  move: Hg2 Hg1 Hg0;
    rewrite /rem_nbf_i2 /rem_nbf_i1 /rem_nbf_i0 /nbI /=;
    unfold_set => Hg2 Hg1 Hg0.
  have Hc2 : c2 = 400000 by lia.
  move: Heq; rewrite Hc2 (rem_nbf_rem c1 ltac:(lia)); lia.
Qed.

(** The [MostPrecise] element of an empty set is γ-empty: [ZInterval.bottom]
    over-approximates ∅, so optimality forces γ-inclusion in it.  The
    empty-set counterpart of [rem_not_most_precise_of_point], and what lets
    the witness be refuted without naming the exhaustive answer. *)
Local Lemma rem_not_most_precise_of_empty (a : interval) (S : ℘ Z) (k : Z) :
  S ⊆⊇ ∅ -> k ∈ γ[itv] a -> ~ MostPrecise (A:=itv) a S.
Proof.
  move=> HS Hka [_ HaU].
  have HbO : Overapproximates (A:=itv) ZInterval.bottom S.
  { move=> x Hx. by move: (proj1 HS x Hx). }
  have Hemp := non_bottom_empty ZInterval.bottom ltac:(cbn; lia).
  by move: (proj1 Hemp k (HaU ZInterval.bottom HbO k Hka)).
Qed.

Example backward_interval_rem_not_best_at_default_fuel :
  ~ MostPrecise (A:=itv)
      (backward_interval_rem_divisor rem_nbf_i2 rem_nbf_i1 rem_nbf_i0)
      (collecting_rem_backward_right
         (γ[nbitv] rem_nbf_i2) (γ[nbitv] rem_nbf_i1) (γ[nbitv] rem_nbf_i0)).
Proof.
  apply: (rem_not_most_precise_of_empty _ _ 265537 rem_nbf_empty).
  rewrite rem_nbf_budgeted. by apply/itv_gammaP.
Qed.

End Rem_backward.
