(* STATUS: rem: convention-typed entry point done; sound (interval +
   congruence); interval best for every constant divisor and on narrow
   inputs; congruence sound everywhere via the gcd rule.

   [rem_final] and the definitions it calls live in the computational
   layer ([ZIntervalCongruenceOps.v]).

   [rem_final : nbzic -> nbzic -> zic] follows the
   transfer-function convention (non-bottom args, bottom-carrying result).
   It is sound ([rem_final_sound]); a [{0}] divisor, the only empty case
   once arguments are non-bottom, gives bottom.

   The result interval is [rem_itv_envelope]. It is *best*:
   - for every nonzero constant divisor [n]
     ([rem_itv_envelope_singleton_best]). Each sign half of the dividend
     is an arithmetic progression, and [RemConstOps.hull] takes the extremes
     of its residues mod [|n|] by an [O(log |n|)] recursion, Euclid on the
     modulus ([RemConstOps.mod_walk_min], [ModWalkTheory.v]). The interval domain
     alone cannot reach it: [[0,45] cap 15Z] rem {7} is {0, 1, 2, 3},
     where [interval_rem] gives [[0,6]];
   - on [interval_narrow_divb] inputs ([rem_itv_envelope_narrow_best]),
     which [interval_rem] answers, [rem_itv_envelope_best_of_itv]
     carrying its bestness over.
   Elsewhere it is not best in general, because the congruence thins the
   operand sets out: [[5,15] cap (5 + 10Z)] rem [[7,8]] is {1, 5, 7}, hull
   [[1,7]], where [interval_rem] gives [[0,7]] and the gcd congruence is
   trivial.

   The result congruence is [rem_cong]: [(r2, gcd m2 (gcd r1 m1))],
   sound for every input pair ([rem_cong_sound], from the algebraic rule
   [rem_cong_divide]). Remaining precision work: the interval for a
   non-constant divisor, and bestness of the congruence beyond the trivial
   regimes. *)


From Stdlib Require Import ZArith Lia Zquot.
Require Import ssreflect ssrbool.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice
  AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  ZTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.RemTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.ModWalkTheory.
Require Transfer_function.ZIntervalCongruence.RemConstOps.

Open Scope Z_scope.

(** ** Z.rem transfer function.

    [Z.rem] is the truncated-division remainder: it has the sign of the
    dividend and satisfies [|Z.rem c d| < |d|] for [d <> 0]. We aim for a
    best transfer function written directly on the product, since the
    result interval depends on the input congruences and vice versa.

    This block collects the foundational arithmetic facts about [Z.rem];
    later definitions (the interval and congruence components) build on
    them. They are pure [ZArith] and make no reference to the abstract
    domains. *)

(* Note: status is in ethereal-cooking-lerdorf, session
   42c6368a-2493-47ee-9f03-55ab18b264f0. *)

(** [Z.rem] uses [|d|] as its modulus: it is invariant under the sign of
    the divisor. *)
Lemma Z_rem_abs_r (c d : Z) : Z.rem c (Z.abs d) = Z.rem c d.
Proof.
  case: (Z.le_gt_cases 0 d) => Hd.
  - by rewrite Z.abs_eq.
  - by rewrite (Z.abs_neq d ltac:(lia)) (Z.rem_opp_r c d ltac:(lia)).
Qed.

(** Sign and magnitude of [Z.rem]: a non-negative dividend yields a
    remainder in [[0, |d|)]; a non-positive dividend yields one in
    [(-|d|, 0]]. *)
Lemma Z_rem_bounds (c d : Z) : d <> 0 ->
  (0 <= c -> 0 <= Z.rem c d < Z.abs d) /\
  (c <= 0 -> - Z.abs d < Z.rem c d <= 0).
Proof.
  move=> Hd.
  have He : 0 < Z.abs d by lia.
  rewrite -Z_rem_abs_r.
  set e := Z.abs d in He *.
  have Hne : e <> 0 by lia.
  split=> Hc.
  - exact: Z.rem_bound_pos c e Hc He.
  - rewrite -(Z.opp_involutive c) (Z.rem_opp_l _ _ Hne).
    have Hb := Z.rem_bound_pos (- c) e ltac:(lia) He.
    lia.
Qed.

(** When the dividend is strictly smaller in magnitude than the divisor,
    [Z.rem] is the identity. This is what lets the divisor interval
    recognise [rem] as a no-op on a narrow dividend. *)
Lemma Z_rem_small_abs (c d : Z) : Z.abs c < Z.abs d -> Z.rem c d = c.
Proof.
  move=> Hlt.
  have He : 0 < Z.abs d by lia.
  rewrite -Z_rem_abs_r. set e := Z.abs d in He Hlt *.
  have Hne : e <> 0 by lia.
  case: (Z.le_gt_cases 0 c) => Hc.
  - apply: Z.rem_small. lia.
  - have Hs : Z.rem (-c) e = -c by apply: Z.rem_small; lia.
    by rewrite -(Z.opp_involutive c) (Z.rem_opp_l _ _ Hne) Hs.
Qed.

(** [|Z.rem c d| < |d|] for a nonzero divisor. *)
Lemma Z_rem_abs_lt (c d : Z) : d <> 0 -> Z.abs (Z.rem c d) < Z.abs d.
Proof.
  move=> Hd. have [Hpos Hneg] := Z_rem_bounds c d Hd.
  case: (Z.le_gt_cases 0 c) => Hc.
  - have := Hpos Hc. lia.
  - have := Hneg ltac:(lia). lia.
Qed.

(** [|Z.rem c d| <= |c|]: the remainder never exceeds the dividend in
    magnitude. *)
Lemma Z_rem_abs_le_l (c d : Z) : d <> 0 -> Z.abs (Z.rem c d) <= Z.abs c.
Proof.
  move=> Hd.
  case: (Z.lt_ge_cases (Z.abs c) (Z.abs d)) => Hcd.
  - rewrite (Z_rem_small_abs c d Hcd). lia.
  - have := Z_rem_abs_lt c d Hd. lia.
Qed.

(** *** Identity / narrow case.

    When every dividend value is strictly smaller in magnitude than every
    nonzero divisor value, [Z.rem] acts as the identity, so the result set
    is exactly [γ[rawzic] a2]. This is the case where the
    *divisor interval*
    certifies that [rem] is a no-op — a refinement visible only on the
    product. *)

Lemma rem_collecting_identity (a2 a1 : rawzic) :
  (exists c1, c1 ∈ γ[rawzic] a1 /\ c1 <> 0) ->
  (forall c2, c2 ∈ γ[rawzic] a2 ->
   forall c1, c1 ∈ γ[rawzic] a1 -> c1 <> 0 -> Z.abs c2 < Z.abs c1) ->
  collecting_rem
    (γ[rawzic] a2) (γ[rawzic] a1)
  ⊆⊇ γ[rawzic] a2.
Proof.
  move=> [d1 [Hd1 Hd1ne]] Hnarrow.
  apply propset_equiv_iff => x. split.
  - move=> [c2 [c1 [Hc2 [Hc1 [Hc1ne Heq]]]]].
    have Hsmall := Hnarrow c2 Hc2 c1 Hc1 Hc1ne.
    rewrite (Z_rem_small_abs c2 c1 Hsmall) in Heq.
    by rewrite -Heq.
  - move=> Hx.
    exists x, d1.
    split; [exact: Hx | split; [exact: Hd1 | split; [exact: Hd1ne |]]].
    exact: Z_rem_small_abs x d1 (Hnarrow x Hx d1 Hd1 Hd1ne).
Qed.

(** In the identity case the best result interval is just the dividend's
    interval component, which [nb_itv_is_alpha] hands over: maximal reduction
    of the dividend is the operand's carrier proof, not a hypothesis. *)
Lemma rem_itv_identity_best (x y : nbzic) :
  (exists c1, c1 ∈ γ[rawzic] (rd_car y) /\ c1 <> 0) ->
  (forall c2, c2 ∈ γ[rawzic] (rd_car x) ->
   forall c1, c1 ∈ γ[rawzic] (rd_car y) -> c1 <> 0 -> Z.abs c2 < Z.abs c1) ->
  BestAbstraction (A:=itv) (fst (rd_car x))
    (collecting_rem
       (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hne1 Hnarrow.
  have Hbest : BestAbstraction (A:=itv) (fst (rd_car x))
                 (γ[rawzic] (rd_car x))
    := is_alpha_is_best_abstraction _ _ (nb_itv_is_alpha x).
  have Heq := rem_collecting_identity (rd_car x) (rd_car y) Hne1 Hnarrow.
  apply: (best_abstraction_equiv (A:=itv) (fst (rd_car x)) _ _ Hbest).
  by symmetry.
Qed.

(** [Z.rem] in terms of [Z.quot]. *)
Lemma Z_rem_quot_eq (c n : Z) : Z.rem c n = c - n * Z.quot c n.
Proof. have := Z.quot_rem' c n. lia. Qed.

(** *** Narrow-dividend (identity) detection.

    [interval_narrow_divb (fst a2) (fst a1)] certifies, from the interval
    components alone, that every dividend value is strictly smaller in
    magnitude than every divisor value (all of which are then nonzero). On
    such inputs [Z.rem] is the identity ([Z_rem_small_abs]), so the best
    result interval is the dividend's own interval [fst a2]
    ([rem_itv_identity_best]). *)

(** [interval_narrow_divb_spec] read on the product, through
    [gamma_fst_itv]. *)
Lemma narrow_divb_spec (a2 a1 : rawzic) :
  interval_narrow_divb (fst a2) (fst a1) ->
  (forall c1, c1 ∈ γ[rawzic] a1 -> c1 <> 0) /\
  (forall c2, c2 ∈ γ[rawzic] a2 ->
   forall c1, c1 ∈ γ[rawzic] a1 -> Z.abs c2 < Z.abs c1).
Proof.
  move=> /interval_narrow_divb_spec [Hnz Hlt]. split.
  - move=> c1 /gamma_fst_itv. exact: Hnz.
  - move=> c2 /gamma_fst_itv Hc2 c1 /gamma_fst_itv. exact: Hlt.
Qed.

(** *** A constant divisor: the hull of the residues.

    With a singleton divisor [{n}], [n <> 0], the collecting set is
    [rem_set a2 n], the remainders of the dividend's members.
    [RemConstOps.hull] is its best interval ([rem_const_hull_alpha]): each
    sign half of a reduced dividend is a progression, whose residues mod
    [|n|] are a [mod_walk] ([prog_rem_hull]). *)

Lemma Z_rem_nonneg_mod (c n : Z) : n <> 0 -> 0 <= c -> Z.rem c n = c mod Z.abs n.
Proof.
  move=> Hn Hc. have HN : 0 < Z.abs n by lia.
  case: (Z.le_gt_cases 0 n) => Hs.
  - rewrite Z.abs_eq; first lia. exact: Zrem_Zmod_pos c n Hc ltac:(lia).
  - rewrite (Z.abs_neq n ltac:(lia)) -(Z.rem_opp_r c n Hn).
    exact: Zrem_Zmod_pos c (- n) Hc ltac:(lia).
Qed.

Lemma Z_rem_nonpos_mod (c n : Z) : n <> 0 -> c <= 0 -> Z.rem c n = - ((- c) mod Z.abs n).
Proof.
  move=> Hn Hc. rewrite -(Z_rem_nonneg_mod (- c) n Hn ltac:(lia)) Z.rem_opp_l //. lia.
Qed.

#[local] Definition above (l : WithTop.with_top Z) (x : Z) : Prop :=
  match l with WithTop.Top => True | WithTop.NotTop l => l <= x end.

#[local] Lemma rawzic_memE (l2 h2 : WithTop.with_top Z) (r2 m2 : Z) Hm (c : Z) :
  c ∈ γ[rawzic] ((l2, h2), exist _ (r2, m2) Hm) <-> above l2 c /\ below h2 c /\ (m2 | c - r2).
Proof.
  split.
  - move=> [Hi Hc]. unfold_set in Hc.
    move: Hi; case: l2 h2 => [|l] [|h]; unfold_set; simpl; intuition.
  - move=> [Hl [Hh Hc]]. split; last by unfold_set.
    move: Hl Hh; case: l2 h2 => [|l] [|h]; unfold_set; simpl; intuition.
Qed.

#[local] Lemma below_opp (l : WithTop.with_top Z) (x : Z) : below (bound_opp l) x <-> above l (- x).
Proof. case: l => [|l] /=; lia. Qed.

(** Reduction, in the syntactic form the hull uses: finite bounds are
    members, and a dividend across zero has a positive modulus. *)
#[local] Lemma reduced_facts (l2 h2 : WithTop.with_top Z) (r2 m2 : Z) Hm :
  MaximallyReduced (A:=rawzic) ((l2, h2), exist _ (r2, m2) Hm) ->
  (forall l, l2 = WithTop.NotTop l -> (m2 | l - r2)) /\
  (forall h, h2 = WithTop.NotTop h -> (m2 | h - r2)) /\
  (exists c, above l2 c /\ below h2 c) /\
  (m2 = 0 -> exists r, l2 = WithTop.NotTop r /\ h2 = WithTop.NotTop r).
Proof.
  move=> Hmr.
  have [z /rawzic_memE [Hzl [Hzh _]]] := rawzic_maximally_reduced_nonempty _ Hmr.
  case: (Z.eq_dec m2 0) => Hm0.
  - subst m2.
    have Hs : ZCongruence.is_singleton (exist _ (r2, 0) Hm) = Some r2 by [].
    have [-> ->] := maximally_reduced_singleton_itv _ _ _ Hmr Hs.
    split; [|split; [|split]].
    + move=> l [<-]. exists 0. lia.
    + move=> h [<-]. exists 0. lia.
    + by exists r2; rewrite /above /below; lia.
    + by exists r2.
  - have [Hbl Hbh] := maximally_reduced_bound_reduced _ _ _ _ _ Hmr ltac:(cbn [snd] in Hm; lia).
    split; [|split; [|split]].
    + by move=> l El; rewrite El in Hbl.
    + by move=> h Eh; rewrite Eh in Hbh.
    + by exists z.
    + done.
Qed.

(** The members [>= 0] of [r + m ℤ] between [lb] and [hb], when [lb] is
    negative: the progression from [r mod m], the least of them. *)
#[local] Lemma nonneg_members_prog (lb hb : WithTop.with_top Z) (r m x : Z) :
  0 < m -> above lb (-1) ->
  (0 <= x /\ above lb x /\ below hb x /\ (m | x - r)) <-> in_prog (r mod m) m hb x.
Proof.
  move=> Hm Hlb. have Hm0 : m <> 0 by lia.
  have Hr := Z.mod_pos_bound r m Hm. have Hrd := Z.div_mod r m Hm0.
  split.
  - move=> [Hx [_ [Hxh [k Hk]]]]. split; last split; last done.
    + have Hxd := Z.div_mod x m Hm0.
      have Hxm : x mod m = r mod m.
      { have -> : x = r + k * m by lia. by rewrite Z_mod_plus_full. }
      have := Z.mod_le x m Hx Hm. lia.
    + exists (k + r / m). lia.
  - move=> [Hx [[k Hk] Hxh]]. split; first lia. split.
    + case: lb Hlb => [|l] //=. lia.
    + split; first done. exists (k - r / m). lia.
Qed.

#[local] Lemma prog_start_pos (r m : Z) : 0 < m -> RemConstOps.prog_start r m = r mod m.
Proof.
  move=> Hm. rewrite /RemConstOps.prog_start.
  destruct (Sumbool.sumbool_of_bool (0 <? m)) as [H|H]; first by [].
  move/Z.ltb_ge: H. lia.
Qed.

#[local] Lemma below_start (hb : WithTop.with_top Z) (r m : Z) : 0 < m -> below hb 1 ->
  (forall h, hb = WithTop.NotTop h -> (m | h - r)) -> below hb (r mod m).
Proof.
  move=> Hm Hhb Hh. case: hb Hhb Hh => [|h] //= Hh1 Hh.
  have [k Hk] := Hh h eq_refl.
  have -> : r mod m = h mod m.
  { have -> : h = r + k * m by lia. by rewrite Z_mod_plus_full. }
  apply: Z.mod_le; lia.
Qed.

Definition rem_set (a2 : rawzic) (n : Z) : ℘ Z :=
  {[ z | exists c, c ∈ γ[rawzic] a2 /\ z = Z.rem c n ]}.

#[local] Lemma rem_hull_nonneg_alpha (l : Z) (h2 : WithTop.with_top Z) (r2 m2 n : Z) Hm
      (Hn : n <> 0) (HN : 0 < Z.abs n) :
  MaximallyReduced (A:=rawzic) ((WithTop.NotTop l, h2), exist _ (r2, m2) Hm) -> 0 <= l ->
  IsAlpha (A:=itv) (RemConstOps.hull_nonneg l m2 h2 (Z.abs n) HN)
    (rem_set ((WithTop.NotTop l, h2), exist _ (r2, m2) Hm) n).
Proof.
  move=> Hmr Hl.
  have [Hlm [_ [[z [Hzl Hzh]] _]]] := reduced_facts _ _ _ _ _ Hmr.
  have [k0 Hk0] := Hlm l eq_refl.
  have Hm0 : 0 <= m2 by cbn [snd] in Hm.
  have Hmem : forall c, c ∈ γ[rawzic] ((WithTop.NotTop l, h2), exist _ (r2, m2) Hm)
                        <-> in_prog l m2 h2 c.
  { move=> c. rewrite rawzic_memE /in_prog /above. split.
    - move=> [Hc [Hch [k Hk]]]. split; first done. split; last done. exists (k - k0). lia.
    - move=> [Hc [[k Hk] Hch]]. split; first done. split; first done. exists (k + k0). lia. }
  have Hhl : below h2 l.
  { move: Hzl Hzh. clear. rewrite /above. case: h2 => [|h] //=. lia. }
  have [Hb [[xlo [Hxlo Hvlo]] [xhi [Hxhi Hvhi]]]] := prog_rem_hull l m2 h2 (Z.abs n) HN Hl Hm0 Hhl.
  rewrite /RemConstOps.hull_nonneg. apply: is_alpha_itv_attained.
  - apply/propset_elem_of_iff. exists xlo. split; first exact/Hmem.
    by rewrite (Z_rem_nonneg_mod xlo n Hn ltac:(case: Hxlo; lia)) Hvlo.
  - apply/propset_elem_of_iff. exists xhi. split; first exact/Hmem.
    by rewrite (Z_rem_nonneg_mod xhi n Hn ltac:(case: Hxhi; lia)) Hvhi.
  - move=> c' /propset_elem_of_iff [c [/Hmem Hc ->]].
    rewrite (Z_rem_nonneg_mod c n Hn ltac:(case: Hc; lia)). exact: Hb.
Qed.

#[local] Lemma rem_hull_nonpos_alpha (l2 : WithTop.with_top Z) (h r2 m2 n : Z) Hm
      (Hn : n <> 0) (HN : 0 < Z.abs n) :
  MaximallyReduced (A:=rawzic) ((l2, WithTop.NotTop h), exist _ (r2, m2) Hm) -> h <= 0 ->
  IsAlpha (A:=itv) (RemConstOps.hull_nonpos (- h) m2 l2 (Z.abs n) HN)
    (rem_set ((l2, WithTop.NotTop h), exist _ (r2, m2) Hm) n).
Proof.
  move=> Hmr Hh.
  have [_ [Hhm [[z [Hzl Hzh]] _]]] := reduced_facts _ _ _ _ _ Hmr.
  have [k0 Hk0] := Hhm h eq_refl.
  have Hm0 : 0 <= m2 by cbn [snd] in Hm.
  have Hmem : forall c, c ∈ γ[rawzic] ((l2, WithTop.NotTop h), exist _ (r2, m2) Hm)
                        <-> in_prog (- h) m2 (bound_opp l2) (- c).
  { move=> c. rewrite rawzic_memE /in_prog below_opp Z.opp_involutive /below. split.
    - move=> [Hcl [Hc [k Hk]]]. split; first lia. split; last done. exists (k0 - k). lia.
    - move=> [Hc [[k Hk] Hcl]]. split; first done. split; first lia. exists (k0 - k). lia. }
  have Hhl : below (bound_opp l2) (- h).
  { rewrite below_opp Z.opp_involutive. move: Hzl Hzh. clear. rewrite /below.
    case: l2 => [|l] //=. lia. }
  have [Hb [[xlo [Hxlo Hvlo]] [xhi [Hxhi Hvhi]]]] :=
    prog_rem_hull (- h) m2 (bound_opp l2) (Z.abs n) HN ltac:(lia) Hm0 Hhl.
  have Hrem : forall x, in_prog (- h) m2 (bound_opp l2) x -> Z.rem (- x) n = - (x mod Z.abs n).
  { move=> x [Hx _]. rewrite (Z_rem_nonpos_mod (- x) n Hn ltac:(lia)) Z.opp_involutive //. }
  rewrite /RemConstOps.hull_nonpos. apply: is_alpha_itv_attained.
  - apply/propset_elem_of_iff. exists (- xhi).
    split; first by apply/Hmem; rewrite Z.opp_involutive.
    by rewrite Hrem // Hvhi.
  - apply/propset_elem_of_iff. exists (- xlo).
    split; first by apply/Hmem; rewrite Z.opp_involutive.
    by rewrite Hrem // Hvlo.
  - move=> c' /propset_elem_of_iff [c [/Hmem Hc ->]].
    rewrite (Z_rem_nonpos_mod c n Hn ltac:(case: Hc; lia)). have := Hb _ Hc. lia.
Qed.

#[local] Lemma rem_hull_mixed_alpha (l2 h2 : WithTop.with_top Z) (r2 m2 n : Z) Hm
      (Hn : n <> 0) (HN : 0 < Z.abs n) :
  MaximallyReduced (A:=rawzic) ((l2, h2), exist _ (r2, m2) Hm) ->
  above l2 (-1) -> below h2 1 ->
  IsAlpha (A:=itv) (RemConstOps.hull_mixed r2 m2 l2 h2 (Z.abs n) HN)
    (rem_set ((l2, h2), exist _ (r2, m2) Hm) n).
Proof.
  move=> Hmr Hl2 Hh2.
  have [Hlm [Hhm [_ Hsing]]] := reduced_facts _ _ _ _ _ Hmr.
  have Hm0 : 0 <= m2 by cbn [snd] in Hm.
  have Hmp : 0 < m2.
  { case: (Z.eq_dec m2 0) => E; last lia.
    have [r [El Eh]] := Hsing E. rewrite El in Hl2. rewrite Eh in Hh2. move: Hl2 Hh2 => /= ? ?. lia. }
  rewrite /RemConstOps.hull_mixed !prog_start_pos //.
  (* the non-negative half *)
  have Hpos : forall c, (c ∈ γ[rawzic] ((l2, h2), exist _ (r2, m2) Hm) /\ 0 <= c)
                        <-> in_prog (r2 mod m2) m2 h2 c.
  { move=> c. rewrite -(nonneg_members_prog l2 h2 r2 m2 c Hmp Hl2) rawzic_memE. tauto. }
  (* the non-positive half, mirrored *)
  have Hneg : forall c, (c ∈ γ[rawzic] ((l2, h2), exist _ (r2, m2) Hm) /\ c <= 0)
                        <-> in_prog ((- r2) mod m2) m2 (bound_opp l2) (- c).
  { have Hh2' : above (bound_opp h2) (-1)
      by move: Hh2; clear; case: h2 => [|h] /=; lia.
    move=> c.
    rewrite -(nonneg_members_prog (bound_opp h2) (bound_opp l2) (- r2) m2 (- c) Hmp Hh2')
            rawzic_memE below_opp Z.opp_involutive.
    clear Hlm Hhm Hmr Hsing Hpos Hl2 Hh2 Hh2'. rewrite /above /below.
    have -> : (m2 | - c - - r2) <-> (m2 | c - r2)
      by split=> -[k Hk]; exists (- k); lia.
    case: l2 h2 => [|l] [|h] /=; intuition lia. }
  have Hxs : below h2 (r2 mod m2) by apply: below_start.
  have Hys : below (bound_opp l2) ((- r2) mod m2).
  { apply: below_start => //.
    - rewrite below_opp. move: Hl2. clear. case: l2 => [|l] /=; lia.
    - move=> h E. move: E Hlm. clear. case: l2 => [|l] //= [<-] Hlm.
      have [k Hk] := Hlm l eq_refl. exists (- k). lia. }
  have Hx0 : 0 <= r2 mod m2 by have := Z.mod_pos_bound r2 m2 Hmp; lia.
  have Hy0 : 0 <= (- r2) mod m2 by have := Z.mod_pos_bound (- r2) m2 Hmp; lia.
  have [Hbp [_ [xp [Hxp Hvp]]]] := prog_rem_hull _ m2 h2 (Z.abs n) HN Hx0 Hm0 Hxs.
  have [Hbn [_ [xn [Hxn Hvn]]]] := prog_rem_hull _ m2 (bound_opp l2) (Z.abs n) HN Hy0 Hm0 Hys.
  have Hnn : forall x, 0 <= x mod Z.abs n by move=> x; have := Z.mod_pos_bound x _ HN; lia.
  apply: is_alpha_itv_attained.
  - apply/propset_elem_of_iff. exists (- xn).
    have [Hmn Hle] : - xn ∈ γ[rawzic] ((l2, h2), exist _ (r2, m2) Hm) /\ - xn <= 0
      by apply/Hneg; rewrite Z.opp_involutive.
    split; first done.
    by rewrite (Z_rem_nonpos_mod _ _ Hn Hle) Z.opp_involutive Hvn.
  - apply/propset_elem_of_iff. exists xp.
    have [Hmp' Hle] := proj2 (Hpos xp) Hxp.
    split; first done.
    by rewrite (Z_rem_nonneg_mod _ _ Hn Hle) Hvp.
  - move=> c' /propset_elem_of_iff [c [Hc ->]].
    case: (Z.le_gt_cases 0 c) => Hc0.
    + have := Hbp c (proj1 (Hpos c) (conj Hc Hc0)).
      have := Hnn xn. have := Hnn c. rewrite (Z_rem_nonneg_mod _ _ Hn Hc0). lia.
    + have Hc0' : c <= 0 by lia.
      have := Hbn (- c) (proj1 (Hneg c) (conj Hc Hc0')).
      have := Hnn xp. have := Hnn (- c). rewrite (Z_rem_nonpos_mod _ _ Hn Hc0'). lia.
Qed.

Lemma rem_const_hull_alpha (a2 : rawzic) (n : Z) (Hn : n <> 0) (HN : 0 < Z.abs n) :
  MaximallyReduced (A:=rawzic) a2 ->
  IsAlpha (A:=itv) (RemConstOps.hull a2 (Z.abs n) HN) (rem_set a2 n).
Proof.
  case: a2 => [[l2 h2] [[r2 m2] Hm]] Hmr. rewrite /RemConstOps.hull /=.
  have Hbelow : above l2 (-1) ->
    IsAlpha (A:=itv) (RemConstOps.hull_below r2 m2 l2 h2 (Z.abs n) HN)
      (rem_set ((l2, h2), exist _ (r2, m2) Hm) n).
  { move=> Hl. rewrite /RemConstOps.hull_below.
    case: h2 Hmr => [|h] Hmr; first exact: rem_hull_mixed_alpha.
    case: (Z.leb_spec h 0) => Hh; first exact: rem_hull_nonpos_alpha.
    apply: rem_hull_mixed_alpha => //=. lia. }
  case: l2 Hmr Hbelow => [|l] Hmr Hbelow; first exact: Hbelow.
  case: (Z.leb_spec 0 l) => Hl; first exact: rem_hull_nonneg_alpha.
  apply: Hbelow => /=. lia.
Qed.

Lemma rem_collecting_singleton (a2 a1 : rawzic) (n : Z) :
  n <> 0 -> (forall c1, c1 ∈ γ[rawzic] a1 -> c1 = n) -> n ∈ γ[rawzic] a1 ->
  collecting_rem (γ[rawzic] a2) (γ[rawzic] a1) ⊆⊇ rem_set a2 n.
Proof.
  move=> Hn Hconst Hn1. apply propset_equiv_iff => z. split.
  - move=> [c2 [c1 [Hc2 [Hc1 [_ <-]]]]]. apply/propset_elem_of_iff.
    exists c2. by rewrite (Hconst c1 Hc1).
  - move=> /propset_elem_of_iff [c2 [Hc2 ->]]. by exists c2, n.
Qed.

(** Soundness of the envelope on a reduced dividend: [RemConstOps.hull]
    reads its bounds as members. *)
Lemma rem_itv_envelope_sound (x : nbzic) (a1 : rawzic) (H1 : non_bottom (fst a1)) :
  Overapproximates (A:=itv) (rem_itv_envelope (rd_car x) a1 H1)
    (collecting_rem (γ[rawzic] (rd_car x)) (γ[rawzic] a1)).
Proof.
  rewrite /rem_itv_envelope.
  case Hs: (ZInterval.is_singleton (fst a1)) => [n|].
  - have Hconst := is_singleton_sound a1 n Hs.
    case: (Z.eq_dec n 0) => Hn.
    + move=> c [c2 [c1 [_ [Hc1 [Hne _]]]]]. exfalso. apply: Hne. by rewrite (Hconst c1 Hc1).
    + move=> c [c2 [c1 [Hc2 [Hc1 [_ <-]]]]].
      apply: (is_alpha_overapproximates _ _
                (rem_const_hull_alpha _ n Hn _ (nb_maximally_reduced x))).
      apply/propset_elem_of_iff. exists c2. by rewrite (Hconst c1 Hc1).
  - have Hsub : collecting_rem (γ[rawzic] (rd_car x)) (γ[rawzic] a1) ⊆
                collecting_rem (γ[itv] (fst (rd_car x))) (γ[itv] (fst a1)).
    { apply: collecting_binary_forward_partial_mono => c Hc; exact: gamma_fst_itv. }
    move=> c Hc. exact: (interval_rem_sound _ (exist _ _ H1) c (Hsub c Hc)).
Qed.

(** With a constant divisor the envelope is the *best* interval, whatever
    the dividend: the case the interval domain alone cannot reach, since
    the dividend's congruence thins out its residues. *)
Lemma rem_itv_envelope_singleton_best (x y : nbzic) (n : Z) :
  ZInterval.is_singleton (fst (rd_car y)) = Some n -> n <> 0 ->
  BestAbstraction (A:=itv)
    (rem_itv_envelope (rd_car x) (rd_car y) (nb_itv_non_bottom y))
    (collecting_rem (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hs Hn.
  have Hconst := is_singleton_sound (rd_car y) n Hs.
  have [c1 Hc1] := nb_nonempty y.
  have Hn1 : n ∈ γ[rawzic] (rd_car y) by rewrite -(Hconst c1 Hc1).
  rewrite /rem_itv_envelope Hs. case: (Z.eq_dec n 0) => // Hn'.
  rewrite (rem_collecting_singleton _ _ n Hn' Hconst Hn1).
  apply/is_alpha_iff_best_abstraction.
  exact: rem_const_hull_alpha _ n Hn' _ (nb_maximally_reduced x).
Qed.

(** Flagship: the reduced dividend [[3,93] ∩ (3 + 10ℤ)] with the constant
    divisor [{10}] is the point [[3,3]], where the interval domain alone
    gives [[0,9]]. *)
Example rem_itv_envelope_flagship :
  rem_itv_envelope ((WithTop.NotTop 3, WithTop.NotTop 93), mk_cong 3 10 ltac:(lia))
                   ((WithTop.NotTop 10, WithTop.NotTop 10), ZCongruence.singleton 10)
                   ltac:(cbn; lia)
  = (WithTop.NotTop 3, WithTop.NotTop 3).
Proof. by vm_compute. Qed.

(** Not only a point: [{5, 15} rem 7 = {5, 1}], and [{0, 15, 30, 45} rem 7]
    is [{0, 1, 2, 3}], where the interval domain gives [[0,6]] for both. *)
Example rem_itv_envelope_two_points :
  rem_itv_envelope ((WithTop.NotTop 5, WithTop.NotTop 15), mk_cong 5 10 ltac:(lia))
                   ((WithTop.NotTop 7, WithTop.NotTop 7), ZCongruence.singleton 7)
                   ltac:(cbn; lia)
  = (WithTop.NotTop 1, WithTop.NotTop 5).
Proof. by vm_compute. Qed.

Example rem_itv_envelope_walk :
  rem_itv_envelope ((WithTop.NotTop 0, WithTop.NotTop 45), mk_cong 0 15 ltac:(lia))
                   ((WithTop.NotTop 7, WithTop.NotTop 7), ZCongruence.singleton 7)
                   ltac:(cbn; lia)
  = (WithTop.NotTop 0, WithTop.NotTop 3).
Proof. by vm_compute. Qed.

(** The envelope is best wherever the interval domain's [Z.rem] is best on
    the interval components and the product's best interval [i] stays sound
    for their (larger) collecting set: [interval_rem] is then below [i]. *)
Lemma rem_itv_envelope_best_of_itv (x y : nbzic) (i : interval) :
  rem_fuel_suffices (fst (rd_car x)) (fst (rd_car y)) ->
  (exists c1, c1 ∈ γ[rawzic] (rd_car y) /\ c1 <> 0) ->
  BestAbstraction (A:=itv) i
    (collecting_rem (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))) ->
  Overapproximates (A:=itv) i
    (collecting_rem (γ[itv] (fst (rd_car x))) (γ[itv] (fst (rd_car y)))) ->
  BestAbstraction (A:=itv)
    (rem_itv_envelope (rd_car x) (rd_car y) (nb_itv_non_bottom y))
    (collecting_rem (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hcov [c1 [Hc1 Hc10]] Hbest Hsound.
  case Hs: (ZInterval.is_singleton (fst (rd_car y))) => [n|].
  { apply: (rem_itv_envelope_singleton_best x y n Hs) => En.
    by apply: Hc10; rewrite (is_singleton_sound _ n Hs c1 Hc1). }
  apply: (best_abstraction_below Hbest); last exact: rem_itv_envelope_sound.
  rewrite /rem_itv_envelope Hs.
  have Hwit : exists c1, c1 ∈ γ[itv] (fst (rd_car y)) /\ c1 <> 0
    by exists c1; split; [exact: gamma_fst_itv |].
  move: (interval_rem_best_itv (fst (rd_car x)) (exist _ _ (nb_itv_non_bottom y))
           (nb_itv_non_bottom x) Hwit Hcov).
  by move=> /best_abstraction_iff [_]; apply.
Qed.

(** On a narrow input the envelope is the dividend's interval, the *best*
    interval by [rem_itv_identity_best]: [interval_rem] sees the same
    identity on the interval components, whatever the divisor's width. *)
Lemma rem_itv_envelope_narrow_best (x y : nbzic) :
  interval_narrow_divb (fst (rd_car x)) (fst (rd_car y)) ->
  BestAbstraction (A:=itv)
    (rem_itv_envelope (rd_car x) (rd_car y) (nb_itv_non_bottom y))
    (collecting_rem
       (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hnb.
  have [c1 Hc1] := nb_nonempty y.
  have [Hnz Hnarrow] := narrow_divb_spec (rd_car x) (rd_car y) Hnb.
  have [_ Hlt] := interval_narrow_divb_spec _ _ Hnb.
  apply: (rem_itv_envelope_best_of_itv x y (fst (rd_car x))).
  - by apply/orP; right.
  - by exists c1; split; [ | exact: Hnz].
  - apply: rem_itv_identity_best.
    + by exists c1; split; [ | exact: Hnz].
    + move=> c2 Hc2 d1 Hd1 _. exact: Hnarrow.
  - move=> c [c2 [d1 [Hc2 [Hd1 [_ <-]]]]].
    by rewrite Z_rem_small_abs //; exact: Hlt c2 Hc2 d1 Hd1.
Qed.

(** ** [rem] on the convention-compliant signature.

    Per the transfer-function convention, [rem] takes *non-bottom*
    arguments ([nbzic]) and returns a *bottom-carrying* result
    ([zic]), because [rem] of two non-empty sets can still be empty
    — namely when the divisor concretizes to [{0}] (no valid divisor
    under the partial [d <> 0] semantics).

    No test for the empty case: a [{0}] divisor has two γ-empty sign
    halves, so [interval_rem] already returns bottom, and [reduce_zic]
    lands it in [zic].

    PRECISION STATUS: the interval is [rem_itv_envelope] (see the header),
    and the congruence [rem_cong], the gcd rule. *)

(** *** Result congruence.

    Algebraic fact (sign-independent, arbitrary divisor): writing the
    dividend congruence [(r2, m2)] and the divisor congruence [(r1, m1)],

      [Z.rem c2 c1 ≡ r2  (mod gcd m2 (gcd r1 m1))].

    Indeed [Z.rem c2 c1 = c2 - c1 * Z.quot c2 c1]; the modulus divides
    [m2], hence [c2 ≡ r2]; and it divides [gcd r1 m1], hence every divisor
    value [c1 = r1 + k*m1], hence the subtracted multiple. This yields a
    *sound* result congruence for every input pair (the argument does not
    even need [c1 <> 0]), replacing the old placeholder [(0,1)]. When
    [gcd m2 (gcd r1 m1) = 1] the result congruence is all of ℤ — which is
    then genuinely the most precise congruence, not a loss. *)

(** The flagship dividend [≡ 3 (mod 10)] with divisor the constant [10]
    (as a congruence, [(10, 0)]): the result congruence is [≡ 3 (mod 10)],
    since [gcd(10, gcd(10, 0)) = 10]. *)
Example rem_cong_flagship :
  proj1_sig (rem_cong (mk_cong 3 10 ltac:(lia)) (ZCongruence.singleton 10)) = (3, 10).
Proof. by vm_compute. Qed.

Lemma rem_cong_divide (r2 m2 r1 m1 c2 c1 : Z) :
  (m2 | c2 - r2) -> (m1 | c1 - r1) ->
  (Z.gcd m2 (Z.gcd r1 m1) | Z.rem c2 c1 - r2).
Proof.
  move=> [k2 Hk2] [k1 Hk1].
  have Hg_m2 : (Z.gcd m2 (Z.gcd r1 m1) | m2) := Z.gcd_divide_l _ _.
  have Hg_r1 : (Z.gcd m2 (Z.gcd r1 m1) | r1).
  { apply: (Z.divide_trans _ (Z.gcd r1 m1)).
    - exact: Z.gcd_divide_r.
    - exact: Z.gcd_divide_l. }
  have Hg_m1 : (Z.gcd m2 (Z.gcd r1 m1) | m1).
  { apply: (Z.divide_trans _ (Z.gcd r1 m1)).
    - exact: Z.gcd_divide_r.
    - exact: Z.gcd_divide_r. }
  have -> : Z.rem c2 c1 - r2 = k2 * m2 - c1 * Z.quot c2 c1
    by rewrite Z_rem_quot_eq; lia.
  apply: Z.divide_sub_r.
  - by apply: Z.divide_mul_r.
  - apply: Z.divide_mul_l.
    have -> : c1 = r1 + k1 * m1 by lia.
    apply: Z.divide_add_r => //.
    by apply: Z.divide_mul_r.
Qed.

(** Soundness of the result congruence, at the product level: for any
    concrete pair drawn from the operands' concretizations, the remainder
    lies in the class computed by [rem_cong]. *)
Lemma rem_cong_sound (a2 a1 : rawzic) (c2 c1 : Z) :
  c2 ∈ γ[rawzic] a2 -> c1 ∈ γ[rawzic] a1 ->
  Z.rem c2 c1 ∈ γ[cong] (rem_cong (snd a2) (snd a1)).
Proof.
  case: a2 => [i2 [[r2 m2] Hm2ge]]; case: a1 => [i1 [[r1 m1] Hm1ge]].
  move=> [_ Hc2] [_ Hc1] /=.
  unfold_set in Hc2. unfold_set in Hc1. unfold_set.
  exact: rem_cong_divide.
Qed.

Lemma rem_final_sound (x y : nbzic) :
  Overapproximates (A:=zic) (rem_final x y)
    (collecting_rem
       (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> c Hc. rewrite !nb_gamma_car in Hc.
  have [_ Hsub] := reduce_zic_gamma (rem_raw (rd_car x) (rd_car y) (nb_itv_non_bottom y)).
  apply: (Hsub c). split.
  - exact: rem_itv_envelope_sound x (rd_car y) _ c Hc.
  - move: Hc => [c2 [c1 [Hc2 [Hc1 [_ <-]]]]].
    exact: rem_cong_sound (rd_car x) (rd_car y) c2 c1 Hc2 Hc1.
Qed.
