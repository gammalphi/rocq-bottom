(* ShiftBackwardTheory.v - Backward [Z.shiftl] and [Z.shiftr] on the
   interval × congruence product ([impl_backward_zic_shiftl],
   [impl_backward_zic_shiftr]).

   STATUS:
   - sound ([impl_backward_zic_{shiftl,shiftr}_overapproximation]);
   - at least as precise as the interval step lifted
     ([impl_backward_zic_{shiftl,shiftr}_le_lift]);
   - [shiftl] exact against a singleton count in range
     ([impl_backward_zic_shiftl_exact_at_count]);
   - against a count set of either sign, the class best in congruence for
     up to [shift_count_fuel + 1] counts a side ([shiftl_class_best],
     [shiftr_class_best]). *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
From FastExtraction Require Import Fuel.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.DivTheory
  Transfer_function.ZCongruence.TimesProgressionTheory
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZInterval.BackwardInterfaceTheory
  Transfer_function.ZInterval.BackwardShiftOps
  Transfer_function.ZInterval.ShiftBackwardTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory
  Transfer_function.ZIntervalCongruence.MulBackwardTheory
  Transfer_function.ZIntervalCongruence.ShiftTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps.
Require BackwardTheory.

Import ZIntervalCongruenceBackwardOps.Private.

Open Scope Z_scope.

(** * [Z.shiftl]. *)

Notation Ll := (collecting_binary_backward_left Z.shiftl).
Notation Rl := (collecting_binary_backward_right Z.shiftl).

Notation cmod a := (snd (` (snd (@proj1_sig ZIntervalCongruence.t _ a)))).

(** The counts [e + m·t], [0 <= t], [max 1 m · t <= k], are
    [[e, e + k] ∩ (e + mℤ)]. *)
Notation in_counts e m k n := (e <= n <= e + k /\ (m | n - e)).

Lemma countsE (e m k n : Z) : 0 <= m ->
  (exists t, 0 <= t /\ Z.max 1 m * t <= k /\ n = e + m * t) <-> in_counts e m k n.
Proof.
  move=> Hm. split=> [[t [Ht [Htk ->]]]|[Hn [t Et]]].
  - split; last by exists t; lia. nia.
  - case: (Z.eq_dec m 0) => [E0|Hnz].
    + exists 0. rewrite E0 in Et. lia.
    + exists t. have -> : Z.max 1 m = m by lia. nia.
Qed.

(** A count is in [[l1, h1] ∩ (l1 + m1ℤ)]: [l1] is a member, the
    reducedness spent ([count_min_witness_cong]). *)
Lemma count_set_decomp (a1 : nbzic) (l1 h1 n : Z) :
  fst (nb_car a1) = (WithTop.NotTop l1, WithTop.NotTop h1) -> n ∈ γ[nbzic] a1 ->
  in_counts l1 (cmod a1) (h1 - l1) n.
Proof.
  move=> Ei Hn.
  have Hw := count_min_witness_low (nb_car a1) l1 (WithTop.NotTop h1) Ei.
  have [t Et] := count_min_witness_cong (nb_car a1) l1 n (nb_maximally_reduced a1) Hw
                   ltac:(by rewrite -nb_gamma_car).
  move: Hn. rewrite nb_gamma_car => /rawzic_gammaE [Hi _]. rewrite Ei in Hi. move: Hi => [Hlo Hhi].
  have Hln : l1 <= n by exact: Hlo.
  have Hnh : n <= h1 by exact: Hhi.
  split; first lia. by exists t.
Qed.

Lemma pow2_progression (l1 m1 t : Z) (Hl : 0 <= l1 <= shiftl_alloc_limit) (Hm : 0 <= m1 <= shiftl_alloc_limit) :
  0 <= t ->
  ZInBits.pow2 (ZInBits.of_Z l1 (shift_count_to_int l1 Hl))
  * ZInBits.pow2 (ZInBits.of_Z m1 (shift_count_to_int m1 Hm)) ^ t = 2 ^ (l1 + m1 * t).
Proof.
  move=> Ht. rewrite !ZInBits.pow2_of_Z -Z.pow_mul_r -?Z.pow_add_r; nia.
Qed.

(** * The class steps. *)

(** Non-negative counts [e + m1·t], [max 1 m1 · t <= k], shifting by [f]. *)
Notation count_set f c2 c0 e m1 k :=
  {[ x | x ∈ γ[cong] c2 /\ exists t, 0 <= t /\ Z.max 1 m1 * t <= k /\ f x (e + m1 * t) ∈ γ[cong] c0 ]}.

Lemma shiftl_nonneg_class_sound (c2 c0 : zcongruence) (e k m1 : Z) Hm :
  count_set Z.shiftl c2 c0 e m1 k ⊆ γ[WithBottom.ad cong] (shiftl_nonneg_class c2 c0 (e, k) m1 Hm).
Proof.
  move=> x [Hx [t [Ht [Htk H]]]]. rewrite /shiftl_nonneg_class.
  case: (Sumbool.sumbool_of_bool _) => He //. case: (scan_fits _ _ _) => //.
  have Hn : 0 <= e + m1 * t
    by move: (ZIntervalCongruenceOps.count_in_range e He) Hm => [? _] [? _]; nia.
  apply: cong_times_progression_preimage_sound; first lia. split=> //. exists t. do 2 (split=> //).
  by rewrite pow2_progression // -Z.shiftl_mul_pow2.
Qed.

Lemma shiftr_nonneg_class_sound (c2 c0 : zcongruence) (e k m1 : Z) Hm :
  count_set Z.shiftr c2 c0 e m1 k ⊆ γ[WithBottom.ad cong] (shiftr_nonneg_class c2 c0 (e, k) m1 Hm).
Proof.
  move=> x [Hx [t [Ht [Htk H]]]]. rewrite /shiftr_nonneg_class.
  case: (Sumbool.sumbool_of_bool _) => He //. case: (scan_fits _ _ _) => //.
  have Hn : 0 <= e + m1 * t
    by move: (ZIntervalCongruenceOps.count_in_range e He) Hm => [? _] [? _]; nia.
  apply: cong_div_progression_preimage_sound; first lia. split=> //. exists t. do 2 (split=> //).
  by rewrite pow2_progression // -Z.shiftr_div_pow2.
Qed.

(** The operands shifted by [f] into [γ c0] by some count of [N]. *)
Definition shift_set (f : Z -> Z -> Z) (c2 c0 : zcongruence) (N : Z -> Prop) : ℘ Z :=
  {[ x | x ∈ γ[cong] c2 /\ exists n, N n /\ f x n ∈ γ[cong] c0 ]}.

Lemma count_set_shift_set (f : Z -> Z -> Z) (c2 c0 : zcongruence) (e m k : Z) : 0 <= m ->
  count_set f c2 c0 e m k ⊆⊇ shift_set f c2 c0 (fun n => in_counts e m k n).
Proof.
  move=> Hm. apply/propset_equiv_iff => x. split=> -[Hx H]; split=> //.
  - move: H => [t [Ht [Htk H]]]. exists (e + m * t). split=> //. apply/countsE; first done. by exists t.
  - move: H => [n [/(countsE _ _ _ _ Hm) [t [Ht [Htk ->]]] H]]. by exists t.
Qed.

(** Counts cut as [N n <-> Nn (-n) \/ Np n] cut the set, the [Nn] side
    shifting by [g], [f x n = g x (-n)]. *)
Lemma shift_set_split (f g : Z -> Z -> Z) (Hfg : forall x n, f x n = g x (- n))
    (c2 c0 : zcongruence) (N Nn Np : Z -> Prop) :
  (forall n, N n <-> Nn (- n) \/ Np n) ->
  shift_set f c2 c0 N ⊆⊇ shift_set g c2 c0 Nn ∪ shift_set f c2 c0 Np.
Proof.
  move=> HN. apply/propset_equiv_iff => x. split.
  - move=> [Hx [n [/HN [Hn|Hn] H]]]; [left|right]; split=> //; [exists (- n)|exists n].
    + by rewrite -Hfg.
    + done.
  - move=> [[Hx [n [Hn H]]]|[Hx [n [Hn H]]]]; split=> //; [exists (- n)|exists n].
    + rewrite Hfg Z.opp_involutive. split=> //. apply/HN. left. by rewrite Z.opp_involutive.
    + split=> //. apply/HN. by right.
Qed.

Lemma top_count_below_spec (l1 m1 c : Z) (Hm : 0 <= m1) :
  l1 <= c ->
  let hn := top_count_below l1 m1 c Hm in
  l1 <= hn <= c /\ (m1 | hn - l1) /\ (0 < m1 -> c < hn + m1).
Proof.
  move=> Hl. rewrite /top_count_below /mod_positive.
  case: (Sumbool.sumbool_of_bool (m1 =? 0)) => [/Z.eqb_eq ->|/Z.eqb_neq Hnz].
  - split; first lia. split; last lia. exists 0. lia.
  - have Hb := Z.mod_pos_bound (c - l1) m1 ltac:(lia).
    have Hd := Z.div_mod (c - l1) m1 ltac:(lia).
    have Hq : 0 <= (c - l1) / m1 by apply: Z.div_pos; lia.
    split; first lia. split; last lia. exists ((c - l1) / m1). lia.
Qed.

(** Two residues equal modulo [m] give the same class. *)
#[local] Lemma divide_rebase (m a b n : Z) : (m | b - a) -> (m | n - a) <-> (m | n - b).
Proof.
  move=> H. have -> : n - a = (n - b) + (b - a) by lia.
  split=> Hn; last exact: Z.divide_add_r.
  have -> : n - b = (n - b + (b - a)) - (b - a) by lia. exact: Z.divide_sub_r.
Qed.

(** The counts of one side of [count_split]. *)
Definition side_counts (m1 : Z) (r : option (Z * Z)) (n : Z) : Prop :=
  match r with
  | None => False
  | Some (e, k) => in_counts e m1 k n
  end.

(** [count_split] partitions the counts exactly, the negative ones by their
    magnitudes; each side's counts [[e, e + k]] lie in [[0, max(-l1, h1)]],
    with span [k] at most [h1 - l1]. *)
Lemma count_split_spec (l1 h1 m1 : Z) (Hm : 0 <= m1) :
  l1 <= h1 ->
  let '(neg, pos) := count_split l1 h1 m1 Hm in
  (forall n, in_counts l1 m1 (h1 - l1) n <-> side_counts m1 neg (- n) \/ side_counts m1 pos n) /\
  (forall e k, neg = Some (e, k) -> 0 <= e /\ 0 <= k <= h1 - l1 /\ e + k <= - l1) /\
  (forall e k, pos = Some (e, k) -> 0 <= e /\ 0 <= k <= h1 - l1 /\ e + k <= h1).
Proof.
  move=> Hlh. rewrite /count_split.
  case: (Z.leb_spec 0 l1) => Hl /=.
  - split; last by split=> e k // [<- <-]; lia.
    move=> n. split=> [H|[[]|H]] //. by right.
  - have Hc : l1 <= Z.min h1 (-1) by lia.
    have := top_count_below_spec l1 m1 _ Hm Hc.
    set hn := top_count_below _ _ _ _ => -[Hhn [Dhn Hnext]].
    have D n : (m1 | n - l1) <-> (m1 | n - hn) by apply: divide_rebase.
    have Dp n : (m1 | n - (hn + m1)) <-> (m1 | n - hn).
    { apply: divide_rebase. have -> : hn - (hn + m1) = - m1 by lia. exact/Z.divide_opp_r/Z.divide_refl. }
    have Dn n : (m1 | - n - - hn) <-> (m1 | n - hn).
    { have -> : - n - - hn = - (n - hn) by lia. exact: Z.divide_opp_r. }
    (* A count past [hn] is at least a period past it. *)
    have Far n : (m1 | n - hn) -> hn < n -> 0 < m1 /\ hn + m1 <= n.
    { move=> Hd Hn. case: (Z.eq_dec m1 0) => [E0|Ne].
      - rewrite E0 in Hd. move: Hd => /Z.divide_0_l. lia.
      - have := Z.divide_pos_le m1 (n - hn) ltac:(lia) Hd. lia. }
    split; [|split].
    + move=> n. rewrite D /side_counts Dn.
      case E: (_ && _).
      * move/andP: E => [/Z.leb_le H0 /Z.leb_le H1]. rewrite Dp.
        split=> [[Hr Hd]|[[Hr Hd]|[Hr Hd]]]; last 2 first.
        -- split=> //. lia.
        -- split=> //. lia.
        -- have := Far n Hd. case: (Z.ltb_spec n 0) => Hn; [left|right]; split=> //; lia.
      * have Hno : ~ (0 <= hn + m1 <= h1) by move=> [/Z.leb_le H0 /Z.leb_le H1]; rewrite H0 H1 in E.
        split=> [[Hr Hd]|[[Hr Hd]|[]]].
        -- left. have := Far n Hd. split=> //. lia.
        -- split=> //. lia.
    + move=> e k [<- <-]. lia.
    + move=> e k. case: (_ && _) /andP => [[/Z.leb_le H0 /Z.leb_le H1]|_] // [<- <-]. lia.
Qed.

(** Joining the classes of [count_split]'s sides. *)
Definition split_class (F G : Z * Z -> WithBottom.with_bottom zcongruence)
    (s : option (Z * Z) * option (Z * Z)) : WithBottom.with_bottom zcongruence :=
  match s with
  | (None, None) => WithBottom.Bot
  | (Some rn, None) => G rn
  | (None, Some rp) => F rp
  | (Some rn, Some rp) => WithBottom.join cong_join (G rn) (F rp)
  end.

Section SplitClass.
  Variables (f g : Z -> Z -> Z) (Hfg : forall x n, f x n = g x (- n)).
  Variables (c2 c0 : zcongruence) (m1 : Z) (Hm : 0 <= m1).
  Variables (F G : Z * Z -> WithBottom.with_bottom zcongruence).

  Notation side h r := (shift_set h c2 c0 (side_counts m1 r)).

  Lemma side_None (h : Z -> Z -> Z) : side h None ⊆⊇ ∅.
  Proof using. by split=> // x [_ [n [[] _]]]. Qed.

  Lemma side_Some (h : Z -> Z -> Z) (e k : Z) : side h (Some (e, k)) ⊆⊇ count_set h c2 c0 e m1 k.
  Proof using Hm. symmetry. exact: count_set_shift_set. Qed.

  (** The count set is the union of [count_split]'s sides. *)
  Lemma count_set_split (l1 h1 : Z) :
    l1 <= h1 ->
    let '(neg, pos) := count_split l1 h1 m1 Hm in
    count_set f c2 c0 l1 m1 (h1 - l1) ⊆⊇ side g neg ∪ side f pos.
  Proof using Hfg.
    move=> Hlh. have := count_split_spec l1 h1 m1 Hm Hlh.
    case: (count_split _ _ _ _) => neg pos [HN _].
    rewrite count_set_shift_set //. exact: shift_set_split.
  Qed.

  Lemma split_class_sound (l1 h1 : Z) :
    (forall e k, count_set f c2 c0 e m1 k ⊆ γ[WithBottom.ad cong] (F (e, k))) ->
    (forall e k, count_set g c2 c0 e m1 k ⊆ γ[WithBottom.ad cong] (G (e, k))) ->
    count_set f c2 c0 l1 m1 (h1 - l1) ⊆ γ[WithBottom.ad cong] (split_class F G (count_split l1 h1 m1 Hm)).
  Proof using Hfg.
    move=> HF HG x Hx.
    have Hlh : l1 <= h1 by move: Hx => [_ [t [Ht [Htk _]]]]; nia.
    have := count_set_split l1 h1 Hlh.
    case: (count_split _ _ _ _) => [[[en kn]|] [[ep kp]|]];
      rewrite ?side_None ?side_Some => /propset_equiv_iff E; move: Hx => /E [H|H] //=.
    - exact/(WithBottom.join_sub_l cong)/HG.
    - exact/(WithBottom.join_sub_r cong)/HF.
    - exact: HG.
    - exact: HF.
  Qed.

  Lemma split_class_best (l1 h1 : Z) :
    l1 <= h1 ->
    (forall e k, 0 <= e -> 0 <= k <= h1 - l1 -> e + k <= Z.max (- l1) h1 ->
       BestAbstraction (A:=WithBottom.ad cong) (F (e, k)) (count_set f c2 c0 e m1 k)) ->
    (forall e k, 0 <= e -> 0 <= k <= h1 - l1 -> e + k <= Z.max (- l1) h1 ->
       BestAbstraction (A:=WithBottom.ad cong) (G (e, k)) (count_set g c2 c0 e m1 k)) ->
    BestAbstraction (A:=WithBottom.ad cong) (split_class F G (count_split l1 h1 m1 Hm))
      (count_set f c2 c0 l1 m1 (h1 - l1)).
  Proof using Hfg.
    move=> Hlh HF HG.
    have := count_set_split l1 h1 Hlh. have := count_split_spec l1 h1 m1 Hm Hlh.
    case: (count_split _ _ _ _) => [[[en kn]|] [[ep kp]|]] [_ [Hn Hp]] E;
      rewrite ?side_None ?side_Some in E; apply: (best_abstraction_equiv _ _ _ _ (symmetry E)).
    - have [? [? ?]] := Hn _ _ erefl. have [? [? ?]] := Hp _ _ erefl.
      apply: (WithBottom.join_best cong); [apply: HG|apply: HF]; lia.
    - have [? [? ?]] := Hn _ _ erefl. rewrite propset_union_empty_r. apply: HG; lia.
    - have [? [? ?]] := Hp _ _ erefl. rewrite propset_union_empty_l. apply: HF; lia.
    - rewrite propset_union_empty_l. exact: WithBottom.BestAbstraction_Bot.
  Qed.
End SplitClass.

Lemma shift_count_span_E : shift_count_span = Z.of_nat shift_count_fuel + 1.
Proof. rewrite /shift_count_span /shift_count_fuel; lia. Qed.

Lemma shiftl_nonneg_class_best (c2 c0 : zcongruence) (e k m1 : Z) Hm :
  0 <= e -> 0 <= k < Z.max 1 m1 * shift_count_span -> e + k <= shiftl_alloc_limit ->
  BestAbstraction (A:=WithBottom.ad cong) (shiftl_nonneg_class c2 c0 (e, k) m1 Hm)
    (count_set Z.shiftl c2 c0 e m1 k).
Proof.
  move=> He Hk Hc. rewrite /shiftl_nonneg_class.
  case: (Sumbool.sumbool_of_bool _) => He'; last by move: He' => /andP []; split; apply/Z.leb_le; lia.
  have -> : scan_fits e k (Z.max 1 m1) by apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; lia.
  rewrite shift_count_span_E in Hk.
  apply: (best_abstraction_equiv _ (progression_preimage c2 c0 _ _ k (Z.max 1 m1))).
  { apply: cong_times_progression_preimage_best; lia. }
  have E x t : 0 <= t ->
    x * (ZInBits.pow2
           (ZInBits.of_Z e (shift_count_to_int e
              (ZIntervalCongruenceOps.count_in_range e He')))
                              * ZInBits.pow2 (ZInBits.of_Z m1 (shift_count_to_int m1 Hm)) ^ t) = Z.shiftl x (e + m1 * t).
  { move=> Ht. rewrite pow2_progression // Z.shiftl_mul_pow2 //. move: Hm => [? _]; nia. }
  apply/propset_equiv_iff => x.
  split=> -[Hx [t [Ht [Htk H]]]]; split=> //; exists t; do 2 (split=> //); by rewrite ?E // -?E.
Qed.

Lemma shiftr_nonneg_class_best (c2 c0 : zcongruence) (e k m1 : Z) Hm :
  0 <= e -> 0 <= k < Z.max 1 m1 * shift_count_span -> e + k <= shiftl_alloc_limit ->
  BestAbstraction (A:=WithBottom.ad cong) (shiftr_nonneg_class c2 c0 (e, k) m1 Hm)
    (count_set Z.shiftr c2 c0 e m1 k).
Proof.
  move=> He Hk Hc. rewrite /shiftr_nonneg_class.
  case: (Sumbool.sumbool_of_bool _) => He'; last by move: He' => /andP []; split; apply/Z.leb_le; lia.
  have -> : scan_fits e k (Z.max 1 m1) by apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; lia.
  rewrite shift_count_span_E in Hk.
  apply: (best_abstraction_equiv _ (div_progression c2 c0 _ _ k (Z.max 1 m1))).
  { apply: cong_div_progression_preimage_best; lia. }
  have E x t : 0 <= t ->
    x / (ZInBits.pow2
           (ZInBits.of_Z e (shift_count_to_int e
              (ZIntervalCongruenceOps.count_in_range e He')))
                              * ZInBits.pow2 (ZInBits.of_Z m1 (shift_count_to_int m1 Hm)) ^ t) = Z.shiftr x (e + m1 * t).
  { move=> Ht. rewrite pow2_progression // Z.shiftr_div_pow2 //. move: Hm => [? _]; nia. }
  apply/propset_equiv_iff => x.
  split=> -[Hx [t [Ht [Htk H]]]]; split=> //; exists t; do 2 (split=> //); by rewrite ?E // -?E.
Qed.

Lemma shiftl_class_sound (c2 c0 : zcongruence) (l1 h1 m1 : Z) Hm :
  count_set Z.shiftl c2 c0 l1 m1 (h1 - l1) ⊆ γ[WithBottom.ad cong] (shiftl_class c2 c0 l1 h1 m1 Hm).
Proof.
  apply: (split_class_sound Z.shiftl Z.shiftr (fun x n => esym (Z.shiftr_opp_r x n)))
    => e k; [exact: shiftl_nonneg_class_sound | exact: shiftr_nonneg_class_sound].
Qed.

Lemma shiftr_class_sound (c2 c0 : zcongruence) (l1 h1 m1 : Z) Hm :
  count_set Z.shiftr c2 c0 l1 m1 (h1 - l1) ⊆ γ[WithBottom.ad cong] (shiftr_class c2 c0 l1 h1 m1 Hm).
Proof.
  apply: (split_class_sound Z.shiftr Z.shiftl (fun x n => esym (Z.shiftl_opp_r x n)))
    => e k; [exact: shiftr_nonneg_class_sound | exact: shiftl_nonneg_class_sound].
Qed.

(** Best in congruence over counts of either sign, when the exponents stay
    under the allocation cap and each side fits the fuel. *)
Theorem shiftl_class_best (c2 c0 : zcongruence) (l1 h1 m1 : Z) Hm :
  l1 <= h1 -> - shiftl_alloc_limit <= l1 -> h1 <= shiftl_alloc_limit ->
  h1 - l1 < Z.max 1 m1 * shift_count_span ->
  BestAbstraction (A:=WithBottom.ad cong) (shiftl_class c2 c0 l1 h1 m1 Hm)
    (count_set Z.shiftl c2 c0 l1 m1 (h1 - l1)).
Proof.
  move=> Hlh Hl Hh Hk.
  apply: (split_class_best Z.shiftl Z.shiftr (fun x n => esym (Z.shiftr_opp_r x n))) => // e k He Hk' Hc.
  - apply: shiftl_nonneg_class_best; lia.
  - apply: shiftr_nonneg_class_best; lia.
Qed.

Theorem shiftr_class_best (c2 c0 : zcongruence) (l1 h1 m1 : Z) Hm :
  l1 <= h1 -> - shiftl_alloc_limit <= l1 -> h1 <= shiftl_alloc_limit ->
  h1 - l1 < Z.max 1 m1 * shift_count_span ->
  BestAbstraction (A:=WithBottom.ad cong) (shiftr_class c2 c0 l1 h1 m1 Hm)
    (count_set Z.shiftr c2 c0 l1 m1 (h1 - l1)).
Proof.
  move=> Hlh Hl Hh Hk.
  apply: (split_class_best Z.shiftr Z.shiftl (fun x n => esym (Z.shiftl_opp_r x n))) => // e k He Hk' Hc.
  - apply: shiftr_nonneg_class_best; lia.
  - apply: shiftl_nonneg_class_best; lia.
Qed.

(** The two class steps, from the count set's decomposition. *)
Lemma class_step_overapproximation (f : Z -> Z -> Z)
    (cls : zcongruence -> zcongruence -> forall l1 h1 m1 : Z, 0 <= m1 <= shiftl_alloc_limit ->
           WithBottom.with_bottom zcongruence)
    (step : non_empty -> non_empty -> non_empty -> zic_binary_result) :
  (forall c2 c0 l1 h1 m1 Hm, count_set f c2 c0 l1 m1 (h1 - l1) ⊆ γ[WithBottom.ad cong] (cls c2 c0 l1 h1 m1 Hm)) ->
  (forall a2 a1 a0, step a2 a1 a0 =
     match fst (`a1) with
     | (WithTop.NotTop l1, WithTop.NotTop h1) =>
         match Sumbool.sumbool_of_bool ((0 <=? ZIntervalCongruence.Fields.modulus (`a1)) && (ZIntervalCongruence.Fields.modulus (`a1) <=? shiftl_alloc_limit)) with
         | left Hm =>
             left_class_answer a2 (cls (snd (`a2)) (snd (`a0)) l1 h1 _
               (ZIntervalCongruenceOps.count_in_range _ Hm))
         | right _ => WithBottom.NotBot (None, None)
         end
     | _ => WithBottom.NotBot (None, None)
     end) ->
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left f) (collecting_binary_backward_right f) step.
Proof.
  move=> Hcls Estep a2 a1 a0. rewrite Estep.
  have Hsub2 := collecting_binary_backward_left_sub f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  have Hsub1 := collecting_binary_backward_right_sub f (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  case Ei: (fst (nb_car a1)) => [[|l1] [|h1]] //.
  case: (Sumbool.sumbool_of_bool _) => [Hm|//].
  apply: (left_class_answer_overapproximation (collecting_binary_backward_empty_iff f)
            (collecting_binary_backward_left_sub f) (collecting_binary_backward_right_sub f)).
  move=> x [n [y [Hx [Hn [Hy E]]]]].
  have HM : 0 <= cmod a1 := proj1 (ZIntervalCongruenceOps.count_in_range _ Hm).
  move: (count_set_decomp a1 l1 h1 n Ei Hn) Hx Hy.
  rewrite !nb_gamma_car => Hc /rawzic_gammaE [_ Hx] /rawzic_gammaE [_ Hy].
  apply/Hcls/(proj2 (count_set_shift_set _ _ _ _ _ _ HM)). split=> //. exists n. by rewrite E.
Qed.

Lemma shiftl_class_step_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) Ll Rl
    shiftl_class_step.
Proof. exact: (class_step_overapproximation Z.shiftl shiftl_class _ shiftl_class_sound). Qed.

Lemma shiftl_counts_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) Ll Rl shiftl_counts.
Proof.
  exact: (BackwardTheory.seq_overapproximation _ _ (collecting_binary_backward_shrink Z.shiftl)
            _ _ (impl_backward_zic_of_itv_total_overapproximation Z.shiftl _
                   impl_backward_interval_shiftl_capped_over)
            shiftl_class_step_overapproximation).
Qed.

Section Shiftl.
  Variables (a2 a1 a0 : nbzic).
  Let S2 := collecting_binary_backward_left Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).
  Let S1 := collecting_binary_backward_right Z.shiftl (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbzic] a0).

  Theorem impl_backward_zic_shiftl_exact_at_count (n : Z) (Hn : 0 <= n <= shiftl_alloc_limit) :
    ZInterval.is_singleton (fst (nb_car a1)) = Some n ->
    BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
      (Backward.pair (impl_backward_zic_times (ZInBits.pow2 (ZInBits.of_Z n (shift_count_to_int n Hn))) a2 a0)
         (WithBottom.NotBot None)) a2 a1 S2 S1.
  Proof using.
    move=> /nbzic_singleton_gamma Hk.
    apply: (pair_exact_point_right _ _ _ _ _ _ (collecting_binary_backward_empty_iff _ _ _ _)
              (proj1 (collecting_binary_backward_inhabited_iff _ _ _ _))).
    - apply: times_answer_exact. rewrite /S2 Hk.
      apply/propset_equiv_iff => x.
      have E : Z.shiftl x n = x * ZInBits.pow2 (ZInBits.of_Z n (shift_count_to_int n Hn)).
      { by rewrite ZInBits.pow2_of_Z Z.shiftl_mul_pow2; lia. }
      split=> -[y [c0 [Hx [Hy [Hc0 Ec0]]]]].
      + have Ey : y = n := Hy. subst y.
        exists (ZInBits.pow2 (ZInBits.of_Z n (shift_count_to_int n Hn))), c0. rewrite -E.
        by split=> //; split=> //; split.
      + have Ey : y = ZInBits.pow2 (ZInBits.of_Z n (shift_count_to_int n Hn)) := Hy. subst y.
        exists n, c0. rewrite E.
        by split=> //; split=> //; split.
    - move=> Hne. split=> //. apply: (exactly_represents_point _ n) => //; first by rewrite Hk.
      exact: collecting_binary_backward_right_sub.
  Qed.

  Theorem impl_backward_zic_shiftl_exact_at_singleton (n : Z)
      (E1 : ZInterval.is_singleton (fst (nb_car a1)) = Some n)
      (Hn : 0 <= n <= shiftl_alloc_limit) :
    BackwardTheory.binary_spec_at (ExactlyRepresents (A:=nbzic)) (ExactlyRepresents (A:=nbzic))
      (impl_backward_zic_shiftl a2 a1 a0) a2 a1 S2 S1.
  Proof using.
    rewrite /impl_backward_zic_shiftl E1.
    case: (Sumbool.sumbool_of_bool _) => [Hn'|Hn'].
    - exact: impl_backward_zic_shiftl_exact_at_count E1.
    - exfalso. move: Hn'. by move: Hn => [/Z.leb_spec0 -> /Z.leb_spec0 ->].
  Qed.

  Theorem impl_backward_zic_shiftl_overapproximation_at :
    BackwardTheory.binary_spec_at (Overapproximates (A:=nbzic)) (Overapproximates (A:=nbzic))
      (impl_backward_zic_shiftl a2 a1 a0) a2 a1 S2 S1.
  Proof using.
    have Hl := shiftl_counts_overapproximation a2 a1 a0.
    rewrite /impl_backward_zic_shiftl.
    case E1: (ZInterval.is_singleton _) => [n|//].
    case: (Sumbool.sumbool_of_bool _) => [Hn|//].
    exact: BackwardTheory.binary_spec_at_exact_overapproximation
             (impl_backward_zic_shiftl_exact_at_count _
                (ZIntervalCongruenceOps.count_in_range n Hn) E1).
  Qed.

  Theorem impl_backward_zic_shiftl_le_lift :
    BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_shiftl a2 a1 a0)
      (impl_backward_zic_of_itv BackwardShiftOps.impl_backward_interval_shiftl_capped a2 a1 a0).
  Proof using.
    have Hl := impl_backward_zic_of_itv_total_overapproximation Z.shiftl _
                 impl_backward_interval_shiftl_capped_over a2 a1 a0.
    have Hc := BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) Ll Rl
                 (impl_backward_zic_of_itv
                    BackwardShiftOps.impl_backward_interval_shiftl_capped) _ a2 a1 a0
                 shiftl_class_step_overapproximation.
    rewrite /impl_backward_zic_shiftl.
    case E1: (ZInterval.is_singleton _) => [n|]; last exact: Hc.
    case: (Sumbool.sumbool_of_bool _) => [Hn|_]; last exact: Hc.
    exact: exact_le_overapproximation
             (impl_backward_zic_shiftl_exact_at_count _
                (ZIntervalCongruenceOps.count_in_range n Hn) E1) Hl.
  Qed.
End Shiftl.

Theorem impl_backward_zic_shiftl_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic)
    (collecting_binary_backward_left Z.shiftl) (collecting_binary_backward_right Z.shiftl)
    impl_backward_zic_shiftl.
Proof. exact: impl_backward_zic_shiftl_overapproximation_at. Qed.

(** * [Z.shiftr]. *)

Notation L := (collecting_binary_backward_left Z.shiftr).
Notation R := (collecting_binary_backward_right Z.shiftr).

Lemma shiftr_class_step_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    shiftr_class_step.
Proof. exact: (class_step_overapproximation Z.shiftr shiftr_class _ shiftr_class_sound). Qed.

Lemma impl_backward_zic_shiftr_itv_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    (impl_backward_zic_of_itv BackwardShiftOps.impl_backward_interval_shiftr_capped).
Proof.
  exact: impl_backward_zic_of_itv_total_overapproximation impl_backward_interval_shiftr_capped_over.
Qed.

Theorem impl_backward_zic_shiftr_overapproximation :
  BackwardTheory.binary_overapproximation (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R
    impl_backward_zic_shiftr.
Proof.
  exact: (BackwardTheory.seq_overapproximation _ _ (collecting_binary_backward_shrink Z.shiftr)
            _ _ impl_backward_zic_shiftr_itv_overapproximation shiftr_class_step_overapproximation).
Qed.

Theorem impl_backward_zic_shiftr_le_lift (a2 a1 a0 : nbzic) :
  BackwardTheory.binary_result_le a2 a1 (impl_backward_zic_shiftr a2 a1 a0)
    (impl_backward_zic_of_itv BackwardShiftOps.impl_backward_interval_shiftr_capped a2 a1 a0).
Proof.
  exact: (BackwardTheory.seq_le (A2:=nbzic) (A1:=nbzic) (A0:=nbzic) L R _ _ a2 a1 a0
            shiftr_class_step_overapproximation).
Qed.
