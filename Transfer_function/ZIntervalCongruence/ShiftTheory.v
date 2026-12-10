(* ShiftTheory.v - [Z.shiftl] / [Z.shiftr] on the ZIntervalCongruence
   single-value abstraction. The interval half is
   [Transfer_function/ZInterval/ShiftTheory.v], the congruence half
   [Transfer_function/ZCongruence/ShiftTheory.v]; what is proved here is the
   raw pair, whose congruence component is *not* componentwise — it reads an
   extreme of the count set off the count's interval.

   That bound is the count set's extreme only because the operand is
   maximally reduced, [nbzic] being the only entry point, so the hypothesis
   is free. [shiftl] carries it, needing the bound to lie *on the class*;
   [shiftr] does not, needing only that the bounds bound.

   STATUS: shiftl: sound ([shiftl_raw_sound]); α-complete wherever the
     operation's own guard fires ([shiftl_raw_alpha_complete]), hence best on
     the product ([shiftl_reduced_best]) — the congruence half is exact for
     every operand ([cong_shiftl_at_alpha_complete]). Outside the guard it
     degrades rather than tops, soundly only
     ([cong_shiftl_at_coarse_sound], [cong_shiftl_gcd_sound]).
   shiftr: sound ([shiftr_raw_sound]), and exact in the two regimes
     [cong_shiftr_at] covers. No α-complete rule exists at all
     ([shiftr_no_alpha_complete]), so it ships *at* the reduced-product
     baseline where [shiftl] exceeds it.

   Rocq's [Z.shiftl] is total, a negative count shifting the other way, so
   the two operations share their operand shapes: the count's minimum drives
   a left shift and its maximum a right one. *)
From Stdlib Require Import ZArith Lia Znumtheory.
Require Import ssreflect ssrbool.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice AbstractionCombination ZTheory
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.ShiftTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.ShiftTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.

Import ZIntervalCongruenceOps.Private.

Open Scope Z_scope.

(** * The count witnesses.

    Two facts each, and they are exactly the hypotheses of
    [cong_shiftl_at_sound]: the witness bounds the count set, and it sits in
    the count's class. Neither needs the operand reduced or non-empty. *)

Section Count_witness.

Lemma count_min_witness_low (a1 : rawzic) (l : Z) (h : WithTop.with_top Z) :
  fst a1 = (WithTop.NotTop l, h) -> count_min_witness a1 = Some l.
Proof. by rewrite /count_min_witness => ->. Qed.

Lemma count_min_witness_lower (a1 : rawzic) (k s : Z) :
  count_min_witness a1 = Some k -> s ∈ γ[rawzic] a1 -> k <= s.
Proof.
  case: a1 => [i c]. rewrite /count_min_witness.
  case Ei: (fst i) => [|lz] // [<-] /rawzic_gammaE [Hi _].
  exact: (itv_low_bound _ _ _ Hi Ei).
Qed.

(** The one place the operand's reducedness is spent: the bound is on the
    class only because an unattained bound would not be best
    ([maximally_reduced_low_member]). The goal is a decidable divisibility,
    so the witness's ¬¬ costs nothing. *)
Lemma count_min_witness_cong (a1 : rawzic) (k s : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  count_min_witness a1 = Some k -> s ∈ γ[rawzic] a1 ->
  (snd (` (snd a1)) | s - k).
Proof.
  move=> Hmr Hw Hs.
  have Hl : fst (fst a1) = WithTop.NotTop k
    by move: Hw; rewrite /count_min_witness; case: (fst (fst a1)) => // lz [->].
  apply: (dec_stable (Zdivide_dec (snd (` (snd a1))) (s - k))) => Hng.
  apply: (maximally_reduced_low_member a1 k Hmr Hl) => Hk. apply: Hng.
  move: (gamma_snd_cong a1 k Hk) (gamma_snd_cong a1 s Hs).
  case: a1 {Hmr Hl Hk Hs Hw} => [i [[r m] Hmge]] /= /cong_gammaE Hkc /cong_gammaE Hsc.
  have -> : s - k = (s - r) - (k - r) by ring.
  exact: Z.divide_sub_r.
Qed.

Lemma count_max_witness_upper (a1 : rawzic) (h s : Z) :
  count_max_witness a1 = Some h -> s ∈ γ[rawzic] a1 -> s <= h.
Proof.
  case: a1 => [i c]. rewrite /count_max_witness.
  case Ei: (snd i) => [|hz] // [<-] /rawzic_gammaE [Hi _].
  exact: (itv_high_bound _ _ _ Hi Ei).
Qed.

End Count_witness.

(** * The raw operations are sound. *)

Section Raw_sound.

Lemma shiftl_cong_sound (a2 a1 : rawzic) (x s : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  x ∈ γ[rawzic] a2 -> s ∈ γ[rawzic] a1 ->
  Z.shiftl x s ∈ γ[cong] (shiftl_cong a2 a1).
Proof.
  move=> Hmr Hx Hs. rewrite /shiftl_cong.
  case Ek: (count_min_witness a1) => [k|]; last exact: cong_gamma_top.
  have Hks := count_min_witness_lower a1 k s Ek Hs.
  case: (Sumbool.sumbool_of_bool _) => [Hk|_].
  - case: (Sumbool.sumbool_of_bool _) => [Hm|_].
    + apply: cong_shiftl_at_sound;
        [exact: gamma_snd_cong | exact: Hks
        | exact: (count_min_witness_cong a1 k s Hmr Ek Hs)].
    + apply: cong_shiftl_at_coarse_sound; [exact: gamma_snd_cong | exact: Hks].
  - case E0: (0 <=? k); last exact: cong_gamma_top.
    apply: cong_shiftl_gcd_sound; first exact: gamma_snd_cong.
    move: E0 => /Z.leb_le. lia.
Qed.

Lemma shiftr_cong_sound (a2 a1 : rawzic) (x s : Z) :
  x ∈ γ[rawzic] a2 -> s ∈ γ[rawzic] a1 ->
  Z.shiftr x s ∈ γ[cong] (shiftr_cong a2 a1).
Proof.
  move=> Hx Hs. rewrite /shiftr_cong.
  case Ek: (count_min_witness a1) => [k|]; last exact: cong_gamma_top.
  case Eh: (count_max_witness a1) => [h|]; last exact: cong_gamma_top.
  case: (Sumbool.sumbool_of_bool _) => [Hh|_]; last exact: cong_gamma_top.
  have Hk := count_min_witness_lower a1 k s Ek Hs.
  have Hsh := count_max_witness_upper a1 h s Eh Hs.
  case Eg: ((0 <=? k) && ((k =? h) || ZCongruence.gammab (snd a2) 0));
    last exact: cong_gamma_top.
  move: Eg => /andP [/Z.leb_le Hk0 /orP [/Z.eqb_eq Hkh|/cong_gammaP H0]].
  - have -> : s = h by lia.
    apply: cong_shiftr_at_sound_point. exact: gamma_snd_cong.
  - apply: cong_shiftr_at_sound_zero => //; first exact: gamma_snd_cong.
    lia.
Qed.

(** Not a [binary_overapproximation]: the count operand must be maximally
    reduced, which every caller's is, [nbzic] being the only entry point.
    [shiftr] needs no such thing — it reads both bounds but no class fact. *)
Lemma shiftl_raw_sound (a2 a1 : rawzic) (c0 : Z) :
  MaximallyReduced (A:=rawzic) a1 ->
  c0 ∈ collecting_binary_forward Z.shiftl (γ[rawzic] a2) (γ[rawzic] a1) ->
  c0 ∈ γ[rawzic] (shiftl_raw a2 a1).
Proof.
  move=> Hmr [d2 [d1 [Hd2 [Hd1 Hc0]]]].
  apply/rawzic_gammaE. split.
  - rewrite -Hc0. apply: (interval_shiftl_capped_sound (fst a2) (fst a1)).
    exists d2, d1. by split; [exact: gamma_fst_itv | split; [exact: gamma_fst_itv|]].
  - rewrite -Hc0. exact: shiftl_cong_sound.
Qed.


Lemma shiftr_raw_sound :
  binary_overapproximation rawzic rawzic rawzic shiftr_raw
    (collecting_binary_forward Z.shiftr).
Proof.
  move=> a2 a1 c0 [d2 [d1 [Hd2 [Hd1 Hc0]]]].
  apply/rawzic_gammaE. split.
  - rewrite -Hc0. apply: (interval_shiftr_capped_sound (fst a2) (fst a1)).
    exists d2, d1. by split; [exact: gamma_fst_itv | split; [exact: gamma_fst_itv|]].
  - rewrite -Hc0. exact: shiftr_cong_sound.
Qed.

End Raw_sound.

(** * The product operation.

    Both halves are α-complete under the guard the operation already tests,
    so the pair is best with no argument of its own — the [add] pattern,
    except that the congruence half reads the count's interval and so does
    not fit [componentwise_raw_alpha_complete]. *)

Section Raw_alpha.

(** The capped interval half is the uncapped one wherever the count bounds
    are in range, so its α-completeness transfers verbatim. *)
Lemma interval_shiftl_capped_alpha_complete (i2 i1 : interval) (S2 S1 : ℘ Z) :
  bound_in_shiftl_range (fst i1) -> bound_in_shiftl_range (snd i1) ->
  binary_alpha_complete itv itv itv ZIntervalOps.interval_shiftl_capped
    (collecting_binary_forward Z.shiftl) i2 i1 S2 S1.
Proof.
  move=> Hl Hh.
  rewrite /binary_alpha_complete /ZIntervalOps.interval_shiftl_capped
          (interval_shiftl_capped_eq i2 i1 Hl Hh).
  move=> Ha2 Ha1.
  apply: (itv_is_alpha_nonempty_witness i2 S2 Ha2) => Hne2.
  apply: (itv_is_alpha_nonempty_witness i1 S1 Ha1) => Hne1.
  exact: interval_shiftl_alpha_complete.
Qed.

(** The count's minimum is *attained*: on an α-abstracted operand the
    witness is a member of the count set, not merely a lower bound. The
    bound is the witness now, so this is [itv_attained_low_witness] on the
    interval component, and the goal must be ¬¬-stable. *)
Lemma count_min_witness_member {G : Prop} `{Stable G}
      (a1 : rawzic) (S1 : ℘ Z) (k : Z) :
  IsAlpha (A:=rawzic) a1 S1 -> count_min_witness a1 = Some k ->
  (k ∈ S1 -> G) -> G.
Proof.
  case: a1 => [[l h] c] Ha Hw Hk.
  have [Hi Hc] := proj1 (rawzic_is_alpha_split (l, h) c S1) Ha.
  apply: (alpha_non_empty_witness _ S1 Hc) => Hne.
  apply: (BoundAbstraction.itv_attained_low_witness l h S1 Hi Hne) => Hat.
  apply: Hk. move: Hat Hw. clear Ha Hi Hne.
  rewrite /count_min_witness /BoundAbstraction.attained.
  case: l => [|lz]; first by move=> _ [].
  by move=> Hlz [<-].
Qed.

(** The congruence half is α-complete exactly where its guard fires. *)
Lemma shiftl_cong_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) (k : Z) :
  IsAlpha (A:=rawzic) a2 S2 -> IsAlpha (A:=rawzic) a1 S1 ->
  count_min_witness a1 = Some k -> k ∈ S1 ->
  0 <= k <= shiftl_alloc_limit ->
  snd (` (snd a1)) <= shiftl_alloc_limit ->
  IsAlpha (A:=cong) (shiftl_cong a2 a1)
    (collecting_binary_forward Z.shiftl S2 S1).
Proof.
  move=> Ha2 Ha1 Hw Hk1 Hk Hm1.
  have Hlow : forall s, s ∈ S1 -> k <= s.
  { move=> s Hs. apply: (count_min_witness_lower a1 k s Hw).
    exact: is_alpha_overapproximates _ _ Ha1 s Hs. }
  case: a2 Ha2 => [i2 c2] Ha2. case: a1 Ha1 Hw Hm1 Hlow => [i1 c1] Ha1 Hw Hm1 Hlow.
  have [_ Hc2] := proj1 (rawzic_is_alpha_split i2 c2 S2) Ha2.
  have [_ Hc1] := proj1 (rawzic_is_alpha_split i1 c1 S1) Ha1.
  rewrite /shiftl_cong Hw.
  have Hgk : ((0 <=? k) && (k <=? shiftl_alloc_limit)) = true
    by apply/andP; split; apply/Z.leb_le; lia.
  have Hgm : (snd (` (snd (i1, c1))) <=? shiftl_alloc_limit) = true
    by apply/Z.leb_le; lia.
  case: (Sumbool.sumbool_of_bool _) => [Hk'|Hk']; last by rewrite Hgk in Hk'.
  case: (Sumbool.sumbool_of_bool _) => [Hm'|Hm']; last by rewrite Hgm in Hm'.
  exact: (cong_shiftl_at_alpha_complete (snd (i2, c2)) (snd (i1, c1)) S2 S1 k
            _ _ Hc2 Hc1 Hk1 Hlow).
Qed.

(** The raw pair is α-complete under the guard: the interval half is
    ([interval_shiftl_capped_alpha_complete]), the congruence half is
    ([shiftl_cong_alpha_complete]), and [rawzic_is_alpha_split] puts them
    together — the split is on [IsAlpha], which is why component
    α-completeness rather than component bestness is what this step
    needs. *)
Lemma shiftl_raw_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) (k : Z) :
  count_min_witness a1 = Some k ->
  0 <= k <= shiftl_alloc_limit ->
  snd (` (snd a1)) <= shiftl_alloc_limit ->
  bound_in_shiftl_range (fst (fst a1)) ->
  bound_in_shiftl_range (snd (fst a1)) ->
  binary_alpha_complete rawzic rawzic rawzic shiftl_raw
    (collecting_binary_forward Z.shiftl) a2 a1 S2 S1.
Proof.
  move=> Hw Hk Hm1 Hbl Hbh Ha2 Ha1.
  apply: (count_min_witness_member a1 S1 k Ha1 Hw) => Hk1.
  have Hc := shiftl_cong_alpha_complete a2 a1 S2 S1 k Ha2 Ha1 Hw Hk1 Hk Hm1.
  case: a2 Ha2 Hc => [i2 c2] Ha2 Hc.
  case: a1 Ha1 Hw Hm1 Hbl Hbh Hc Hk1 => [i1 c1] Ha1 Hw Hm1 Hbl Hbh Hc Hk1.
  have [Hi2 _] := proj1 (rawzic_is_alpha_split i2 c2 S2) Ha2.
  have [Hi1 _] := proj1 (rawzic_is_alpha_split i1 c1 S1) Ha1.
  rewrite /shiftl_raw. apply/rawzic_is_alpha_split. split; last exact: Hc.
  exact: (interval_shiftl_capped_alpha_complete i2 i1 S2 S1 Hbl Hbh).
Qed.

End Raw_alpha.

(** * The typed operations.

    They live here rather than in the API for the usual reason: landing in
    [nbzic] means supplying a non-emptiness proof, and the theory is what
    discharges it. [reduce_nb] rather than a skip — the guarded branch is
    already maximally reduced, being α of the collecting set, but the ⊤
    fallback is not once the result interval has collapsed to a point. *)

Section Typed.

(** By hand rather than through [NonEmpty.nonempty_lift_binary_sound],
    which wants soundness on all of [rawzic]: shift a witness of each
    operand and the image is inhabited. *)
Lemma shiftl_raw_nonempty (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a1 ->
  nonempty_pred a2 -> nonempty_pred a1 -> nonempty_pred (shiftl_raw a2 a1).
Proof.
  move=> Hmr [c2 Hc2] [c1 Hc1]. exists (Z.shiftl c2 c1).
  apply: (shiftl_raw_sound a2 a1 _ Hmr). by exists c2, c1.
Qed.

Lemma shiftr_raw_nonempty (a2 a1 : rawzic) :
  nonempty_pred a2 -> nonempty_pred a1 -> nonempty_pred (shiftr_raw a2 a1).
Proof.
  exact: (NonEmpty.nonempty_lift_binary_sound rawzic nonempty_pred
            (fun a => iff_refl _) shiftr_raw Z.shiftr (Hsound:=shiftr_raw_sound)).
Qed.

Definition shiftl_reduced (x y : nbzic) : nbzic :=
  reduce_nb (shiftl_raw (rd_car x) (rd_car y))
    (shiftl_raw_nonempty _ _ (nb_maximally_reduced y)
       (nb_nonempty x) (nb_nonempty y)).

Definition shiftr_reduced (x y : nbzic) : nbzic :=
  reduce_nb (shiftr_raw (rd_car x) (rd_car y))
    (shiftr_raw_nonempty _ _ (nb_nonempty x) (nb_nonempty y)).

(** An operand is α of its own concretization: that is what maximal
    reduction says, and it is the operand hypothesis every α-completeness
    lemma above asks for. *)
Lemma nbzic_rawzic_is_alpha (x : nbzic) :
  IsAlpha (A:=rawzic) (rd_car x) (γ[rawzic] (rd_car x)).
Proof. case: x => [a Hma]. by apply/is_alpha_iff_best_abstraction. Qed.

(** Best on the product, under the guard the operation itself tests. The
    optimality hop is [quot_final_best_const]'s: an over-approximating
    [nbzic] element is an over-approximating [rawzic] element, the raw
    result's optimality applies there, and [sound_order] turns the ⊑ back
    into the γ-inclusion [reduce_nb_best] wants. *)
Lemma shiftl_reduced_best (x y : nbzic) (k : Z) :
  count_min_witness (rd_car y) = Some k ->
  0 <= k <= shiftl_alloc_limit ->
  snd (` (snd (rd_car y))) <= shiftl_alloc_limit ->
  bound_in_shiftl_range (fst (fst (rd_car y))) ->
  bound_in_shiftl_range (snd (fst (rd_car y))) ->
  BestAbstraction (A:=nbzic) (shiftl_reduced x y)
    (collecting_binary_forward Z.shiftl (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> Hw Hk Hm1 Hbl Hbh.
  rewrite !nb_gamma_car /shiftl_reduced.
  have Hraw := shiftl_raw_alpha_complete (rd_car x) (rd_car y) _ _ k
                 Hw Hk Hm1 Hbl Hbh (nbzic_rawzic_is_alpha x) (nbzic_rawzic_is_alpha y).
  have [Hover Hopt] := proj1 (best_abstraction_iff _ _)
                         (reduce_nb_best (shiftl_raw (rd_car x) (rd_car y))
                            (shiftl_raw_nonempty _ _ (nb_maximally_reduced y)
                               (nb_nonempty x) (nb_nonempty y))).
  apply/best_abstraction_iff; split.
  - move=> c Hc. apply: Hover. exact: (is_alpha_overapproximates _ _ Hraw c Hc).
  - move=> a' Ha'.
    have Hsub : collecting_binary_forward Z.shiftl
                  (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))
                ⊆ γ[rawzic] (nb_car a').
    { move=> w Hw'. rewrite -(nb_gamma_car a'). exact: Ha' w Hw'. }
    have Hle := proj1 (Hraw (nb_car a')) Hsub.
    have Hγ : γ[rawzic] (shiftl_raw (rd_car x) (rd_car y))
              ⊆ γ[rawzic] (nb_car a') := sound_order _ _ Hle.
    apply: Hopt => c Hc. rewrite (nb_gamma_car a'). exact: Hγ c Hc.
Qed.

End Typed.

(** * The right shift has no α-complete rule at all.

    [{0,3,9}] and [{0,6,9}] have the same box — hull [[0,9]], class [3ℤ] —
    and [>> 2] separates them: [{0,2}], whose class is [2ℤ], against
    [{0,1,2}], whose class is ⊤. So no function of the abstraction can be α
    of the image, and [shiftr] ships *at* the reduced-product baseline where
    [shiftl] exceeds it. The two sets are α of the same element for the
    reason [eqb_S2] is: every enclosure of either contains the third class
    point, so the abstraction cannot tell them apart. *)

Section ShiftrNotAlphaComplete.

Definition shr_S : ℘ Z := {[ x | x = 0 \/ x = 3 \/ x = 9 ]}.
Definition shr_S' : ℘ Z := {[ x | x = 0 \/ x = 6 \/ x = 9 ]}.
(** The modulus proof is named: an inline [ltac:(lia)] elaborates to a
    [ZTautoChecker] term, which fills the goal in every proof below. *)
Lemma shr_le_0_3 : 0 <= 3. Proof. lia. Qed.
Lemma shr_le_0_2 : 0 <= 2. Proof. lia. Qed.

Definition shr_box : rawzic :=
  ((WithTop.NotTop 0, WithTop.NotTop 9), mk_cong 0 3 shr_le_0_3).
Definition shr_count : rawzic :=
  ((WithTop.NotTop 2, WithTop.NotTop 2), mk_cong 2 0 (Z.le_refl 0)).
Definition shr_S1 : ℘ Z := {[ x | x = 2 ]}.

Lemma shr_box_alpha_gen (S : ℘ Z) :
  (forall z, z ∈ S -> z = 0 \/ z = 3 \/ z = 6 \/ z = 9) ->
  0 ∈ S -> 3 ∈ S \/ 6 ∈ S -> 9 ∈ S ->
  IsAlpha (A:=rawzic) shr_box S.
Proof.
  move=> Hin H0 H36 H9.
  apply/rawzic_is_alpha_split. split.
  - apply: is_alpha_itv_attained => // c Hc.
    by case: (Hin c Hc) => [->|[->|[->|->]]]; lia.
  - move=> [[r m] Hm]. rewrite /shr_box /=. split.
    + move=> Hsub.
      have Hc0 : (m | 0 - r) by have := Hsub 0 H0; move=> /cong_gammaE.
      have Hc9 : (m | 9 - r) by have := Hsub 9 H9.
      have Hm3 : (m | 3).
      { case: H36 => H3.
        - have Hc3 : (m | 3 - r) by have := Hsub 3 H3.
          have H := Z.divide_sub_r m (3 - r) (0 - r) Hc3 Hc0.
          by replace (3 - r - (0 - r)) with 3 in H by lia.
        - have Hc6 : (m | 6 - r) by have := Hsub 6 H3.
          have H6 := Z.divide_sub_r m (6 - r) (0 - r) Hc6 Hc0.
          replace (6 - r - (0 - r)) with 6 in H6 by lia.
          have H9' := Z.divide_sub_r m (9 - r) (0 - r) Hc9 Hc0.
          replace (9 - r - (0 - r)) with 9 in H9' by lia.
          have := Z.divide_sub_r m 9 6 H9' H6.
          by replace (9 - 6) with 3 by lia. }
      by split; [exact: Hm3 | exact: Hc0].
    + move=> [Hm3 Hcr] z Hz. apply/cong_gammaE; first exact: Hm.
      have [c Hc] := Hm3. have [d Hd] := Hcr.
      by case: (Hin z Hz) => [->|[->|[->|->]]];
        [exists d | exists (c + d) | exists (2 * c + d) | exists (3 * c + d)]; lia.
Qed.

Lemma shr_S_is_alpha : IsAlpha (A:=rawzic) shr_box shr_S.
Proof.
  apply: shr_box_alpha_gen; rewrite /shr_S.
  - by move=> z /propset_elem_of_iff [->|[->|->]]; tauto.
  - by apply/propset_elem_of_iff; left.
  - by left; apply/propset_elem_of_iff; right; left.
  - by apply/propset_elem_of_iff; right; right.
Qed.

Lemma shr_S'_is_alpha : IsAlpha (A:=rawzic) shr_box shr_S'.
Proof.
  apply: shr_box_alpha_gen; rewrite /shr_S'.
  - by move=> z /propset_elem_of_iff [->|[->|->]]; tauto.
  - by apply/propset_elem_of_iff; left.
  - by right; apply/propset_elem_of_iff; right; left.
  - by apply/propset_elem_of_iff; right; right.
Qed.

Lemma shr_count_is_alpha : IsAlpha (A:=rawzic) shr_count shr_S1.
Proof.
  apply/rawzic_is_alpha_split. split.
  - apply: is_alpha_itv_attained.
    + by apply/propset_elem_of_iff.
    + by apply/propset_elem_of_iff.
    + by move=> c /propset_elem_of_iff ->; lia.
  - move=> [[r m] Hm]. rewrite /shr_count /=. split.
    + move=> Hsub. have H2 : (m | 2 - r).
      { have := Hsub 2 ltac:(by apply/propset_elem_of_iff). by move=> /cong_gammaE. }
      by split; [exact: Z.divide_0_r | exact: H2].
    + move=> [_ Hcr] z /propset_elem_of_iff ->. apply/cong_gammaE; first exact: Hm.
      exact: Hcr.
Qed.

Lemma shiftr_no_alpha_complete :
  ~ (exists f : rawzic -> rawzic -> zcongruence,
       forall (a2 a1 : rawzic) (S2 S1 : ℘ Z),
         IsAlpha (A:=rawzic) a2 S2 -> IsAlpha (A:=rawzic) a1 S1 ->
         IsAlpha (A:=cong) (f a2 a1)
           (collecting_binary_forward Z.shiftr S2 S1)).
Proof.
  move=> [f Hf].
  have Ha := Hf shr_box shr_count shr_S shr_S1 shr_S_is_alpha shr_count_is_alpha.
  have Ha' := Hf shr_box shr_count shr_S' shr_S1 shr_S'_is_alpha shr_count_is_alpha.
  (* the first image is [{0,2}], so the answer is at most the class [2ℤ] *)
  have Hsub : collecting_binary_forward Z.shiftr shr_S shr_S1
              ⊆ γ[cong] (mk_cong 0 2 shr_le_0_2).
  { move=> z [x [s [/propset_elem_of_iff Hx [/propset_elem_of_iff -> <-]]]].
    apply/cong_gammaE.
    by case: Hx => [->|[->|->]]; [exists 0 | exists 0 | exists 1]. }
  have Hle := proj1 (Ha _) Hsub.
  have Hγ := sound_order _ _ Hle.
  (* the second contains [1], which that class does not *)
  have H1 : 1 ∈ collecting_binary_forward Z.shiftr shr_S' shr_S1.
  { exists 6, 2. split; first by apply/propset_elem_of_iff; right; left.
    by split; [apply/propset_elem_of_iff |]. }
  have Hg : γ[cong] (f shr_box shr_count)
            ⊆ γ[cong] (mk_cong 0 2 shr_le_0_2) := Hγ _.
  have Hmem := is_alpha_overapproximates _ _ Ha' 1 H1.
  have Hinst : SoundOrder cong by apply _.
  have := Hg Hinst 1 Hmem. move=> /cong_gammaE [c Hc]. lia.
Qed.

End ShiftrNotAlphaComplete.
