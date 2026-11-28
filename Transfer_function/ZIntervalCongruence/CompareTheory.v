(* CompareTheory.v - [Z.eqb] / [Z.leb] / [Z.ltb] for the ZIntervalCongruence
   single-value abstraction: [eqb_raw], [leb_raw], [ltb_raw] from
   [ZIntervalCongruenceOps], their soundness and their optimality. *)

(* STATUS: leb, ltb: exact + α-complete ([leb_raw_alpha_complete],
     [ltb_raw_alpha_complete]), hence best.
   eqb: best ([eqb_raw_best]); provably not α-complete
     ([eqb_raw_no_alpha_complete]).

   The comparisons leave the domain — the result is a [quadrivalent] — so
   there is no maximal reduction to preserve and no [reduce]. Splitting each
   into its "[true] is possible" and "[false] is possible" halves is what
   locates the difference between the two answers above
   ([QuadrivalentTheory.to_quadrivalent_is_alpha] recombines them).

   Three of the four halves read the operands only through their extremes,
   and α records those exactly: a ⊑-least interval has its finite bounds
   attained *in the abstracted set* ([singleton_witness_is_alpha],
   [not_singleton_two_witnesses_is_alpha], [glbtop_below_witness]). So [leb] is decided by
   the interval component alone, and the congruence half is not merely
   redundant but strictly weaker — [cong_le_no_alpha_complete].

   [eqb]'s remaining half is different in kind: it asks whether the two γ's
   *intersect*, which no component sees ([{0,30}] against [{10,15,20}] is
   disjoint while both components overlap). It is answered by the domain's
   own meet ([ZIntervalCongruence.meet]), and there α is not enough — a set
   with a hole abstracts to one without it, which is
   [eqb_raw_no_alpha_complete]. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice
  AbstractionCombination
  Quadrivalent QuadrivalentTheory
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruenceTheory
  Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.Quadrivalent.OpsTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.LeTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.LeTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.

Open Scope Z_scope.

(** ** Soundness. *)

Lemma eqb_raw_sound :
  binary_overapproximation rawzic rawzic qv eqb_raw
    (collecting_binary_forward Z.eqb).
Proof.
  move=> a2 a1 b [c2 [c1 [Hc2 [Hc1 <-]]]].
  rewrite /eqb_raw.
  case Hb: (ZIntervalCongruence.disjointb a2 a1).
  - have Hne : c2 <> c1.
    { move=> Heq. apply: (disjointb_empty a2 a1 c2 Hb).
      split=> //. by rewrite Heq. }
    have -> : (c2 =? c1) = false by apply/Z.eqb_neq.
    by apply/in_QFalse_iff.
  - case Hs2: (ZInterval.is_singleton (fst a2)) => [x2|];
      last by apply/in_QTop_iff.
    case Hs1: (ZInterval.is_singleton (fst a1)) => [x1|];
      last by apply/in_QTop_iff.
    (* two point intervals whose meet is non-empty are the same point *)
    have [z [Hz2 Hz1]] := disjointb_witness a2 a1 Hb.
    have Hpt2 : forall w, w ∈ γ[rawzic] a2 -> w = x2.
    { move=> w /gamma_fst_itv Hw. move: Hs2 Hw. case: (fst a2) => l2 h2 Hs2 Hw.
      by apply: (proj1 (proj1 (ZIntervalTheory.is_singleton_spec _ _ _) Hs2 w) Hw). }
    have Hpt1 : forall w, w ∈ γ[rawzic] a1 -> w = x1.
    { move=> w /gamma_fst_itv Hw. move: Hs1 Hw. case: (fst a1) => l1 h1 Hs1 Hw.
      by apply: (proj1 (proj1 (ZIntervalTheory.is_singleton_spec _ _ _) Hs1 w) Hw). }
    have Heq : c2 = c1
      by rewrite (Hpt2 _ Hc2) (Hpt1 _ Hc1) -(Hpt2 _ Hz2) -(Hpt1 _ Hz1).
    have -> : (c2 =? c1) = true by apply/Z.eqb_eq.
    by apply/in_QTrue_iff.
Qed.

(** [leb_raw] is the interval component alone, so its soundness is
    [interval_leb_sound] read through the pair's γ — no meet, and no
    [meet_components_sound]. *)
Lemma leb_raw_sound :
  binary_overapproximation rawzic rawzic qv leb_raw
    (collecting_binary_forward Z.leb).
Proof.
  move=> [i2 c2] [i1 c1] b [d2 [d1 [[Hd2 _] [[Hd1 _] Heq]]]].
  apply: (interval_leb_sound i2 i1). by exists d2, d1.
Qed.

(** [Z.ltb c2 c1 = negb (Z.leb c1 c2)], matched abstractly by [abs_negb] on
    the swapped [leb_raw]; [abs_negb] is exact, so nothing is lost here that
    [leb_raw] had not already lost. *)
Lemma ltb_raw_sound :
  binary_overapproximation rawzic rawzic qv ltb_raw
    (collecting_binary_forward Z.ltb).
Proof.
  move=> a2 a1 b [c2 [c1 [Hc2 [Hc1 Heq]]]].
  rewrite /ltb_raw.
  apply: (proj2 (OpsTheory.abs_negb_exact _)).
  exists (Z.leb c1 c2). split.
  - apply: (leb_raw_sound a1 a2). by exists c1, c2.
  - by rewrite -Heq Z.ltb_antisym.
Qed.

(** ** Non-bottom results.

    A comparison of two γ-non-empty operands realises at least one boolean,
    and a sound abstraction of a non-empty set is not [QBottom]. This is
    what types the API operations in [nb_quadrivalent]. *)
Lemma cmp_raw_non_bottom (fA : rawzic -> rawzic -> quadrivalent) (f : Z -> Z -> bool) :
  binary_overapproximation rawzic rawzic qv fA (collecting_binary_forward f) ->
  forall a2 a1, nonempty_pred a2 -> nonempty_pred a1 -> fA a2 a1 <> QBottom.
Proof.
  move=> Hs a2 a1 [c2 Hc2] [c1 Hc1].
  apply: (QuadrivalentTheory.in_gamma_not_bottom _ (f c2 c1)).
  apply: (Hs a2 a1). by exists c2, c1.
Qed.

Definition eqb_nb (x y : nbzic) : nb_quadrivalent :=
  exist _ (eqb_raw (`x) (`y))
    (cmp_raw_non_bottom _ _ eqb_raw_sound _ _
       (rawzic_maximally_reduced_nonempty _ (proj2_sig x))
       (rawzic_maximally_reduced_nonempty _ (proj2_sig y))).

Definition leb_nb (x y : nbzic) : nb_quadrivalent :=
  exist _ (leb_raw (`x) (`y))
    (cmp_raw_non_bottom _ _ leb_raw_sound _ _
       (rawzic_maximally_reduced_nonempty _ (proj2_sig x))
       (rawzic_maximally_reduced_nonempty _ (proj2_sig y))).

Definition ltb_nb (x y : nbzic) : nb_quadrivalent :=
  exist _ (ltb_raw (`x) (`y))
    (cmp_raw_non_bottom _ _ ltb_raw_sound _ _
       (rawzic_maximally_reduced_nonempty _ (proj2_sig x))
       (rawzic_maximally_reduced_nonempty _ (proj2_sig y))).

(** ** The two halves of [leb], over arbitrary operand sets.

    [interval_leb] answers "[true] is possible" by [l2 ≤ h1] and "[false]
    is possible" by [l1 < h2]. Both are decisions rather than
    over-approximations, because a ⊑-least interval has its finite bounds
    attained *in the abstracted set* — [glbtop_below_witness] /
    [lubtop_above_witness], which cover the [Top] side by unboundedness.

    Leastness yields witnesses only under a double negation, so that is
    where these conclude; [to_quadrivalent_is_alpha] is the combinator that
    accepts them, and the reason the published result is [IsAlpha] rather
    than [ExactlyRepresents]. *)

(** A concrete point between the two bounds, which is what the boolean test
    asserts the existence of. *)
Lemma may_be_true_leb_point (l2 h1 : WithTop.with_top Z) :
  may_be_true_leb l2 h1 = true ->
  exists t : Z, t ∈ γ[glbtop] l2 /\ t ∈ γ[lubtop] h1.
Proof.
  case: l2 => [|a]; case: h1 => [|b] //= H.
  - by exists 0.
  - by exists b; split=> //; unfold_set; simpl; lia.
  - by exists a; split=> //; unfold_set; simpl; lia.
  - move/Z.leb_le: H => H. by exists a; split; unfold_set; simpl; lia.
Qed.

(** ...and two points the wrong way round, for the [false] half. *)
Lemma may_be_false_leb_points (h2 l1 : WithTop.with_top Z) :
  may_be_false_leb h2 l1 = true ->
  exists t1 t2 : Z, t1 < t2 /\ t1 ∈ γ[glbtop] l1 /\ t2 ∈ γ[lubtop] h2.
Proof.
  case: h2 => [|b]; case: l1 => [|a] //= H.
  - by exists 0, 1.
  - by exists a, (a + 1); split; [lia | split; unfold_set; simpl; lia].
  - by exists (b - 1), b; split; [lia | split; unfold_set; simpl; lia].
  - move: H => /Bool.negb_true_iff /Z.leb_gt H.
    by exists a, b; split; [lia | split; unfold_set; simpl; lia].
Qed.

Lemma may_be_true_leb_complete (i2 i1 : ZInterval.interval) (S2 S1 : ℘ Z) :
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) i1 S1 ->
  may_be_true_leb (fst i2) (snd i1) = true ->
  ~ ~ (true ∈ collecting_binary_forward Z.leb S2 S1).
Proof.
  move: i2 i1 => [l2 h2] [l1 h1].
  move/Conjunction.is_alpha_pair_iff => [Hg2 _].
  move/Conjunction.is_alpha_pair_iff => [_ Hl1] /= Hmt Hn.
  have [t [Ht2 Ht1]] := may_be_true_leb_point l2 h1 Hmt.
  apply: (glbtop_below_witness l2 S2 t Ht2 Hg2) => -[c2 [Hc2 Hc2t]].
  apply: (lubtop_above_witness h1 S1 t Ht1 Hl1) => -[c1 [Hc1 Htc1]].
  apply: Hn. exists c2, c1. split=> //. split=> //. by apply/Z.leb_le; lia.
Qed.

Lemma may_be_false_leb_complete (i2 i1 : ZInterval.interval) (S2 S1 : ℘ Z) :
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) i1 S1 ->
  may_be_false_leb (snd i2) (fst i1) = true ->
  ~ ~ (false ∈ collecting_binary_forward Z.leb S2 S1).
Proof.
  move: i2 i1 => [l2 h2] [l1 h1].
  move/Conjunction.is_alpha_pair_iff => [_ Hh2].
  move/Conjunction.is_alpha_pair_iff => [Hg1 _] /= Hmf Hn.
  have [t1 [t2 [Hlt [Ht1 Ht2]]]] := may_be_false_leb_points h2 l1 Hmf.
  apply: (glbtop_below_witness l1 S1 t1 Ht1 Hg1) => -[c1 [Hc1 Hc1t]].
  apply: (lubtop_above_witness h2 S2 t2 Ht2 Hh2) => -[c2 [Hc2 Htc2]].
  apply: Hn. exists c2, c1. split=> //. split=> //. by apply/Z.leb_gt; lia.
Qed.

(** The converse halves: the tests are sound, which needs only the operands'
    over-approximation and no witness at all. *)
Lemma may_be_true_leb_sound (i2 i1 : ZInterval.interval) (S2 S1 : ℘ Z) :
  S2 ⊆ γ[itv] i2 -> S1 ⊆ γ[itv] i1 ->
  true ∈ collecting_binary_forward Z.leb S2 S1 ->
  may_be_true_leb (fst i2) (snd i1) = true.
Proof.
  move: i2 i1 => [l2 h2] [l1 h1] Hs2 Hs1 [c2 [c1 [Hc2 [Hc1 /Z.leb_le Hle]]]].
  have Hi2 := Hs2 _ Hc2. have Hi1 := Hs1 _ Hc1. clear Hs2 Hs1.
  case: l2 Hi2 => [|a] Hi2 //=; case: h1 Hi1 => [|b] Hi1 //=.
  apply/Z.leb_le.
  have := gamma_itv_low a h2 c2 Hi2. have := gamma_itv_high l1 b c1 Hi1. lia.
Qed.

Lemma may_be_false_leb_sound (i2 i1 : ZInterval.interval) (S2 S1 : ℘ Z) :
  S2 ⊆ γ[itv] i2 -> S1 ⊆ γ[itv] i1 ->
  false ∈ collecting_binary_forward Z.leb S2 S1 ->
  may_be_false_leb (snd i2) (fst i1) = true.
Proof.
  move: i2 i1 => [l2 h2] [l1 h1] Hs2 Hs1 [c2 [c1 [Hc2 [Hc1 /Z.leb_gt Hgt]]]].
  have Hi2 := Hs2 _ Hc2. have Hi1 := Hs1 _ Hc1. clear Hs2 Hs1.
  case: h2 Hi2 => [|b] Hi2 //=; case: l1 Hi1 => [|a] Hi1 //=.
  apply/Bool.negb_true_iff. apply/Z.leb_gt.
  have := gamma_itv_high l2 b c2 Hi2. have := gamma_itv_low a h1 c1 Hi1. lia.
Qed.

(** ** [interval_leb] is α-complete on the interval components. *)
Lemma interval_leb_is_alpha (i2 i1 : ZInterval.interval) (S2 S1 : ℘ Z) :
  IsAlpha (A:=itv) i2 S2 -> IsAlpha (A:=itv) i1 S1 ->
  IsAlpha (A:=qv) (interval_leb i2 i1)
    (collecting_binary_forward Z.leb S2 S1).
Proof.
  move: i2 i1 => [l2 h2] [l1 h1] Ha2 Ha1.
  have Hs2 : S2 ⊆ γ[itv] (l2, h2) by apply: (proj2 (Ha2 (l2, h2))); reflexivity.
  have Hs1 : S1 ⊆ γ[itv] (l1, h1) by apply: (proj2 (Ha1 (l1, h1))); reflexivity.
  apply: to_quadrivalent_is_alpha.
  - exact: (may_be_true_leb_sound (l2, h2) (l1, h1) S2 S1).
  - exact: (may_be_false_leb_sound (l2, h2) (l1, h1) S2 S1).
  - exact: (may_be_true_leb_complete (l2, h2) (l1, h1) S2 S1).
  - exact: (may_be_false_leb_complete (l2, h2) (l1, h1) S2 S1).
Qed.

(** ** [leb] on the product: the congruence half carries nothing.

    [leb_raw] is the interval component alone, and that component is already
    α-complete, so the product operation is too: [rawzic_is_alpha_split] peels
    the operands and [interval_leb_is_alpha] does the rest. *)
Lemma leb_raw_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete rawzic rawzic qv leb_raw
    (collecting_binary_forward Z.leb) a2 a1 S2 S1.
Proof.
  move: a2 a1 => [i2 c2] [i1 c1].
  move=> /rawzic_is_alpha_split [Hi2 _] /rawzic_is_alpha_split [Hi1 _].
  exact: interval_leb_is_alpha.
Qed.

(** [ltb] is [leb] swapped and negated, and both halves of that transport:
    [collecting_binary_forward_negb_dual] on the concrete side,
    [abs_negb_alpha_complete] on the abstract one. *)
Lemma ltb_raw_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete rawzic rawzic qv ltb_raw
    (collecting_binary_forward Z.ltb) a2 a1 S2 S1.
Proof.
  move=> Ha2 Ha1.
  apply: (is_alpha_set_equiv _ (collecting_forward Concrete.negb
            (collecting_binary_forward Z.leb S1 S2))).
  - symmetry. apply: (collecting_binary_forward_negb_dual Z.ltb Z.leb) => a b.
    by rewrite Z.ltb_antisym.
  - exact: (abs_negb_alpha_complete _ _ (leb_raw_alpha_complete a1 a2 S1 S2 Ha1 Ha2)).
Qed.

(** ** The typed operands.

    [nbzic] and the raw product agree on α
    ([is_alpha_nbzic_iff_is_alpha_rawzic]), so the subset layer costs
    nothing. *)
Lemma leb_nb_alpha_complete (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  IsAlpha (A:=nbzic) a2 S2 -> IsAlpha (A:=nbzic) a1 S1 ->
  IsAlpha (A:=qv) (leb_raw (`a2) (`a1)) (collecting_binary_forward Z.leb S2 S1).
Proof.
  move=> Ha2 Ha1.
  exact: (leb_raw_alpha_complete (`a2) (`a1) S2 S1
            (proj1 (is_alpha_nbzic_iff_is_alpha_rawzic a2 S2) Ha2)
            (proj1 (is_alpha_nbzic_iff_is_alpha_rawzic a1 S1) Ha1)).
Qed.

Lemma ltb_nb_alpha_complete (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  IsAlpha (A:=nbzic) a2 S2 -> IsAlpha (A:=nbzic) a1 S1 ->
  IsAlpha (A:=qv) (ltb_raw (`a2) (`a1)) (collecting_binary_forward Z.ltb S2 S1).
Proof.
  move=> Ha2 Ha1.
  exact: (ltb_raw_alpha_complete (`a2) (`a1) S2 S1
            (proj1 (is_alpha_nbzic_iff_is_alpha_rawzic a2 S2) Ha2)
            (proj1 (is_alpha_nbzic_iff_is_alpha_rawzic a1 S1) Ha1)).
Qed.

(** ** [eqb] is best.

    The three-way match is the [to_quadrivalent] of the two halves — on
    operands with a non-empty γ, which is every [nbzic]. The case it
    optimises away is a pair whose point interval its congruence does not
    contain: γ-empty, where [QFalse] is sound but [QBottom] would be better,
    and only the API's non-emptiness rules it out. *)
Lemma eqb_raw_E (a2 a1 : rawzic) :
  (exists z, z ∈ γ[rawzic] a2) -> (exists z, z ∈ γ[rawzic] a1) ->
  eqb_raw a2 a1 =
    to_quadrivalent
      (negb (ZIntervalCongruence.disjointb a2 a1))
      (match ZInterval.is_singleton (fst a2), ZInterval.is_singleton (fst a1) with
       | Some x2, Some x1 => negb (Z.eqb x2 x1)
       | _, _ => true
       end).
Proof.
  move=> [w2 Hw2] [w1 Hw1]. rewrite /eqb_raw.
  (* the point of a point interval is in γ as soon as γ is non-empty *)
  have Hpt : forall (a : rawzic) (x w : Z), ZInterval.is_singleton (fst a) = Some x ->
             w ∈ γ[rawzic] a -> w = x.
  { move=> a x w Hs /gamma_fst_itv Hw. move: Hs Hw. case: (fst a) => l h Hs Hw.
    by apply: (proj1 (proj1 (ZIntervalTheory.is_singleton_spec _ _ _) Hs w) Hw). }
  case Hb: (ZIntervalCongruence.disjointb a2 a1) => /=.
  - case Hs2: (ZInterval.is_singleton (fst a2)) => [x2|] //.
    case Hs1: (ZInterval.is_singleton (fst a1)) => [x1|] //.
    have -> : (x2 =? x1) = false.
    { apply/Z.eqb_neq => Heq. apply: (disjointb_empty a2 a1 x2 Hb). split.
      - by rewrite -(Hpt _ _ _ Hs2 Hw2).
      - by rewrite Heq -(Hpt _ _ _ Hs1 Hw1). }
    by [].
  - case Hs2: (ZInterval.is_singleton (fst a2)) => [x2|] //.
    case Hs1: (ZInterval.is_singleton (fst a1)) => [x1|] //.
    have [z [Hz2 Hz1]] := disjointb_witness a2 a1 Hb.
    have -> : (x2 =? x1) = true
      by apply/Z.eqb_eq; rewrite -(Hpt _ _ _ Hs2 Hz2) -(Hpt _ _ _ Hs1 Hz1).
    by [].
Qed.

Lemma eqb_raw_best (a2 a1 : nbzic) :
  BestAbstraction (A:=qv) (eqb_raw (`a2) (`a1))
    (collecting_binary_forward Z.eqb (γ[nbzic] a2) (γ[nbzic] a1)).
Proof.
  have Hne2 := rawzic_maximally_reduced_nonempty (`a2) (proj2_sig a2).
  have Hne1 := rawzic_maximally_reduced_nonempty (`a1) (proj2_sig a1).
  have Hpt : forall (a : rawzic) (x w : Z),
      ZInterval.is_singleton (fst a) = Some x -> w ∈ γ[rawzic] a -> w = x.
  { move=> a x w Hs /gamma_fst_itv Hw. move: Hs Hw. case: (fst a) => l h Hs Hw.
    by apply: (proj1 (proj1 (ZIntervalTheory.is_singleton_spec _ _ _) Hs w) Hw). }
  apply/is_alpha_iff_best_abstraction.
  rewrite (eqb_raw_E (`a2) (`a1) Hne2 Hne1).
  apply: to_quadrivalent_is_alpha.
  - (* true realised => the meet is not empty *)
    move=> [c2 [c1 [Hc2 [Hc1 /Z.eqb_eq Heq]]]]. apply/Bool.negb_true_iff.
    case Hb: (ZIntervalCongruence.disjointb _ _) => //.
    exfalso. apply: (disjointb_empty (`a2) (`a1) c2 Hb).
    split; first exact: (proj1 (nbzic_gammaE a2 c2) Hc2).
    rewrite Heq. exact: (proj1 (nbzic_gammaE a1 c1) Hc1).
  - (* false realised => the two operands are not the same point *)
    move=> [c2 [c1 [Hc2 [Hc1 /Z.eqb_neq Hne]]]].
    case Hs2: (ZInterval.is_singleton (fst (`a2))) => [x2|] //.
    case Hs1: (ZInterval.is_singleton (fst (`a1))) => [x1|] //.
    apply/Bool.negb_true_iff. apply/Z.eqb_neq.
    by rewrite -(Hpt _ _ _ Hs2 (proj1 (nbzic_gammaE a2 c2) Hc2))
               -(Hpt _ _ _ Hs1 (proj1 (nbzic_gammaE a1 c1) Hc1)).
  - (* a non-empty meet exhibits an equal pair *)
    move=> /Bool.negb_true_iff Hb Hn.
    have [z [Hz2 Hz1]] := disjointb_witness (`a2) (`a1) Hb.
    apply: Hn. exists z, z.
    split; first exact: (proj2 (nbzic_gammaE a2 z) Hz2).
    split; first exact: (proj2 (nbzic_gammaE a1 z) Hz1).
    exact: Z.eqb_refl.
  - (* an operand that is not a point exhibits an unequal pair *)
    move=> Hmf Hn.
    have Hin2 : forall z, z ∈ γ[rawzic] (nb_car a2) -> z ∈ γ[nbzic] a2
      by move=> z Hz; exact: (proj2 (nbzic_gammaE a2 z) Hz).
    have Hin1 : forall z, z ∈ γ[rawzic] (nb_car a1) -> z ∈ γ[nbzic] a1
      by move=> z Hz; exact: (proj2 (nbzic_gammaE a1 z) Hz).
    case Hs2: (ZInterval.is_singleton (fst (`a2))) => [x2|]; last first.
    { apply: (not_singleton_two_witnesses_is_alpha _ _ (nb_itv_is_alpha a2) Hs2)
        => -[z1 [z2 [Hz1 [Hz2 Hz12]]]].
      have [c1 Hc1] := Hne1.
      apply: Hn. case: (Z.eq_dec z1 c1) => [Heq|Hne].
      - exists z2, c1. split; first exact: Hin2.
        split; first exact: Hin1. apply/Z.eqb_neq. lia.
      - exists z1, c1. split; first exact: Hin2.
        split; first exact: Hin1. by apply/Z.eqb_neq. }
    case Hs1: (ZInterval.is_singleton (fst (`a1))) => [x1|]; last first.
    { apply: (not_singleton_two_witnesses_is_alpha _ _ (nb_itv_is_alpha a1) Hs1)
        => -[z1 [z2 [Hz1 [Hz2 Hz12]]]].
      have [c2 Hc2] := Hne2.
      apply: Hn. case: (Z.eq_dec z1 c2) => [Heq|Hne].
      - exists c2, z2. split; first exact: Hin2.
        split; first exact: Hin1. apply/Z.eqb_neq. lia.
      - exists c2, z1. split; first exact: Hin2.
        split; first exact: Hin1. apply/Z.eqb_neq. lia. }
    move: Hmf. rewrite Hs2 Hs1 => /Bool.negb_true_iff /Z.eqb_neq Hx.
    apply: (singleton_witness_is_alpha _ _ _ (nb_itv_is_alpha a2) Hs2) => Hx2.
    apply: (singleton_witness_is_alpha _ _ _ (nb_itv_is_alpha a1) Hs1) => Hx1.
    apply: Hn. exists x2, x1. split; first exact: Hin2.
    split; first exact: Hin1. by apply/Z.eqb_neq.
Qed.

(** ** ...and best is the ceiling: [eqb] is not α-complete.

    The [true] half asks whether the two *sets* intersect, and the domain
    cannot see a hole: [{0,2,6}] and [{4}] abstract to [([0,6], 0 + 2ℤ)] and
    [{4}], whose γ's meet at [4] although the sets are disjoint. So [QTop] is
    forced by the operands and [QFalse] is the right answer for the sets.

    Contrast [leb_raw_alpha_complete]: a comparison reads a set only through
    its extremes, which α does record, while equality reads it through
    membership, which α does not. *)
Section EqbNotAlphaComplete.

Definition eqb_S2 : ℘ Z := {[ x | x = 0 \/ x = 2 \/ x = 6 ]}.
Definition eqb_S1 : ℘ Z := {[ x | x = 4 ]}.

Definition eqb_a2 : nbzic :=
  interval_cong_elt 0 6 0 2
    ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 3) ltac:(lia).

(** Every interval × congruence enclosure of [{0,2,6}] also admits [4]: the
    interval covers [[0,6]] by convexity, and a modulus dividing both [2] and
    [6] divides [4]. The shape of [quad_enclosure_has_1]
    ([ComponentwiseTheory.v]). *)
Lemma eqb_S2_enclosure_has_4 (b : rawzic) :
  eqb_S2 ⊆ γ[rawzic] b -> (4:Z) ∈ γ[rawzic] b.
Proof.
  case: b => [[l h] [[r m] Hm]] Hsub.
  have mem : forall k : Z, k = 0 \/ k = 2 \/ k = 6 ->
             k ∈ γ[rawzic] ((l, h), exist _ (r, m) Hm).
  { move=> k Hk. apply: Hsub. rewrite /eqb_S2. by apply/propset_elem_of_iff. }
  have [H0i H0c] := mem 0 (or_introl eq_refl).
  have [H2i H2c] := mem 2 (or_intror (or_introl eq_refl)).
  have [H6i H6c] := mem 6 (or_intror (or_intror eq_refl)).
  have H0c' : (m | 0 - r) := H0c.
  have H2c' : (m | 2 - r) := H2c.
  split.
  - apply: (itv_convex (l, h) 0 6 4 H0i H6i); lia.
  - have Hm2 : (m | 2).
    { have H := Z.divide_sub_r m (2 - r) (0 - r) H2c' H0c'.
      by replace (2 - r - (0 - r)) with 2 in H by lia. }
    have Hm4 : (m | 4) by have [k Hk] := Hm2; exists (2 * k); lia.
    have Hd : (m | 4 - r).
    { have H := Z.divide_add_r m 4 (0 - r) Hm4 H0c'.
      by replace (4 + (0 - r)) with (4 - r) in H by lia. }
    exact: Hd.
Qed.

Lemma eqb_a2_is_alpha : IsAlpha (A:=nbzic) eqb_a2 eqb_S2.
Proof.
  apply/(is_alpha_nbzic_iff_is_alpha_rawzic eqb_a2 eqb_S2).
  apply/(is_alpha_same_abstraction (A:=rawzic) (`eqb_a2)
           (γ[rawzic] (`eqb_a2)) eqb_S2).
  - move=> z /propset_elem_of_iff Hz.
    apply/(nbzic_gammaE eqb_a2 z). apply/rawzic_gammaE. rewrite /eqb_a2 /=.
    split; first by unfold_set; simpl; lia.
    case: Hz => [->|[->|->]]; by [exists 0 | exists 1 | exists 3].
  - move=> b Hb z Hz.
    have H4 := eqb_S2_enclosure_has_4 b Hb.
    have Hmem : forall k : Z, k = 0 \/ k = 2 \/ k = 6 -> k ∈ γ[rawzic] b
      by move=> k Hk; apply: Hb; rewrite /eqb_S2; apply/propset_elem_of_iff.
    move/rawzic_gammaE: Hz => [Hi Hc].
    have Hb6 : 0 <= z <= 6 by move: Hi; rewrite /eqb_a2 /=; unfold_set; simpl; lia.
    have [k Hk] : (2 | z - 0) := Hc.
    have Hz4 : z = 0 \/ z = 2 \/ z = 4 \/ z = 6 by lia.
    case: Hz4 => [->|[->|[->|->]]]; try exact: H4;
      apply: Hmem; by [left | right; left | right; right].
  - apply/is_alpha_iff_best_abstraction. exact: (proj2_sig eqb_a2).
Qed.

Lemma eqb_a1_is_alpha : IsAlpha (A:=nbzic) (singleton_nb 4) eqb_S1.
Proof.
  apply: exact_is_is_alpha. rewrite /ExactlyRepresents /eqb_S1.
  exact: (singleton_nb_gamma 4).
Qed.

Lemma eqb_raw_no_alpha_complete :
  ~ (forall (a2 a1 : nbzic) (S2 S1 : ℘ Z),
       IsAlpha (A:=nbzic) a2 S2 -> IsAlpha (A:=nbzic) a1 S1 ->
       IsAlpha (A:=qv) (eqb_raw (`a2) (`a1))
         (collecting_binary_forward Z.eqb S2 S1)).
Proof.
  move=> Hac.
  have Halpha := Hac eqb_a2 (singleton_nb 4) eqb_S2 eqb_S1
                     eqb_a2_is_alpha eqb_a1_is_alpha.
  have Hsub : collecting_binary_forward Z.eqb eqb_S2 eqb_S1 ⊆ γ[qv] QFalse.
  { move=> b [c2 [c1 [/propset_elem_of_iff Hc2 [/propset_elem_of_iff Hc1 <-]]]].
    apply/in_QFalse_iff. apply/Z.eqb_neq. lia. }
  have Hle := proj1 (Halpha QFalse) Hsub.
  by move: Hle; rewrite /eqb_a2; vm_compute.
Qed.

End EqbNotAlphaComplete.
