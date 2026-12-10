(* ComponentwiseTheory.v - the componentwise transfer functions of the
   ZIntervalCongruence single-value abstraction: [Z.add], [Z.sub] and
   [Z.mul]. Their abstract operation is the two component transfer
   functions run side by side ([add_raw], [sub_raw], [mul_raw] in
   [ZIntervalCongruenceOps]), which is why none of them needs a [reduce].
   That argument is made once here and instantiated three times. *)

(* STATUS: add, sub, mul: α-complete, with no side condition, on both
     [rawzic] ([<op>_raw_alpha_complete]) and [nbzic]
     ([<op>_reduced_alpha_complete]), hence best ([<op>_reduced_best]).
   add: not γ-exact ([add_reduced_not_gamma_exact]), because no element of
     the domain has that sum as its concretization.

   The raw operations live in [ZIntervalCongruenceOps.v]. The user-facing
   ones are [add_reduced], [sub_reduced] and [mul_reduced], typed on the
   non-bottom maximally-reduced domain [nbzic]: the three operations send
   non-empty sets to non-empty sets, so there is no bottom case here, and
   composing with operations that can be empty is the caller's job. *)
From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice
  AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruenceTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.AddTheory
  Transfer_function.ZInterval.MulTheory
  Transfer_function.ZCongruence.ZCongruenceOps
  Transfer_function.ZCongruence.AddTheory
  Transfer_function.ZCongruence.MulTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.

Import ZIntervalCongruenceOps.Private.

Open Scope Z_scope.

(** * The shared argument.

    An operation is componentwise when [op (i2, c2) (i1, c1)] equals
    [(fi i2 i1, fc c2 c1)]; that is [Hop] below, and [eq_refl] proves it
    at each call site. From there the four lemmas go from α-completeness
    of [fi] and [fc] to bestness of the [nbzic]-typed operation, so an
    instantiation only names the concrete [f] and its two component
    lemmas. *)

Section Componentwise.

(** ** α-completeness on the plain product base [rawzic]. *)
Lemma componentwise_raw_alpha_complete
  (f : Z -> Z -> Z)
  (fi : ZInterval.interval -> ZInterval.interval -> ZInterval.interval)
  (fc : zcongruence -> zcongruence -> zcongruence)
  (op : rawzic -> rawzic -> rawzic)
  (Hi : forall i2 i1 S2 S1,
        binary_alpha_complete itv itv itv fi
          (collecting_binary_forward f) i2 i1 S2 S1)
  (Hc : forall c2 c1 S2 S1,
        binary_alpha_complete cong cong cong fc
          (collecting_binary_forward f) c2 c1 S2 S1)
  (Hop : forall i2 c2 i1 c1, op (i2, c2) (i1, c1) = (fi i2 i1, fc c2 c1))
  (a2 a1 : rawzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete rawzic rawzic rawzic op
    (collecting_binary_forward f) a2 a1 S2 S1.
Proof using.
  rewrite /binary_alpha_complete.
  move: a2 a1 => [i2 c2] [i1 c1] Ha2 Ha1.
  have [Hi2 Hc2] := proj1 (rawzic_is_alpha_split i2 c2 S2) Ha2.
  have [Hi1 Hc1] := proj1 (rawzic_is_alpha_split i1 c1 S1) Ha1.
  rewrite Hop.
  apply/(rawzic_is_alpha_split (fi i2 i1) (fc c2 c1)).
  split; last exact: Hc c2 c1 S2 S1 Hc2 Hc1.
  exact: Hi i2 i1 S2 S1 Hi2 Hi1.
Qed.

(** ** Maximal reduction is preserved — the obligation the [nbzic]-typed
       operation has to discharge.

    Only maximal reduction of the operands is needed: it makes each
    operand α of its own γ, and α-completeness does the rest. *)
Lemma componentwise_preserves_maximally_reduced
  (f : Z -> Z -> Z) (op : rawzic -> rawzic -> rawzic)
  (Hac : forall a2 a1 S2 S1,
         binary_alpha_complete rawzic rawzic rawzic op
           (collecting_binary_forward f) a2 a1 S2 S1)
  (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  MaximallyReduced (A:=rawzic) (op a2 a1).
Proof using.
  move=> Hmr2 Hmr1.
  have Ha2 : IsAlpha (A:=rawzic) a2 (γ[rawzic] a2)
    by apply/is_alpha_iff_best_abstraction.
  have Ha1 : IsAlpha (A:=rawzic) a1 (γ[rawzic] a1)
    by apply/is_alpha_iff_best_abstraction.
  apply: (is_alpha_maximally_reduced (A:=rawzic) (op a2 a1)
            (collecting_binary_forward f (γ[rawzic] a2) (γ[rawzic] a1))).
  exact: (Hac a2 a1 _ _ Ha2 Ha1).
Qed.

(** ** α-completeness of the typed operation, at arbitrary operand sets.

    Stronger than bestness, which fixes the sets to the operands' own
    concretizations, and it uses nothing new about the operation: the three
    transports across the [Subset] layer carry it, all of them
    [is_alpha_nbzic_iff_is_alpha_rawzic]. [Hcar] says the typed operation is
    the raw one under the subset wrapper, again [eq_refl] at each call
    site. *)
Lemma componentwise_reduced_alpha_complete
  (f : Z -> Z -> Z) (op : rawzic -> rawzic -> rawzic)
  (opnb : nbzic -> nbzic -> nbzic)
  (Hcar : forall x y : nbzic, proj1_sig (opnb x y) = op (`x) (`y))
  (Hac : forall a2 a1 S2 S1,
         binary_alpha_complete rawzic rawzic rawzic op
           (collecting_binary_forward f) a2 a1 S2 S1)
  (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete nbzic nbzic nbzic opnb
    (collecting_binary_forward f) a2 a1 S2 S1.
Proof using.
  move=> Ha2 Ha1.
  apply/(is_alpha_nbzic_iff_is_alpha_rawzic (opnb a2 a1)).
  rewrite Hcar.
  exact: (Hac (`a2) (`a1) S2 S1
            (proj1 (is_alpha_nbzic_iff_is_alpha_rawzic a2 S2) Ha2)
            (proj1 (is_alpha_nbzic_iff_is_alpha_rawzic a1 S1) Ha1)).
Qed.

(** ** Bestness, a corollary of the previous lemma: every [nbzic] element
       is maximally reduced ([nbzic_maximally_reduced]), so α-completeness
       at the operands' own concretizations is [binary_best]
       ([binary_alpha_complete_to_best], whose operand witnesses are the
       two [have]s below). *)
Lemma componentwise_reduced_best
  (f : Z -> Z -> Z) (opnb : nbzic -> nbzic -> nbzic)
  (Hac : forall a2 a1 S2 S1,
         binary_alpha_complete nbzic nbzic nbzic opnb
           (collecting_binary_forward f) a2 a1 S2 S1) :
  binary_best nbzic nbzic nbzic opnb (collecting_binary_forward f).
Proof using.
  move=> [a2 m2] [a1 m1].
  have MR2 := nbzic_maximally_reduced (exist _ a2 m2).
  have MR1 := nbzic_maximally_reduced (exist _ a1 m1).
  apply: (binary_alpha_complete_to_best nbzic nbzic nbzic).
  exact: Hac.
Qed.

End Componentwise.

(** * [add]. *)

Lemma add_raw_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete rawzic rawzic rawzic add_raw
    (collecting_binary_forward Z.add) a2 a1 S2 S1.
Proof.
  exact: (componentwise_raw_alpha_complete Z.add ZIntervalOps.interval_add
            ZCongruenceOps.cong_add add_raw
            interval_add_alpha_complete cong_add_alpha_complete
            (fun _ _ _ _ => eq_refl)).
Qed.

Lemma add_raw_preserves_maximally_reduced (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  MaximallyReduced (A:=rawzic) (add_raw a2 a1).
Proof.
  exact: (componentwise_preserves_maximally_reduced Z.add add_raw
            add_raw_alpha_complete a2 a1).
Qed.

(** The typed operation through which "[add] returns a maximally-reduced
    element when given maximally-reduced ones" holds. Extracts to
    [add_raw]. *)
Definition add_reduced (x y : nbzic) : nbzic :=
  exist _ (add_raw (`x) (`y))
    (add_raw_preserves_maximally_reduced (`x) (`y)
       (proj2_sig x) (proj2_sig y)).

Lemma add_reduced_alpha_complete (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete nbzic nbzic nbzic add_reduced
    (collecting_binary_forward Z.add) a2 a1 S2 S1.
Proof.
  exact: (componentwise_reduced_alpha_complete Z.add add_raw add_reduced
            (fun _ _ => eq_refl) add_raw_alpha_complete a2 a1 S2 S1).
Qed.

Lemma add_reduced_best :
  binary_best nbzic nbzic nbzic add_reduced
    (collecting_binary_forward Z.add).
Proof.
  exact: (componentwise_reduced_best Z.add add_reduced
            add_reduced_alpha_complete).
Qed.

(** [add] is non-bottom in and non-bottom out (per the transfer-function
    convention): the user-facing operation is [add_reduced] above, on the
    non-bottom maximally-reduced domain [nbzic]. Bottom
    short-circuiting, when composing with operations that can be empty, is
    the caller's responsibility — there is no [zic]-typed [add]. *)

(** * [sub].

    [sub_raw] differs from [add_raw] only in the two component operations,
    and both of those are α-complete for the same reason their [add]
    counterparts are ([interval_sub_alpha_complete], [cong_sub_alpha_complete],
    each derived from [add] and [opp]). *)

Lemma sub_raw_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete rawzic rawzic rawzic sub_raw
    (collecting_binary_forward Z.sub) a2 a1 S2 S1.
Proof.
  exact: (componentwise_raw_alpha_complete Z.sub ZIntervalOps.interval_sub
            ZCongruenceOps.cong_sub sub_raw
            interval_sub_alpha_complete cong_sub_alpha_complete
            (fun _ _ _ _ => eq_refl)).
Qed.

Lemma sub_raw_preserves_maximally_reduced (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  MaximallyReduced (A:=rawzic) (sub_raw a2 a1).
Proof.
  exact: (componentwise_preserves_maximally_reduced Z.sub sub_raw
            sub_raw_alpha_complete a2 a1).
Qed.

Definition sub_reduced (x y : nbzic) : nbzic :=
  exist _ (sub_raw (`x) (`y))
    (sub_raw_preserves_maximally_reduced (`x) (`y)
       (proj2_sig x) (proj2_sig y)).

Lemma sub_reduced_alpha_complete (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete nbzic nbzic nbzic sub_reduced
    (collecting_binary_forward Z.sub) a2 a1 S2 S1.
Proof.
  exact: (componentwise_reduced_alpha_complete Z.sub sub_raw sub_reduced
            (fun _ _ => eq_refl) sub_raw_alpha_complete a2 a1 S2 S1).
Qed.

Lemma sub_reduced_best :
  binary_best nbzic nbzic nbzic sub_reduced
    (collecting_binary_forward Z.sub).
Proof.
  exact: (componentwise_reduced_best Z.sub sub_reduced
            sub_reduced_alpha_complete).
Qed.

(** * [mul]. *)

Lemma mul_raw_alpha_complete (a2 a1 : rawzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete rawzic rawzic rawzic mul_raw
    (collecting_binary_forward Z.mul) a2 a1 S2 S1.
Proof.
  exact: (componentwise_raw_alpha_complete Z.mul ZIntervalOps.interval_mul
            ZCongruenceOps.cong_mul mul_raw
            interval_mul_alpha_complete cong_mul_alpha_complete
            (fun _ _ _ _ => eq_refl)).
Qed.

Lemma mul_raw_preserves_maximally_reduced (a2 a1 : rawzic) :
  MaximallyReduced (A:=rawzic) a2 -> MaximallyReduced (A:=rawzic) a1 ->
  MaximallyReduced (A:=rawzic) (mul_raw a2 a1).
Proof.
  exact: (componentwise_preserves_maximally_reduced Z.mul mul_raw
            mul_raw_alpha_complete a2 a1).
Qed.

Definition mul_reduced (x y : nbzic) : nbzic :=
  exist _ (mul_raw (`x) (`y))
    (mul_raw_preserves_maximally_reduced (`x) (`y)
       (proj2_sig x) (proj2_sig y)).

Lemma mul_reduced_alpha_complete (a2 a1 : nbzic) (S2 S1 : ℘ Z) :
  binary_alpha_complete nbzic nbzic nbzic mul_reduced
    (collecting_binary_forward Z.mul) a2 a1 S2 S1.
Proof.
  exact: (componentwise_reduced_alpha_complete Z.mul mul_raw mul_reduced
            (fun _ _ => eq_refl) mul_raw_alpha_complete a2 a1 S2 S1).
Qed.

Lemma mul_reduced_best :
  binary_best nbzic nbzic nbzic mul_reduced
    (collecting_binary_forward Z.mul).
Proof.
  exact: (componentwise_reduced_best Z.mul mul_reduced
            mul_reduced_alpha_complete).
Qed.

(** * Non-exactness of the (best) addition.

    [add_reduced] computes the *best* abstraction of the collecting sum
    ([add_reduced_best]), yet it is not γ-exact ([binary_exact]): the
    interval × congruence domain simply cannot represent every collecting
    sum exactly.

    Counterexample [{0,8} + {0,3} = {0,3,8,11}]. The non-exactness is a
    property of the *domain*, not of [add_reduced], so we factor it that
    way (general → specific):

    - [quad_enclosure_has_1] — the structural core: every interval ×
      congruence enclosure of [{0,3,8,11}] also admits [1] (the interval
      must cover [[0,11]]; the modulus must divide [gcd 3 8 = 1], so the
      congruence is all of ℤ).
    - [quad_set_not_representable] — hence [{0,3,8,11}] is not in the image
      of [γ]: no element has it as exact concretization.
    - [add_reduced_not_gamma_exact] — the corollary: were [add_reduced]
      exact, its result would exactly represent the collecting sum
      [= {0,3,8,11}], contradicting the above. *)

Section AddNotExact.

(** The concrete set [{0,3,8,11}] — the collecting sum of [{0,8}] and
    [{0,3}] (proved equal in [add_collecting_quad]). The whole argument is
    that this set is not in the image of [γ]. *)
Definition quad_set : ℘ Z := {[ x | x = 0 \/ x = 3 \/ x = 8 \/ x = 11 ]}.

(** *** Structural core.

    Every interval × congruence pair that over-approximates [{0,3,8,11}]
    also admits [1]: the interval contains [0] and [11] hence (by
    [itv_convex]) the whole of [[0,11] ∋ 1]; and the modulus divides both
    [3] and [8], hence [gcd 3 8 = 1], so the congruence class is all of ℤ. *)
Lemma quad_enclosure_has_1 (i : interval) (c : zcongruence) :
  quad_set ⊆ γ[rawzic] (i, c) -> (1:Z) ∈ γ[rawzic] (i, c).
Proof.
  case: i => l h. case: c => [[r m] Hm]. move=> Hsub.
  have mem : forall k : Z, k = 0 \/ k = 3 \/ k = 8 \/ k = 11 ->
              k ∈ γ[rawzic] ((l, h), mk_cong r m Hm).
  { move=> k Hk. apply: Hsub. rewrite /quad_set. by apply/propset_elem_of_iff. }
  have [H0i  H0c]  := mem 0  (or_introl eq_refl).
  have [H3i  H3c]  := mem 3  (or_intror (or_introl eq_refl)).
  have [H8i  H8c]  := mem 8  (or_intror (or_intror (or_introl eq_refl))).
  have [H11i H11c] := mem 11 (or_intror (or_intror (or_intror eq_refl))).
  have H0c' : (m | 0 - r) := H0c.
  have H3c' : (m | 3 - r) := H3c.
  have H8c' : (m | 8 - r) := H8c.
  (* modulus divides gcd(3,8) = 1, so the congruence covers all of ℤ *)
  have Hm3 : (m | 3).
  { have H := Z.divide_sub_r m (3 - r) (0 - r) H3c' H0c'.
    by replace (3 - r - (0 - r)) with 3 in H by lia. }
  have Hm8 : (m | 8).
  { have H := Z.divide_sub_r m (8 - r) (0 - r) H8c' H0c'.
    by replace (8 - r - (0 - r)) with 8 in H by lia. }
  have Hm1 : (m | 1).
  { have Hg := Z.gcd_greatest 3 8 m Hm3 Hm8.
    have e : Z.gcd 3 8 = 1 by []. by rewrite e in Hg. }
  split.
  - (* interval covers 1, by convexity between 0 and 11 *)
    apply: (itv_convex (l, h) 0 11 1 H0i H11i); lia.
  - (* congruence: m | 1 - r, from m | 1 and m | 0 - r *)
    have Hadd := Z.divide_add_r m 1 (0 - r) Hm1 H0c'.
    have Hdiv : (m | 1 - r) by replace (1 - r) with (1 + (0 - r)) by lia.
    exact: Hdiv.
Qed.

(** *** Intermediate fact.

    [{0,3,8,11}] is not exactly representable: no interval × congruence
    element has it as its concretization. Such an element would
    over-approximate the set, hence (by [quad_enclosure_has_1]) admit [1];
    yet it would also be included in the set, forcing the absurd
    [1 ∈ {0,3,8,11}]. *)
Lemma quad_set_not_representable :
  ~ exists a : rawzic, ExactlyRepresents (A := rawzic) a quad_set.
Proof.
  move=> [[i c] Hrep]. have [Hfwd Hbwd] := Hrep.
  have H1 := quad_enclosure_has_1 i c Hbwd.
  have H1q : (1:Z) ∈ quad_set := Hfwd 1 H1.
  move: H1q; rewrite /quad_set => /propset_elem_of_iff [E|[E|[E|E]]]; lia.
Qed.

(** The two operands: [{0,8} = [0,8] ∩ (0+8ℤ)] and [{0,3} = [0,3] ∩ (0+3ℤ)],
    each an exact (two-point) representation. *)
Definition op08 : nbzic :=
  interval_cong_elt 0 8 0 8
    ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 1) ltac:(lia).
Definition op03 : nbzic :=
  interval_cong_elt 0 3 0 3
    ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 1) ltac:(lia).

(** The collecting sum of the two operands is exactly [{0,3,8,11}]:
    [γ op08 = {0,8}], [γ op03 = {0,3}], and their pairwise sums exhaust
    [{0,3,8,11}]. *)
Lemma add_collecting_quad :
  collecting_binary_forward Z.add (γ[nbzic] op08) (γ[nbzic] op03)
    ⊆⊇ quad_set.
Proof.
  (* Membership in each operand: "in range and on the class", both ways. *)
  have e08 : forall z, 0 <= z <= 8 -> (8 | z - 0) -> z ∈ γ[nbzic] op08.
  { move=> z Hb Hc. rewrite /op08. apply/interval_cong_elt_gammaE. by split. }
  have e03 : forall z, 0 <= z <= 3 -> (3 | z - 0) -> z ∈ γ[nbzic] op03.
  { move=> z Hb Hc. rewrite /op03. apply/interval_cong_elt_gammaE. by split. }
  have d08 : forall z, z ∈ γ[nbzic] op08 -> 0 <= z <= 8 /\ (8 | z - 0).
  { move=> z H. rewrite /op08 in H. by move/interval_cong_elt_gammaE: H => H. }
  have d03 : forall z, z ∈ γ[nbzic] op03 -> 0 <= z <= 3 /\ (3 | z - 0).
  { move=> z H. rewrite /op03 in H. by move/interval_cong_elt_gammaE: H => H. }
  rewrite /quad_set. split.
  - (* collecting ⊆ {0,3,8,11}: divide both summands out, then lia *)
    move=> c0 Hcol. unfold_set in Hcol.
    move: Hcol => [c2 [c1 [Hc2 [Hc1 <-]]]].
    move: (d08 _ Hc2) => [Hb2 [k2 Hk2]]. move: (d03 _ Hc1) => [Hb1 [k1 Hk1]].
    apply/propset_elem_of_iff. lia.
  - (* {0,3,8,11} ⊆ collecting: pick the summands for each value *)
    move=> c0 /propset_elem_of_iff [->|[->|[->|->]]]; unfold_set.
    + exists 0, 0. split; [by apply: e08; [lia | exists 0] |].
      split; [by apply: e03; [lia | exists 0] | by []].
    + exists 0, 3. split; [by apply: e08; [lia | exists 0] |].
      split; [by apply: e03; [lia | exists 1] | by []].
    + exists 8, 0. split; [by apply: e08; [lia | exists 1] |].
      split; [by apply: e03; [lia | exists 0] | by []].
    + exists 8, 3. split; [by apply: e08; [lia | exists 1] |].
      split; [by apply: e03; [lia | exists 1] | by []].
Qed.

(** *** Headline (corollary): the best addition is not γ-exact.

    Were [add_reduced] exact, [add_reduced op08 op03] would exactly
    represent the collecting sum [= {0,3,8,11}] (its carrier is a
    [rawzic] element with that concretization), contradicting
    [quad_set_not_representable]. *)
Lemma add_reduced_not_gamma_exact :
  ~ binary_exact nbzic nbzic nbzic add_reduced
      (collecting_binary_forward Z.add).
Proof.
  move=> Hex. apply: quad_set_not_representable.
  exists (nb_car (add_reduced op08 op03)).
  have Hrep := Hex op08 op03.
  have Hgoal : γ[rawzic] (nb_car (add_reduced op08 op03)) ⊆⊇ quad_set.
  { transitivity (collecting_binary_forward Z.add
                    (γ[nbzic] op08) (γ[nbzic] op03)).
    - exact: Hrep.
    - exact: add_collecting_quad. }
  exact: Hgoal.
Qed.

End AddNotExact.

(** * Exact against a point.

    [add_reduced_not_gamma_exact] needs two operands of two points each.
    Against a point [{k}] both components are translates by [k], each exact,
    and the two witnesses they give agree by cancellation. *)

Section AgainstPoint.
  Variables (f : Z -> Z -> Z)
    (fi : ZInterval.interval -> ZInterval.interval -> ZInterval.interval)
    (fc : zcongruence -> zcongruence -> zcongruence)
    (op : rawzic -> rawzic -> rawzic).
  Hypothesis Hop : forall i2 c2 i1 c1, op (i2, c2) (i1, c1) = (fi i2 i1, fc c2 c1).
  Hypothesis Hi : forall i2 i1, ZInterval.non_bottom i2 -> ZInterval.non_bottom i1 ->
    γ[itv] (fi i2 i1) ⊆ collecting_binary_forward f (γ[itv] i2) (γ[itv] i1).
  Hypothesis Hc : forall c2 c1,
    γ[cong] (fc c2 c1) ⊆ collecting_binary_forward f (γ[cong] c2) (γ[cong] c1).
  Hypothesis Hsound : forall a2 a1 : nbzic,
    collecting_binary_forward f (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))
    ⊆ γ[rawzic] (op (nb_car a2) (nb_car a1)).

  Local Lemma componentwise_witnesses (a2 a1 : nbzic) (z : Z) :
    z ∈ γ[rawzic] (op (nb_car a2) (nb_car a1)) ->
    (exists x2 x1, x2 ∈ γ[itv] (fst (nb_car a2)) /\ x1 ∈ γ[itv] (fst (nb_car a1))
                   /\ f x2 x1 = z) /\
    (exists y2 y1, y2 ∈ γ[cong] (snd (nb_car a2)) /\ y1 ∈ γ[cong] (snd (nb_car a1))
                   /\ f y2 y1 = z).
  Proof using Hop Hi Hc.
    move: (nb_itv_non_bottom a2) (nb_itv_non_bottom a1).
    case: (nb_car a2) => i2 c2; case: (nb_car a1) => i1 c1; cbn [fst snd] => H2 H1.
    rewrite Hop => /rawzic_gammaE [Hzi Hzc].
    split; [exact: (Hi _ _ H2 H1 z Hzi) | exact: (Hc _ _ z Hzc)].
  Qed.

  Lemma componentwise_point_right_exact (a2 a1 : nbzic) (k : Z) :
    γ[rawzic] (nb_car a1) ⊆ {[ z | z = k ]} ->
    (forall x y, f x k = f y k -> x = y) ->
    ExactlyRepresents (A:=rawzic) (op (nb_car a2) (nb_car a1))
      (collecting_binary_forward f (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))).
  Proof using Hop Hi Hc Hsound.
    move=> Hk Hinj. split; last exact: Hsound.
    move=> z /componentwise_witnesses [[x2 [x1 [Hx2 [Hx1 Ex]]]] [y2 [y1 [Hy2 [Hy1 Ey]]]]].
    have [Hpi Hpc] := nbzic_point_parts a1 k Hk.
    move: Ex Ey. rewrite (Hpi _ Hx1) (Hpc _ Hy1) => Ex Ey.
    have Exy : x2 = y2 by apply: Hinj; rewrite Ex Ey.
    exists x2, k. split; first by apply/rawzic_gammaE; split; last rewrite Exy.
    split=> //. have [w Hw] := nb_nonempty a1. have Ew : w = k := Hk w Hw. by rewrite -Ew.
  Qed.

  Lemma componentwise_point_left_exact (a2 a1 : nbzic) (k : Z) :
    γ[rawzic] (nb_car a2) ⊆ {[ z | z = k ]} ->
    (forall x y, f k x = f k y -> x = y) ->
    ExactlyRepresents (A:=rawzic) (op (nb_car a2) (nb_car a1))
      (collecting_binary_forward f (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))).
  Proof using Hop Hi Hc Hsound.
    move=> Hk Hinj. split; last exact: Hsound.
    move=> z /componentwise_witnesses [[x2 [x1 [Hx2 [Hx1 Ex]]]] [y2 [y1 [Hy2 [Hy1 Ey]]]]].
    have [Hpi Hpc] := nbzic_point_parts a2 k Hk.
    move: Ex Ey. rewrite (Hpi _ Hx2) (Hpc _ Hy2) => Ex Ey.
    have Exy : x1 = y1 by apply: Hinj; rewrite Ex Ey.
    exists k, x1. split.
    { have [w Hw] := nb_nonempty a2. have Ew : w = k := Hk w Hw. by rewrite -Ew. }
    split=> //. by apply/rawzic_gammaE; split; last rewrite Exy.
  Qed.
End AgainstPoint.

(** Bestness, read as soundness on the raw carrier. *)
Lemma forward_reduced_sound (f : Z -> Z -> Z) (op : nbzic -> nbzic -> nbzic)
  (Hbest : binary_best nbzic nbzic nbzic op (collecting_binary_forward f))
  (a2 a1 : nbzic) :
  collecting_binary_forward f (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))
  ⊆ γ[rawzic] (nb_car (op a2 a1)).
Proof. rewrite -!nb_gamma_car. by case: (Hbest a2 a1). Qed.

Section AddSubPoint.
  Variables (a2 a1 : nbzic) (k : Z).

  Lemma add_raw_point_right_exact : γ[rawzic] (nb_car a1) ⊆ {[ z | z = k ]} ->
    ExactlyRepresents (A:=rawzic) (add_raw (nb_car a2) (nb_car a1))
      (collecting_binary_forward Z.add (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))).
  Proof.
    move=> Hk. apply: (componentwise_point_right_exact Z.add ZIntervalOps.interval_add
      ZCongruenceOps.cong_add add_raw
      (fun _ _ _ _ => eq_refl) (fun i2 i1 H2 H1 => proj1 (interval_add_exact i2 i1 H2 H1))
      (fun c2 c1 => proj1 (cong_add_exact c2 c1))
      (forward_reduced_sound Z.add add_reduced add_reduced_best) a2 a1 k Hk). lia.
  Qed.

  Lemma add_raw_point_left_exact : γ[rawzic] (nb_car a2) ⊆ {[ z | z = k ]} ->
    ExactlyRepresents (A:=rawzic) (add_raw (nb_car a2) (nb_car a1))
      (collecting_binary_forward Z.add (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))).
  Proof.
    move=> Hk. apply: (componentwise_point_left_exact Z.add ZIntervalOps.interval_add
      ZCongruenceOps.cong_add add_raw
      (fun _ _ _ _ => eq_refl) (fun i2 i1 H2 H1 => proj1 (interval_add_exact i2 i1 H2 H1))
      (fun c2 c1 => proj1 (cong_add_exact c2 c1))
      (forward_reduced_sound Z.add add_reduced add_reduced_best) a2 a1 k Hk). lia.
  Qed.

  Lemma sub_raw_point_right_exact : γ[rawzic] (nb_car a1) ⊆ {[ z | z = k ]} ->
    ExactlyRepresents (A:=rawzic) (sub_raw (nb_car a2) (nb_car a1))
      (collecting_binary_forward Z.sub (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))).
  Proof.
    move=> Hk. apply: (componentwise_point_right_exact Z.sub ZIntervalOps.interval_sub
      ZCongruenceOps.cong_sub sub_raw
      (fun _ _ _ _ => eq_refl) (fun i2 i1 H2 H1 => proj1 (interval_sub_exact i2 i1 H2 H1))
      (fun c2 c1 => proj1 (cong_sub_exact c2 c1))
      (forward_reduced_sound Z.sub sub_reduced sub_reduced_best) a2 a1 k Hk). lia.
  Qed.

  Lemma sub_raw_point_left_exact : γ[rawzic] (nb_car a2) ⊆ {[ z | z = k ]} ->
    ExactlyRepresents (A:=rawzic) (sub_raw (nb_car a2) (nb_car a1))
      (collecting_binary_forward Z.sub (γ[rawzic] (nb_car a2)) (γ[rawzic] (nb_car a1))).
  Proof.
    move=> Hk. apply: (componentwise_point_left_exact Z.sub ZIntervalOps.interval_sub
      ZCongruenceOps.cong_sub sub_raw
      (fun _ _ _ _ => eq_refl) (fun i2 i1 H2 H1 => proj1 (interval_sub_exact i2 i1 H2 H1))
      (fun c2 c1 => proj1 (cong_sub_exact c2 c1))
      (forward_reduced_sound Z.sub sub_reduced sub_reduced_best) a2 a1 k Hk). lia.
  Qed.
End AddSubPoint.
