(* STATUS: rem: convention-typed entry point done; sound on all inputs
   (interval + congruence); interval best on three detected cases;
   congruence sound everywhere via the gcd rule.

   [rem_final] and the definitions it calls live in the computational
   layer ([ZIntervalCongruenceOps.v]).

   [rem_final : nbzic -> nbzic -> zic] follows the
   transfer-function convention (non-bottom args, bottom-carrying result).
   It is sound ([rem_final_sound]) for all inputs and *exact* on the
   bottom branch (empty result <-> divisor trivially {0}, the only empty
   case once arguments are non-bottom).

   The result interval is [rem_itv_envelope]: the point [rho] where
   [const_residue] pins the residue, [interval_rem] on the two interval
   components everywhere else. It is *best* on three cases:
   - [const_residue]: constant divisor n with |n| dividing the dividend
     modulus m2 and a single-sign dividend, so the remainder is the
     constant rho = +-(r2 mod |n|) even across many quotient blocks
     ([rem_itv_envelope_const_residue_best]; flagship example
     [[0,100] cap (3 + 10Z)] rem {10} = [3,3]). The interval domain alone
     cannot reach it;
   - [const_block]: constant divisor, dividend within a single quotient
     block ([rem_itv_envelope_const_block_best], via [itv_add_const_best]);
   - [interval_narrow_divb]: every dividend value strictly smaller in
     magnitude than every divisor value, so [Z.rem] is the identity
     ([rem_itv_envelope_narrow_best], via [rem_itv_identity_best]).
   The last two are not tests of their own: [interval_rem] answers them, and
   [rem_itv_envelope_best_of_itv] carries its bestness over. Elsewhere it is
   not best in general, because the congruence thins the operand sets out:
   [[5,15] cap (5 + 10Z)] rem {7} is {5, 1}, hull [[1,5]], where
   [interval_rem] gives [[0,6]] and the gcd congruence is trivial.

   The result congruence is [rem_cong]: [(r2, gcd m2 (gcd r1 m1))],
   sound for every input pair ([rem_cong_sound], from the algebraic rule
   [rem_cong_divide]). Remaining precision work: the interval beyond the
   three cases, and bestness of the congruence beyond the trivial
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
  Transfer_function.ZInterval.AddTheory
  Transfer_function.ZInterval.RemTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.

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

(** *** Constant-divisor, single-block case.

    When the divisor abstraction is a constant [n] and the dividend lies
    entirely within one quotient block (i.e. [Z.quot c2 n] is a constant
    [q] across [γ[rawzic] a2]), [Z.rem c2 n] is the affine map
    [c2 ↦ c2 - n*q]. The result set is then [γ[rawzic] a2] shifted by
    [-(n*q)] — exactly the collecting sum with the singleton [{-(n*q)}],
    so the best interval is obtained by interval addition of a constant. *)

(** [Z.rem] in terms of [Z.quot]. *)
Lemma Z_rem_quot_eq (c n : Z) : Z.rem c n = c - n * Z.quot c n.
Proof. have := Z.quot_rem' c n. lia. Qed.

(** [Z.quot _ n] is constant across an interval whose two endpoints share
    the same quotient: since [Z.quot] (truncation toward zero) is monotone
    in the dividend for fixed [n], equal quotients at the endpoints squeeze
    every value in between to that same block. This is the certificate the
    constant-divisor [rem] case uses to read [q] off the dividend interval. *)
Lemma Z_quot_const_on_interval (l h n c : Z) :
  l <= c <= h -> Z.quot l n = Z.quot h n -> Z.quot c n = Z.quot l n.
Proof.
  move=> [Hlc Hch] Heq.
  case: (Z.lt_trichotomy n 0) => [Hn | [Hn | Hn]].
  - have R : forall x, Z.quot x n = - Z.quot x (- n).
    { move=> x. by rewrite -(Zquot_opp_r x (- n)) Z.opp_involutive. }
    rewrite !R in Heq *.
    have H1 := Z_quot_monotone l c (- n) ltac:(lia) Hlc.
    have H2 := Z_quot_monotone c h (- n) ltac:(lia) Hch.
    lia.
  - subst n. by rewrite !Zquot_0_r.
  - have H1 := Z_quot_monotone l c n ltac:(lia) Hlc.
    have H2 := Z_quot_monotone c h n ltac:(lia) Hch.
    lia.
Qed.

Lemma rem_collecting_const_block (a2 a1 : rawzic) (n q : Z) :
  n <> 0 ->
  (exists c1, c1 ∈ γ[rawzic] a1) ->
  (forall c1, c1 ∈ γ[rawzic] a1 -> c1 = n) ->
  (forall c2, c2 ∈ γ[rawzic] a2 -> Z.quot c2 n = q) ->
  collecting_rem
    (γ[rawzic] a2) (γ[rawzic] a1)
  ⊆⊇ collecting_binary_forward Z.add
       (γ[rawzic] a2) {[ x | x = - (n * q) ]}.
Proof.
  move=> Hn [d1 Hd1] Hconst Hblock.
  apply propset_equiv_iff => x. split.
  - move=> [c2 [c1 [Hc2 [Hc1 [_ Heq]]]]].
    have Hc1n := Hconst c1 Hc1. subst c1.
    rewrite (Z_rem_quot_eq c2 n) (Hblock c2 Hc2) in Heq.
    exists c2, (- (n * q)).
    split; [exact: Hc2 | split; [by apply/propset_elem_of_iff | lia]].
  - move=> [c2 [k [Hc2 [Hk Hsum]]]].
    move/propset_elem_of_iff: Hk => Hk.
    have Hd1n := Hconst d1 Hd1.
    exists c2, n.
    split; [exact: Hc2 | split; [by rewrite -Hd1n | split; [exact: Hn |]]].
    rewrite (Z_rem_quot_eq c2 n) (Hblock c2 Hc2). lia.
Qed.

(** *** Constant-divisor, single-block case — best interval.

    When the divisor is a known constant [n] and the dividend lies in one
    quotient block ([Z.quot c2 n = q] throughout [γ a2]), [Z.rem] is the
    affine map [c2 ↦ c2 - n*q]; the best result interval is then the
    dividend's interval [fst a2] shifted by [-(n*q)]. Combines
    [rem_collecting_const_block] with [itv_add_const_best]. *)
Lemma rem_itv_const_block_best (x y : nbzic) (n q : Z) :
  n <> 0 ->
  (forall c1, c1 ∈ γ[rawzic] (rd_car y) -> c1 = n) ->
  (forall c2, c2 ∈ γ[rawzic] (rd_car x) -> Z.quot c2 n = q) ->
  BestAbstraction (A:=itv) (itv_add_const (- (n * q)) (fst (rd_car x)))
    (collecting_rem
       (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hn Hconst Hblock.
  have Hbest : BestAbstraction (A:=itv) (fst (rd_car x))
                 (γ[rawzic] (rd_car x))
    := is_alpha_is_best_abstraction _ _ (nb_itv_is_alpha x).
  apply: (best_abstraction_equiv (A:=itv)
            (itv_add_const (- (n * q)) (fst (rd_car x)))).
  - exact: (itv_add_const_best (- (n * q)) (fst (rd_car x)) _ Hbest).
  - symmetry.
    exact: (rem_collecting_const_block (rd_car x) (rd_car y) n q Hn
              (nb_nonempty y) Hconst Hblock).
Qed.

(** *** Constant-divisor / single-block detection.

    [const_block a2 a1 = Some (n, q)] when the divisor [a1] is a nonzero
    constant [n] ([is_singleton]) and the dividend's interval [fst a2] lies
    within a single [Z.quot _ n] block (both endpoints have quotient [q]).
    In that case [Z.rem _ n] is the affine map [c2 ↦ c2 - n*q] over
    [γ a2], whose best interval is [fst a2] shifted by [-(n*q)] — the
    shift itself is [itv_add_const] ([ZIntervalOps.v]).  *)
Definition const_block (a2 a1 : ZIntervalCongruence.t) : option (Z * Z) :=
  match ZInterval.is_singleton (fst a1) with
  | Some n =>
      match Z.eq_dec n 0 with
      | left _ => None
      | right Hn =>
          match fst a2 with
          | (WithTop.NotTop l2, WithTop.NotTop h2) =>
              if quot_non_zero l2 n Hn =? quot_non_zero h2 n Hn
              then Some (n, quot_non_zero l2 n Hn) else None
          | _ => None
          end
      end
   | None => None
   end.

(** When [const_block] fires it certifies the three facts feeding
    [rem_collecting_const_block] / [rem_itv_const_block_best]: a nonzero
    constant divisor, and a constant dividend quotient [q]. *)
Lemma const_block_some (a2 a1 : rawzic) (n q : Z) :
  const_block a2 a1 = Some (n, q) ->
  n <> 0 /\
  (forall c1, c1 ∈ γ[rawzic] a1 -> c1 = n) /\
  (forall c2, c2 ∈ γ[rawzic] a2 -> Z.quot c2 n = q).
Proof.
  case: a2 => [ia2 ca2]. rewrite /const_block.
  case Hsg: (ZInterval.is_singleton (fst a1)) => [m|] //.
  case: (Z.eq_dec m 0) => Hm0 //.
  change (fst (ia2, ca2)) with ia2.
  case: ia2 => [[|l2] [|h2]] //.
  case Hq: (ZPrimitives.quot_non_zero l2 m Hm0 =? ZPrimitives.quot_non_zero h2 m Hm0) => // [= Hmn Hqq].
  subst n q.
  move: Hq => /Z.eqb_eq Hq.
  split; [exact: Hm0 | split].
  - exact: is_singleton_sound a1 m Hsg.
  - move=> c2 Hc2.
    move/itv_gammaP: (gamma_fst_itv _ c2 Hc2).
    rewrite /itv_gammab /ZInterval.glb_gammab /ZInterval.lub_gammab => /andP [/Z.leb_le Hle /Z.leb_le Hge].
    have Hb : l2 <= c2 <= h2 by lia.
    rewrite /ZPrimitives.quot_non_zero in Hq.
    exact: Z_quot_const_on_interval l2 h2 m c2 Hb Hq.
Qed.

(** The same certificate read on the interval components: a singleton
    divisor, and a bounded dividend whose endpoints share the quotient. *)
Lemma const_block_shape (a2 a1 : rawzic) (n q : Z) :
  const_block a2 a1 = Some (n, q) ->
  fst a1 = (WithTop.NotTop n, WithTop.NotTop n) /\
  exists l2 h2, fst a2 = (WithTop.NotTop l2, WithTop.NotTop h2) /\
                Z.quot l2 n = q /\ Z.quot h2 n = q.
Proof.
  rewrite /const_block /ZInterval.is_singleton.
  case: (fst a1) => [[|l1] [|h1]] //.
  case: (Z.eqb_spec l1 h1) => [<-|] //.
  case: (Z.eq_dec l1 0) => Hn //.
  case: (fst a2) => [[|l2] [|h2]] //.
  rewrite /quot_non_zero.
  case: (Z.eqb_spec (Z.quot l2 l1) (Z.quot h2 l1)) => // Hq [<- <-].
  split=> //. by exists l2, h2.
Qed.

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

(** *** Constant-divisor, congruence-pinned residue (multi-block).

    When the divisor is a nonzero constant [n] with [|n|] dividing the
    dividend's modulus [m2], every dividend value is congruent to [r2]
    modulo [|n|], so [Z.rem _ n] is *constant* across the whole dividend
    set as soon as the dividend has a single sign — even when it spans
    many quotient blocks (where [const_block] gives up). The result is
    the point interval at [rho = r2 mod |n|] (nonnegative dividend) or
    [rho = -((-r2) mod |n|)] (nonpositive dividend). Flagship example:
    [[0,100] ∩ (3 + 10ℤ)] rem [{10}] yields the point interval [[3,3]]. *)

Lemma itv_positive_or_zerob_spec (i : interval) (c : Z) :
  itv_positive_or_zerob i -> c ∈ γ[itv] i -> 0 <= c.
Proof.
  rewrite /itv_positive_or_zerob. case: i => [[|l] h] //.
  move=> /Z.leb_le Hl [Hlo _].
  have : l <= c by exact: Hlo. lia.
Qed.

Lemma itv_negative_or_zerob_spec (i : interval) (c : Z) :
  itv_negative_or_zerob i -> c ∈ γ[itv] i -> c <= 0.
Proof.
  rewrite /itv_negative_or_zerob. case: i => [l [|h]] //.
  move=> /Z.leb_le Hh [_ Hhi].
  have : c <= h by exact: Hhi. lia.
Qed.

(** What [const_residue] certifies: a nonzero constant divisor [n], and
    a *constant* remainder [rho] across the dividend's concretization. *)
Lemma const_residue_some (a2 a1 : rawzic) (rho : Z) :
  const_residue a2 a1 = Some rho ->
  exists n : Z,
    n <> 0 /\
    (forall c1, c1 ∈ γ[rawzic] a1 -> c1 = n) /\
    (forall c2, c2 ∈ γ[rawzic] a2 -> Z.rem c2 n = rho).
Proof.
  case: a2 => [i2 [[r2 m2] Hm2ge]].
  rewrite /const_residue /=.
  case Hsg: (ZInterval.is_singleton (fst a1)) => [n|] //.
  case: (Z.eq_dec n 0) => [Hn0|Hn].
  - by rewrite /=.
  - case Hguard: (negb (divisible m2 (Z.abs n)
                                 (not_eq_sym (Z.lt_neq 0 (Z.abs n) (proj2 (Z.abs_pos n) Hn))))) => //.
    move: Hguard
      => /Bool.negb_false_iff /Z.eqb_eq Hdiv.
    have HN : 0 < Z.abs n by apply (proj2 (Z.abs_pos n) Hn).
    have [j Hj] := proj1 (Zmod_divides m2 (Z.abs n) ltac:(lia)) Hdiv.
    have HNdvd : (Z.abs n | m2) by rewrite Hj; apply Z.divide_factor_l.
    case Hnn: (itv_positive_or_zerob i2).
    + move=> [= <-]. exists n.
      split; first exact: Hn.
      split; first exact: is_singleton_sound a1 n Hsg.
      move=> c2 [Hc2i Hc2g].
      unfold_set in Hc2g.
      have Hc2nn : 0 <= c2 := itv_positive_or_zerob_spec i2 c2 Hnn Hc2i.
      have [k Hk] : exists k, c2 - r2 = k * Z.abs n
        := Z.divide_trans _ _ _ HNdvd Hc2g.
      rewrite -(Z_rem_abs_r c2 n).
      rewrite (Zrem_Zmod_pos c2 (Z.abs n) Hc2nn HN).
      have -> : c2 = r2 + k * Z.abs n by lia.
      exact: Z_mod_plus_full.
    + case Hnp: (itv_negative_or_zerob i2) => // [= <-]. exists n.
      split; first exact: Hn.
      split; first exact: is_singleton_sound a1 n Hsg.
      move=> c2 [Hc2i Hc2g].
      unfold_set in Hc2g.
      have Hc2np : c2 <= 0 := itv_negative_or_zerob_spec i2 c2 Hnp Hc2i.
      have [k Hk] : exists k, c2 - r2 = k * Z.abs n
        := Z.divide_trans _ _ _ HNdvd Hc2g.
      rewrite -(Z.opp_involutive c2) (Z.rem_opp_l _ _ Hn).
      rewrite -(Z_rem_abs_r (- c2) n).
      rewrite (Zrem_Zmod_pos (- c2) (Z.abs n) ltac:(lia) HN).
      have -> : - c2 = - r2 + (- k) * Z.abs n by lia.
      by rewrite Z_mod_plus_full.
Qed.

(** On a [const_residue] input the collecting set is exactly the
    singleton [{rho}] (both operands being non-empty). *)
Lemma rem_collecting_const_residue (a2 a1 : rawzic) (rho : Z) :
  const_residue a2 a1 = Some rho ->
  (exists c2, c2 ∈ γ[rawzic] a2) ->
  (exists c1, c1 ∈ γ[rawzic] a1) ->
  collecting_rem
    (γ[rawzic] a2) (γ[rawzic] a1)
  ⊆⊇ {[ x | x = rho ]}.
Proof.
  move=> Hcr [c20 Hc20] [c10 Hc10].
  have [n [Hn0 [Hconst Hrem]]] := const_residue_some a2 a1 rho Hcr.
  apply propset_equiv_iff => x. split.
  - move=> [c2 [c1 [Hc2 [Hc1 [_ Heq]]]]].
    have Hc1n := Hconst c1 Hc1. subst c1.
    apply/propset_elem_of_iff. rewrite -Heq.
    exact: Hrem.
  - move=> Hx. move/propset_elem_of_iff: Hx => ->.
    have Hc10n := Hconst c10 Hc10.
    exists c20, n.
    split; [exact: Hc20 | split; [by rewrite -Hc10n | split; [exact: Hn0 |]]].
    exact: Hrem.
Qed.

(** The point interval [[rho, rho]] is the best interval for the
    singleton [{rho}]. *)
Lemma itv_point_best (rho : Z) :
  BestAbstraction (A:=itv) (WithTop.NotTop rho, WithTop.NotTop rho)
    {[ x | x = rho ]}.
Proof.
  apply best_abstraction_iff; split.
  - move=> z Hz. move/propset_elem_of_iff: Hz => ->.
    apply/itv_gammaP.
    by rewrite /itv_gammab /ZInterval.glb_gammab /ZInterval.lub_gammab /= !Z.leb_refl.
  - move=> b Hb.
    have Hrho : rho ∈ γ[itv] b.
    { apply: Hb. by apply/propset_elem_of_iff. }
    case: b Hrho {Hb} => [[|lb] [|hb]] [Hlo Hhi]; apply/is_includedP => //=.
    + have Hh : rho <= hb by exact: Hhi.
      by apply/Z.leb_le.
    + have Hl : lb <= rho by exact: Hlo.
      by apply/andP; split; [apply/Z.leb_le |].
    + have Hl : lb <= rho by exact: Hlo.
      have Hh : rho <= hb by exact: Hhi.
      by apply/andP; split; apply/Z.leb_le.
Qed.

(** Soundness of the envelope for *all* inputs: the point on the
    [const_residue] branch, and otherwise the interval domain's [Z.rem],
    whose soundness carries over because each operand set lies in its
    interval component's γ and the collecting set grows with its operands. *)
Lemma rem_itv_envelope_sound (a2 a1 : rawzic) (H1 : non_bottom (fst a1)) :
  Overapproximates (A:=itv) (rem_itv_envelope a2 a1 H1)
    (collecting_rem
       (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  rewrite /rem_itv_envelope.
  case Hcr: (const_residue a2 a1) => [rho|].
  - have [n [Hn0 [Hconst Hrem]]] := const_residue_some a2 a1 rho Hcr.
    move=> c [c2 [c1 [Hc2 [Hc1 [_ Heq]]]]].
    rewrite -Heq (Hconst c1 Hc1) (Hrem c2 Hc2).
    apply/itv_gammaP.
    by rewrite /itv_gammab /ZInterval.glb_gammab /ZInterval.lub_gammab /= !Z.leb_refl.
  - have Hsub : collecting_rem (γ[rawzic] a2) (γ[rawzic] a1) ⊆
                collecting_rem (γ[itv] (fst a2)) (γ[itv] (fst a1)).
    { apply: collecting_binary_forward_partial_mono => c Hc; exact: gamma_fst_itv. }
    move=> c Hc. exact: (interval_rem_sound (fst a2) (exist _ _ H1) c (Hsub c Hc)).
Qed.

(** On the [const_residue] branch the envelope is the *best* interval:
    the collecting set is exactly the singleton [{rho}], and the point
    interval is its best abstraction. Maximal reduction of the operands
    plays no part, which is why this one stays on [rawzic] where its two
    siblings take [nbzic]. *)
Lemma rem_itv_envelope_const_residue_best (a2 a1 : rawzic)
      (H1 : non_bottom (fst a1)) (rho : Z) :
  const_residue a2 a1 = Some rho ->
  (exists c2, c2 ∈ γ[rawzic] a2) ->
  (exists c1, c1 ∈ γ[rawzic] a1) ->
  BestAbstraction (A:=itv) (rem_itv_envelope a2 a1 H1)
    (collecting_rem
       (γ[rawzic] a2) (γ[rawzic] a1)).
Proof.
  move=> Hcr Hne2 Hne1. rewrite /rem_itv_envelope Hcr.
  apply: (best_abstraction_equiv (A:=itv)
            (WithTop.NotTop rho, WithTop.NotTop rho) _ _ (itv_point_best rho)).
  symmetry.
  exact: rem_collecting_const_residue Hcr Hne2 Hne1.
Qed.

(** Flagship: the dividend [[0,100] ∩ (3 + 10ℤ)] with the constant
    divisor [{10}] produces the point interval [[3,3]], where the interval
    domain alone gives [[0,9]]; the congruence pins the residue. Together
    with [rem_cong] (which yields [(3, 10)] here) the reduced result
    concretizes to [{3}]. *)
Example rem_itv_envelope_flagship :
  rem_itv_envelope ((WithTop.NotTop 0, WithTop.NotTop 100),
                    mk_cong 3 10 ltac:(lia))
                   ((WithTop.NotTop 10, WithTop.NotTop 10), ZCongruence.singleton 10)
                   ltac:(cbn; lia)
  = (WithTop.NotTop 3, WithTop.NotTop 3).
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
  case Hcr: (const_residue (rd_car x) (rd_car y)) => [rho|].
  { apply: (rem_itv_envelope_const_residue_best _ _ _ rho Hcr (nb_nonempty x)).
    by exists c1. }
  apply: (best_abstraction_below Hbest); last exact: rem_itv_envelope_sound.
  rewrite /rem_itv_envelope Hcr.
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

(** On a [const_block] input the envelope is the *best* interval, by
    [rem_itv_const_block_best]: [interval_rem] answers the same shift on the
    interval components ([interval_rem_const_shift_best]), and a singleton
    divisor is always within the fuel. *)
Lemma rem_itv_envelope_const_block_best (x y : nbzic) (n q : Z) :
  const_block (rd_car x) (rd_car y) = Some (n, q) ->
  BestAbstraction (A:=itv)
    (rem_itv_envelope (rd_car x) (rd_car y) (nb_itv_non_bottom y))
    (collecting_rem
       (γ[rawzic] (rd_car x)) (γ[rawzic] (rd_car y))).
Proof.
  move=> Hcb.
  have [Hn [Hconst Hblock]] := const_block_some (rd_car x) (rd_car y) n q Hcb.
  have [Hy [l2 [h2 [Hx [Hql Hqh]]]]] := const_block_shape (rd_car x) (rd_car y) n q Hcb.
  have [c1 Hc1] := nb_nonempty y.
  apply: (rem_itv_envelope_best_of_itv x y
           (itv_add_const (- (n * q)) (fst (rd_car x)))).
  - by rewrite Hy; apply/orP; left; exact: rem_fuel_covers_singleton.
  - by exists c1; split; [| rewrite (Hconst c1 Hc1)].
  - exact: rem_itv_const_block_best x y n q Hn Hconst Hblock.
  - have Hl2h2 : l2 <= h2 by move: (nb_itv_non_bottom x); rewrite /= Hx.
    rewrite Hx Hy.
    exact: (proj1 (proj1 (best_abstraction_iff _ _)
                     (interval_rem_const_shift_best l2 h2 n q Hn Hl2h2 Hql Hqh))).
Qed.

(** ** [rem] on the convention-compliant signature.

    Per the transfer-function convention, [rem] takes *non-bottom*
    arguments ([nbzic]) and returns a *bottom-carrying* result
    ([zic]), because [rem] of two non-empty sets can still be empty
    — namely when the divisor concretizes to [{0}] (no valid divisor
    under the partial [d <> 0] semantics).

    With non-bottom arguments the empty-result condition collapses to a
    single test, [divisor_trivialb_nb]; otherwise we land a raw result
    into [zic] via [reduce_zic].

    PRECISION STATUS: the bottom branch is exact. On the non-bottom
    branch the interval is [rem_itv_envelope] (see the header), and the
    congruence [rem_cong], the gcd rule. *)

Lemma divisor_trivial_nb_empty (a1 : rawzic) :
  divisor_trivialb_nb a1 -> forall c1, c1 ∈ γ[rawzic] a1 -> c1 = 0.
Proof.
  rewrite /divisor_trivialb_nb.
  case: a1 => [[l h] c]. rewrite /fst.
  case: l => [|lz] //; case: h => [|hz] //.
  move=> /andP [/Z.eqb_eq -> /Z.eqb_eq ->] c1 [Hc1i _].
  move/itv_gammaP: Hc1i.
  rewrite /itv_gammab /ZInterval.glb_gammab /ZInterval.lub_gammab => /andP [Hle Hge].
  move: Hle Hge => /Z.leb_le ? /Z.leb_le ?. lia.
Qed.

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

(** With non-bottom arguments, the collecting [Z.rem] set is empty
    exactly when the divisor is trivial. *)
Lemma rem_final_empty (x y : nbzic) :
  divisor_trivialb_nb (rd_car y) ->
  forall c, c ∈ collecting_rem
                 (γ[nbzic] x) (γ[nbzic] y) -> False.
Proof.
  move=> Ht c [c2 [c1 [_ [Hc1 [Hc1ne _]]]]].
  apply: Hc1ne. move: Ht Hc1. case: y => [ay my] Ht Hc1.
  exact: (divisor_trivial_nb_empty ay Ht c1 Hc1).
Qed.

Lemma rem_final_sound (x y : nbzic) :
  Overapproximates (A:=zic) (rem_final x y)
    (collecting_rem
       (γ[nbzic] x) (γ[nbzic] y)).
Proof.
  move=> c Hc. rewrite /rem_final.
  case Hcond: (divisor_trivialb_nb (rd_car y)).
  - exfalso. exact: rem_final_empty x y Hcond c Hc.
  - have [_ Hsub] := reduce_zic_gamma (rem_raw (rd_car x) (rd_car y) (nb_itv_non_bottom y)).
    apply: (Hsub c). split.
    + rewrite !nb_gamma_car in Hc.
      exact: rem_itv_envelope_sound (rd_car x) (rd_car y) _ c Hc.
    + rewrite !nb_gamma_car in Hc.
      move: Hc => [c2 [c1 [Hc2 [Hc1 [_ Heq]]]]].
      rewrite -Heq.
      exact: rem_cong_sound (rd_car x) (rd_car y) c2 c1 Hc2 Hc1.
Qed.
