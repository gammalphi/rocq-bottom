(* TimesProgressionTheory.v - Backward multiplication by a geometric
   progression on congruences ([cong_times_progression_preimage]).

   STATUS: sound at any fuel ([cong_times_progression_preimage_sound]),
   best when the fuel covers the progression
   ([cong_times_progression_preimage_best]), early stop included. *)

From Stdlib Require Import ZArith Znumtheory Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import base Abstraction AbstractLattice AbstractionCombination.
Require Import ZCongruence ZCongruenceTheory.
Require Import Transfer_function.ZCongruence.ZCongruenceOps.
Require Import Transfer_function.ZCongruence.DivTheory.
Open Scope Z_scope.

Notation progression_preimage c2 c0 p q k m :=
  {[ x | x ∈ γ[cong] c2 /\ exists t, 0 <= t /\ m * t <= k /\ x * (p * q ^ t) ∈ γ[cong] c0 ]}.

Lemma cong_times_piece_gammaE (c2 c0 : zcongruence) (k : Z) (Hk : k <> 0) (x : Z) :
  x ∈ γ[WithBottom.ad cong] (cong_times_piece c2 c0 k Hk) <-> x ∈ γ[cong] c2 /\ x * k ∈ γ[cong] c0.
Proof.
  rewrite -(cong_times_preimage_gammaE c0 k Hk).
  exact: (proj1 (propset_equiv_iff _ _) (WithBottom.meet_gamma cong cong_meet cong_meet_gammaE
    (WithBottom.NotBot c2) (cong_times_preimage c0 k Hk)) x).
Qed.

(** A γ-exact value is best: the order on classes is exact. *)
Lemma cong_bot_exact_best (a : WithBottom.with_bottom zcongruence) (S : ℘ Z) :
  γ[WithBottom.ad cong] a ⊆⊇ S -> BestAbstraction (A:=WithBottom.ad cong) a S.
Proof.
  move=> /propset_equiv_iff HS. split; first by move=> x /HS.
  case: a HS => [|p] HS [|c] Hc //=.
  - by have /HS /Hc := cong_rep_mem p.
  - apply/exact_order => x Hx. exact/Hc/HS.
Qed.

Section Progression.
  Variables (c2 c0 : zcongruence) (q : Z) (m : Z) (Hm : 0 < m).

  Lemma progression_preimage_split (p k : Z) :
    m <= k ->
    progression_preimage c2 c0 p q k m
      ⊆⊇ {[ x | x ∈ γ[cong] c2 /\ x * p ∈ γ[cong] c0 ]} ∪ progression_preimage c2 c0 (p * q) q (k - m) m.
  Proof using Hm.
    have Ep (t : Z) : 0 <= t -> p * q * q ^ t = p * q ^ (t + 1).
    { move=> Ht. have E := Z.pow_add_r q t 1 Ht ltac:(lia). rewrite E Z.pow_1_r. ring. }
    move=> Hk. apply/propset_equiv_iff => x. split.
    - move=> [Hx [t [Ht [Htk H]]]].
      case: (Z.eq_dec t 0) => [Et|Et].
      + left. split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
      + right. split=> //. exists (t - 1). do 2 (split; first nia).
        rewrite Ep; first lia. by rewrite Z.sub_add.
    - move=> [[Hx H]|[Hx [t [Ht [Htk H]]]]].
      + split=> //. exists 0. rewrite Z.pow_0_r Z.mul_1_r. by do 2 (split; first lia).
      + split=> //. exists (t + 1). do 2 (split; first nia).
        by rewrite -Ep; first lia.
  Qed.

  Lemma progression_preimage_last (p k : Z) :
    0 <= k < m ->
    progression_preimage c2 c0 p q k m ⊆⊇ {[ x | x ∈ γ[cong] c2 /\ x * p ∈ γ[cong] c0 ]}.
  Proof using Hm.
    move=> Hk. apply/propset_equiv_iff => x. split.
    - move=> [Hx [t [Ht [Htk H]]]]. have Et : t = 0 by nia.
      split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
    - move=> [Hx H]. split=> //. exists 0. rewrite Z.pow_0_r Z.mul_1_r.
      split; first lia. split=> //. lia.
  Qed.

  Lemma progression_preimage_last_sub (p k : Z) :
    k < m ->
    progression_preimage c2 c0 p q k m ⊆ {[ x | x ∈ γ[cong] c2 /\ x * p ∈ γ[cong] c0 ]}.
  Proof using Hm.
    move=> Hk x [Hx [t [Ht [Htk H]]]]. have Et : t = 0 by nia.
    split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
  Qed.

End Progression.

(** * The arithmetic of the early stop.

    Past the point where [gcd(a, m0)] stops changing, [a = A·d],
    [m0 = M·d] with [A] and [q] units modulo [M]; a piece at [a·q^e] is
    [{ y ∈ γ c2 | y·q^e ≡ x1 (mod M) }] for any member [x1] of the piece at
    [a] ([piece_rel]). The [e] with a non-empty piece are closed under
    subtraction ([cons_sub]), hence the multiples of the least positive one
    ([cons_euclid]); and the join of the first two pieces holds the others
    ([stop_join], from [w^k − 1 = σ·(w − 1)]). *)

Lemma cong_divE (c : zcongruence) (x : Z) : x ∈ γ[cong] c <-> (snd (`c) | x - fst (`c)).
Proof. case: c => [[r m] Hc]. exact: cong_gammaE. Qed.

#[local] Lemma geom_sum (w k : Z) : 0 <= k -> exists s, w ^ k - 1 = s * (w - 1).
Proof.
  move: k; apply: natlike_ind => [|k Hk [s E]]; first by exists 0; rewrite Z.pow_0_r.
  exists (w * s + 1). rewrite Z.pow_succ_r //.
  have -> : w * w ^ k - 1 = w * (w ^ k - 1) + (w - 1) by ring.
  rewrite E. ring.
Qed.

#[local] Lemma pow_cong_one (M z n : Z) : 0 <= n -> (M | z - 1) -> (M | z ^ n - 1).
Proof. move=> Hn H. have [s ->] := geom_sum z n Hn. exact: Z.divide_mul_r. Qed.

(** [u] inverts [q] modulo [M]: multiplying by [u^n] undoes [q^n]. *)
#[local] Lemma undo_pow (M q u z x n : Z) :
  (M | u * q - 1) -> 0 <= n -> (M | z * q ^ n - x) -> (M | z - x * u ^ n).
Proof.
  move=> Hu Hn H.
  have E : z - x * u ^ n = u ^ n * (z * q ^ n - x) - z * ((u * q) ^ n - 1)
    by rewrite Z.pow_mul_l; ring.
  rewrite E. apply: Z.divide_sub_r; [exact: Z.divide_mul_r | apply: Z.divide_mul_r].
  exact: pow_cong_one.
Qed.

#[local] Lemma gcd_one_of_divide (x y : Z) : (Z.gcd x y | 1) -> Z.gcd x y = 1.
Proof. move=> H. apply: Z.divide_1_r_nonneg => //. exact: Z.gcd_nonneg. Qed.

#[local] Lemma coprime_mul (x y M : Z) : Z.gcd x M = 1 -> Z.gcd y M = 1 -> Z.gcd (x * y) M = 1.
Proof.
  move=> /Zgcd_1_rel_prime Hx /Zgcd_1_rel_prime Hy. apply/Zgcd_1_rel_prime.
  apply: rel_prime_sym. apply: rel_prime_mult; exact: rel_prime_sym.
Qed.

Definition stable (q m0 a : Z) : Prop := Z.gcd (a * q) m0 = Z.gcd a m0.

Lemma stable_setup (q m0 a : Z) : a <> 0 -> stable q m0 a ->
  exists A M d, 0 < d /\ a = A * d /\ m0 = M * d /\ Z.gcd A M = 1 /\ Z.gcd q M = 1.
Proof.
  move=> Ha Hst. set d := Z.gcd a m0.
  have Hd : 0 < d.
  { have := Z.gcd_nonneg a m0. have : d <> 0 by move/Z.gcd_eq_0_l. rewrite /d. lia. }
  have [A EA] : (d | a) := Z.gcd_divide_l _ _.
  have [M EM] : (d | m0) := Z.gcd_divide_r _ _.
  have HAM : Z.gcd A M = 1.
  { have := Z.gcd_mul_mono_r_nonneg A M d ltac:(lia). rewrite -EA -EM -/d. nia. }
  exists A, M, d. do 3 (split=> //). split=> //.
  have HAqM : Z.gcd (A * q) M = 1.
  { move: Hst. rewrite /stable -/d.
    have -> : a * q = (A * q) * d by rewrite EA; ring.
    rewrite {1}EM Z.gcd_mul_mono_r_nonneg; [lia | nia]. }
  apply: gcd_one_of_divide. rewrite -HAqM. apply: Z.gcd_greatest.
  - apply: Z.divide_mul_r. exact: Z.gcd_divide_l.
  - exact: Z.gcd_divide_r.
Qed.

Lemma stable_next (q m0 a : Z) : a <> 0 -> stable q m0 a -> stable q m0 (a * q).
Proof.
  move=> Ha Hst. have [A [M [d [Hd [EA [EM [HAM HqM]]]]]]] := stable_setup q m0 a Ha Hst.
  rewrite /stable.
  have -> : a * q * q = (A * q * q) * d by rewrite EA; ring.
  have -> : a * q = (A * q) * d by rewrite EA; ring.
  rewrite EM !Z.gcd_mul_mono_r_nonneg; try lia.
  by rewrite !coprime_mul.
Qed.

Lemma stable_pow (q m0 a e : Z) : a <> 0 -> q <> 0 -> 0 <= e -> stable q m0 a -> stable q m0 (a * q ^ e).
Proof.
  move=> Ha Hq He Hst. move: e He; apply: natlike_ind => [|e He IH]; first by rewrite Z.pow_0_r Z.mul_1_r.
  rewrite Z.pow_succ_r // (Z.mul_comm q) Z.mul_assoc. apply: stable_next => //.
  apply/Z.neq_mul_0. split=> //. exact: Z.pow_nonzero.
Qed.

(** A piece at [a·q^e], read against a member [x1] of the piece at [a]. *)
Lemma piece_rel (A M d a m0 r0 q x1 y e : Z) :
  0 < d -> a = A * d -> m0 = M * d -> Z.gcd A M = 1 -> (m0 | x1 * a - r0) ->
  (m0 | y * (a * q ^ e) - r0) <-> (M | y * q ^ e - x1).
Proof.
  move=> Hd EA EM HAM H1.
  have E : y * (a * q ^ e) - r0 = (A * (y * q ^ e - x1)) * d + (x1 * a - r0) by rewrite EA; ring.
  rewrite E. split=> H.
  - have H' : (M * d | A * (y * q ^ e - x1) * d).
    { rewrite -EM. apply: (Z.divide_add_cancel_r _ (x1 * a - r0)) => //. by rewrite Z.add_comm. }
    move/Z.mul_divide_cancel_r: H' => /(_ ltac:(lia)) H'.
    apply: Z.gauss H' _. by rewrite Z.gcd_comm.
  - apply: Z.divide_add_r => //. rewrite EM. apply: Z.mul_divide_mono_r. exact: Z.divide_mul_r.
Qed.

Section Cons.
  Variables (M q u m2 r2 x1 : Z).
  Hypothesis Hu : (M | u * q - 1).
  Hypothesis Hx1 : (m2 | x1 - r2).

  Definition cons (e : Z) : Prop := exists z, (m2 | z - r2) /\ (M | z * q ^ e - x1).

  Lemma cons_sub (e f : Z) : 0 <= e <= f -> cons e -> cons f -> cons (f - e).
  Proof using Hu Hx1.
    move=> Hef [ye [Hye He]] [yf [Hyf Hf]].
    have Eq : q ^ f = q ^ e * q ^ (f - e) by rewrite -Z.pow_add_r; [lia | lia | f_equal; lia].
    have H1 : (M | q ^ e * (yf * q ^ (f - e) - ye)).
    { have -> : q ^ e * (yf * q ^ (f - e) - ye) = (yf * q ^ f - x1) - (ye * q ^ e - x1)
        by rewrite Eq; ring.
      exact: Z.divide_sub_r. }
    have H2 : (M | yf * q ^ (f - e) - ye).
    { have E : yf * q ^ (f - e) - ye
               = u ^ e * (q ^ e * (yf * q ^ (f - e) - ye)) - (yf * q ^ (f - e) - ye) * ((u * q) ^ e - 1)
        by rewrite Z.pow_mul_l; ring.
      rewrite E. apply: Z.divide_sub_r; first exact: Z.divide_mul_r.
      apply: Z.divide_mul_r. apply: pow_cong_one => //. lia. }
    exists (yf + u ^ (f - e) * (x1 - ye)). split.
    - have -> : yf + u ^ (f - e) * (x1 - ye) - r2 = (yf - r2) + u ^ (f - e) * ((x1 - r2) - (ye - r2)) by ring.
      apply: Z.divide_add_r => //. apply: Z.divide_mul_r. exact: Z.divide_sub_r.
    - have -> : (yf + u ^ (f - e) * (x1 - ye)) * q ^ (f - e) - x1
                = (yf * q ^ (f - e) - ye) + ((u * q) ^ (f - e) - 1) * (x1 - ye)
        by rewrite Z.pow_mul_l; ring.
      apply: Z.divide_add_r => //. apply: Z.divide_mul_l. apply: pow_cong_one => //. lia.
  Qed.

  Lemma cons_euclid (P : Z) : 0 < P -> cons P -> (forall e, 0 < e < P -> ~ cons e) ->
    forall e, 0 <= e -> cons e -> (P | e).
  Proof using Hu Hx1.
    move=> HP HcP Hmin.
    suff H : forall n : nat, forall e, 0 <= e <= Z.of_nat n -> cons e -> (P | e).
    { move=> e He. apply: (H (Z.to_nat e)). lia. }
    elim=> [|n IH] e He Hc.
    - have -> : e = 0 by lia. exact: Z.divide_0_r.
    - case: (Z.lt_ge_cases e P) => HeP.
      + case: (Z.eq_dec e 0) => [->|Hne]; first exact: Z.divide_0_r.
        exfalso. apply: (Hmin e) => //. lia.
      + have := IH (e - P) ltac:(lia) (cons_sub P e ltac:(lia) HcP Hc).
        move=> H. have -> : e = (e - P) + P by ring.
        apply: Z.divide_add_r => //. exact: Z.divide_refl.
  Qed.

  (** A class holding [x1], [x2] and the piece at [a] holds every piece at
      a multiple of [P]. *)
  Lemma stop_join (P j x2 y r mc : Z) : 0 <= P -> 0 <= j ->
    (m2 | x2 - r2) -> (M | x2 * q ^ P - x1) ->
    (m2 | y - r2) -> (M | y * q ^ (P * j) - x1) ->
    (mc | x1 - r) -> (mc | x2 - r) ->
    (forall z, (m2 | z - r2) -> (M | z - x1) -> (mc | z - r)) ->
    (mc | y - r).
  Proof using Hu Hx1.
    move=> HP Hj Hx2 Hx2q Hy Hyq H1 H2 Hcls.
    have Hw2 := undo_pow M q u x2 x1 P Hu HP Hx2q.
    have Hwy := undo_pow M q u y x1 (P * j) Hu ltac:(nia) Hyq.
    rewrite Z.pow_mul_r in Hwy; [lia | lia |].
    have [s Es] := geom_sum (u ^ P) j Hj.
    set E := (y - x1) - s * (x2 - x1).
    have HME : (M | E).
    { have -> : E = (y - x1 * (u ^ P) ^ j) - s * (x2 - x1 * u ^ P) + x1 * ((u ^ P) ^ j - 1 - s * (u ^ P - 1))
        by rewrite /E; ring.
      rewrite Es Z.sub_diag Z.mul_0_r Z.add_0_r.
      apply: Z.divide_sub_r => //. exact: Z.divide_mul_r. }
    have Hm2E : (m2 | E).
    { have -> : E = (y - r2) - (x1 - r2) - s * ((x2 - r2) - (x1 - r2)) by rewrite /E; ring.
      apply: Z.divide_sub_r; first exact: Z.divide_sub_r.
      apply: Z.divide_mul_r. exact: Z.divide_sub_r. }
    have Hz : (mc | x1 + E - r).
    { apply: Hcls.
      - have -> : x1 + E - r2 = (x1 - r2) + E by ring. exact: Z.divide_add_r.
      - by have -> : x1 + E - x1 = E by ring. }
    have -> : y - r = (x1 + E - r) + s * ((x2 - r) - (x1 - r)) by rewrite /E; ring.
    apply: Z.divide_add_r; first exact: Hz.
    apply: Z.divide_mul_r. exact: Z.divide_sub_r.
  Qed.
End Cons.

(** * The scan. *)

#[local] Lemma best_widen (a : WithBottom.with_bottom zcongruence) (S' S : ℘ Z) :
  BestAbstraction (A:=WithBottom.ad cong) a S' -> S' ⊆ S -> S ⊆ γ[WithBottom.ad cong] a ->
  BestAbstraction (A:=WithBottom.ad cong) a S.
Proof. move=> [_ Hopt] HS' HS. split=> // b Hb. apply: Hopt => x /HS'. exact: Hb. Qed.

Section Scan.
  Variables (c2 c0 : zcongruence) (q m : Z) (Hm : 0 < m) (Hq : q <> 0).
  Notation piece b := {[ x | x ∈ γ[cong] c2 /\ x * b ∈ γ[cong] c0 ]}.
  Notation m0 := (snd (`c0)).

  (** After the first non-empty piece past stability, at [a]: [p] is
      [a·q^e0] and the pieces in between are empty. *)
  Definition found_inv (p : Z) (A : ℘ Z) : Prop :=
    exists a x1 e0, a <> 0 /\ stable q m0 a /\ x1 ∈ piece a /\ piece a ⊆ A /\
      p = a * q ^ e0 /\ 0 < e0 /\ forall e x, 0 < e < e0 -> ~ x ∈ piece (a * q ^ e).

  Lemma piece_E (p : Z) (Hp : p <> 0) (x : Z) :
    x ∈ γ[WithBottom.ad cong] (cong_times_piece c2 c0 p Hp) <-> x ∈ piece p.
  Proof. exact: cong_times_piece_gammaE. Qed.

  Lemma stop_cover (p : Z) (Hp : p <> 0) (k : Z) (p2 : zcongruence)
      (acc : WithBottom.with_bottom zcongruence) (A : ℘ Z) :
    found_inv p A -> A ⊆ γ[WithBottom.ad cong] acc ->
    cong_times_piece c2 c0 p Hp = WithBottom.NotBot p2 ->
    progression_preimage c2 c0 p q k m ⊆ γ[WithBottom.ad cong] (WithBottom.join cong_join acc (WithBottom.NotBot p2)).
  Proof using Hm Hq.
    move=> [a [x1 [e0 [Ha [Hst [[Hx1c Hx1a] [HA [Ep [He0 Hmin]]]]]]]]] HAacc Ep2.
    have [A' [M [d [Hd [EA [EM [HAM HqM]]]]]]] := stable_setup q m0 a Ha Hst.
    have [u [v Euv]] := Z.gcd_bezout q M 1 HqM.
    have Hu : (M | u * q - 1) by exists (- v); lia.
    have Hx1r := proj1 (cong_divE c2 x1) Hx1c.
    have Hrel e z : z * (a * q ^ e) ∈ γ[cong] c0 <-> (M | z * q ^ e - x1).
    { rewrite cong_divE. apply: (piece_rel A' M d) => //. exact/cong_divE. }
    have Hcons e z : z ∈ piece (a * q ^ e) -> cons M q (snd (`c2)) (fst (`c2)) x1 e.
    { move=> [Hz Hza]. exists z. split; [exact/cong_divE | exact/Hrel]. }
    have Hmin' e : 0 < e < e0 -> ~ cons M q (snd (`c2)) (fst (`c2)) x1 e.
    { move=> He [z [Hz Hzq]]. apply: (Hmin e z He). split; [exact/cong_divE | exact/Hrel]. }
    have Hx2 : fst (`p2) ∈ piece (a * q ^ e0).
    { rewrite -Ep -(piece_E p Hp) Ep2. exact: cong_rep_mem. }
    have Hdiv e z : 0 <= e -> z ∈ piece (a * q ^ e) -> (e0 | e).
    { move=> He Hz. exact: (cons_euclid M q u _ _ x1 Hu Hx1r e0 He0 (Hcons _ _ Hx2) Hmin' e He (Hcons _ _ Hz)). }
    case: acc HAacc => [|pa] HAacc.
    - by have := HAacc x1 (HA x1 (conj Hx1c Hx1a)).
    - move=> y [Hyc [t [Ht [Htk Hyt]]]].
      have Hy : y ∈ piece (a * q ^ (e0 + t)).
      { split=> //. have -> : a * q ^ (e0 + t) = p * q ^ t by rewrite Ep Z.pow_add_r; [lia | lia | ring].
        exact: Hyt. }
      have [j Ej] := Hdiv (e0 + t) y ltac:(lia) Hy.
      have Hy' : (M | y * q ^ (e0 * j) - x1).
      { have -> : e0 * j = e0 + t by lia. exact/Hrel/(proj2 Hy). }
      have Hpa : forall z, z ∈ γ[cong] pa -> z ∈ γ[cong] (cong_join pa p2) := cong_join_sub_l pa p2.
      apply/cong_divE.
      apply: (stop_join M q u _ _ x1 Hu Hx1r e0 j (fst (`p2)) y) => //; try lia.
      + exact/cong_divE/(proj1 Hx2).
      + exact/Hrel/(proj2 Hx2).
      + exact/cong_divE.
      + apply/cong_divE/Hpa. exact: (HAacc x1 (HA x1 (conj Hx1c Hx1a))).
      + apply/cong_divE/cong_join_sub_r. exact: cong_rep_mem.
      + move=> z Hz Hzx. apply/cong_divE/Hpa/HAacc/HA. split; first exact/cong_divE.
        have H0 := proj2 (Hrel 0 z). rewrite Z.pow_0_r !Z.mul_1_r in H0. exact: H0.
  Qed.

  Lemma found_next (p : Z) (Hp : p <> 0) (A : ℘ Z) (found hit : bool) :
    hit = (Z.gcd (p * q) m0 =? Z.gcd p m0) && notbotb (cong_times_piece c2 c0 p Hp) ->
    (found = true -> found_inv p A) -> ~~ (found && hit) -> found || hit ->
    found_inv (p * q) (A ∪ piece p).
  Proof using Hq.
    move=> Eh Hinv Hnot Hor. case: found Hinv Hnot Hor => Hinv Hnot Hor.
    - have [a [x1 [e0 [Ha [Hst [Hx1 [HA [Ep [He0 Hmin]]]]]]]]] := Hinv erefl.
      have Hstp : stable q m0 p by rewrite Ep; apply: stable_pow => //; lia.
      have Hbot : cong_times_piece c2 c0 p Hp = WithBottom.Bot.
      { move: Hnot. rewrite /stable in Hstp. rewrite Eh Hstp Z.eqb_refl /=. by case: (cong_times_piece c2 c0 p Hp). }
      exists a, x1, (e0 + 1). do 3 (split=> //). split; first by move=> x /HA; left.
      split; first by rewrite Ep Z.pow_add_r ?Z.pow_1_r; [lia | lia | ring].
      split; first lia.
      move=> e x He Hx. case: (Z.eq_dec e e0) => [Ee|Ne].
      + move: Hx. rewrite Ee -Ep -(piece_E p Hp) Hbot. by [].
      + exact: (Hmin e x ltac:(lia) Hx).
    - move: Hor. rewrite Eh => /andP [/Z.eqb_eq Hg Hnb].
      move: Hnb. case Ep2: (cong_times_piece c2 c0 p Hp) => [//|p2] _.
      exists p, (fst (`p2)), 1. split=> //. split=> //.
      split; first by rewrite -(piece_E p Hp) Ep2; exact: cong_rep_mem.
      split; first by move=> x Hx; right.
      split; first by rewrite Z.pow_1_r.
      split; first lia. lia.
  Qed.

  #[local] Lemma join_cover (acc : WithBottom.with_bottom zcongruence) (A : ℘ Z) (p : Z) (Hp : p <> 0) :
    A ⊆ γ[WithBottom.ad cong] acc ->
    A ∪ piece p ⊆ γ[WithBottom.ad cong] (WithBottom.join cong_join acc (cong_times_piece c2 c0 p Hp)).
  Proof.
    move=> HAacc x [/HAacc H|/(proj2 (piece_E p Hp x)) H].
    - exact: (WithBottom.join_sub_l cong).
    - exact: (WithBottom.join_sub_r cong).
  Qed.

  Theorem cong_times_progression_scan_sound (fuel : nat) :
    forall (p : Z) (Hp : p <> 0) (k g : Z) (found : bool)
           (acc : WithBottom.with_bottom zcongruence) (A : ℘ Z),
      g = Z.gcd p m0 -> A ⊆ γ[cong] c2 -> A ⊆ γ[WithBottom.ad cong] acc ->
      (found = true -> found_inv p A) ->
      A ∪ progression_preimage c2 c0 p q k m
        ⊆ γ[WithBottom.ad cong] (cong_times_progression_scan fuel c2 c0 p q Hp Hq k m g found acc).
  Proof using Hm.
    have Hlast p (Hp : p <> 0) k acc (A : ℘ Z) : k < m -> A ⊆ γ[WithBottom.ad cong] acc ->
      A ∪ progression_preimage c2 c0 p q k m
        ⊆ γ[WithBottom.ad cong] (WithBottom.join cong_join acc (cong_times_piece c2 c0 p Hp)).
    { move=> Hk HAacc x [Hx|Hx]; apply: (join_cover acc A p Hp HAacc).
      - by left.
      - right. exact: (progression_preimage_last_sub c2 c0 q m Hm p k Hk). }
    have Hstop p (Hp : p <> 0) k acc (A : ℘ Z) :
      found_inv p A -> A ⊆ γ[WithBottom.ad cong] acc ->
      notbotb (cong_times_piece c2 c0 p Hp) ->
      A ∪ progression_preimage c2 c0 p q k m
        ⊆ γ[WithBottom.ad cong] (WithBottom.join cong_join acc (cong_times_piece c2 c0 p Hp)).
    { move=> Hinv HAacc. case Ep2: (cong_times_piece c2 c0 p Hp) => [//|p2] _ x [H|H].
      - exact/(WithBottom.join_sub_l cong)/HAacc.
      - exact: (stop_cover p Hp k p2 acc A Hinv HAacc Ep2). }
    elim: fuel => [|f IH] p Hp k g found acc A Eg HA2 HAacc Hinv;
      cbn [cong_times_progression_scan];
      case: (Z.ltb_spec k m) => Hk; try exact: Hlast.
    - case Eh: ((Z.gcd (p * q) m0 =? g) && notbotb (cong_times_piece c2 c0 p Hp)).
      + case: found Hinv => Hinv /=.
        * apply: Hstop => //; first exact: Hinv. by move: Eh => /andP [].
        * by move=> x [/HA2|[]].
      + rewrite andbF. by move=> x [/HA2|[]].
    - set hit := (Z.gcd (p * q) m0 =? g) && notbotb (cong_times_piece c2 c0 p Hp).
      case Ef: (found && hit).
      + move: Ef => /andP [Hf Hh]. apply: Hstop => //; first exact: Hinv.
        by move: Hh => /andP [].
      + rewrite (progression_preimage_split c2 c0 q m Hm p k) //.
        move=> x Hx.
        apply: (IH (p * q) (mul_non_zero p q Hp Hq) (k - m) _ (found || hit) _ (A ∪ piece p) erefl).
        * by move=> z [/HA2|[]].
        * exact: join_cover.
        * move=> Hor. apply: (found_next p Hp A found hit) => //; first by rewrite /hit Eg.
          by rewrite Ef.
        * by case: Hx => [H|[H|H]]; [left; left | left; right | right].
  Qed.

  Theorem cong_times_progression_scan_best (fuel : nat) :
    forall (p : Z) (Hp : p <> 0) (k g : Z) (found : bool)
           (acc : WithBottom.with_bottom zcongruence) (A : ℘ Z),
      g = Z.gcd p m0 -> 0 <= k < m * (Z.of_nat fuel + 1) ->
      BestAbstraction (A:=WithBottom.ad cong) acc A ->
      (found = true -> found_inv p A) ->
      BestAbstraction (A:=WithBottom.ad cong)
        (cong_times_progression_scan fuel c2 c0 p q Hp Hq k m g found acc)
        (A ∪ progression_preimage c2 c0 p q k m).
  Proof using Hm.
    have Hpiece (p : Z) (Hp : p <> 0) :
      BestAbstraction (A:=WithBottom.ad cong) (cong_times_piece c2 c0 p Hp) (piece p).
    { apply: cong_bot_exact_best. apply/propset_equiv_iff => x. exact: piece_E. }
    have Hfirst p k : 0 <= k -> piece p ⊆ progression_preimage c2 c0 p q k m.
    { move=> Hk x [Hx H]. split=> //. exists 0. rewrite Z.pow_0_r Z.mul_1_r. split; [lia | split=> //; lia]. }
    elim: fuel => [|f IH] p Hp k g found acc A Eg Hfuel Hacc Hinv;
      cbn [cong_times_progression_scan];
      case: (Z.ltb_spec k m) => Hk.
    1,3: rewrite (progression_preimage_last c2 c0 q m Hm p k) //; first lia;
         exact: (WithBottom.join_best cong).
    - lia.
    - set hit := (Z.gcd (p * q) m0 =? g) && notbotb (cong_times_piece c2 c0 p Hp).
      case Ef: (found && hit).
      + move: Ef => /andP [Hf /andP [_ Hnb]].
        apply: (best_widen _ (A ∪ piece p)); first exact: (WithBottom.join_best cong).
        * move=> x [H|H]; [by left | right; exact: (Hfirst p k ltac:(lia))].
        * move: Hnb. case Ep2: (cong_times_piece c2 c0 p Hp) => [//|p2] _ x [H|H].
          -- apply: (WithBottom.join_sub_l cong). exact: (best_abstraction_overapproximates (BestAbstraction:=Hacc)).
          -- have [Hov _] := Hacc.
             exact: (stop_cover p Hp k p2 acc A (Hinv Hf) Hov Ep2).
      + have E := progression_preimage_split c2 c0 q m Hm p k ltac:(lia).
        apply: (best_abstraction_equiv _ ((A ∪ piece p) ∪ progression_preimage c2 c0 (p * q) q (k - m) m)).
        * apply: (IH (p * q) (mul_non_zero p q Hp Hq) (k - m) _ (found || hit) _ (A ∪ piece p) erefl).
          -- lia.
          -- exact: (WithBottom.join_best cong).
          -- move=> Hor. have [Hov _] := Hacc.
             apply: (found_next p Hp A found hit) => //; first by rewrite /hit Eg.
             by rewrite Ef.
        * rewrite E. apply/propset_equiv_iff => x.
          split=> [[[H|H]|H]|[H|[H|H]]]; by [left | right; left | right; right | left; left | left; right | right].
  Qed.
End Scan.

Theorem cong_times_progression_preimage_sound (c2 c0 : zcongruence) (q m : Z) (Hm : 0 < m) (Hq : q <> 0)
    (fuel : nat) (p : Z) (Hp : p <> 0) (k : Z) :
  progression_preimage c2 c0 p q k m
    ⊆ γ[WithBottom.ad cong] (cong_times_progression_preimage fuel c2 c0 p q Hp Hq k m).
Proof.
  move=> x Hx. apply: (cong_times_progression_scan_sound c2 c0 q m Hm Hq fuel p Hp k _ false WithBottom.Bot ∅) => //.
  by right.
Qed.

Theorem cong_times_progression_preimage_best (c2 c0 : zcongruence) (q m : Z) (Hm : 0 < m) (Hq : q <> 0)
    (fuel : nat) (p : Z) (Hp : p <> 0) (k : Z) :
  0 <= k < m * (Z.of_nat fuel + 1) ->
  BestAbstraction (A:=WithBottom.ad cong)
    (cong_times_progression_preimage fuel c2 c0 p q Hp Hq k m)
    (progression_preimage c2 c0 p q k m).
Proof.
  move=> Hk. apply: (best_abstraction_equiv _ (∅ ∪ progression_preimage c2 c0 p q k m)).
  - apply: (cong_times_progression_scan_best c2 c0 q m Hm Hq fuel p Hp k _ false WithBottom.Bot ∅) => //.
    apply: WithBottom.BestAbstraction_Bot. by move=> c.
  - apply/propset_equiv_iff => x. split=> [[[]|]|H] //. by right.
Qed.

(** * Division by a geometric progression: every piece joined. *)

Notation div_progression c2 c0 p q k m :=
  {[ x | x ∈ γ[cong] c2 /\ exists t, 0 <= t /\ m * t <= k /\ x / (p * q ^ t) ∈ γ[cong] c0 ]}.

Section DivProgression.
  Variables (c2 c0 : zcongruence) (q m : Z) (Hm : 0 < m).

  Lemma div_progression_split (p k : Z) :
    m <= k ->
    div_progression c2 c0 p q k m ⊆⊇ div_preimage c2 c0 p ∪ div_progression c2 c0 (p * q) q (k - m) m.
  Proof using Hm.
    have Ep (t : Z) : 0 <= t -> p * q * q ^ t = p * q ^ (t + 1).
    { move=> Ht. have E := Z.pow_add_r q t 1 Ht ltac:(lia). rewrite E Z.pow_1_r. ring. }
    move=> Hk. apply/propset_equiv_iff => x. split.
    - move=> [Hx [t [Ht [Htk H]]]].
      case: (Z.eq_dec t 0) => [Et|Et].
      + left. split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
      + right. split=> //. exists (t - 1). do 2 (split; first nia).
        rewrite Ep; first lia. by rewrite Z.sub_add.
    - move=> [[Hx H]|[Hx [t [Ht [Htk H]]]]].
      + split=> //. exists 0. rewrite Z.pow_0_r Z.mul_1_r. by do 2 (split; first lia).
      + split=> //. exists (t + 1). do 2 (split; first nia).
        by rewrite -Ep; first lia.
  Qed.

  Lemma div_progression_last (p k : Z) :
    0 <= k < m -> div_progression c2 c0 p q k m ⊆⊇ div_preimage c2 c0 p.
  Proof using Hm.
    move=> Hk. apply/propset_equiv_iff => x. split.
    - move=> [Hx [t [Ht [Htk H]]]]. have Et : t = 0 by nia.
      split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
    - move=> [Hx H]. split=> //. exists 0. rewrite Z.pow_0_r Z.mul_1_r.
      split; first lia. split=> //. lia.
  Qed.

  Lemma div_progression_last_sub (p k : Z) :
    k < m -> div_progression c2 c0 p q k m ⊆ div_preimage c2 c0 p.
  Proof using Hm.
    move=> Hk x [Hx [t [Ht [Htk H]]]]. have Et : t = 0 by nia.
    split=> //. by rewrite Et Z.pow_0_r Z.mul_1_r in H.
  Qed.

  Theorem cong_div_progression_preimage_sound (Hq : 0 < q) (fuel : nat) (p : Z) (Hp : 0 < p) (k : Z) :
    div_progression c2 c0 p q k m
      ⊆ γ[WithBottom.ad cong] (cong_div_progression_preimage fuel c2 c0 p q Hp Hq k m).
  Proof using Hm.
    elim: fuel p Hp k => [|f IH] p Hp k /=; case: (Z.ltb_spec k m) => Hk.
    1,3: move=> x /(div_progression_last_sub _ _ Hk); exact: cong_div_preimage_in_sound.
    - by move=> x [].
    - rewrite div_progression_split // => x [H|H].
      + apply: (WithBottom.join_sub_l cong). exact: cong_div_preimage_in_sound.
      + apply: (WithBottom.join_sub_r cong). exact: IH.
  Qed.

  Theorem cong_div_progression_preimage_best (Hq : 0 < q) (fuel : nat) (p : Z) (Hp : 0 < p) (k : Z) :
    0 <= k < m * (Z.of_nat fuel + 1) ->
    BestAbstraction (A:=WithBottom.ad cong)
      (cong_div_progression_preimage fuel c2 c0 p q Hp Hq k m) (div_progression c2 c0 p q k m).
  Proof using Hm.
    elim: fuel p Hp k => [|f IH] p Hp k Hfuel /=; case: (Z.ltb_spec k m) => Hk.
    1,3: rewrite div_progression_last; [lia | exact: cong_div_preimage_in_best].
    - lia.
    - rewrite div_progression_split //. apply: (WithBottom.join_best cong); first exact: cong_div_preimage_in_best.
      apply: IH. lia.
  Qed.
End DivProgression.
