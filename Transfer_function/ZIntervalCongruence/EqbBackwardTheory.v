(* EqbBackwardTheory.v - Backward [Z.eqb] on the interval × congruence
   product: best, exact on the one hole the product can keep, and not exact
   in general. The executable side is [eqb_refine_left]
   ([ZIntervalCongruenceBackwardOps.v]).

   [Z.eqb] is [best] and not [exact], for the interval domain's reason: the
   [QFalse] half against a point removes one value, and a hole is not an
   interval. The product recovers exactly one shape of hole that the interval
   domain cannot: a three-point progression with its middle removed is again
   a congruence class, of twice the modulus
   ([backward_zic_eqb_qfalse_three_exact]). Four points and the hole is lost
   again ([backward_zic_eqb_left_not_exact]) — with two neighbours one
   modulus apart left in the set, every candidate class that holds them holds
   the removed point too. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool ssrfun.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  Quadrivalent QuadrivalentTheory
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.Quadrivalent.OpsTheory
  Transfer_function.ZInterval.ZIntervalBackwardOps
  Transfer_function.ZInterval.BackwardInterface
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardInterface
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceBackwardOps
  Transfer_function.ZIntervalCongruence.BackwardInterfaceTheory.
Require BackwardTheory ZIntervalCongruenceAPI.
Import ZIntervalCongruence.Fields.

Import ZIntervalCongruenceBackwardOps.Private.

Open Scope Z_scope.

(** * Backward [Z.eqb], best.

    Three of the four cases learn nothing the interval domain would not, and
    are exact: [QTrue] is the product [meet], [QTop] and a [QFalse] against a
    non-point operand are the operand itself. The content is [QFalse] against
    a point [{x}], whose solve set is [γ a2 \\ {x}] — a set with a hole, which
    the product can represent in exactly one shape: a three-point progression
    with its middle removed is again a class, of twice the modulus. Outside
    that shape the hole is really lost, and the answer is the operand's own
    hull.

    Optimality is one argument either way: a candidate [b] containing
    [γ a2 \\ {x}] contains [x] as soon as the removed point is pinned from
    both sides — by two members straddling it, its interval component being
    convex, and by two members one modulus apart, its congruence component's
    modulus then dividing [m]. The three-point shape is precisely where the
    second witness pair does not exist. *)

(** ** Where the hole can be kept.

    An interior member [x] always has the two neighbours [x ∓ m] to straddle
    it. What decides whether a candidate can *exclude* it is whether the
    progression has a further step on one side or the other: two members one
    modulus apart, neither of them [x], force any class containing them to
    have a modulus dividing [m], and then to contain [x] as well. The only
    shape without such a pair is the three-point one — [x] in the middle,
    both bounds finite and one step away — which is the branch
    [solve_zic_eqb_qfalse] tests for. *)
Lemma nbzic_step_pair_around (a : nbzic) (x : Z) :
  x ∈ γ[rawzic] (nb_car a) ->
  (forall lz, lo (nb_car a) = WithTop.NotTop lz -> lz < x) ->
  (forall hz, hi (nb_car a) = WithTop.NotTop hz -> x < hz) ->
  (exists u v, u ∈ γ[rawzic] (nb_car a) /\ v ∈ γ[rawzic] (nb_car a) /\
               u <> x /\ v <> x /\ v - u = nb_modulus a) \/
  (0 < nb_modulus a /\
   lo (nb_car a) = WithTop.NotTop (x - nb_modulus a) /\
   hi (nb_car a) = WithTop.NotTop (x + nb_modulus a)).
Proof.
  move=> Hx Hlo Hhi.
  have [c0 [Hc0 Hlt0]] := nbzic_member_strictly_below a x Hlo.
  have Hm : 0 < nb_modulus a by apply: (nbzic_modulus_pos a c0 x) => //; lia.
  have Hp : x - nb_modulus a ∈ γ[rawzic] (nb_car a) by apply: nbzic_member_pred.
  have Hq : x + nb_modulus a ∈ γ[rawzic] (nb_car a) by apply: nbzic_member_succ.
  (* Either side may supply the pair; the low side is tried first. *)
  have Hleft : (forall lz, lo (nb_car a) = WithTop.NotTop lz ->
                           lz < x - nb_modulus a) ->
               exists u v, u ∈ γ[rawzic] (nb_car a) /\ v ∈ γ[rawzic] (nb_car a) /\
                           u <> x /\ v <> x /\ v - u = nb_modulus a.
  { move=> Hc. exists (x - nb_modulus a - nb_modulus a), (x - nb_modulus a).
    split; first exact: nbzic_member_pred.
    split=> //. split; first lia. split; first lia. lia. }
  have Hright : (forall hz, hi (nb_car a) = WithTop.NotTop hz ->
                            x + nb_modulus a < hz) ->
                exists u v, u ∈ γ[rawzic] (nb_car a) /\ v ∈ γ[rawzic] (nb_car a) /\
                            u <> x /\ v <> x /\ v - u = nb_modulus a.
  { move=> Hc. exists (x + nb_modulus a), (x + nb_modulus a + nb_modulus a).
    split=> //. split; first exact: nbzic_member_succ.
    split; first lia. split; first lia. lia. }
  case E: (lo (nb_car a)) => [|lz]; first by left; apply: Hleft => lz'; rewrite E.
  case: (Z.lt_ge_cases lz (x - nb_modulus a)) => Hcmp.
  { by left; apply: Hleft => lz'; rewrite E => -[<-]. }
  (* The low bound is not below [x - m], a member: it is [x - m]. *)
  have Elz := itv_low_bound _ _ _ (gamma_fst_itv _ _ Hp) E.
  case E2: (hi (nb_car a)) => [|hz];
    first by left; apply: Hright => hz'; rewrite E2.
  case: (Z.lt_ge_cases (x + nb_modulus a) hz) => Hcmp2.
  { by left; apply: Hright => hz'; rewrite E2 => -[<-]. }
  have Ehz := itv_high_bound _ _ _ (gamma_fst_itv _ _ Hq) E2.
  right. split=> //. split; congr WithTop.NotTop; lia.
Qed.

(** ** The specification: the solve set each case of [eqb_refine_left] stands
    for. Every case is then a meet, which the theorems below are about. *)
Definition solve_zic_eqb_qfalse (a2 : nbzic) (x : Z) : ZIntervalCongruence.t :=
  solve_of (eqb_refine_qfalse (nb_car a2) x).

Definition solve_zic_eqb_left (a2 a1 : nbzic) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t :=
  solve_of (eqb_refine_left (nb_car a2) (nb_car a1) (`q0)).

Definition solve_zic_eqb_right (a2 a1 : nbzic) (q0 : nb_quadrivalent)
  : ZIntervalCongruence.t := solve_zic_eqb_left a1 a2 q0.

(** ** The two branches of [solve_zic_eqb_qfalse], separated. *)

Lemma solve_zic_eqb_qfalse_E (a2 : nbzic) (x l h : Z) :
  lo (nb_car a2) = WithTop.NotTop l ->
  hi (nb_car a2) = WithTop.NotTop h ->
  solve_zic_eqb_qfalse a2 x =
  (if three_pointb (nb_modulus a2) l x h
   then ((WithTop.NotTop l, WithTop.NotTop h), cong_double (snd (nb_car a2)) l)
   else (ZInterval.itv_remove_point (fst (nb_car a2)) x, ZCongruence.top_cong)).
Proof.
  move=> E1 E2. rewrite /solve_zic_eqb_qfalse /eqb_refine_qfalse E1 E2 -/(nb_modulus a2).
  by case: (three_pointb _ _ _ _).
Qed.

Lemma solve_zic_eqb_qfalse_top_low (a2 : nbzic) (x : Z) :
  lo (nb_car a2) = WithTop.Top ->
  solve_zic_eqb_qfalse a2 x
  = (ZInterval.itv_remove_point (fst (nb_car a2)) x, ZCongruence.top_cong).
Proof. move=> E. by rewrite /solve_zic_eqb_qfalse /eqb_refine_qfalse E. Qed.

Lemma solve_zic_eqb_qfalse_top_high (a2 : nbzic) (x : Z) :
  hi (nb_car a2) = WithTop.Top ->
  solve_zic_eqb_qfalse a2 x
  = (ZInterval.itv_remove_point (fst (nb_car a2)) x, ZCongruence.top_cong).
Proof.
  move=> E. rewrite /solve_zic_eqb_qfalse /eqb_refine_qfalse E.
  by case: (lo (nb_car a2)).
Qed.

(** ** The hull branch is best outside the three-point shape.

    Everything of [γ a2] except [x] is kept by construction; the argument is
    that [x] itself, when the interval cannot drop it, is in every candidate
    as well — straddled by [x ∓ m] and pinned on the class by the step pair
    [nbzic_step_pair_around] provides. *)
Lemma backward_zic_eqb_qfalse_hull_best (a2 : nbzic) (x : Z) :
  ~ (0 < nb_modulus a2 /\
     lo (nb_car a2) = WithTop.NotTop (x - nb_modulus a2) /\
     hi (nb_car a2) = WithTop.NotTop (x + nb_modulus a2)) ->
  MostPrecise (A:=rawzic)
    (refine_zic a2 (ZInterval.itv_remove_point (fst (nb_car a2)) x, ZCongruence.top_cong))
    {[ c | c ∈ γ[rawzic] (nb_car a2) /\ c <> x ]}.
Proof.
  move=> Hnot. apply/most_precise_iff. split.
  - move=> c Hc. unfold_set in Hc. move: Hc => [Hc Hne].
    apply/backward_zic_gammaE. split=> //.
    case: (most_precise_itv_remove_point (fst (nb_car a2)) x) => Hover _.
    exact: (Hover c (conj (gamma_fst_itv _ _ Hc) Hne)).
  - move=> b Hb c /backward_zic_gammaE [Hc Hrem].
    case: (Z.eq_dec c x) => [Ecx|Hne]; last by apply: Hb; unfold_set; split.
    move: Hc Hrem. rewrite Ecx => Hc Hrem.
    have Hlo : forall lz, lo (nb_car a2) = WithTop.NotTop lz -> lz < x
      by move=> lz E; exact: (itv_remove_point_low (fst (nb_car a2)) x lz Hrem E).
    have Hhi : forall hz, hi (nb_car a2) = WithTop.NotTop hz -> x < hz
      by move=> hz E; exact: (itv_remove_point_high (fst (nb_car a2)) x hz Hrem E).
    have Hm : 0 < nb_modulus a2.
    { have [c0 [Hc0 Hlt0]] := nbzic_member_strictly_below a2 x Hlo.
      apply: (nbzic_modulus_pos a2 c0 x) => //. lia. }
    have Hp : x - nb_modulus a2 ∈ γ[rawzic] (nb_car a2) by apply: nbzic_member_pred.
    have Hq : x + nb_modulus a2 ∈ γ[rawzic] (nb_car a2) by apply: nbzic_member_succ.
    have Hbp : x - nb_modulus a2 ∈ γ[rawzic] b
      by apply: Hb; unfold_set; split=> //; lia.
    have Hbq : x + nb_modulus a2 ∈ γ[rawzic] b
      by apply: Hb; unfold_set; split=> //; lia.
    have [[u [v [Hu [Hv [Hux [Hvx Huv]]]]]]|Hshape] :=
      nbzic_step_pair_around a2 x Hc Hlo Hhi; last by exfalso; apply: Hnot.
    have Hbu : u ∈ γ[rawzic] b by apply: Hb; unfold_set; split.
    have Hbv : v ∈ γ[rawzic] b by apply: Hb; unfold_set; split.
    apply/rawzic_gammaE. split.
    + apply: (itv_gamma_convex (fst b) (x - nb_modulus a2) (x + nb_modulus a2));
        [exact: (gamma_fst_itv _ _ Hbp) | exact: (gamma_fst_itv _ _ Hbq) | lia].
    + apply: (cong_pin (snd b) u v);
        [exact: (gamma_snd_cong _ _ Hbu) | exact: (gamma_snd_cong _ _ Hbv) |].
      rewrite Huv. exact: (nbzic_modulus_divides a2 u x Hu Hc).
Qed.

(** ** The three-point branch: exact.

    [γ a2 = {l, l+m, l+2m}] with the middle removed is [{l, l+2m}], and that
    is a congruence class again — the one [cong_double] names. This is the
    one place where the product strictly beats [itv_remove_point], which
    never moves an interior bound. *)

Lemma cong_double_nb_gammaE (a : nbzic) (r z : Z) :
  z ∈ γ[cong] (cong_double (snd (nb_car a)) r) <->
  (nb_modulus a + nb_modulus a | z - r).
Proof. exact: (cong_gammaE r _ (cong_double_nonneg (snd (nb_car a))) z). Qed.

(** The three points, as a set identity. The bounds are attained, so both
    ends are members; a third member would need a class step that the width
    [2m] does not allow. *)
Lemma nbzic_three_points (a2 : nbzic) (x l h : Z) :
  lo (nb_car a2) = WithTop.NotTop l ->
  hi (nb_car a2) = WithTop.NotTop h ->
  0 < nb_modulus a2 -> l + nb_modulus a2 = x -> x + nb_modulus a2 = h ->
  {[ z | z = l \/ z = h ]} ⊆⊇ {[ c | c ∈ γ[rawzic] (nb_car a2) /\ c <> x ]}.
Proof.
  move=> E1 E2 Hm Ex Eh.
  have Hl := nbzic_low_member a2 l E1.
  have Hh := nbzic_high_member a2 h E2.
  apply/propset_equiv_iff => z. unfold_set. split.
  - move=> [->|->]; split=> //; lia.
  - move=> [Hz Hne].
    have Hlo := itv_low_bound _ _ _ (gamma_fst_itv _ _ Hz) E1.
    have Hhi := itv_high_bound _ _ _ (gamma_fst_itv _ _ Hz) E2.
    have [k Hk] := nbzic_modulus_divides a2 l z Hl Hz.
    have Hk0 : 0 <= k by nia.
    have Hk2 : k <= 2 by nia.
    have : k = 0 \/ k = 1 \/ k = 2 by lia.
    move=> [Hkv|[Hkv|Hkv]]; rewrite Hkv in Hk;
      [left | exfalso; apply: Hne | right]; lia.
Qed.

(** The doubled class over [[l, l+2m]] is its two ends. *)
Lemma three_pair_gamma (a2 : nbzic) (x l h : Z) :
  0 < nb_modulus a2 -> l + nb_modulus a2 = x -> x + nb_modulus a2 = h ->
  γ[rawzic] ((WithTop.NotTop l, WithTop.NotTop h), cong_double (snd (nb_car a2)) l)
  ⊆⊇ {[ z | z = l \/ z = h ]}.
Proof.
  move=> Hm Ex Eh.
  apply/propset_equiv_iff => z. rewrite rawzic_gammaE cong_double_nb_gammaE.
  unfold_set. cbn [fst snd]. split.
  - move=> [[Hlo Hhi] [k Hk]]. have : k = 0 \/ k = 1 by nia.
    move=> [Hkv|Hkv]; rewrite Hkv in Hk; [left|right]; lia.
  - move=> [->|->]; (split; first lia); [by exists 0; lia | by exists 1; lia].
Qed.

Theorem backward_zic_eqb_qfalse_three_exact (a2 : nbzic) (x l h : Z) :
  lo (nb_car a2) = WithTop.NotTop l ->
  hi (nb_car a2) = WithTop.NotTop h ->
  0 < nb_modulus a2 -> l + nb_modulus a2 = x -> x + nb_modulus a2 = h ->
  ExactlyRepresents (A:=rawzic) (refine_zic a2 (solve_zic_eqb_qfalse a2 x))
    {[ c | c ∈ γ[rawzic] (nb_car a2) /\ c <> x ]}.
Proof.
  move=> E1 E2 Hm Ex Eh.
  rewrite (solve_zic_eqb_qfalse_E a2 x l h E1 E2).
  have Htest : three_pointb (nb_modulus a2) l x h = true.
  { rewrite /three_pointb. apply/andP; split; last by apply/Z.eqb_eq.
    apply/andP; split; first by apply/Z.ltb_lt.
    by apply/Z.eqb_eq. }
  rewrite Htest /ExactlyRepresents /refine_zic meet_gamma
          (three_pair_gamma a2 x l h Hm Ex Eh)
          -(nbzic_three_points a2 x l h E1 E2 Hm Ex Eh).
  have Hl := nbzic_low_member a2 l E1.
  have Hh := nbzic_high_member a2 h E2.
  apply/propset_equiv_iff => z. unfold_set. split; first by move=> [_ H].
  by move=> [->|->]; split=> //; [left|right].
Qed.

(** ** [QFalse] against a point, assembled. *)
Lemma backward_zic_eqb_qfalse_best (a2 : nbzic) (x : Z) :
  MostPrecise (A:=rawzic) (refine_zic a2 (solve_zic_eqb_qfalse a2 x))
    {[ c | c ∈ γ[rawzic] (nb_car a2) /\ c <> x ]}.
Proof.
  case E1: (lo (nb_car a2)) => [|l].
  { rewrite (solve_zic_eqb_qfalse_top_low a2 x E1).
    apply: backward_zic_eqb_qfalse_hull_best => -[_ [Habs _]].
    by rewrite E1 in Habs. }
  case E2: (hi (nb_car a2)) => [|h].
  { rewrite (solve_zic_eqb_qfalse_top_high a2 x E2).
    apply: backward_zic_eqb_qfalse_hull_best => -[_ [_ Habs]].
    by rewrite E2 in Habs. }
  case Htest: (three_pointb (nb_modulus a2) l x h).
  - move: Htest; rewrite /three_pointb => /andP [/andP [/Z.ltb_lt Hm /Z.eqb_eq Ex] /Z.eqb_eq Eh].
    apply: exact_is_most_precise.
    exact: (backward_zic_eqb_qfalse_three_exact a2 x l h E1 E2 Hm Ex Eh).
  - rewrite (solve_zic_eqb_qfalse_E a2 x l h E1 E2) Htest.
    apply: backward_zic_eqb_qfalse_hull_best => -[Hm [Hl Hh]].
    rewrite E1 in Hl. rewrite E2 in Hh.
    case: Hl => El. case: Hh => Eh.
    have Htrue : three_pointb (nb_modulus a2) l x h = true.
    { rewrite /three_pointb El Eh. apply/andP; split; last exact: Z.eqb_refl.
      apply/andP; split; first by apply/Z.ltb_lt.
      apply/Z.eqb_eq; lia. }
    by rewrite Htrue in Htest.
Qed.

(** ** The collecting set, read through the result quadrivalent.

    One elimination for all four cases: the result operand only ever says
    which booleans [c2 =? c1] may take. *)
Lemma collecting_eqb_left_E (a2 a1 : nbzic) (q0 : nb_quadrivalent) (c2 : Z) :
  c2 ∈ collecting_binary_backward_left Z.eqb
         (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbqv] q0)
  <-> c2 ∈ γ[rawzic] (nb_car a2) /\
      exists c1, c1 ∈ γ[rawzic] (nb_car a1) /\ (c2 =? c1) ∈ γ[qv] (`q0).
Proof.
  rewrite /collecting_binary_backward_left. unfold_set. split.
  - move=> [c1 [c0 [H2 [H1 [H0 Heq]]]]].
    split; first exact: H2.
    exists c1. split; first exact: H1.
    rewrite Heq. by apply/nbqv_gammaE.
  - move=> [H2 [c1 [H1 H0]]].
    exists c1, (c2 =? c1).
    by split.
Qed.

(** * [Z.eqb] left, best. *)
Theorem backward_zic_eqb_left_best :
  ternary_best nbzic nbzic nbqv rawzic (refine_left solve_zic_eqb_left)
    (collecting_binary_backward_left Z.eqb).
Proof.
  move=> a2 a1 q0. rewrite /refine_left /solve_zic_eqb_left /eqb_refine_left.
  case E: (`q0) => [|||].
  - by have := proj2_sig q0; rewrite E.
  - (* [QTrue]: the product meet, exact — the congruence intersects too. *)
    apply: exact_is_most_precise. rewrite /ExactlyRepresents /refine_zic.
    rewrite (meet_gamma (nb_car a2) (nb_car a1)).
    apply/propset_equiv_iff => c2.
    rewrite (collecting_eqb_left_E a2 a1 q0 c2) E. unfold_set. split.
    + move=> [H2 H1]. split=> //. exists c2. split=> //. exact: Z.eqb_refl.
    + move=> [H2 [c1 [H1 /Z.eqb_eq Heq]]]. split=> //. by rewrite Heq.
  - (* [QFalse]: the other operand is a point, or it teaches nothing. *)
    case Es: (ZInterval.is_singleton (fst (nb_car a1))) => [x|].
    + apply: (most_precise_set_equiv (A:=rawzic) _
                {[ c | c ∈ γ[rawzic] (nb_car a2) /\ c <> x ]});
        last exact: backward_zic_eqb_qfalse_best.
      apply/propset_equiv_iff => c2.
      rewrite (collecting_eqb_left_E a2 a1 q0 c2) E. unfold_set. split.
      * move=> [H2 Hne]. split=> //. exists x.
        split; first by apply/(nbzic_is_point a1 x x Es).
        by apply/Z.eqb_neq; lia.
      * move=> [H2 [c1 [H1 /Z.eqb_neq Hne]]]. split=> //.
        by move: (proj1 (nbzic_is_point a1 x c1 Es) H1) => <-.
    + apply: refine_zic_top_most_precise. apply/propset_equiv_iff => c2.
      rewrite (collecting_eqb_left_E a2 a1 q0 c2) E. unfold_set. split.
      * move=> H2. split=> //.
        have [c1 [H1 Hne]] := nbzic_member_ne a1 c2 Es.
        exists c1. split=> //. by apply/Z.eqb_neq; lia.
      * by move=> [H2 _].
  - (* [QTop]. *)
    apply: refine_zic_top_most_precise. apply/propset_equiv_iff => c2.
    rewrite (collecting_eqb_left_E a2 a1 q0 c2) E. unfold_set. split.
    + move=> H2. split=> //. have [c1 H1] := nb_nonempty a1. by exists c1.
    + by move=> [H2 _].
Qed.

(** * [Z.eqb] right, by commutativity.

    [solve] is symmetric in the operands, so the right refinement is the left
    one on the swap and only the collecting set has to be turned round. *)
Theorem backward_zic_eqb_right_best :
  ternary_best nbzic nbzic nbqv rawzic (refine_right solve_zic_eqb_right)
    (collecting_binary_backward_right Z.eqb).
Proof.
  move=> a2 a1 q0.
  apply: (most_precise_set_equiv (A:=rawzic) _
            (collecting_binary_backward_left Z.eqb
               (γ[nbzic] a1) (γ[nbzic] a2) (γ[nbqv] q0))).
  - exact: (collecting_binary_backward_left_comm Z.eqb Z.eqb_sym _ _ _).
  - exact: (backward_zic_eqb_left_best a1 a2 q0).
Qed.

(** * ...and where it stops: four points keep the hole.

    [a2 = {0,1,2,3}] against [{1}] with the result known [false]. The solve
    set is [{0,2,3}]; its best product element is [([0,3], ⊤)], because
    [{0,2,3}] spans the same range and its differences have gcd [1]. So [1]
    survives, [MostPrecise] holds and [ExactlyRepresents] cannot — the
    three-point shape of [solve_zic_eqb_qfalse] is the *only* hole the
    product can keep. *)

Local Definition nb_0_3 : nbzic.
Proof.
  refine (interval_cong_elt 0 3 0 1 _ _ _ _ _);
    [lia | lia | exists 0; lia | exists 3; lia | lia].
Defined.

Example backward_zic_eqb_left_not_exact :
  ~ ExactlyRepresents (A:=rawzic)
      (refine_left solve_zic_eqb_left nb_0_3 (singleton_nb 1) nb_qfalse)
      (collecting_binary_backward_left Z.eqb
         (γ[nbzic] nb_0_3) (γ[nbzic] (singleton_nb 1)) (γ[nbqv] nb_qfalse)).
Proof.
  move=> H.
  have Hhull : refine_left solve_zic_eqb_left nb_0_3 (singleton_nb 1) nb_qfalse
               = refine_zic nb_0_3 (ZInterval.itv_remove_point
                   (fst (nb_car nb_0_3)) 1, ZCongruence.top_cong) by [].
  rewrite Hhull in H.
  have H1 : 1 ∈ γ[rawzic] (refine_zic nb_0_3 (ZInterval.itv_remove_point
                   (fst (nb_car nb_0_3)) 1, ZCongruence.top_cong)).
  { apply/backward_zic_gammaE. split.
    - apply/rawzic_gammaE. split.
      + by unfold_set; simpl; lia.
      + by exists 1; lia.
    - by unfold_set; simpl; lia. }
  move: (proj1 H 1 H1) => /(collecting_eqb_left_E nb_0_3 (singleton_nb 1)
                              nb_qfalse 1) [_ [c1 [Hc1 Hne]]].
  have Ec1 : c1 = 1.
  { apply: (proj1 (singleton_nb_gamma 1) c1). done. }
  by move: Hne; rewrite Ec1.
Qed.

Local Definition nb_0_6 : nbzic := interval_cong_elt 0 6 0 1
  ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 6) ltac:(lia).
Local Definition nb_0_10_even : nbzic := interval_cong_elt 0 10 0 2
  ltac:(lia) ltac:(lia) ltac:(by exists 0) ltac:(by exists 5) ltac:(lia).

(** [S2 = γ a2 = [0,6]] against [S1 = {0,2,10}], known [true]: the backward
    set is [{0,2}], but [α S1 = [0,10] ∩ 2ℤ] and the meet keeps [4]. *)
Example backward_zic_eqb_left_no_alpha_complete :
  ~ (forall (a2 a1 : nbzic) (q0 : nb_quadrivalent) (S1 : ℘ Z) (S0 : ℘ bool),
       IsAlpha (A:=nbzic) a1 S1 -> IsAlpha (A:=nbqv) q0 S0 ->
       IsAlpha (A:=rawzic) (refine_left solve_zic_eqb_left a2 a1 q0)
         (collecting_binary_backward_left Z.eqb (γ[nbzic] a2) S1 S0)).
Proof.
  move=> Hac.
  set a2 := nb_0_6. set a1 := nb_0_10_even.
  have Ha1 : IsAlpha (A:=nbzic) a1 {[ x | x = 0 \/ x = 2 \/ x = 10 ]}.
  { apply: (nbzic_is_alpha_of_points a1 0 10 0 2 0 _ _ erefl);
      try by unfold_set; lia.
    move=> z Hz. unfold_set in Hz. apply/rawzic_gammaE. split.
    - by unfold_set; simpl; lia.
    - have Hz' : z = 0 \/ z = 2 \/ z = 10 := Hz.
      case: Hz' => [->|[->|->]]; first [ by exists 0 | by exists 1 | by exists 5 ]. }
  have H := Hac a2 _ _ _ _ Ha1 nbqv_qtrue_is_alpha.
  apply: (not_is_alpha_witness _ ((WithTop.NotTop 0, WithTop.NotTop 2), ZCongruence.top_cong)
            _ 4 _ _ _ H).
  - move=> c Hc'. unfold_set in Hc'.
    move: Hc' => -[c1 [c0 [H2 [H1 [-> /Z.eqb_eq Ec]]]]].
    move: H2 => [Hi _].
    have Hc : 0 <= c <= 6 by move: Hi; unfold_set; simpl; lia.
    apply/rawzic_gammaE. split; last exact: cong_gamma_top.
    unfold_set; simpl; lia.
  - rewrite /refine_left /solve_zic_eqb_left /eqb_refine_left /=.
    apply/(proj2 (proj1 (propset_equiv_iff _ _) (meet_gamma (nb_car a2) (nb_car a1)) 4)).
    split; apply/rawzic_gammaE; (split; first by unfold_set; simpl; lia).
    + by exists 4; lia.
    + by exists 2; lia.
  - move=> /rawzic_gammaE [Hi _]. move: Hi. unfold_set. simpl. lia.
Qed.

(** * The executable [eqb_refine_left].

    [solve_zic_eqb_left] is [eqb_refine_left] read as solve sets, so the
    theorems above are about the executable already; what remains is that a
    [Refined] value is a strict refinement, and maximally reduced. *)

(** The two ends of a three-point progression, already maximally reduced. *)
Lemma three_point_reduced (c : ZCongruence.zcongruence) (l x h : Z) :
  three_pointb (snd (`c)) l x h = true ->
  MaximallyReducedSubset.pred rawzic
    ((WithTop.NotTop l, WithTop.NotTop h), cong_double c l).
Proof.
  rewrite /three_pointb => /andP [/andP [/Z.ltb_lt Hm /Z.eqb_eq Ex] /Z.eqb_eq Eh].
  apply: interval_cong_maximally_reduced; first lia.
  - by exists 0; lia.
  - by exists 1; lia.
  - lia.
Qed.

Lemma eqb_refine_left_reduced (a2 a1 : ZIntervalCongruence.t) (q0 : quadrivalent) p :
  eqb_refine_left a2 a1 q0 = Refined p -> MaximallyReducedSubset.pred rawzic p.
Proof.
  rewrite /eqb_refine_left. case: q0 => //.
  case: (ZInterval.is_singleton (fst a1)) => [x|] //.
  rewrite /eqb_refine_qfalse.
  case: (lo a2) => [|l] //; case: (hi a2) => [|h] //.
  case Ht: (three_pointb _ l x h) => // -[<-]. exact: three_point_reduced Ht.
Qed.

Lemma eqb_refine_left_refined (a2 a1 : nbzic) (q0 : nb_quadrivalent) p :
  eqb_refine_left (nb_car a2) (nb_car a1) (`q0) = Refined p ->
  γ[rawzic] p ⊆ γ[rawzic] (nb_car a2) /\ ~ γ[rawzic] (nb_car a2) ⊆ γ[rawzic] p.
Proof.
  rewrite /eqb_refine_left. case: (`q0) => //.
  case: (ZInterval.is_singleton (fst (nb_car a1))) => [x|] //.
  rewrite /eqb_refine_qfalse.
  case E1: (lo (nb_car a2)) => [|l] //; case E2: (hi (nb_car a2)) => [|h] //.
  case Ht: (three_pointb _ l x h) => // -[<-].
  have [Hm [Ex Eh]] : 0 < nb_modulus a2 /\ l + nb_modulus a2 = x /\ x + nb_modulus a2 = h.
  { move: Ht. rewrite /three_pointb.
    by move=> /andP [/andP [/Z.ltb_lt ? /Z.eqb_eq ?] /Z.eqb_eq ?]. }
  have Hthree := three_pair_gamma a2 x l h Hm Ex Eh.
  have Hpts := nbzic_three_points a2 x l h E1 E2 Hm Ex Eh.
  split.
  - move=> z /(proj1 Hthree) /(proj1 Hpts) [Hz _]. exact: Hz.
  - move=> Hsub.
    have Hx : x ∈ γ[rawzic] (nb_car a2).
    { rewrite -Ex. apply: nbzic_member_succ; first exact: nbzic_low_member.
      move=> hz. rewrite E2 => -[<-]. lia. }
    move: (proj1 Hthree x (Hsub x Hx)). unfold_set. lia.
Qed.

(** The packaged answers, for any proof of reducedness. *)
Lemma backward_zic_eqb_left_answer (a2 a1 : nbzic) (q0 : nb_quadrivalent) H :
  BackwardTheory.result_spec (MostPrecise (A:=nbzic))
    (zic_answer a2 (eqb_refine_left (nb_car a2) (nb_car a1) (`q0)) H) a2
    (collecting_binary_backward_left Z.eqb (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbqv] q0)).
Proof.
  apply: zic_answer_most_precise; first exact: backward_zic_eqb_left_best.
  exact: eqb_refine_left_refined.
Qed.

Lemma backward_zic_eqb_right_answer (a2 a1 : nbzic) (q0 : nb_quadrivalent) H :
  BackwardTheory.result_spec (MostPrecise (A:=nbzic))
    (zic_answer a1 (eqb_refine_left (nb_car a1) (nb_car a2) (`q0)) H) a1
    (collecting_binary_backward_right Z.eqb (γ[nbzic] a2) (γ[nbzic] a1) (γ[nbqv] q0)).
Proof.
  apply: zic_answer_most_precise; first exact: backward_zic_eqb_right_best.
  exact: eqb_refine_left_refined.
Qed.
