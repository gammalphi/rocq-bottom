(** * ModWalkTheory.v - The residues of an arithmetic progression.

    [mod_walk_min] and [mod_walk_max] ([RemConstOps.v]) are
    the extremes of [(b + k s) mod n] over [0 <= k < t]
    ([mod_walk_minP], [mod_walk_maxP]); [prog_rem_hull] reads them as the
    extremes of [x mod N] over a progression [x0 + k m] below a bound. *)

From Stdlib Require Import ZArith Zquot Zwf Lia ssreflect.
From FastExtraction Require Import ZPrimitives.
Require Import
  base Abstraction AbstractLattice AbstractionCombination
  ZInterval ZIntervalTheory ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  ZTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.RemTheory.
Require Transfer_function.ZIntervalCongruence.RemConstOps.
Import RemConstOps.Private.

Open Scope Z_scope.


(** The walk's values: [b + k s] reduced mod [n], for [k] in [[0, t)]. *)
Definition walk_val (n s b k : Z) : Z := (b + k * s) mod n.

Definition is_walk_min (t n s b v : Z) : Prop :=
  (forall k, 0 <= k < t -> v <= walk_val n s b k) /\
  (exists k, 0 <= k < t /\ walk_val n s b k = v).

#[local] Lemma mod_eq_sub_mul (x n q : Z) : 0 <= x - q * n < n -> x mod n = x - q * n.
Proof.
  move=> H. have Hn : 0 < n by lia.
  rewrite (Z.mod_unique x n q (x - q * n)); lia.
Qed.

(** Climbing by [s <= n/2]: past each wrap the walk lands below [s], on the
    walk [(b - n) mod s], stepping by [(- n) mod s]. *)
#[local] Lemma walk_up_wrap (n s b i : Z) : 0 < s ->
  walk_val s ((- n) mod s) ((b - n) mod s) i = (b - (i + 1) * n) mod s.
Proof.
  move=> Hs. rewrite /walk_val.
  have Hs0 : s <> 0 by lia.
  rewrite Zplus_mod_idemp_l -Zplus_mod_idemp_r (Z.mul_mod_idemp_r _ _ _ Hs0).
  rewrite Zplus_mod_idemp_r. congr Z.modulo. ring.
Qed.

#[local] Lemma walk_up (t n s b v : Z) :
  0 < s -> s <= n - s -> 0 <= b < n -> 1 <= t ->
  let J := (b + (t - 1) * s) / n in
  0 < J ->
  is_walk_min J s ((- n) mod s) ((b - n) mod s) v ->
  is_walk_min t n s b (Z.min b v).
Proof.
  move=> Hs Hup Hb Ht J HJ [Hlow [i [Hi Hiv]]].
  rewrite walk_up_wrap // in Hiv.
  have Hn : 0 < n by lia.
  have HJdef := Z.div_mod (b + (t - 1) * s) n ltac:(lia).
  have HJmod := Z.mod_pos_bound (b + (t - 1) * s) n Hn.
  rewrite -/J in HJdef.
  split.
  - move=> k Hk. rewrite /walk_val.
    set j := (b + k * s) / n.
    have Hjdef := Z.div_mod (b + k * s) n ltac:(lia).
    have Hjmod := Z.mod_pos_bound (b + k * s) n Hn.
    rewrite -/j in Hjdef.
    have Hj0 : 0 <= j by apply: Z.div_pos; nia.
    have HjJ : j <= J by apply: Z.div_le_mono; nia.
    case: (Z.eq_dec j 0) => Hj.
    + rewrite Hj in Hjdef. lia.
    + have Hl := Hlow (j - 1) ltac:(lia).
      rewrite walk_up_wrap // in Hl.
      have -> : (b + k * s) mod n = b + k * s - j * n by lia.
      have Hm : (b - (j - 1 + 1) * n) mod s = (b + k * s - j * n) mod s.
      { have -> : b + k * s - j * n = b - (j - 1 + 1) * n + k * s by ring.
        by rewrite Z_mod_plus_full. }
      have := Z.mod_le (b + k * s - j * n) s ltac:(lia) Hs. lia.
  - (* witness *)
    case: (Z.le_gt_cases b v) => Hbv.
    + exists 0. split; first lia. rewrite /walk_val Z.mul_0_l Z.add_0_r Z.mod_small //. lia.
    + set j := i + 1.
      set e := (b - j * n) mod s.
      have He := Z.mod_pos_bound (b - j * n) s Hs.
      have Hed := Z.div_mod (b - j * n) s ltac:(lia).
      set k := - ((b - j * n) / s).
      have Hek : e = b + k * s - j * n by rewrite /k /e; lia.
      exists k. split.
      * split.
        -- have : j * n - b > 0 by nia. nia.
        -- have HjJ : j <= J by rewrite /j; lia.
           have : k * s < (t - 1) * s + s by nia. nia.
      * rewrite /walk_val (mod_eq_sub_mul _ _ j); first lia.
        rewrite -/j -/e in Hiv. lia.
Qed.

(** Climbing by [s > n/2] is falling by [d = n - s]: just before each wrap the
    walk sits below [d], on the walk [b mod d], stepping by [n mod d]. *)
#[local] Lemma walk_down_wrap (n d b i : Z) : 0 < d ->
  walk_val d (n mod d) (b mod d) i = (b + i * n) mod d.
Proof.
  move=> Hd. have Hd0 : d <> 0 by lia. rewrite /walk_val.
  rewrite Zplus_mod_idemp_l -Zplus_mod_idemp_r (Z.mul_mod_idemp_r _ _ _ Hd0).
  by rewrite Zplus_mod_idemp_r.
Qed.

#[local] Lemma walk_down_nowrap (t n s b : Z) :
  0 < s < n -> 0 <= b < n -> 1 <= t -> t * (n - s) <= b ->
  is_walk_min t n s b ((b + (t - 1) * s) mod n).
Proof.
  move=> Hs Hb Ht Htd.
  have Hval : forall k, 0 <= k < t -> walk_val n s b k = b - k * (n - s).
  { move=> k Hk. rewrite /walk_val (mod_eq_sub_mul _ _ k); nia. }
  split.
  - move=> k Hk. rewrite -/(walk_val n s b (t - 1)) !Hval; nia.
  - exists (t - 1). split; [lia | done].
Qed.

#[local] Lemma walk_down (t n s b v : Z) :
  0 < s < n -> n - s < s -> 0 <= b < n -> 1 <= t -> b < t * (n - s) ->
  is_walk_min ((t * (n - s) - 1 - b) / n + 1) (n - s) (n mod (n - s)) (b mod (n - s)) v ->
  is_walk_min t n s b (Z.min ((b + (t - 1) * s) mod n) v).
Proof.
  move=> Hs Hdown Hb Ht Htd [Hlow [i [Hi Hiv]]].
  set d := n - s in Hdown Htd Hlow Hi Hiv *.
  have Hd : 0 < d by rewrite /d; lia.
  have Hn : 0 < n by lia.
  rewrite walk_down_wrap // in Hiv.
  set W := (t * d - 1 - b) / n in Hi.
  have HWdef := Z.div_mod (t * d - 1 - b) n ltac:(lia).
  have HWmod := Z.mod_pos_bound (t * d - 1 - b) n Hn.
  rewrite -/W in HWdef.
  split.
  - move=> k Hk. rewrite /walk_val.
    set q := (b + k * s) / n.
    have Hqdef := Z.div_mod (b + k * s) n ltac:(lia).
    have Hqmod := Z.mod_pos_bound (b + k * s) n Hn.
    rewrite -/q in Hqdef.
    set u := (b + k * s) mod n in Hqdef Hqmod *.
    set j := k - q.
    have Hu : u = b - k * d + j * n by rewrite /j /d; lia.
    have Hj : 0 <= j by nia.
    set K := (b + j * n) / d.
    have HKdef := Z.div_mod (b + j * n) d ltac:(lia).
    have HKmod := Z.mod_pos_bound (b + j * n) d Hd.
    rewrite -/K in HKdef.
    have HkK : k <= K by apply: Z.div_le_lower_bound; nia.
    case: (Z.lt_ge_cases K t) => HKt.
    + have HjW : j <= W.
      { apply: Z.div_le_lower_bound; first lia. nia. }
      have Hl := Hlow j ltac:(lia).
      rewrite walk_down_wrap // in Hl.
      have Hm : (b + j * n) mod d = u mod d.
      { have -> : b + j * n = u + k * d by lia. by rewrite Z_mod_plus_full. }
      have := Z.mod_le u d ltac:(lia) Hd. lia.
    + have Hlast : (b + (t - 1) * s) mod n = u - (t - 1 - k) * d.
      { rewrite (mod_eq_sub_mul _ _ (q + t - 1 - k)); rewrite /d; nia. }
      nia.
  - case: (Z.le_gt_cases ((b + (t - 1) * s) mod n) v) => Hlv.
    + exists (t - 1). split; first lia. rewrite /walk_val Z.min_l //.
    + set k := (b + i * n) / d.
      have Hkdef := Z.div_mod (b + i * n) d ltac:(lia).
      have Hkmod := Z.mod_pos_bound (b + i * n) d Hd.
      rewrite -/k in Hkdef.
      exists k. split.
      * split; first by apply: Z.div_pos; nia.
        apply: Z.div_lt_upper_bound; first lia. nia.
      * rewrite Z.min_r; first lia.
        rewrite -Hiv /walk_val (mod_eq_sub_mul _ _ (k - i)); rewrite /d in Hkdef Hkmod *; nia.
Qed.

#[local] Lemma walk_up_nowrap (t n s b : Z) :
  0 <= s -> 0 <= b < n -> 1 <= t -> (b + (t - 1) * s) / n <= 0 ->
  is_walk_min t n s b b.
Proof.
  move=> Hs Hb Ht HJ.
  have Hn : 0 < n by lia.
  have Hlt : b + (t - 1) * s < n.
  { case: (Z.lt_ge_cases (b + (t - 1) * s) n) => // H.
    have := Z.div_le_mono n (b + (t - 1) * s) n Hn H. rewrite Z.div_same; lia. }
  split.
  - move=> k Hk. rewrite /walk_val Z.mod_small; nia.
  - exists 0. split; first lia. by rewrite /walk_val Z.mul_0_l Z.add_0_r Z.mod_small.
Qed.

#[local] Lemma mod_walk_min_accP (n : Z) : forall t s b Hsn ACC,
  0 < n -> 0 <= s -> 0 <= b < n -> 1 <= t ->
  is_walk_min t n s b (mod_walk_min_acc t n s b Hsn ACC).
Proof.
  induction n as [n IH] using (well_founded_induction (Zwf_well_founded 0)).
  move=> t s b Hsn [ACC] Hn Hs0 Hb Ht /=.
  destruct (Sumbool.sumbool_of_bool (0 <? s)) as [Hs|Hs].
  - have Hs' : 0 < s by apply/Z.ltb_lt.
    destruct (Sumbool.sumbool_of_bool (s <=? n - s)) as [Hup|Hup].
    + have Hup' : s <= n - s by apply/Z.leb_le.
      rewrite /fdiv_non_zero.
      case: (Z.leb_spec ((b + (t - 1) * s) / n) 0) => HJ.
      * exact: walk_up_nowrap.
      * apply: walk_up => //.
        rewrite /mod_positive.
        have := Z.mod_pos_bound (- n) s Hs'. have := Z.mod_pos_bound (b - n) s Hs'.
        move=> ? ?. apply: IH => //; [rewrite /Zwf | |]; lia.
    + have Hdown : n - s < s by move/Z.leb_gt: Hup.
      rewrite /mod_positive /fdiv_non_zero.
      case: (Z.leb_spec (t * (n - s)) b) => Htd.
      * exact: walk_down_nowrap.
      * apply: walk_down => //.
        have := Z.mod_pos_bound n (n - s) ltac:(lia).
        have := Z.mod_pos_bound b (n - s) ltac:(lia).
        have : 0 <= (t * (n - s) - 1 - b) / n by apply: Z.div_pos; lia.
        move=> ? ? ?. apply: IH; [rewrite /Zwf | | | |]; lia.
  - have -> : s = 0 by move/Z.ltb_ge: Hs; lia.
    split.
    + move=> k Hk. rewrite /walk_val Z.mul_0_r Z.add_0_r Z.mod_small; lia.
    + exists 0. split; first lia. by rewrite /walk_val Z.mul_0_r Z.add_0_r Z.mod_small.
Qed.

Lemma mod_walk_minP (t n s b : Z) (Hsn : s < n) :
  0 < n -> 0 <= s -> 0 <= b < n -> 1 <= t ->
  is_walk_min t n s b (mod_walk_min t n s b Hsn).
Proof. exact: mod_walk_min_accP. Qed.

Definition is_walk_max (t n s b v : Z) : Prop :=
  (forall k, 0 <= k < t -> walk_val n s b k <= v) /\
  (exists k, 0 <= k < t /\ walk_val n s b k = v).

#[local] Lemma walk_mirror (n s b k : Z) : 0 < n -> 0 <= s < n -> 0 <= b < n ->
  walk_val n (if 0 <? s then n - s else 0) (n - 1 - b) k = n - 1 - walk_val n s b k.
Proof.
  move=> Hn Hs Hb. rewrite /walk_val.
  have Hm := Z.mod_pos_bound (b + k * s) n Hn.
  have Hd := Z.div_mod (b + k * s) n ltac:(lia).
  case: (Z.ltb_spec 0 s) => Hs'.
  - rewrite (mod_eq_sub_mul _ _ (k - (b + k * s) / n)); nia.
  - have Hs0 : s = 0 by lia. subst s.
    rewrite (mod_eq_sub_mul _ _ (- ((b + k * 0) / n))); nia.
Qed.

Lemma mod_walk_maxP (t n s b : Z) (Hn : 0 < n) (Hsn : s < n) :
  0 <= s -> 0 <= b < n -> 1 <= t ->
  is_walk_max t n s b (mod_walk_max t n s b Hn Hsn).
Proof.
  move=> Hs Hb Ht. rewrite /mod_walk_max.
  have [Hlow [k [Hk Hkv]]] := mod_walk_minP t n _ (n - 1 - b) (mod_walk_mirror_lt n s Hn Hsn) Hn ltac:(case: (Z.ltb_spec 0 s); lia) ltac:(lia) Ht.
  split.
  - move=> k' Hk'. have := Hlow k' Hk'. rewrite walk_mirror //; lia.
  - exists k. split; first done. move: Hkv. rewrite walk_mirror //; lia.
Qed.

Definition below (h : WithTop.with_top Z) (x : Z) : Prop :=
  match h with WithTop.Top => True | WithTop.NotTop h => x <= h end.

(** The members [x0, x0 + m, ...] up to [h]; at [m = 0], [x0] alone. *)
Definition in_prog (x0 m : Z) (h : WithTop.with_top Z) (x : Z) : Prop :=
  x0 <= x /\ (m | x - x0) /\ below h x.

#[local] Lemma prog_walk (x0 m : Z) (h : WithTop.with_top Z) (N : Z) :
  0 < N -> 0 <= x0 -> 0 <= m -> below h x0 ->
  let t := prog_count x0 m h N in
  1 <= t /\
  (forall x, in_prog x0 m h x ->
     exists k, 0 <= k < t /\ x mod N = walk_val N (m mod N) (x0 mod N) k) /\
  (forall k, 0 <= k < t ->
     exists x, in_prog x0 m h x /\ x mod N = walk_val N (m mod N) (x0 mod N) k).
Proof.
  move=> HN Hx0 Hm Hh; cbv zeta.
  have HN0 : N <> 0 by lia.
  have Hval : forall j, (x0 + j * m) mod N = walk_val N (m mod N) (x0 mod N) j.
  { move=> j. rewrite /walk_val; symmetry. rewrite Zplus_mod_idemp_l -Zplus_mod_idemp_r
                      (Z.mul_mod_idemp_r _ _ _ HN0) Zplus_mod_idemp_r //. }
  have Hper : forall j, walk_val N (m mod N) (x0 mod N) j
                        = walk_val N (m mod N) (x0 mod N) (j mod N).
  { move=> j. rewrite -!Hval.
    rewrite {1}(Z.div_mod j N HN0).
    have -> : x0 + (N * (j / N) + j mod N) * m = x0 + j mod N * m + (j / N * m) * N by ring.
    by rewrite Z_mod_plus_full. }
  case: (Z.eq_dec m 0) => [Hm0 | Hmpos].
  - (* a single member *)
    subst m.
    have Ht1 : 1 <= prog_count x0 0 h N by rewrite /prog_count; case: h Hh => [|hz] /=; lia.
    split; first done. split.
    + move=> x [Hle [Hd _]]. apply Z.divide_0_l in Hd.
      exists 0. split; first lia. rewrite -Hval. congr Z.modulo. lia.
    + move=> k Hk. exists x0. split; first by split; [lia | split; [exists 0; lia | done]].
      rewrite -Hval. congr Z.modulo. lia.
  - have Hm' : 0 < m by lia.
    have Hmb : (0 <? m) = true by apply/Z.ltb_lt.
    case: h Hh => [|hz] Hh /=.
    + (* unbounded: a full period *)
      split; first lia. split.
      * move=> x [Hle [[j Hj] _]].
        exists (j mod N). split; first exact: Z.mod_pos_bound.
        rewrite -Hper -Hval. congr Z.modulo. lia.
      * move=> k Hk. exists (x0 + k * m). split; last exact: Hval.
        split; first nia. split; last done. by exists k; ring.
    + rewrite /prog_count.
      destruct (Sumbool.sumbool_of_bool (0 <? m)) as [Hmb'|Hmb']; last by rewrite Hmb in Hmb'.
      rewrite /fdiv_non_zero.
      have Hh' : x0 <= hz := Hh.
      have Hq := Z.div_mod (hz - x0) m ltac:(lia).
      have Hr := Z.mod_pos_bound (hz - x0) m Hm'.
      have Hq0 : 0 <= (hz - x0) / m by apply: Z.div_pos; lia.
      split; first lia. split.
      * move=> x [Hle [[j Hj] Hxh]].
        have Hxh' : x <= hz := Hxh.
        exists j. split; last by rewrite -Hval; congr Z.modulo; lia.
        split; first nia.
        have : j <= (hz - x0) / m by apply: Z.div_le_lower_bound; nia.
        lia.
      * move=> k Hk. exists (x0 + k * m). split; last exact: Hval.
        split; first nia. split; first by exists k; ring.
        rewrite /below. nia.
Qed.

Lemma prog_rem_hull (x0 m : Z) (h : WithTop.with_top Z) (N : Z) (HN : 0 < N) :
  0 <= x0 -> 0 <= m -> below h x0 ->
  let t := prog_count x0 m h N in
  let s := mod_positive m N HN in
  let b := mod_positive x0 N HN in
  let lo := mod_walk_min t N s b (mod_positive_lt m N HN) in
  let hi := mod_walk_max t N s b HN (mod_positive_lt m N HN) in
  (forall x, in_prog x0 m h x -> lo <= x mod N <= hi) /\
  (exists x, in_prog x0 m h x /\ x mod N = lo) /\
  (exists x, in_prog x0 m h x /\ x mod N = hi).
Proof.
  move=> Hx0 Hm Hh t s b lo hi.
  have [Ht [Hin Hout]] := prog_walk x0 m h N HN Hx0 Hm Hh.
  have Hs : 0 <= s by have := Z.mod_pos_bound m N HN; rewrite /s /mod_positive; lia.
  have Hb : 0 <= b < N by have := Z.mod_pos_bound x0 N HN; rewrite /b /mod_positive; lia.
  have [Hlo [klo [Hklo Hvlo]]] := mod_walk_minP t N s b (mod_positive_lt m N HN) HN Hs Hb Ht.
  have [Hhi [khi [Hkhi Hvhi]]] := mod_walk_maxP t N s b HN (mod_positive_lt m N HN) Hs Hb Ht.
  rewrite -/lo in Hlo Hvlo. rewrite -/hi in Hhi Hvhi.
  split; last split.
  - move=> x Hx. have [k [Hk ->]] := Hin x Hx.
    split; [exact: Hlo | exact: Hhi].
  - have [x [Hx Hxv]] := Hout klo Hklo. exists x. split; first done. by rewrite Hxv.
  - have [x [Hx Hxv]] := Hout khi Hkhi. exists x. split; first done. by rewrite Hxv.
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

#[local] Lemma below_opp (l : WithTop.with_top Z) (x : Z) :
  below (ZIntervalOps.bound_opp l) x <-> above l (- x).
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

#[local] Lemma prog_start_pos (r m : Z) : 0 < m -> prog_start r m = r mod m.
Proof.
  move=> Hm. rewrite /prog_start.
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
  IsAlpha (A:=itv) (hull_nonneg l m2 h2 (Z.abs n) HN)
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
  rewrite /hull_nonneg. apply: is_alpha_itv_attained.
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
  IsAlpha (A:=itv) (hull_nonpos (- h) m2 l2 (Z.abs n) HN)
    (rem_set ((l2, WithTop.NotTop h), exist _ (r2, m2) Hm) n).
Proof.
  move=> Hmr Hh.
  have [_ [Hhm [[z [Hzl Hzh]] _]]] := reduced_facts _ _ _ _ _ Hmr.
  have [k0 Hk0] := Hhm h eq_refl.
  have Hm0 : 0 <= m2 by cbn [snd] in Hm.
  have Hmem : forall c, c ∈ γ[rawzic] ((l2, WithTop.NotTop h), exist _ (r2, m2) Hm)
                        <-> in_prog (- h) m2 (ZIntervalOps.bound_opp l2) (- c).
  { move=> c. rewrite rawzic_memE /in_prog below_opp Z.opp_involutive /below. split.
    - move=> [Hcl [Hc [k Hk]]]. split; first lia. split; last done. exists (k0 - k). lia.
    - move=> [Hc [[k Hk] Hcl]]. split; first done. split; first lia. exists (k0 - k). lia. }
  have Hhl : below (ZIntervalOps.bound_opp l2) (- h).
  { rewrite below_opp Z.opp_involutive. move: Hzl Hzh. clear. rewrite /below.
    case: l2 => [|l] //=. lia. }
  have [Hb [[xlo [Hxlo Hvlo]] [xhi [Hxhi Hvhi]]]] :=
    prog_rem_hull (- h) m2 (ZIntervalOps.bound_opp l2) (Z.abs n) HN ltac:(lia) Hm0 Hhl.
  have Hrem : forall x, in_prog (- h) m2 (ZIntervalOps.bound_opp l2) x ->
              Z.rem (- x) n = - (x mod Z.abs n).
  { move=> x [Hx _]. rewrite (Z_rem_nonpos_mod (- x) n Hn ltac:(lia)) Z.opp_involutive //. }
  rewrite /hull_nonpos. apply: is_alpha_itv_attained.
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
  IsAlpha (A:=itv) (hull_mixed r2 m2 l2 h2 (Z.abs n) HN)
    (rem_set ((l2, h2), exist _ (r2, m2) Hm) n).
Proof.
  move=> Hmr Hl2 Hh2.
  have [Hlm [Hhm [_ Hsing]]] := reduced_facts _ _ _ _ _ Hmr.
  have Hm0 : 0 <= m2 by cbn [snd] in Hm.
  have Hmp : 0 < m2.
  { case: (Z.eq_dec m2 0) => E; last lia.
    have [r [El Eh]] := Hsing E. rewrite El in Hl2. rewrite Eh in Hh2.
    move: Hl2 Hh2 => /= ? ?. lia. }
  rewrite /hull_mixed !prog_start_pos //.
  (* the non-negative half *)
  have Hpos : forall c, (c ∈ γ[rawzic] ((l2, h2), exist _ (r2, m2) Hm) /\ 0 <= c)
                        <-> in_prog (r2 mod m2) m2 h2 c.
  { move=> c. rewrite -(nonneg_members_prog l2 h2 r2 m2 c Hmp Hl2) rawzic_memE. tauto. }
  (* the non-positive half, mirrored *)
  have Hneg : forall c, (c ∈ γ[rawzic] ((l2, h2), exist _ (r2, m2) Hm) /\ c <= 0)
                        <-> in_prog ((- r2) mod m2) m2 (ZIntervalOps.bound_opp l2) (- c).
  { have Hh2' : above (ZIntervalOps.bound_opp h2) (-1)
      by move: Hh2; clear; case: h2 => [|h] /=; lia.
    move=> c.
    rewrite -(nonneg_members_prog (ZIntervalOps.bound_opp h2) (ZIntervalOps.bound_opp l2)
                (- r2) m2 (- c) Hmp Hh2')
            rawzic_memE below_opp Z.opp_involutive.
    clear Hlm Hhm Hmr Hsing Hpos Hl2 Hh2 Hh2'. rewrite /above /below.
    have -> : (m2 | - c - - r2) <-> (m2 | c - r2)
      by split=> -[k Hk]; exists (- k); lia.
    case: l2 h2 => [|l] [|h] /=; intuition lia. }
  have Hxs : below h2 (r2 mod m2) by apply: below_start.
  have Hys : below (ZIntervalOps.bound_opp l2) ((- r2) mod m2).
  { apply: below_start => //.
    - rewrite below_opp. move: Hl2. clear. case: l2 => [|l] /=; lia.
    - move=> h E. move: E Hlm. clear. case: l2 => [|l] //= [<-] Hlm.
      have [k Hk] := Hlm l eq_refl. exists (- k). lia. }
  have Hx0 : 0 <= r2 mod m2 by have := Z.mod_pos_bound r2 m2 Hmp; lia.
  have Hy0 : 0 <= (- r2) mod m2 by have := Z.mod_pos_bound (- r2) m2 Hmp; lia.
  have [Hbp [_ [xp [Hxp Hvp]]]] := prog_rem_hull _ m2 h2 (Z.abs n) HN Hx0 Hm0 Hxs.
  have [Hbn [_ [xn [Hxn Hvn]]]] :=
    prog_rem_hull _ m2 (ZIntervalOps.bound_opp l2) (Z.abs n) HN Hy0 Hm0 Hys.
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
  IsAlpha (A:=itv) (hull a2 (Z.abs n) HN) (rem_set a2 n).
Proof.
  case: a2 => [[l2 h2] [[r2 m2] Hm]] Hmr. rewrite /hull /=.
  have Hbelow : above l2 (-1) ->
    IsAlpha (A:=itv) (hull_below r2 m2 l2 h2 (Z.abs n) HN)
      (rem_set ((l2, h2), exist _ (r2, m2) Hm) n).
  { move=> Hl. rewrite /hull_below.
    case: h2 Hmr => [|h] Hmr; first exact: rem_hull_mixed_alpha.
    case: (Z.leb_spec h 0) => Hh; first exact: rem_hull_nonpos_alpha.
    apply: rem_hull_mixed_alpha => //=. lia. }
  case: l2 Hmr Hbelow => [|l] Hmr Hbelow; first exact: Hbelow.
  case: (Z.leb_spec 0 l) => Hl; first exact: rem_hull_nonneg_alpha.
  apply: Hbelow => /=. lia.
Qed.
