(** * BitopBoxTheory.v - a digitwise operation on interval x congruence
    pieces whose valuations differ, as [raw] on boxes.

    [zic_cut_cell_is_alpha]: the best interval of the operation on two pieces
    relaxed to their known low bits, for any bounds.

    Cut at [K], the larger valuation. A piece is then a union of at most three
    boxes [{2^K·h + l | h ∈ H, l ∈ L}], [H] and [L] independent intervals
    ([zic_cut_gamma]). On a box the operation acts on the halves apart
    ([bitop_box_split], [collecting_box]). Neither half has differing
    valuations: the high halves carry no congruence, and the low half of the
    side with [K] known bits is a singleton. So [raw] is best on each half
    ([raw_best_unneeded]). [h, l ↦ 2^K·h + l] is monotone and
    order-reflecting, so a pair of boxes recombines bound by bound
    ([box_is_alpha]), and the pairs are joined ([is_alpha_fold_join]).

    The relaxation forgets the odd factor of the modulus: it is exact on
    power-of-two moduli, and sound otherwise. *)

From Stdlib Require Import ZArith Lia Bool List.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice AbstractionCombination BoundAbstraction
  Primitives ZTheory
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.BitAutomatonTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps
  Transfer_function.ZIntervalCongruence.BitopDpOps.
Import ListNotations.

Open Scope Z_scope.

(** * What [raw] owes. *)

(** The fragment: a modulus [0] or a power of two. *)
Definition pow2_fragment (c : zcongruence) : Prop :=
  let (_, m) := proj1_sig c in m = 0 \/ exists n : nat, m = pow2_nat n.

(** [raw]'s interval is best on reduced finite operands of the fragment
    whose valuations agree: [raw_itv_best_unneeded] for [lor_raw] and
    [lxor_raw], [land_raw_itv_best_unneeded] for [land_raw]. *)
Definition raw_best_unneeded (opZ : Z -> Z -> Z)
    (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t) : Prop :=
  forall (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1),
  l2 <= h2 -> (m2 | l2 - r2) -> (m2 | h2 - r2) ->
  l1 <= h1 -> (m1 | l1 - r1) -> (m1 | h1 - r1) ->
  pow2_fragment (mk_cong r2 m2 Hm2) -> pow2_fragment (mk_cong r1 m1 Hm1) ->
  zic_dp_valuations_differ (mk_cong r2 m2 Hm2) (mk_cong r1 m1 Hm1) = false ->
  BestAbstraction (A:=itv)
    (fst (raw ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2)
              ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1)))
    (collecting_binary_forward opZ
       (γ[rawzic] ((WithTop.NotTop l2, WithTop.NotTop h2), mk_cong r2 m2 Hm2))
       (γ[rawzic] ((WithTop.NotTop l1, WithTop.NotTop h1), mk_cong r1 m1 Hm1))).

(** * The split at bit [K]. *)

Lemma pow2_split_bits (K : nat) (h l n : Z) :
  0 <= l < pow2_nat K -> 0 <= n ->
  Z.testbit (pow2_nat K * h + l) n
  = if n <? Z.of_nat K then Z.testbit l n else Z.testbit h (n - Z.of_nat K).
Proof.
  move=> Hl Hn. have Hp := pow2_nat_pos K.
  have Ediv : (pow2_nat K * h + l) / pow2_nat K = h.
  { rewrite Z.mul_comm Z.div_add_l; first lia. rewrite Z.div_small; lia. }
  have Emod : (pow2_nat K * h + l) mod pow2_nat K = l.
  { rewrite Z.mul_comm Z.add_comm Z.mod_add; first lia. exact: Z.mod_small. }
  case: Z.ltb_spec => Hnk.
  - have := Z.mod_pow2_bits_low (pow2_nat K * h + l) (Z.of_nat K) n Hnk.
    rewrite -/(pow2_nat K) Emod => ->. reflexivity.
  - have := Z.div_pow2_bits (pow2_nat K * h + l) (Z.of_nat K) (n - Z.of_nat K)
              (Nat2Z.is_nonneg K) ltac:(lia).
    rewrite -/(pow2_nat K) Ediv Z.sub_add => ->. reflexivity.
Qed.

(** [op false false = false] keeps the low half below [2^K]. *)
Lemma bitop_low_range (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (K : nat) (a b : Z) :
  bitop_agree opZ op -> op false false = false ->
  0 <= a < pow2_nat K -> 0 <= b < pow2_nat K -> 0 <= opZ a b < pow2_nat K.
Proof.
  move=> Hag Hff Ha Hb.
  have Hhigh : forall x n, 0 <= x < pow2_nat K -> Z.of_nat K <= n -> Z.testbit x n = false.
  { move=> x n Hx Hn. rewrite -(Z.mod_small x (pow2_nat K)) // /pow2_nat.
    apply: Z.mod_pow2_bits_high. lia. }
  have E : opZ a b = opZ a b mod pow2_nat K.
  { apply: Z.bits_inj' => n Hn. rewrite /pow2_nat.
    case: (Z.lt_ge_cases n (Z.of_nat K)) => Hnk.
    - by rewrite Z.mod_pow2_bits_low.
    - rewrite Z.mod_pow2_bits_high; first lia.
      by rewrite Hag (Hhigh a n Ha Hnk) (Hhigh b n Hb Hnk). }
  rewrite E. apply: Z.mod_pos_bound. exact: pow2_nat_pos.
Qed.

Lemma bitop_box_split (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (K : nat)
  (h2 l2 h1 l1 : Z) :
  bitop_agree opZ op -> op false false = false ->
  0 <= l2 < pow2_nat K -> 0 <= l1 < pow2_nat K ->
  opZ (pow2_nat K * h2 + l2) (pow2_nat K * h1 + l1)
  = pow2_nat K * opZ h2 h1 + opZ l2 l1.
Proof.
  move=> Hag Hff H2 H1.
  have Hr := bitop_low_range opZ op K l2 l1 Hag Hff H2 H1.
  apply: Z.bits_inj' => n Hn.
  rewrite Hag (pow2_split_bits K h2 l2 n H2 Hn) (pow2_split_bits K h1 l1 n H1 Hn)
          (pow2_split_bits K _ _ n Hr Hn).
  case: (n <? Z.of_nat K); by rewrite Hag.
Qed.

(** * Boxes. *)

Definition box_set (K : nat) (SH SL : ℘ Z) : ℘ Z :=
  collecting_binary_forward (fun h l => pow2_nat K * h + l) SH SL.

Lemma collecting_box (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (K : nat)
  (H2 L2 H1 L1 : ℘ Z) :
  bitop_agree opZ op -> op false false = false ->
  (forall l, l ∈ L2 -> 0 <= l < pow2_nat K) ->
  (forall l, l ∈ L1 -> 0 <= l < pow2_nat K) ->
  collecting_binary_forward opZ (box_set K H2 L2) (box_set K H1 L1)
  ⊆⊇ box_set K (collecting_binary_forward opZ H2 H1)
               (collecting_binary_forward opZ L2 L1).
Proof.
  move=> Hag Hff HL2 HL1. apply/propset_equiv_iff => z. rewrite /box_set. unfold_set.
  split.
  - move=> [x2 [x1 [[h2 [l2 [Hh2 [Hl2 E2]]]] [[h1 [l1 [Hh1 [Hl1 E1]]]] Ez]]]].
    exists (opZ h2 h1), (opZ l2 l1).
    split; first by exists h2, h1.
    split; first by exists l2, l1.
    rewrite -Ez -E2 -E1. symmetry.
    exact: (bitop_box_split opZ op K h2 l2 h1 l1 Hag Hff (HL2 _ Hl2) (HL1 _ Hl1)).
  - move=> [y [w [[h2 [h1 [Hh2 [Hh1 Ey]]]] [[l2 [l1 [Hl2 [Hl1 Ew]]]] Ez]]]].
    exists (pow2_nat K * h2 + l2), (pow2_nat K * h1 + l1).
    split; first by exists h2, l2.
    split; first by exists h1, l1.
    rewrite -Ez -Ey -Ew.
    exact: (bitop_box_split opZ op K h2 l2 h1 l1 Hag Hff (HL2 _ Hl2) (HL1 _ Hl1)).
Qed.

(** The halves recombine bound by bound: [2^K·h + l] is the generic
    [interval_lift2] case, monotone, order-reflecting and unbounded in each
    argument. No range condition on [l]: the extremes of an independent sum
    are the sums of the extremes. *)
Lemma box_is_alpha (K : nat) (ih il : interval) (SH SL : ℘ Z) :
  (exists c, c ∈ SH) -> (exists c, c ∈ SL) ->
  IsAlpha (A:=itv) ih SH -> IsAlpha (A:=itv) il SL ->
  IsAlpha (A:=itv)
    (WithTop.lift2 (fun h l => pow2_nat K * h + l) (fst ih) (fst il),
     WithTop.lift2 (fun h l => pow2_nat K * h + l) (snd ih) (snd il))
    (box_set K SH SL).
Proof.
  move=> Hex2 Hex1 Ha2 Ha1. have Hp := pow2_nat_pos K.
  set p := pow2_nat K in Hp *.
  apply: (Z_interval_lift2_alpha_complete (fun h l => p * h + l)) => //.
  - move=> a a' b b' Ha Hb. have := Z.mul_le_mono_nonneg_l a a' p ltac:(lia) Ha. lia.
  - move=> a a' b Hle. apply: (proj2 (Z.mul_le_mono_pos_l a a' p Hp)). lia.
  - move=> a b b' Hle. lia.
  - move=> b z. exists (Z.min 0 (z - b)).
    have := Z.mul_le_mono_nonpos_r 1 p (Z.min 0 (z - b)) ltac:(lia) ltac:(lia). lia.
  - move=> a z. exists (z - p * a). lia.
  - move=> b z. exists (Z.max 0 (z - b)).
    have := Z.mul_le_mono_nonneg_r 1 p (Z.max 0 (z - b)) ltac:(lia) ltac:(lia). lia.
  - move=> a z. exists (z - p * a). lia.
Qed.

(** The extracted grid is the generic fold over the product list. *)
#[local] Definition join_all (xs : list interval) : option interval :=
  match xs with nil => None | x :: xs' => Some (fold_join (⊔[itv]) x xs') end.

#[local] Lemma join_all_cons (x : interval) (xs : list interval) :
  join_all (x :: xs) = Some (zic_join_opt x (join_all xs)).
Proof. by case: xs. Qed.

#[local] Lemma zic_box_row_E raw K b2 bs1 (xs : list interval) :
  zic_box_row raw K b2 bs1 (join_all xs)
  = join_all (map (zic_box_pair raw K b2) bs1 ++ xs).
Proof.
  elim: bs1 => [|b1 bs1 IH] //. cbn [zic_box_row map app].
  by rewrite IH join_all_cons.
Qed.

Lemma zic_box_grid_E raw K bs2 bs1 :
  zic_box_grid raw K bs2 bs1
  = join_all (map (fun b => zic_box_pair raw K (fst b) (snd b)) (list_prod bs2 bs1)).
Proof.
  elim: bs2 => [|b2 bs2 IH] //. cbn [zic_box_grid list_prod].
  by rewrite IH zic_box_row_E map_app map_map.
Qed.

(** * A pair of boxes, and a cell. *)

Definition box_gamma (K : nat) (b : zic_box) : ℘ Z :=
  box_set K (γ[itv] (fst b)) (γ[rawzic] (snd b)).

(** What [raw] needs of a box: both halves inhabited and reduced, the low
    one on the fragment and below [2^K]. *)
Definition box_ok (K : nat) (b : zic_box) : Prop :=
  exists hlo hhi llo lhi r m (Hm : 0 <= m),
    b = ((WithTop.NotTop hlo, WithTop.NotTop hhi),
         ((WithTop.NotTop llo, WithTop.NotTop lhi), mk_cong r m Hm))
    /\ hlo <= hhi /\ llo <= lhi /\ (m | llo - r) /\ (m | lhi - r)
    /\ 0 <= llo /\ lhi < pow2_nat K /\ pow2_fragment (mk_cong r m Hm).

#[local] Lemma itv_finE (a b z : Z) :
  z ∈ γ[itv] (WithTop.NotTop a, WithTop.NotTop b) <-> a <= z <= b.
Proof.
  split.
  - move=> Hz. split; [exact: gamma_itv_low Hz | exact: gamma_itv_high Hz].
  - move=> Hz. by split; unfold_set; simpl; lia.
Qed.

#[local] Lemma top_cong_gamma (i : interval) :
  γ[rawzic] (i, top_cong) ⊆⊇ γ[itv] i.
Proof.
  apply/propset_equiv_iff => z. rewrite rawzic_gammaE. cbn [fst snd].
  split; first by case.
  move=> Hz. split=> //. apply/cong_gammaE. exact: Z.divide_1_l.
Qed.

Lemma zic_box_pair_is_alpha
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (K : nat) (b2 b1 : zic_box) :
  bitop_agree opZ op -> op false false = false -> raw_best_unneeded opZ raw ->
  box_ok K b2 -> box_ok K b1 ->
  zic_dp_valuations_differ (snd (snd b2)) (snd (snd b1)) = false ->
  IsAlpha (A:=itv) (zic_box_pair raw K b2 b1)
    (collecting_binary_forward opZ (box_gamma K b2) (box_gamma K b1)).
Proof.
  move=> Hag Hff Hun
    [hlo2 [hhi2 [llo2 [lhi2 [r2 [m2 [Hm2 [-> [Hh2 [Hl2 [D2l [D2h [L20 [L2K F2]]]]]]]]]]]]]]
    [hlo1 [hhi1 [llo1 [lhi1 [r1 [m1 [Hm1 [-> [Hh1 [Hl1 [D1l [D1h [L10 [L1K F1]]]]]]]]]]]]]] Hv.
  rewrite /box_gamma. cbn [fst snd] in Hv |- *.
  have HL : forall l lo hi r m (Hm : 0 <= m), 0 <= lo -> hi < pow2_nat K ->
      l ∈ γ[rawzic] ((WithTop.NotTop lo, WithTop.NotTop hi), mk_cong r m Hm) ->
      0 <= l < pow2_nat K
    by move=> l lo hi r m Hm H0 HK /rawzic_gamma_finE [Hb _]; lia.
  have Hbox := collecting_box opZ op K
                 (γ[itv] (WithTop.NotTop hlo2, WithTop.NotTop hhi2))
                 (γ[rawzic] ((WithTop.NotTop llo2, WithTop.NotTop lhi2), mk_cong r2 m2 Hm2))
                 (γ[itv] (WithTop.NotTop hlo1, WithTop.NotTop hhi1))
                 (γ[rawzic] ((WithTop.NotTop llo1, WithTop.NotTop lhi1), mk_cong r1 m1 Hm1))
                 Hag Hff (fun l => HL l _ _ _ _ Hm2 L20 L2K) (fun l => HL l _ _ _ _ Hm1 L10 L1K).
  symmetry in Hbox.
  apply: (is_alpha_set_equiv _ _ _ Hbox).
  have Htop : pow2_fragment top_cong by right; exists 0%nat.
  apply: box_is_alpha.
  - exists (opZ hlo2 hlo1), hlo2, hlo1.
    split; first by apply/itv_finE; lia.
    split; first by apply/itv_finE; lia.
    reflexivity.
  - exists (opZ llo2 llo1), llo2, llo1.
    split; first by apply/rawzic_gamma_finE; split; [lia | exact: D2l].
    split; first by apply/rawzic_gamma_finE; split; [lia | exact: D1l].
    reflexivity.
  - apply/is_alpha_iff_best_abstraction.
    apply: (best_abstraction_equiv _ _ _
              (Hun hlo2 hhi2 0 1 Z.le_0_1 hlo1 hhi1 0 1 Z.le_0_1 Hh2
                   (Z.divide_1_l _) (Z.divide_1_l _) Hh1
                   (Z.divide_1_l _) (Z.divide_1_l _) Htop Htop eq_refl)).
    exact: (collecting_binary_forward_proper opZ _ _ (top_cong_gamma _) _ _ (top_cong_gamma _)).
  - apply/is_alpha_iff_best_abstraction.
    exact: (Hun llo2 lhi2 r2 m2 Hm2 llo1 lhi1 r1 m1 Hm1 Hl2 D2l D2h Hl1 D1l D1h F2 F1 Hv).
Qed.

Lemma zic_box_cell_is_alpha
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (K : nat) (bs2 bs1 : list zic_box) :
  bitop_agree opZ op -> op false false = false -> raw_best_unneeded opZ raw ->
  bs2 <> [] -> bs1 <> [] ->
  (forall b, In b bs2 -> box_ok K b) -> (forall b, In b bs1 -> box_ok K b) ->
  (forall b2 b1, In b2 bs2 -> In b1 bs1 ->
     zic_dp_valuations_differ (snd (snd b2)) (snd (snd b1)) = false) ->
  IsAlpha (A:=itv) (zic_box_cell raw K bs2 bs1)
    (collecting_binary_forward opZ (list_union bs2 (box_gamma K))
                                   (list_union bs1 (box_gamma K))).
Proof.
  move=> Hag Hff Hun Hn2 Hn1 Hok2 Hok1 Hv.
  apply: (is_alpha_set_equiv _ _ _ (symmetry (collecting_binary_forward_list_union opZ _ _ _ _))).
  rewrite /zic_box_cell zic_box_grid_E.
  have Hin : forall u, In u (list_prod bs2 bs1) ->
      IsAlpha (A:=itv) (zic_box_pair raw K (fst u) (snd u))
        (collecting_binary_forward opZ (box_gamma K (fst u)) (box_gamma K (snd u))).
  { move=> [b2 b1] /in_prod_iff [H2 H1].
    exact: (zic_box_pair_is_alpha raw opZ op K b2 b1 Hag Hff Hun
              (Hok2 _ H2) (Hok1 _ H1) (Hv _ _ H2 H1)). }
  move: Hin. case E: (list_prod bs2 bs1) => [|u us] Hin.
  - exfalso. case: bs2 Hn2 E {Hok2 Hv} => [|b2 bs2] // _.
    case: bs1 Hn1 {Hok1} => [|b1 bs1] //.
  - have H := (is_alpha_fold_join itv
              (fun b => zic_box_pair raw K (fst b) (snd b))
              (fun u => collecting_binary_forward opZ (box_gamma K (fst u)) (box_gamma K (snd u)))
              u us Hin).
    exact: H.
Qed.

(** * A piece is a union of boxes. *)

(** A piece relaxed to its class's known low bits. *)
Definition zic_relaxed (v : nat) (p : Z * Z) : ℘ Z :=
  {[ z | fst p <= z <= snd p /\ (pow2_nat v | z - fst p) ]}.

Lemma zic_val_dvd (r m : Z) (Hm : 0 <= m) : (pow2_nat (zic_val (mk_cong r m Hm)) | m).
Proof.
  rewrite /zic_val. cbn [proj1_sig snd mk_cong].
  case: Sumbool.sumbool_of_bool => H.
  - move/Z.eqb_eq: H => ->. exact: Z.divide_0_r.
  - rewrite trailing_zeros_nonzero_E. apply: low_mask_divides_nonzero. exact/Z.eqb_neq.
Qed.

Lemma zic_val_zero (r : Z) (Hm : 0 <= 0) : zic_val (mk_cong r 0 Hm) = 0%nat.
Proof. by rewrite /zic_val; case: Sumbool.sumbool_of_bool. Qed.

#[local] Lemma land_ones_nat (x : Z) (k : nat) : Z.land x (ones_nat k) = x mod pow2_nat k.
Proof. rewrite ones_nat_ones Z.land_ones; first lia. reflexivity. Qed.

(** Coordinates at bit [K] are unique, and ordered lexicographically. *)
#[local] Lemma coords_unique (P h l : Z) : 0 <= l < P ->
  (P * h + l) / P = h /\ (P * h + l) mod P = l.
Proof.
  move=> Hl. split.
  - rewrite Z.mul_comm Z.div_add_l; first lia. rewrite Z.div_small; lia.
  - rewrite Z.mul_comm Z.add_comm Z.mod_add; first lia. exact: Z.mod_small.
Qed.

#[local] Lemma coords_lex (P h l h' l' : Z) : 0 <= l < P -> 0 <= l' < P ->
  P * h + l <= P * h' + l' <-> h < h' \/ (h = h' /\ l <= l').
Proof.
  move=> Hl Hl'. split.
  - move=> H. case: (Z.lt_trichotomy h h') => [Hlt | [Heq | Hgt]]; [by left | right; lia |].
    have := Z.mul_le_mono_nonneg_l (h' + 1) h P ltac:(lia) ltac:(lia). lia.
  - case=> [Hlt | [-> Hle]]; last lia.
    have := Z.mul_le_mono_nonneg_l (h + 1) h' P ltac:(lia) ltac:(lia). lia.
Qed.

(** A low part on the class lies between its least and greatest members
    below [2^K]. *)
#[local] Lemma class_range (P q bot x : Z) : 0 < q -> (q | P) -> 0 <= bot < q ->
  0 <= x < P -> (q | x - bot) -> bot <= x <= bot + (P - q).
Proof.
  move=> Hq [s Hs] Hb Hx [t Ht].
  have Ht0 : 0 <= t.
  { case: (Z.le_gt_cases 0 t) => // Hneg.
    have := Z.mul_le_mono_nonneg_r t (-1) q ltac:(lia) ltac:(lia). lia. }
  have Hts : t <= s - 1.
  { case: (Z.le_gt_cases t (s - 1)) => // Hbig.
    have := Z.mul_le_mono_nonneg_r s t q ltac:(lia) ltac:(lia). lia. }
  have := Z.mul_le_mono_nonneg_r t (s - 1) q ltac:(lia) Hts. lia.
Qed.

#[local] Lemma box_memE (K : nat) (hlo hhi llo lhi r m : Z) (Hm : 0 <= m) (z : Z) :
  z ∈ box_gamma K ((WithTop.NotTop hlo, WithTop.NotTop hhi),
                   ((WithTop.NotTop llo, WithTop.NotTop lhi), mk_cong r m Hm))
  <-> exists h' l', hlo <= h' <= hhi /\ llo <= l' <= lhi /\ (m | l' - r)
                    /\ pow2_nat K * h' + l' = z.
Proof.
  rewrite /box_gamma /box_set /collecting_binary_forward. cbn [fst snd]. split.
  - move=> [h' [l' [/itv_finE Hh [/rawzic_gamma_finE [Hl Hd] E]]]].
    by exists h', l'.
  - move=> [h' [l' [Hh [Hl [Hd E]]]]]. exists h', l'.
    split; first exact/itv_finE.
    split; first by apply/rawzic_gamma_finE.
    exact: E.
Qed.

Lemma zic_cut_gamma (K : nat) (r m : Z) (Hm : 0 <= m) (l h : Z) :
  l <= h -> (m | l - r) -> (m | h - r) ->
  (zic_val (mk_cong r m Hm) <= K)%nat ->
  zic_relaxed (zic_val (mk_cong r m Hm)) (l, h)
    ⊆⊇ list_union (zic_cut K (mk_cong r m Hm) (l, h)) (box_gamma K)
  /\ (forall b, In b (zic_cut K (mk_cong r m Hm) (l, h)) -> box_ok K b)
  /\ zic_cut K (mk_cong r m Hm) (l, h) <> [].
Proof.
  move=> Hlh Hl Hh HvK.
  have Hq := zic_val_dvd r m Hm.
  rewrite /zic_cut. cbn [fst snd proj1_sig mk_cong].
  move: Hq HvK. set v := zic_val (mk_cong r m Hm) => Hq HvK.
  have HqP : (pow2_nat v | pow2_nat K) by apply/pow2_nat_dvd_iff_le.
  have HP := pow2_nat_pos K. have Hq0 := pow2_nat_pos v.
  have Hhl : (pow2_nat v | h - l).
  { apply: (Z.divide_trans _ m) => //.
    have -> : h - l = (h - r) - (l - r) by lia. exact: Z.divide_sub_r. }
  rewrite !shiftr_nat_div !land_ones_nat.
  move: HqP Hhl HP Hq0. set P := pow2_nat K. set q := pow2_nat v => HqP Hhl HP Hq0.
  have [El Rl] : l = P * (l / P) + l mod P /\ 0 <= l mod P < P
    by split; [(apply: Z.div_mod; lia) | (apply: Z.mod_pos_bound; lia)].
  have [Eh Rh] : h = P * (h / P) + h mod P /\ 0 <= h mod P < P
    by split; [(apply: Z.div_mod; lia) | (apply: Z.mod_pos_bound; lia)].
  have Hlhh : l / P <= h / P by exact: Z.div_le_mono.
  have Hdz : forall z, (q | z - l) <-> (q | z mod P - l mod P).
  { move=> z. have Ez : z = P * (z / P) + z mod P by apply: Z.div_mod; lia.
    have E : z - l = P * (z / P - l / P) + (z mod P - l mod P) by lia.
    have HqPx : (q | P * (z / P - l / P)) by apply: Z.divide_mul_l.
    rewrite E. split => H.
    - have -> : z mod P - l mod P = (P * (z / P - l / P) + (z mod P - l mod P))
                                    - P * (z / P - l / P) by lia.
      exact: Z.divide_sub_r.
    - exact: Z.divide_add_r. }
  case: ifP => Hs.
  - (* one box *)
    have Hll : h mod P = l mod P.
    { move/orP: Hs => [/Z.eqb_eq Hm0 | /Nat.leb_le HKv].
      - subst m. have [k1 Hk1] := Hl. have [k2 Hk2] := Hh.
        have -> : h = l by lia. reflexivity.
      - have Ev : v = K by lia.
        have HPd : (P | h - l) by rewrite /P -Ev.
        have [t Ht] := HPd. have -> : h = l + t * P by lia.
        rewrite Z_mod_plus_full. reflexivity. }
    split; [|split].
    + apply/propset_equiv_iff => z. rewrite /zic_relaxed /list_union. unfold_set.
      cbn [fst snd]. split.
      * move=> [Hz Hd].
        have Hzm : z mod P = l mod P.
        { move/orP: Hs => [/Z.eqb_eq Hm0 | /Nat.leb_le HKv].
          - subst m. have [k1 Hk1] := Hl. have [k2 Hk2] := Hh.
            have -> : z = l by lia. reflexivity.
          - have Ev : v = K by lia.
            have HPd : (P | z - l) by rewrite /P -Ev.
            have [t Ht] := HPd. have -> : z = l + t * P by lia.
            rewrite Z_mod_plus_full. reflexivity. }
        eexists. split; first by left.
        rewrite /ZCongruence.singleton. apply/box_memE.
        exists (z / P), (l mod P).
        split; first by split; apply: Z.div_le_mono; lia.
        split; first lia. split; first by rewrite Z.sub_diag; exact: Z.divide_0_r.
        rewrite -Hzm. have := Z.div_mod z P ltac:(lia). lia.
      * move=> [b [[<- | []] Hb]]. move: Hb.
        rewrite /ZCongruence.singleton => /box_memE [h' [l' [Hh' [Hl' [_ <-]]]]].
        have El' : l' = l mod P by lia. subst l'.
        have Hlo := Z.mul_le_mono_nonneg_l (l / P) h' P ltac:(lia) ltac:(lia).
        have Hhi := Z.mul_le_mono_nonneg_l h' (h / P) P ltac:(lia) ltac:(lia).
        split; first lia.
        have -> : P * h' + l mod P - l = P * (h' - l / P) by lia.
        exact: Z.divide_mul_l.
    + move=> b [<- | []]. rewrite /ZCongruence.singleton.
      exists (l / P), (h / P), (l mod P), (l mod P), (l mod P), 0, (Z.le_refl 0).
      split; first reflexivity.
      split; first exact: Hlhh. split; first lia.
      split; first by rewrite Z.sub_diag; exact: Z.divide_0_r.
      split; first by rewrite Z.sub_diag; exact: Z.divide_0_r.
      split; first lia. split; first lia. by left.
    + by [].
  - (* the cut: fewer than [K] known bits *)
    move/norP: (negbT Hs) => [/negbTE/Z.eqb_neq Hm0 /negbTE/Nat.leb_nle HKv].
    clear Hs.
    set bot := l mod q.
    have Rb : 0 <= bot < q by apply: Z.mod_pos_bound; lia.
    have Dll : (q | l mod P - bot).
    { have Eb : l = q * (l / q) + bot by apply: Z.div_mod; lia.
      have -> : l mod P - bot = q * (l / q) - P * (l / P) by lia.
      apply: Z.divide_sub_r; [exact: Z.divide_factor_l | exact: Z.divide_mul_l]. }
    have Dhl : (q | h mod P - bot).
    { have -> : h mod P - bot = (h - l) - P * (h / P - l / P) + (l mod P - bot) by lia.
      apply: Z.divide_add_r; last exact: Dll.
      apply: Z.divide_sub_r; [exact: Hhl | exact: Z.divide_mul_l]. }
    have Hrange := class_range P q bot.
    have Dcl : forall x, (q | x - bot) <-> (q | x - l mod P).
    { move=> x. have -> : x - l mod P = (x - bot) - (l mod P - bot) by lia.
      split => H; first exact: Z.divide_sub_r.
      have -> : x - bot = (x - bot - (l mod P - bot)) + (l mod P - bot) by lia.
      exact: Z.divide_add_r. }
    (* the boxes' sets, in coordinates *)
    have Hin_box : forall z, z ∈ zic_relaxed v (l, h) <->
        exists h' l', l / P <= h' <= h / P /\ 0 <= l' < P /\ (q | l' - bot)
          /\ (l / P < h' \/ (l / P = h' /\ l mod P <= l'))
          /\ (h' < h / P \/ (h' = h / P /\ l' <= h mod P))
          /\ P * h' + l' = z.
    { move=> z. rewrite /zic_relaxed. unfold_set. cbn [fst snd]. split.
      - move=> [[Hzl Hzh] Hd].
        have [Ez Rz] : z = P * (z / P) + z mod P /\ 0 <= z mod P < P
          by split; [(apply: Z.div_mod; lia) | (apply: Z.mod_pos_bound; lia)].
        exists (z / P), (z mod P).
        split; first by split; apply: Z.div_le_mono; lia.
        split; first exact: Rz.
        split; first by apply/Dcl; apply/Hdz.
        split; first by apply: (proj1 (coords_lex P _ _ _ _ Rl Rz)); lia.
        split; first by apply: (proj1 (coords_lex P _ _ _ _ Rz Rh)); lia.
        lia.
      - move=> [h' [l' [_ [Rl' [Hd [Hlo [Hhi <-]]]]]]].
        split; first split.
        + rewrite {1}El. exact: (proj2 (coords_lex P _ _ _ _ Rl Rl') Hlo).
        + rewrite [X in _ <= X]Eh. exact: (proj2 (coords_lex P _ _ _ _ Rl' Rh) Hhi).
        + have [_ Em] := coords_unique P h' l' Rl'.
          apply/Hdz. rewrite Em. exact/Dcl. }
    case: (Z.eqb_spec (l / P) (h / P)) => Ehh.
    + split; [|split]; last by [].
      * apply/propset_equiv_iff => z. rewrite Hin_box /list_union. unfold_set. split.
        -- move=> [h' [l' [Hh' [Rl' [Hd [Hlo [Hhi Ez]]]]]]].
           eexists. split; first by left.
           apply/box_memE. exists h', l'. split; first lia. split; last by split.
           lia.
        -- move=> [b [[<- | []] /box_memE [h' [l' [Hh' [Hl' [Hd Ez]]]]]]].
           exists h', l'. split; first lia. split; first lia.
           split; first exact: Hd. split; first lia. split; first lia. exact: Ez.
      * move=> b [<- | []].
        eexists _, _, _, _, _, _, _. split; first reflexivity.
        split; first lia.
        split; first by have := proj1 (coords_lex P _ _ _ _ Rl Rh); lia.
        split; first exact: Dll. split; first exact: Dhl.
        split; first lia. split; first lia. by right; exists v.
    + have Hlt : l / P < h / P by lia.
      have Rtop : bot + (P - q) < P by lia.
      have Dtop : (q | bot + (P - q) - bot).
      { have -> : bot + (P - q) - bot = P - q by lia.
        apply: Z.divide_sub_r => //. exact: Z.divide_refl. }
      have Bll := Hrange (l mod P) Hq0 HqP Rb Rl Dll.
      have Bhl := Hrange (h mod P) Hq0 HqP Rb Rh Dhl.
      have Hok : forall hlo hhi llo lhi, hlo <= hhi -> llo <= lhi ->
          (q | llo - bot) -> (q | lhi - bot) -> 0 <= llo -> lhi < P ->
          box_ok K ((WithTop.NotTop hlo, WithTop.NotTop hhi),
                    ((WithTop.NotTop llo, WithTop.NotTop lhi),
                     mk_cong bot q (pow2_nat_nonneg v))).
      { move=> hlo hhi llo lhi H1 H2 H3 H4 H5 H6.
        exists hlo, hhi, llo, lhi, bot, q, (pow2_nat_nonneg v).
        split; first reflexivity. do 6 (split; first done). by right; exists v. }
      split; [|split]; last by case: (_ <? _).
      * apply/propset_equiv_iff => z. rewrite Hin_box /list_union. unfold_set. split.
        -- move=> [h' [l' [Hh' [Rl' [Hd [Hlo [Hhi Ez]]]]]]].
           have Bl' := Hrange l' Hq0 HqP Rb Rl' Hd.
           case: (Z.eqb_spec h' (l / P)) => E1.
           { eexists. split; first by left.
             apply/box_memE. exists h', l'. split; first lia. split; last by split.
             lia. }
           case: (Z.eqb_spec h' (h / P)) => E2.
           { eexists. split; first by right; left.
             apply/box_memE. exists h', l'. split; first lia. split; last by split.
             lia. }
           have Hmid : (Z.succ (l / P) <? h / P) = true by apply/Z.ltb_lt; lia.
           eexists. split; first by right; right; rewrite Hmid; left.
           apply/box_memE. exists h', l'. split; first lia. split; last by split.
           lia.
        -- move=> [b [Hb Hz]]. move: Hb Hz => [<- | [<- | Hb]] Hz.
           ++ move: Hz => /box_memE [h' [l' [Hh' [Hl' [Hd Ez]]]]].
              exists h', l'. do 3 (split; first (try exact: Hd; lia)).
              split; first lia. split; first lia. exact: Ez.
           ++ move: Hz => /box_memE [h' [l' [Hh' [Hl' [Hd Ez]]]]].
              exists h', l'. do 3 (split; first (try exact: Hd; lia)).
              split; first lia. split; first lia. exact: Ez.
           ++ move: Hb. case: Z.ltb_spec => Hm'; last by [].
              move=> [Eb | []]. subst b.
              move: Hz => /box_memE [h' [l' [Hh' [Hl' [Hd Ez]]]]].
              exists h', l'. do 3 (split; first (try exact: Hd; lia)).
              split; first lia. split; first lia. exact: Ez.
      * have Dbot : (q | bot - bot) by rewrite Z.sub_diag; exact: Z.divide_0_r.
        move=> b [<- | [<- | Hb]].
        -- apply: Hok; [lia | lia | exact: Dll | exact: Dtop | lia | lia].
        -- apply: Hok; [lia | lia | exact: Dbot | exact: Dhl | lia | lia].
        -- move: Hb. case: Z.ltb_spec => Hm'; last by [].
           move=> [<- | []].
           apply: Hok; [lia | lia | exact: Dbot | exact: Dtop | lia | lia].
Qed.

(** A side with at least [K] known bits is one box with a singleton low part,
    so against it [raw] sees modulus [0] on the low halves. *)
Lemma zic_cut_single_low (K : nat) (r m : Z) (Hm : 0 <= m) (p : Z * Z) :
  (m = 0 \/ (K <= zic_val (mk_cong r m Hm))%nat) ->
  forall b, In b (zic_cut K (mk_cong r m Hm) p) -> snd (` (snd (snd b))) = 0.
Proof.
  move=> Hs b. rewrite /zic_cut. cbn [proj1_sig snd mk_cong].
  have -> : ((m =? 0) || (K <=? zic_val (mk_cong r m Hm))%nat) = true.
  { case: Hs => [Hm0 | /Nat.leb_le ->]; last by rewrite orbT.
    by rewrite (proj2 (Z.eqb_eq m 0) Hm0). }
  by move=> [<- | []].
Qed.

Lemma zic_dp_valuations_differ_zero (c2 c1 : zcongruence) :
  snd (` c2) = 0 \/ snd (` c1) = 0 -> zic_dp_valuations_differ c2 c1 = false.
Proof. rewrite /zic_dp_valuations_differ. by case=> ->; rewrite /= ?andbF. Qed.

(** The boxes are best for the two pieces relaxed to their known low bits,
    with [K] the larger count. *)
Theorem zic_cut_cell_is_alpha
  (raw : ZIntervalCongruence.t -> ZIntervalCongruence.t -> ZIntervalCongruence.t)
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (l2 h2 r2 m2 : Z) (Hm2 : 0 <= m2) (l1 h1 r1 m1 : Z) (Hm1 : 0 <= m1) :
  bitop_agree opZ op -> op false false = false -> raw_best_unneeded opZ raw ->
  l2 <= h2 -> (m2 | l2 - r2) -> (m2 | h2 - r2) ->
  l1 <= h1 -> (m1 | l1 - r1) -> (m1 | h1 - r1) ->
  let K := Nat.max (zic_val (mk_cong r2 m2 Hm2)) (zic_val (mk_cong r1 m1 Hm1)) in
  IsAlpha (A:=itv)
    (zic_box_cell raw K (zic_cut K (mk_cong r2 m2 Hm2) (l2, h2))
                        (zic_cut K (mk_cong r1 m1 Hm1) (l1, h1)))
    (collecting_binary_forward opZ
       (zic_relaxed (zic_val (mk_cong r2 m2 Hm2)) (l2, h2))
       (zic_relaxed (zic_val (mk_cong r1 m1 Hm1)) (l1, h1))).
Proof.
  move=> Hag Hff Hun Hlh2 Hl2 Hh2 Hlh1 Hl1 Hh1 K.
  have [E2 [Ok2 Ne2]] := zic_cut_gamma K r2 m2 Hm2 l2 h2 Hlh2 Hl2 Hh2 (Nat.le_max_l _ _).
  have [E1 [Ok1 Ne1]] := zic_cut_gamma K r1 m1 Hm1 l1 h1 Hlh1 Hl1 Hh1 (Nat.le_max_r _ _).
  apply: (is_alpha_set_equiv _ _ _
            (symmetry (collecting_binary_forward_proper opZ _ _ E2 _ _ E1))).
  apply: zic_box_cell_is_alpha => // b2 b1 H2 H1.
  apply: zic_dp_valuations_differ_zero.
  case: (Nat.le_ge_cases (zic_val (mk_cong r1 m1 Hm1)) (zic_val (mk_cong r2 m2 Hm2))) => Hv.
  - left. apply: (zic_cut_single_low K r2 m2 Hm2 (l2, h2)) => //.
    right. rewrite /K. lia.
  - right. apply: (zic_cut_single_low K r1 m1 Hm1 (l1, h1)) => //.
    right. rewrite /K. lia.
Qed.
