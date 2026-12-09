(* DivisorProgressionTheory.v - An arithmetic progression of divisors is short. *)

(** If every nonzero term of [l, l+s, …, l+(n-1)s] divides [M ≠ 0], then
    [n ≤ 4·numbits M + 1]: a run of divisors is logarithmic in [M], not
    linear, so a count of bits bounds a walk along it.

    The argument is the finite-difference proof of the lcm growth of a
    progression. With [P = x(x+s)⋯(x+ms)] and [W = m!·s^m], the [m]-th
    difference of [y ↦ M/y] at [x] is [W·M/P]; it is an integer when every
    term divides [M] ([prod_divides]), and positive, so [P ≤ W·|M|].
    When [x ≥ m·s] each factor [x+ks] is at least [2ks], so
    [x·2^m·W ≤ P] ([prod_lower]) and [2^m ≤ |M|]. *)

From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia.
Require Import Stdlib.ZArith.ZArith.
Open Scope Z_scope.

(** [x (x+s) ⋯ (x+ms)]. *)
#[local] Fixpoint prog_prod (x s : Z) (m : nat) : Z :=
  match m with
  | O => x
  | S m' => prog_prod x s m' * (x + Z.of_nat m * s)
  end.

(** [m! s^m]. *)
#[local] Fixpoint fact_pow (s : Z) (m : nat) : Z :=
  match m with
  | O => 1
  | S m' => fact_pow s m' * (Z.of_nat m * s)
  end.

#[local] Lemma prog_prod_shift (x s : Z) (m : nat) :
  prog_prod x s (S m) = x * prog_prod (x + s) s m.
Proof.
  elim: m => [|m IH]; first by cbn [prog_prod]; ring.
  cbn [prog_prod] in IH |- *. rewrite IH. rewrite !Nat2Z.inj_succ. ring.
Qed.

#[local] Lemma prod_divides (x s M : Z) (m : nat) :
  (forall k : nat, (k <= m)%nat -> (x + Z.of_nat k * s | M)) ->
  (prog_prod x s m | fact_pow s m * M).
Proof.
  elim: m x => [|m IH] x Hdiv.
  - cbn [prog_prod fact_pow]; rewrite Z.mul_1_l.
    by have := Hdiv O (le_n _); rewrite Z.mul_0_l Z.add_0_r.
  - have [a Ha] := IH x (fun k Hk => Hdiv k (le_S _ _ Hk)).
    have [b Hb] : (prog_prod (x + s) s m | fact_pow s m * M).
    { apply: IH => k Hk.
      have -> : x + s + Z.of_nat k * s = x + Z.of_nat (S k) * s by lia.
      apply: Hdiv; lia. }
    exists (a - b).
    have E1 : prog_prod x s (S m) = prog_prod x s m * (x + Z.of_nat (S m) * s) by [].
    have E2 := prog_prod_shift x s m.
    have -> : fact_pow s (S m) * M
              = fact_pow s m * M * (x + Z.of_nat (S m) * s) - fact_pow s m * M * x.
    { cbn [fact_pow]; ring. }
    rewrite Z.mul_sub_distr_r {1}Ha Hb {1}E1 E2. ring.
Qed.

#[local] Lemma fact_pow_pos (s : Z) (m : nat) : 0 < s -> 0 < fact_pow s m.
Proof. move=> Hs; elim: m => [|m IH]; cbn [fact_pow]; nia. Qed.

#[local] Lemma prod_lower (x s : Z) (m : nat) :
  0 < s -> 0 < x -> Z.of_nat m * s <= x ->
  x * 2 ^ Z.of_nat m * fact_pow s m <= prog_prod x s m.
Proof.
  move=> Hs Hx; elim: m => [|m IH] Hm; cbn [prog_prod fact_pow].
  { change (Z.of_nat 0) with 0; rewrite Z.pow_0_r; lia. }
  have IH' := IH ltac:(lia).
  have Hf := fact_pow_pos s m Hs.
  rewrite Nat2Z.inj_succ Z.pow_succ_r; first lia.
  have Hfac : 2 * (Z.of_nat (S m) * s) <= x + Z.of_nat (S m) * s by lia.
  have H2 : 0 < 2 ^ Z.of_nat m by apply: Z.pow_pos_nonneg; lia.
  rewrite -Nat2Z.inj_succ.
  set P := prog_prod x s m in IH' *; set F := fact_pow s m in Hf IH' *.
  set T := Z.of_nat (S m) * s in Hfac *.
  have HT : 0 < T by rewrite /T; nia.
  nia.
Qed.

(** The window: [m+1] terms from [x ≥ m·s], all dividing [M]. *)
Lemma window_divisors_bound (x s M : Z) (m : nat) :
  0 < s -> 0 < x -> Z.of_nat m * s <= x -> M <> 0 ->
  (forall k : nat, (k <= m)%nat -> (x + Z.of_nat k * s | M)) ->
  2 ^ Z.of_nat m <= Z.abs M.
Proof.
  move=> Hs Hx Hm HM Hdiv.
  have Hd := prod_divides x s M m Hdiv.
  have Hl := prod_lower x s m Hs Hx Hm.
  have Hf := fact_pow_pos s m Hs.
  have H2 : 0 < 2 ^ Z.of_nat m by apply: Z.pow_pos_nonneg; lia.
  have HP : 0 < prog_prod x s m by nia.
  have Hle : prog_prod x s m <= Z.abs (fact_pow s m * M).
  { apply: Z.divide_pos_le; last by apply/Z.divide_abs_r.
    apply/Z.abs_pos; nia. }
  rewrite Z.abs_mul Z.abs_eq in Hle; first lia.
  set Q := 2 ^ Z.of_nat m in Hl H2 *; set F := fact_pow s m in Hl Hf Hle *.
  have HQF : Q * F <= x * Q * F by nia.
  apply/(Z.mul_le_mono_pos_r _ _ F Hf); lia.
Qed.

(** The headline. The middle term [l + 2N·s] sits on one side of zero, and
    the half beyond it holds a window of [N+1] divisors starting past
    [N·s]: on the positive side directly, on the negative side after
    negating. *)
Lemma progression_divisors_bound (l s M : Z) (n : nat) :
  0 < s -> M <> 0 ->
  (forall k : nat, (k < n)%nat -> l + Z.of_nat k * s <> 0 ->
     (l + Z.of_nat k * s | M)) ->
  Z.of_nat n <= 4 * InBits.to_Z (ZInBits.numbits M) + 1.
Proof.
  move=> Hs HM Hdiv.
  set N := InBits.to_Z (ZInBits.numbits M).
  have HN : Z.abs M < 2 ^ N.
  { rewrite /N ZInBits.numbitsE.
    case: (Z.eqb_spec M 0) => [//|].
    move=> HM0; rewrite Z.add_1_r. have := Z.log2_spec (Z.abs M) ltac:(lia). lia. }
  have HN0 : 0 <= N by rewrite /N; exact: InBits.to_Z_nonneg.
  apply/Z.nlt_ge => Hn.
  set Nn := Z.to_nat N.
  have HNn : Z.of_nat Nn = N by rewrite /Nn Z2Nat.id.
  have Hbound : 2 ^ N <= Z.abs M.
  { rewrite -HNn.
    case: (Z_le_gt_dec 0 (l + Z.of_nat (2 * Nn) * s)) => Hmid.
    - (* positive side: window from index 3N+1 *)
      apply: (window_divisors_bound (l + Z.of_nat (3 * Nn + 1) * s) s M Nn);
        [lia | nia | nia | exact: HM |].
      move=> k Hk.
      have -> : l + Z.of_nat (3 * Nn + 1) * s + Z.of_nat k * s
                = l + Z.of_nat (3 * Nn + 1 + k) * s by lia.
      apply: Hdiv; nia.
    - (* negative side: negated window from index N down to 0 *)
      apply: (window_divisors_bound (- (l + Z.of_nat Nn * s)) s M Nn);
        [lia | nia | nia | exact: HM |].
      move=> k Hk.
      have -> : - (l + Z.of_nat Nn * s) + Z.of_nat k * s
                = - (l + Z.of_nat (Nn - k) * s) by rewrite Nat2Z.inj_sub //; lia.
      apply/Z.divide_opp_l; apply: Hdiv; nia. }
  lia.
Qed.
