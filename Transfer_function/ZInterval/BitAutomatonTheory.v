(** * BitAutomatonTheory.v - the bounded-digit automaton's theory, shared.

   The direction-free half of [BitOpBackwardTheory.v], lifted out when
   [ZIntervalKnownBits/UnsignedBitwiseForwardOps.v] came to need it: the prefix function
   [prefix] and its recurrence, the reading of [one_step] as the prefix guard, the
   known-bits predicate [kb_val], and the link from a truth table to the
   concrete operation. None of it mentions a window, a table or a scan
   direction, so both solvers instantiate it.

   The window-indexed statements — [Reaches], [covered], [attained] and the
   two DP invariants — stay with their own solver; they are what a direction
   actually is. *)

Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia ZArith List Bool.
Require Import Primitives.
Require Import ZTheory.
Require Import Transfer_function.ZInterval.BitAutomatonOps.

Open Scope Z_scope.

(** * The digit-level link to the concrete operations. *)
Definition bitop_agree (op : Z -> Z -> Z) (t : bool -> bool -> bool) : Prop :=
  forall x y n, Z.testbit (op x y) n = t (Z.testbit x n) (Z.testbit y n).

Lemma andb_agree : bitop_agree Z.land andb.
Proof. by move=> x y n; rewrite Z.land_spec. Qed.
Lemma orb_agree : bitop_agree Z.lor orb.
Proof. by move=> x y n; rewrite Z.lor_spec. Qed.
Lemma xorb_agree : bitop_agree Z.lxor xorb.
Proof. by move=> x y n; rewrite Z.lxor_spec. Qed.

Definition prefix (k : nat) (x : Z) : Z := x / 2 ^ Z.of_nat k.

Lemma pow2_pos (k : nat) : 0 < 2 ^ Z.of_nat k.
Proof. apply: Z.pow_pos_nonneg; lia. Qed.

Lemma prefix_0 (x : Z) : prefix 0 x = x.
Proof. by rewrite /prefix /= Z.div_1_r. Qed.

(** The recurrence that drives everything: one more bit consumed doubles the
   prefix and appends the bit. *)
Lemma prefix_S (k : nat) (x : Z) :
  prefix k x = 2 * prefix (S k) x + (if testbit_nat x k then 1 else 0).
Proof.
  have Hk : 0 <= Z.of_nat k by lia.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hs : 2 ^ Z.of_nat (S k) = 2 ^ Z.of_nat k * 2.
  { have H := Z.pow_succ_r 2 (Z.of_nat k) Hk. rewrite Nat2Z.inj_succ H. lia. }
  have Hdd : x / 2 ^ Z.of_nat (S k) = x / 2 ^ Z.of_nat k / 2.
  { have H := Z.div_div x (2 ^ Z.of_nat k) 2 (ltac:(lia)) (ltac:(lia)).
    by rewrite Hs H. }
  have Hbit : (if testbit_nat x k then 1 else 0) = Z.b2z (Z.odd (x / 2 ^ Z.of_nat k)).
  { rewrite /testbit_nat -Z.bit0_odd.
    have H := Z.div_pow2_bits x (Z.of_nat k) 0 Hk (Z.le_refl 0).
    rewrite Z.add_0_l in H. rewrite H. by case: (Z.testbit x (Z.of_nat k)). }
  rewrite /prefix Hdd Hbit -Z.div2_div. exact: Z.div2_odd.
Qed.

(** Above the window every prefix is [0], which is where the automaton starts. *)
Lemma prefix_top (W : nat) (x : Z) : 0 <= x < 2 ^ Z.of_nat W -> prefix W x = 0.
Proof. move=> [H1 H2]. by rewrite /prefix Z.div_small. Qed.

(** Division is monotone, so a number inside the bounds has its prefix inside
   the bounds' prefixes, at every level. *)
Lemma prefix_mono (k : nat) (x y : Z) : x <= y -> prefix k x <= prefix k y.
Proof.
  move=> H. rewrite /prefix. apply: Z.div_le_mono; [exact: pow2_pos | exact H].
Qed.

(** * [one_step] is the prefix guard.

   Three elementary facts about appending one digit to two prefixes. [P] is the
   number's prefix and [L] / [H] the bounds' prefixes at level [S k]; appending
   the digits gives the level-[k] prefixes [2*P+b] and [2*L+lb] / [2*H+hb].

   Read together they say: [one_step] rejects a digit exactly when appending it
   would push the prefix out of [[2*L+lb, 2*H+hb]], and the flags it carries
   are the two equality tests on the extended prefixes. *)

(** Appending a digit can only break the *lower* bound when the prefix was
   already equal to the lower bound's, the bound's digit is [1] and ours is
   [0] — which is exactly [one_step]'s first rejection clause. *)
#[local] Lemma step_lower (L P : Z) (lb b : bool) : L <= P ->
  (2*L + (if lb then 1 else 0) <=? 2*P + (if b then 1 else 0))
  = negb ((P =? L) && negb b && lb).
Proof.
  move=> HLP. case: (Z.eqb_spec P L) => [->|Hne];
    case: lb; case: b; cbn [negb andb];
    case: Z.leb_spec0 => Hc; first [by [] | lia].
Qed.

(** Dually for the upper bound and [one_step]'s second rejection clause. *)
#[local] Lemma step_upper (H P : Z) (hb b : bool) : P <= H ->
  (2*P + (if b then 1 else 0) <=? 2*H + (if hb then 1 else 0))
  = negb ((P =? H) && b && negb hb).
Proof.
  move=> HPH. case: (Z.eqb_spec P H) => [->|Hne];
    case: hb; case: b; cbn [negb andb];
    case: Z.leb_spec0 => Hc; first [by [] | lia].
Qed.

(** The extended prefixes are equal exactly when the prefixes were equal and
   the appended digits agree. No ordering hypothesis: when the digits differ
   the two extensions have different parities. *)
#[local] Lemma step_flag (A P : Z) (ab b : bool) :
  (2*P + (if b then 1 else 0) =? 2*A + (if ab then 1 else 0))
  = (P =? A) && Bool.eqb ab b.
Proof.
  case: (Z.eqb_spec P A) => [->|Hne];
    case: ab; case: b; cbn [negb andb Bool.eqb];
    case: Z.eqb_spec => Hc; first [by [] | lia].
Qed.

(** Putting the three together, on *abstract* prefixes: given [L <= P <= H],
   one digit step either keeps the extended prefixes ordered and reports the
   two equality flags, or breaks the order and reports [None]. Nothing else can
   happen, which is what makes this readable in both directions — forwards to
   show a genuine solution is accepted, backwards to show an accepted digit
   sequence is a genuine solution. *)
Lemma one_step_abs (L H P : Z) (lb hb b : bool) : L <= P -> P <= H ->
  if (2*L + (if lb then 1 else 0) <=? 2*P + (if b then 1 else 0))
     && (2*P + (if b then 1 else 0) <=? 2*H + (if hb then 1 else 0))
  then one_step (P =? L) (P =? H) lb hb b
       = Some (2*P + (if b then 1 else 0) =? 2*L + (if lb then 1 else 0),
               2*P + (if b then 1 else 0) =? 2*H + (if hb then 1 else 0))
  else one_step (P =? L) (P =? H) lb hb b = None.
Proof.
  move=> HL HH.
  rewrite /one_step (step_lower _ _ lb b HL) (step_upper _ _ hb b HH) !step_flag.
  by case: b; case: lb; case: hb; case: (P =? L); case: (P =? H).
Qed.

(** The instance for the prefixes of an actual number. *)
#[local] Lemma one_step_char (lo hi x : Z) (k : nat) :
  prefix (S k) lo <= prefix (S k) x -> prefix (S k) x <= prefix (S k) hi ->
  if (prefix k lo <=? prefix k x) && (prefix k x <=? prefix k hi)
  then one_step (prefix (S k) x =? prefix (S k) lo) (prefix (S k) x =? prefix (S k) hi)
                (testbit_nat lo k) (testbit_nat hi k) (testbit_nat x k)
       = Some (prefix k x =? prefix k lo, prefix k x =? prefix k hi)
  else one_step (prefix (S k) x =? prefix (S k) lo) (prefix (S k) x =? prefix (S k) hi)
                (testbit_nat lo k) (testbit_nat hi k) (testbit_nat x k)
       = None.
Proof.
  move=> HL HH.
  by rewrite (prefix_S k lo) (prefix_S k hi) (prefix_S k x); apply: one_step_abs.
Qed.

(** Read backwards: a step that succeeded had its extended prefixes in order,
   and its flags are the two equality tests. *)
Lemma one_step_inv (L H P : Z) (lb hb b : bool) (e h : bool) :
  L <= P -> P <= H ->
  one_step (P =? L) (P =? H) lb hb b = Some (e, h) ->
  2*L + (if lb then 1 else 0) <= 2*P + (if b then 1 else 0)
  /\ 2*P + (if b then 1 else 0) <= 2*H + (if hb then 1 else 0)
  /\ e = (2*P + (if b then 1 else 0) =? 2*L + (if lb then 1 else 0))
  /\ h = (2*P + (if b then 1 else 0) =? 2*H + (if hb then 1 else 0)).
Proof.
  move=> HL HH Hs. move: (one_step_abs L H P lb hb b HL HH).
  case E1: (2*L + (if lb then 1 else 0) <=? 2*P + (if b then 1 else 0));
  case E2: (2*P + (if b then 1 else 0) <=? 2*H + (if hb then 1 else 0));
    rewrite /= => Hc; rewrite Hs in Hc; try by [].
  case: Hc => <- <-.
  by split; [apply: (proj1 (Z.leb_le _ _)) | split; [apply: (proj1 (Z.leb_le _ _)) |]].
Qed.

(** In-range specialisation: when the number really is between the bounds, the
   step always succeeds and reports the two equality flags. *)
Lemma one_step_in (lo hi x : Z) (k : nat) : lo <= x -> x <= hi ->
  one_step (prefix (S k) x =? prefix (S k) lo) (prefix (S k) x =? prefix (S k) hi)
           (testbit_nat lo k) (testbit_nat hi k) (testbit_nat x k)
  = Some (prefix k x =? prefix k lo, prefix k x =? prefix k hi).
Proof.
  move=> H1 H2.
  have HL : prefix (S k) lo <= prefix (S k) x := prefix_mono (S k) _ _ H1.
  have HH : prefix (S k) x <= prefix (S k) hi := prefix_mono (S k) _ _ H2.
  have E1 : (prefix k lo <=? prefix k x) = true.
  { apply: (proj2 (Z.leb_le _ _)). exact: prefix_mono. }
  have E2 : (prefix k x <=? prefix k hi) = true.
  { apply: (proj2 (Z.leb_le _ _)). exact: prefix_mono. }
  have := one_step_char lo hi x k HL HH. by rewrite E1 E2.
Qed.

(** * Reading a prefix's own bits.

   [2*p + b] is [p] with the digit [b] appended at the bottom, so its bit [0]
   is [b] and its bit [S j] is [p]'s bit [j]. *)
Lemma bitw_double_0 (p : Z) (b : bool) :
  testbit_nat (2*p + (if b then 1 else 0)) 0 = b.
Proof.
  rewrite /testbit_nat. have -> : Z.of_nat 0 = 0 by [].
  rewrite Z.bit0_odd Z.odd_add Z.odd_mul. by case: b.
Qed.

Lemma bitw_double_S (p : Z) (b : bool) (j : nat) :
  testbit_nat (2*p + (if b then 1 else 0)) (S j) = testbit_nat p j.
Proof.
  rewrite /testbit_nat Nat2Z.inj_succ. case: b.
  - by rewrite Z.testbit_odd_succ //; exact: Nat2Z.is_nonneg.
  - by rewrite Z.add_0_r Z.testbit_even_succ //; exact: Nat2Z.is_nonneg.
Qed.

(** * From digit agreement to the concrete operation.

   Inside the window the digit constraint pins [c0] to [opZ c2 c1]: the two
   agree below [W] by hypothesis, and above [W] both are all zeros — [c0]
   because it fits the window, [opZ c2 c1] because [op false false = false],
   which holds for all three tables. *)
Lemma bits_determine (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (W : nat) (x y z : Z) :
  bitop_agree opZ op -> op false false = false ->
  0 <= x < 2 ^ Z.of_nat W -> 0 <= y < 2 ^ Z.of_nat W -> 0 <= z < 2 ^ Z.of_nat W ->
  (forall j, (j < W)%nat -> testbit_nat z j = op (testbit_nat x j) (testbit_nat y j)) ->
  z = opZ x y.
Proof.
  move=> Hag Hff Hx Hy Hz Hbits.
  apply: Z.bits_inj' => n Hn.
  case: (Z_lt_le_dec n (Z.of_nat W)) => Hcmp.
  - have Hj : n = Z.of_nat (Z.to_nat n) by rewrite Z2Nat.id.
    have HjW : (Z.to_nat n < W)%nat by lia.
    rewrite Hj Hag. have := Hbits (Z.to_nat n) HjW. by rewrite /testbit_nat.
  - rewrite Hag (bits_high W x n Hx Hcmp) (bits_high W y n Hy Hcmp) Hff.
    exact: (bits_high W z n Hz Hcmp).
Qed.

(** The three tables all send [false false] to [false]. *)
Lemma andb_ff : andb false false = false. Proof. by []. Qed.
Lemma orb_ff  : orb  false false = false. Proof. by []. Qed.
Lemma xorb_ff : xorb false false = false. Proof. by []. Qed.

(** One operand's known-bits constraint, on the bottom [W] bits. *)
Definition kb_val (W : nat) (may mst x : Z) : Prop :=
  forall k, (k < W)%nat -> digit_ok (testbit_nat may k) (testbit_nat mst k) (testbit_nat x k) = true.

(** The all-unknown mask pair constrains nothing, so a window built with
   [mkwin_itv] is the pure-interval problem and every statement below
   specialises to the one it replaces. *)
Lemma kb_val_top (W : nat) (x : Z) : kb_val W (-1) 0 x.
Proof.
  move=> k _. have Hk : 0 <= Z.of_nat k by lia.
  rewrite /digit_ok /testbit_nat (Z.bits_m1 _ Hk) Z.bits_0.
  by case: (Z.testbit x (Z.of_nat k)).
Qed.
