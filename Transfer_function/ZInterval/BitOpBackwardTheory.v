(* BitOpBackwardTheory.v - Correctness and bestness of the bitwise backward
   transfer functions of [BitOpBackwardOps.v], on the ZInterval abstraction.

   The executable core ([bitop_backward_pair], one digit-DP parameterised by
   the 4-bit truth table [op]) computes, for a window of width [W], the hull of
   the *intersection*
<<
       { c2 | lo2 <= c2 <= hi2
              /\ exists c1 c0, lo1<=c1<=hi1 /\ lo0<=c0<=hi0 /\ op c2 c1 = c0 }
>>
   and the same for [c1], i.e. the exact least and greatest possible value of
   each input operand over the satisfying triples (empty when no triple
   satisfies). Because it is the hull
   of the *intersection* — not of a solve set met afterwards — the abstract
   answer is exact at γ, and the transfer function is [ternary_best]. This
   file proves that.

   The DP is a bounded-digit automaton: it processes the [W] bits high-to-low,
   carrying per-number tight-prefix flags, and records for each flag state the
   exact min and max of each input operand's reachable prefix value. It is the third
   route of [Abstraction.v]: abstract the intersection, not the solve set. The
   three concrete operations instantiate the 4-bit table:
<<
       land_op = b2 && b1      ==  Z.land
       lor_op  = b2 || b1      ==  Z.lor
       lxor_op = xorb b2 b1    ==  Z.lxor
>>
   which are bitwise ([Z.land_spec], [Z.lor_spec], [Z.lxor_spec]).

   Each operand carries a **known-bits mask pair** as well as its interval, so
   the window is a point of the reduced product ZInterval × KnownBits. That
   costs nothing here: an interval bound is a *cross-bit* constraint and is the
   only reason the automaton has states at all, while a known-bits mask is
   per-bit and memoryless, so it enters as a digit filter ([digit_ok] in
   [BitOpBackwardOps.v]) and leaves [BitFlags] alone. Everything from [Reaches] down
   to [reach_extremes] is therefore *literally unchanged* by the masks — they
   appear only in the bridge, as one extra conjunct the induction carries
   along. Pass [mkwin_itv] to recover the pure-interval problem
   ([kb_val_top] is why every statement below specialises to it).

   STATUS: executable core and [Top] layer are complete, including masks
   (below, "The known-bits half of the window") and packaging into
   [impl_backward_interval_{iand,ior,ixor}] at the end. What is *not* done is
   the product answer (OR/AND aggregates per state — [todo] note
   [bitop_backward_product.md]); the intervals shipped today are the interval
   component only. The window width and the [lo/hi] bounds are arguments, so
   the finite non-negative core is separated from the sign/[Top] handling
   layered on at the top level (there).

   Both operands come out of one scan. Everything below is proved *once*, for
   whichever operand's aggregate the statement reads, and instantiated at both
   ("One side of the DP, twice"); the two are exchanged by
   [collecting_binary_backward_left_comm] at the very end.

   *** The invariant is two-component, not three. ***

   An earlier draft carried a third conjunct — "every recorded interval bounds
   every value reachable at its state" — and most of its unfinished proof
   obligations were about that conjunct. It is not needed. [reach_extremes]
   only ever asks for the global min of the recorded [a_lo]s and the global max
   of the recorded [a_hi]s, and

   - global min <= every reachable value  follows from [covered] alone
     (the value's own entry already has [a_lo <= v]);
   - global min is itself reachable       follows from [attained] alone.

   Dropping it also removes the need to know the table has no duplicate keys,
   which [table_add] does not by itself guarantee. *)

(* The DP layer is pure arithmetic over [BitOpBackwardOps]' data structures; it
   needs neither the abstraction interfaces nor the interval theory. Those come
   back in with the [Top] layer at the end of the file, which is where the
   [Abstraction] / [ZIntervalTheory] imports below are used; nothing before it
   mentions [gamma] or an abstract domain. *)
Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia ZArith List.
Require Import Abstraction AbstractLattice AbstractionCombination.
Require Import Primitives.
Require Import ZTheory.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.BitOpBackwardOps.
Require Import Transfer_function.ZInterval.BitwiseOps.
Require Import Transfer_function.ZInterval.BitwiseTheory.
(* The packaging at the very end of the file; nothing above it needs these. *)
Require Import Transfer_function.ZInterval.ZIntervalBackwardOps.
Require Import Transfer_function.ZInterval.BackwardInterface.
Require Import Transfer_function.ZInterval.BackwardInterfaceTheory.
Open Scope Z_scope.

(** * The digit-level link to the concrete operations. *)
Definition bitop_agree (op : Z -> Z -> Z) (t : bool -> bool -> bool) : Prop :=
  forall x y n, Z.testbit (op x y) n = t (Z.testbit x n) (Z.testbit y n).

Lemma land_op_agree : bitop_agree Z.land land_op.
Proof. by move=> x y n; rewrite Z.land_spec. Qed.
Lemma lor_op_agree : bitop_agree Z.lor lor_op.
Proof. by move=> x y n; rewrite Z.lor_spec. Qed.
Lemma lxor_op_agree : bitop_agree Z.lxor lxor_op.
Proof. by move=> x y n; rewrite Z.lxor_spec. Qed.

(** * One side of the DP, twice.

   The scan carries two aggregate quadruples per state, one per input operand,
   and every statement from here to the [Top] layer holds of each. So the whole
   development is parameterised by which one it reads — [side = false] is the
   left operand, [side = true] the right — and the section is instantiated at
   both just before the packaged transfer functions.

   Three things depend on the side, each one [case: side]: [sel] picks the digit
   that extends the prefix, [selZ] the operand whose prefix it is, and
   [rproj] / [qproj] the four fields of a [Reach] / a [Result]. The automaton,
   the table and the merges are shared, which is why one scan serves both. *)

(** The four aggregates of one operand, abstracted from which one. *)
Record Agg := { a_lo : Z; a_hi : Z; a_or : Z; a_and : Z }.

Definition agg_join (p q : Agg) : Agg :=
  {| a_lo := Z.min (a_lo p) (a_lo q); a_hi := Z.max (a_hi p) (a_hi q);
     a_or := Z.lor (a_or p) (a_or q); a_and := Z.land (a_and p) (a_and q) |}.

Definition agg_ext (pv : Z) (b : bool) (p : Agg) : Agg :=
  {| a_lo := a_lo p + (if b then pv else 0);
     a_hi := a_hi p + (if b then pv else 0);
     a_or := Z.lor (a_or p) (if b then pv else 0);
     a_and := Z.lor (a_and p) (if b then pv else 0) |}.

Section Side.

Variable side : bool.

(** The digit of this side, and the operand whose prefix it builds.

   [selP] is the same choice at any type: the [Top] layer applies it to
   intervals and to sets of integers, where it names "this side's operand" and
   "the other one". *)
Definition selP {A : Type} (x2 x1 : A) : A := if side then x1 else x2.
Definition sel (b2 b1 : bool) : bool := selP b2 b1.
Definition selZ (x2 x1 : Z) : Z := selP x2 x1.

(** This side's four fields of a [Reach] and of a [Result]. *)
Definition rproj (r : Reach) : Agg :=
  if side
  then {| a_lo := r1_lo r; a_hi := r1_hi r; a_or := r1_or r; a_and := r1_and r |}
  else {| a_lo := r2_lo r; a_hi := r2_hi r; a_or := r2_or r; a_and := r2_and r |}.

Definition qproj (q : Result) : Agg :=
  if side
  then {| a_lo := res1_lo q; a_hi := res1_hi q;
          a_or := res1_or q; a_and := res1_and q |}
  else {| a_lo := res2_lo q; a_hi := res2_hi q;
          a_or := res2_or q; a_and := res2_and q |}.

(** The projections are homomorphisms for the two operations the DP performs
   on a [Reach], and [Result_of] is the identity through them. These four
   equations are the *whole* interface between the sided development and the
   eight-field records; nothing below unfolds [rproj] or [qproj] again. *)
Lemma rproj_join (r0 r : Reach) :
  rproj (reach_join r0 r) = agg_join (rproj r0) (rproj r).
Proof. rewrite /rproj /reach_join /agg_join. by case: side. Qed.

Lemma rproj_ext (pv : Z) (b2 b1 : bool) (r : Reach) :
  rproj (ext_of pv b2 b1 r) = agg_ext pv (sel b2 b1) (rproj r).
Proof. rewrite /rproj /ext_of /agg_ext /sel /selP. by case: side. Qed.

Lemma qproj_join (p q : Result) :
  qproj (result_join p q) = agg_join (qproj p) (qproj q).
Proof. rewrite /qproj /result_join /agg_join. by case: side. Qed.

Lemma qproj_of (r : Reach) : qproj (Result_of r) = rproj r.
Proof. rewrite /qproj /rproj /Result_of. by case: side. Qed.

(** [sel] and [selZ] pick the same operand, at the digit level and at the
   value level. These three are all the bridge below needs of the choice. *)
Lemma sel_bit (x y : Z) (k : nat) :
  sel (testbit_nat x k) (testbit_nat y k) = testbit_nat (selZ x y) k.
Proof. rewrite /sel /selZ /selP. by case: side. Qed.

(** Appending a digit to both prefixes appends this side's digit to this
   side's prefix. *)
Lemma selZ_double (p2 p1 : Z) (b2 b1 : bool) :
  selZ (2*p2 + (if b2 then 1 else 0)) (2*p1 + (if b1 then 1 else 0))
  = 2 * selZ p2 p1 + (if sel b2 b1 then 1 else 0).
Proof. rewrite /sel /selZ /selP. by case: side. Qed.

Lemma selZ_add (x y t : Z) : selZ (x + t) (y + t) = selZ x y + t.
Proof. rewrite /selZ /selP. by case: side. Qed.

Lemma selZ_sub (x y t : Z) : selZ (x - t) (y - t) = selZ x y - t.
Proof. rewrite /selZ /selP. by case: side. Qed.

Lemma selZ_cases (x y : Z) : selZ x y = x \/ selZ x y = y.
Proof. rewrite /selZ /selP. case: side; by [right | left]. Qed.

Lemma selZ_00 : selZ 0 0 = 0.
Proof. by case: (selZ_cases 0 0) => ->. Qed.

Lemma rproj_zero :
  rproj reach_zero = {| a_lo := 0; a_hi := 0; a_or := 0; a_and := 0 |}.
Proof. rewrite /rproj /reach_zero. by case: side. Qed.

(** The bounds pair this side reads off the eight-field answer. *)
Definition bitop_backward (op : nat -> bool -> bool -> bool)
  (nbits : nat) (win : BitWin) : option (Z * Z) :=
  match bitop_backward_full op nbits win with
  | Some q => Some (a_lo (qproj q), a_hi (qproj q))
  | None => None
  end.

(** * Reachability of prefix values.

   [Reaches op w W n s v]: the window has width [W]; [n] high bits have been
   consumed (bits [W-1 .. W-n]); the tight-prefix state is [s] and the
   accumulated prefix of *this side's* operand (the value of bits
   [W-1 .. W-n]) is [v]. The next step consumes bit [W-1-n].

   The automaton is the same for both sides — the transition is [three_step],
   which reads both digits — and only which digit is accumulated differs, so
   the relation takes it from [sel]. *)
Inductive Reaches (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) : nat -> BitFlags -> Z -> Prop :=
| Reaches0 : Reaches op w W O bitflags_init 0
| ReachesS (n : nat) (s s' : BitFlags) (v v' : Z) (b2 b1 : bool) :
    Reaches op w W n s v ->
    three_step (op (W - 1 - n)%nat) s (wdigits w (W - 1 - n)) b2 b1 = Some s' ->
    v' = v + (if sel b2 b1 then 2 ^ Z.of_nat (W - 1 - n) else 0) ->
    Reaches op w W (S n) s' v'.

(** The only reachable value at depth [O] is [0] at the initial state. *)
Lemma Reaches_O (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) (s : BitFlags) (v : Z) :
  Reaches op w W O s v -> s = bitflags_init /\ v = 0.
Proof. by move=> H; inversion H; subst. Qed.

(** A reachable value at depth [S n] has a predecessor at depth [n]. *)
Lemma Reaches_inv (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
    (s' : BitFlags) (v' : Z) :
  Reaches op w W (S n) s' v' ->
  exists s v b2 b1, Reaches op w W n s v
     /\ three_step (op (W - 1 - n)%nat) s (wdigits w (W - 1 - n)) b2 b1 = Some s'
     /\ v' = v + (if sel b2 b1 then 2^Z.of_nat (W - 1 - n) else 0).
Proof.
  move=> H. inversion H. subst.
  eexists. eexists. eexists. eexists. split. exact H1. split. exact H2. done.
Qed.

(** The digit extension of a reached value is reached: this is [ReachesS] with the
   bit index supplied as an equation, which is how every caller has it. *)
Lemma Reaches_digit (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (s s' : BitFlags) (v : Z) (b2 b1 : bool) :
  k = (W - 1 - n)%nat ->
  Reaches op w W n s v -> three_step (op k) s (wdigits w k) b2 b1 = Some s' ->
  Reaches op w W (S n) s' (v + (if sel b2 b1 then 2^Z.of_nat k else 0)).
Proof. move=> Hk H H1. subst k. by apply: (ReachesS op w W n s s' v _ b2 b1 H H1). Qed.

(** Reachability is prefix-closed: if anything reaches depth [m], something
   reaches every shallower depth — a derivation at [m] contains one at [n].
   This is what turns "the DP table is empty at depth [n]" into "it is empty at
   depth [W]", which is why [dp_fold] may stop as soon as it empties. *)
Lemma Reaches_prefix (op : nat -> bool -> bool -> bool) (w : BitWin) (W m n : nat)
  (s : BitFlags) (v : Z) :
  (n <= m)%nat -> Reaches op w W m s v -> exists s' v', Reaches op w W n s' v'.
Proof.
  move=> Hnm H; elim: H n Hnm => [| k s0 s' v0 v' b2 b1 H IH Hstep Heq] n Hnm.
  - have -> : n = O by lia.
    by exists bitflags_init, 0; apply: Reaches0.
  - case: (Nat.eq_dec n (S k)) => [->|Hne].
    + by exists s', v'; apply: (ReachesS op w W k s0 s' v0 v' b2 b1).
    + by apply: (IH n); lia.
Qed.

(** The digit extension of a *reach interval* is reached at both endpoints. *)
Lemma Reaches_ext_of (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (s s' : BitFlags) (r : Reach) (b2 b1 : bool) :
  k = (W - 1 - n)%nat ->
  three_step (op k) s (wdigits w k) b2 b1 = Some s' ->
  Reaches op w W n s (a_lo (rproj r)) -> Reaches op w W n s (a_hi (rproj r)) ->
  Reaches op w W (S n) s' (a_lo (rproj (ext_of (2^Z.of_nat k) b2 b1 r)))
  /\ Reaches op w W (S n) s' (a_hi (rproj (ext_of (2^Z.of_nat k) b2 b1 r))).
Proof.
  move=> Hk Hstep Hlo Hhi. rewrite rproj_ext /agg_ext /=.
  by split; apply: (Reaches_digit op w W n k s s' _ b2 b1 Hk).
Qed.

(** [2 ^ (S k) = 2 * 2 ^ k], the only arithmetic the value bookkeeping needs. *)

(** * The place value of a reached prefix.

   A prefix reached at depth [n] has consumed only bits [W-1 .. W-n], so it is a
   multiple of [2 ^ (W - n)] — its low bits are all zero. Non-negativity is the
   corollary ([Reaches_ge0], below, where the arithmetic it needs is in scope).

   This is the only arithmetic obligation the [OR]/[AND] aggregates have that
   the bounds do not: with the low bits zero, appending a digit is a *disjoint*
   [Z.lor] rather than an addition ([ext_disjoint]), which is what makes the
   aggregates distribute over the union defining the reachable set. *)
Lemma Reaches_low_bits_zero (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) :
  forall n s v, (n <= W)%nat -> Reaches op w W n s v ->
    exists m, 0 <= m /\ v = m * 2 ^ Z.of_nat (W - n).
Proof.
  elim=> [| n IH] s v Hle HR.
  - have [_ Hv] := Reaches_O op w W s v HR. exists 0. by rewrite Hv; split; lia.
  - have Hk1 : (W - n = S (W - S n))%nat by lia.
    have Hk2 : (W - 1 - n = W - S n)%nat by lia.
    have [s0 [v0 [b2 [b1 [HR0 [_ Hv]]]]]] := Reaches_inv op w W n s v HR.
    have [m [Hm0 Hm]] := IH s0 v0 (ltac:(lia) : (n <= W)%nat) HR0.
    rewrite Hk1 pow2_S in Hm.
    exists (2*m + (if sel b2 b1 then 1 else 0)).
    split; first by destruct (sel b2 b1); lia.
    rewrite Hv Hm Hk2. by destruct (sel b2 b1); ring.
Qed.

(** [min] and [max] of two reachable values are reachable: the reachable set of
   a state may have holes, but it is closed under choosing between two of its
   own elements. This is what makes the merge in [table_add] keep exact
   endpoints. *)
Lemma min_lo_of (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (s : BitFlags) (v1 v2 : Z) :
  Reaches op w W n s v1 -> Reaches op w W n s v2 -> Reaches op w W n s (Z.min v1 v2).
Proof.
  move=> H1 H2.
  by have [-> | ->] : Z.min v1 v2 = v1 \/ Z.min v1 v2 = v2 by lia.
Qed.

Lemma max_hi_of (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (s : BitFlags) (v1 v2 : Z) :
  Reaches op w W n s v1 -> Reaches op w W n s v2 -> Reaches op w W n s (Z.max v1 v2).
Proof.
  move=> H1 H2.
  by have [-> | ->] : Z.max v1 v2 = v1 \/ Z.max v1 v2 = v2 by lia.
Qed.

(** * The table invariant.

   [attained]: every recorded endpoint is a genuinely reachable prefix.
   [covered] : every reachable prefix lies inside some recorded entry.

   Together they say the table's endpoints are exactly the extremes, without
   ever claiming the recorded interval has no holes — which it does have. *)
Definition attained (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (t : Table) : Prop :=
  forall s r, In (s, r) t -> Reaches op w W n s (a_lo (rproj r)) /\ Reaches op w W n s (a_hi (rproj r)).

Definition covered (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (t : Table) : Prop :=
  forall s v, Reaches op w W n s v ->
    exists r, In (s, r) t /\ a_lo (rproj r) <= v <= a_hi (rproj r).

Definition table_ok (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (t : Table) : Prop :=
  attained op w W n t /\ covered op w W n t.

(** * The submask order.

   Both aggregates are bit-set inclusions, and both occur in two algebraic
   shapes: [Z.lor a b = b] on the [OR] side, [Z.land a b = a] on the [AND]
   side. Naming the relation once, and proving the shapes equivalent, keeps
   every later step a statement about bits rather than a fresh
   [Z.lor]/[Z.land] rearrangement. *)
Definition submask (a b : Z) : Prop :=
  forall k, Z.testbit a k = true -> Z.testbit b k = true.

Lemma submask_lorE (a b : Z) : submask a b <-> Z.lor a b = b.
Proof.
  split.
  - move=> H. apply: Z.bits_inj' => k _. rewrite Z.lor_spec.
    case E: (Z.testbit a k); last by [].
    by rewrite (H k E) Bool.orb_true_r.
  - move=> H k Hk. have : Z.testbit (Z.lor a b) k = true
      by rewrite Z.lor_spec Hk.
    by rewrite H.
Qed.

Lemma submask_landE (a b : Z) : submask a b <-> Z.land a b = a.
Proof.
  split.
  - move=> H. apply: Z.bits_inj' => k _. rewrite Z.land_spec.
    case E: (Z.testbit a k); last by [].
    by rewrite (H k E).
  - move=> H k Hk. have : Z.testbit (Z.land a b) k = true by rewrite H.
    rewrite Z.land_spec. by move=> /andP [_ ->].
Qed.

Lemma submask_refl (a : Z) : submask a a.
Proof. by []. Qed.

Lemma submask_trans {a b c : Z} : submask a b -> submask b c -> submask a c.
Proof. move=> H1 H2 k Hk. exact: H2 (H1 k Hk). Qed.

Lemma submask_lor_l (a b : Z) : submask a (Z.lor a b).
Proof. move=> k Hk. by rewrite Z.lor_spec Hk. Qed.

Lemma submask_lor_r (a b : Z) : submask b (Z.lor a b).
Proof. move=> k Hk. by rewrite Z.lor_spec Hk Bool.orb_true_r. Qed.

Lemma submask_land_l (a b : Z) : submask (Z.land a b) a.
Proof. move=> k. rewrite Z.land_spec. by move=> /andP [-> _]. Qed.

Lemma submask_land_r (a b : Z) : submask (Z.land a b) b.
Proof. move=> k. rewrite Z.land_spec. by move=> /andP [_ ->]. Qed.

Lemma submask_lor_mono (a b c d : Z) :
  submask a c -> submask b d -> submask (Z.lor a b) (Z.lor c d).
Proof.
  move=> H1 H2 k. rewrite !Z.lor_spec => /orP [Hk | Hk].
  - by rewrite (H1 k Hk).
  - by rewrite (H2 k Hk) Bool.orb_true_r.
Qed.

(** A set bit is at a non-negative index; the [AND] side gets no such fact,
   since [Z.testbit] is [false] below zero for every argument. *)
Lemma testbit_true_nonneg (x i : Z) : Z.testbit x i = true -> 0 <= i.
Proof.
  move=> H. case: (Z.le_gt_cases 0 i) => // Hneg.
  by rewrite (Z.testbit_neg_r x i (ltac:(lia) : i < 0)) in H.
Qed.

(** * Exact masks of a set.

   [masks_of P q]: [a_or (qproj q)] is the [OR] of [P] and [a_and (qproj q)] is its [AND],
   both stated as a bound with every bit witnessed — an upper bound whose set
   bits all occur, a lower bound whose clear bits are all clear somewhere.
   Element-wise exactness is unavailable and unnecessary: [min]/[max] of two
   members of [P] are members again, but [Z.lor] of two members need not be. *)
Definition masks_of (P : Z -> Prop) (q : Agg) : Prop :=
  (forall x, P x -> submask x (a_or q))
  /\ (forall k, Z.testbit (a_or q) k = true ->
        exists x, P x /\ Z.testbit x k = true)
  /\ (forall x, P x -> submask (a_and q) x)
  /\ (forall k, Z.testbit (a_and q) k = false ->
        exists x, P x /\ Z.testbit x k = false).

Lemma masks_of_ext (P Q : Z -> Prop) (q : Agg) :
  (forall x, P x <-> Q x) -> masks_of P q -> masks_of Q q.
Proof.
  move=> E [H1 [H2 [H3 H4]]]. split; last split; last split.
  - move=> x Hx. exact: H1 x (proj2 (E x) Hx).
  - move=> k Hk. have [x [Hx Hb]] := H2 k Hk.
    by exists x; split; [exact: (proj1 (E x) Hx) |].
  - move=> x Hx. exact: H3 x (proj2 (E x) Hx).
  - move=> k Hk. have [x [Hx Hb]] := H4 k Hk.
    by exists x; split; [exact: (proj1 (E x) Hx) |].
Qed.

(** * The aggregate invariants.

   [OR] and [AND] split along exactly the seam [min]/[max] split along. The
   soundness half — every recorded aggregate bit has a reachable witness — is
   quantified over the table's entries, the way [attained] is, and survives a
   merge one entry at a time. The completeness half — every reachable value
   lies inside some entry's aggregates — is existential, the way [covered] is,
   and is only true of the whole table; it is recovered at [step_dp] by tracing
   a reachable value back to the entry that recorded it. Stating the
   completeness half universally would additionally demand that the table hold
   at most one entry per state, which nothing else here needs. *)
Definition agg_attained (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (t : Table) : Prop :=
  forall s r, In (s, r) t ->
    (forall k, Z.testbit (a_or (rproj r)) k = true ->
       exists v, Reaches op w W n s v /\ Z.testbit v k = true)
    /\ (forall k, Z.testbit (a_and (rproj r)) k = false ->
       exists v, Reaches op w W n s v /\ Z.testbit v k = false).

Definition agg_covered (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (t : Table) : Prop :=
  forall s v, Reaches op w W n s v ->
    exists r, In (s, r) t /\ submask v (a_or (rproj r)) /\ submask (a_and (rproj r)) v.

Definition table_ok4 (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (t : Table) : Prop :=
  table_ok op w W n t /\ agg_attained op w W n t /\ agg_covered op w W n t.

(** The initial table records exactly {0} at the initial state. *)
Lemma table_ok_init (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) :
  table_ok op w W O dp_init.
Proof.
  split.
  - move=> s r [Heq | []]. case: Heq => <- <-. rewrite rproj_zero /=.
    by split; exact: Reaches0.
  - move=> s v Hv. have [Hs HEq] := Reaches_O op w W s v Hv.
    exists reach_zero. rewrite Hs HEq rproj_zero /=.
    split; [by left | by split].
Qed.

(** The initial table is [table_ok4]: the reachable set at the initial state is
    [{0}], so [0] witnesses both aggregates — the [OR] of [{0}] is [0] with no
    set bits to witness (the bit clause is vacuous, [Z.bits_0]), the [AND] of
    [{0}] is [0] with every bit witnessed clear by [0] itself. *)
Lemma table_ok4_init (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) :
  table_ok4 op w W O dp_init.
Proof.
  split; first exact: table_ok_init.
  split.
  - move=> s r [Heq | []]; case: Heq => <- <-. rewrite rproj_zero. split=> k /=.
    + by rewrite Z.bits_0.
    + move=> _. exists 0. split; first exact: Reaches0. exact: Z.bits_0.
  - move=> s v Hv. have [Hs Hval] := Reaches_O op w W s v Hv.
    exists reach_zero.
    rewrite Hs Hval rproj_zero /=. split; first by left.
    by split; exact: submask_refl.
Qed.

(** * [flags_eqb] is a decision procedure for equality of [BitFlags]. *)
Lemma flags_eqb_true (s1 s2 : BitFlags) : flags_eqb s1 s2 = true -> s1 = s2.
Proof.
  case: s1 s2 => e1 h1 s1l s1h d1l d1h [] e2 h2 s2l s2h d2l d2h.
  rewrite /flags_eqb /= => H.
  move: H; case: e1; case: e2; case: h1; case: h2; case: s1l; case: s2l;
    case: s1h; case: s2h; case: d1l; case: d2l; case: d1h; case: d2h; by [].
Qed.

(** * [table_add]: the four facts the DP needs.

   [table_add s r t] merges the reach [r] into the entry stored under [s].
   Everything downstream uses only these four.

   [reach_le] is the containment of reaches in all four components: the bounds
   widen, the [OR] grows, the [AND] shrinks. Every merge moves the entry it
   touches up this order, and that is all the covering arguments need to know
   about the merges. *)
Definition reach_le (r0 r : Reach) : Prop :=
  (a_lo (rproj r) <= a_lo (rproj r0) /\ a_hi (rproj r0) <= a_hi (rproj r))
  /\ submask (a_or (rproj r0)) (a_or (rproj r)) /\ submask (a_and (rproj r)) (a_and (rproj r0)).

Lemma reach_le_refl (r : Reach) : reach_le r r.
Proof. by split; [split; lia | split; exact: submask_refl]. Qed.

Lemma reach_le_trans {r0 r1 r2 : Reach} :
  reach_le r0 r1 -> reach_le r1 r2 -> reach_le r0 r2.
Proof.
  move=> [[L1 H1] [O1 A1]] [[L2 H2] [O2 A2]].
  split; first by split; lia.
  by split; [exact: submask_trans O1 O2 | exact: submask_trans A2 A1].
Qed.

(** The join moves both of its arguments up. *)
Lemma reach_le_join_l (r0 r : Reach) : reach_le r0 (reach_join r0 r).
Proof.
  rewrite /reach_le rproj_join /agg_join /=. split; first lia.
  by split; [exact: submask_lor_l | exact: submask_land_l].
Qed.

Lemma reach_le_join_r (r0 r : Reach) : reach_le r (reach_join r0 r).
Proof.
  rewrite /reach_le rproj_join /agg_join /=. split; first lia.
  by split; [exact: submask_lor_r | exact: submask_land_r].
Qed.

(** Where an entry of the merged table can have come from. *)
Lemma In_table_add (a : BitFlags) (b r : Reach) (s : BitFlags) (t : Table) :
  In (a, b) (table_add s r t) ->
  (a = s /\ (b = r \/ exists r0, In (s, r0) t
       /\ b = reach_join r0 r))
  \/ In (a, b) t.
Proof.
  elim: t => [| [s0f r0] tl IH] /=.
  - move=> [Heq | []]. left. case: Heq => <- <-. by split; [| left].
  - case E: (flags_eqb s0f s) => Hin.
    + move: (flags_eqb_true s0f s E) => Es. move: Hin => [Heq | Htl].
      * left. case: Heq => <- <-. split; first exact Es.
        right. exists r0. by split; [rewrite Es; left |].
      * right. by right.
    + move: Hin => [Heq | Htl].
      * right. case: Heq => <- <-. by left.
      * case: (IH Htl) => [[Ha Hb] | Hr].
        -- left. split; first exact Ha. case: Hb => [Hbr | [r1 [Hin1 Hm]]].
           ++ by left.
           ++ right. exists r1. by split; [right |].
        -- right. by right.
Qed.

(** After the merge there *is* an entry at [s], and it contains [r]. *)
Lemma table_add_has (s : BitFlags) (r : Reach) (t : Table) :
  exists r'', In (s, r'') (table_add s r t) /\ reach_le r r''.
Proof.
  elim: t => [| [s0 r0] tl IH] /=.
  - exists r. by split; [left | exact: reach_le_refl].
  - case Hf: (flags_eqb s0 s).
    + move: (flags_eqb_true s0 s Hf) => <-.
      exists (reach_join r0 r). by split; [left | exact: reach_le_join_r].
    + case: IH => [r' [Hin Hle]]. exists r'. by split; [right |].
Qed.

(** The merge never drops an entry; it only widens the one at [s]. *)
Lemma table_add_preserves (s : BitFlags) (r : Reach) (t : Table) :
  forall s' r0, In (s', r0) t ->
  exists r'', In (s', r'') (table_add s r t) /\ reach_le r0 r''.
Proof.
  elim: t => [| [s0 r0] tl IH] /=; first by move=> s' ? [].
  case Hf: (flags_eqb s0 s).
  - (* head state matches: the head is merged in place, the tail is untouched *)
    move=> s' r1 [Heq | Htl].
    + case: Heq => <- <-.
      by exists (reach_join r0 r); split; [left | exact: reach_le_join_l].
    + exists r1. by split; [right | exact: reach_le_refl].
  - (* head state differs: the head is kept, the merge recurses into the tail *)
    move=> s' r1 [Heq | Htl].
    + case: Heq => <- <-. exists r0. by split; [left | exact: reach_le_refl].
    + case: (IH s' r1 Htl) => [r'' [Hin Hle]]. exists r''. by split; [right |].
Qed.

(** The merge keeps every endpoint attained, at every state — the merged one
   because [min]/[max] of two reachable values is reachable, the others because
   they are untouched. *)
Lemma table_add_attained (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (s : BitFlags) (r : Reach) (t : Table) :
  attained op w W n t ->
  Reaches op w W n s (a_lo (rproj r)) -> Reaches op w W n s (a_hi (rproj r)) ->
  attained op w W n (table_add s r t).
Proof.
  move=> Hall Hlo Hhi s' r' Hin.
  case: (In_table_add s' r' r s t Hin) => [[-> Hb] | Hold]; last exact: Hall Hold.
  case: Hb => [-> | [r0 [Hin0 ->]]]; first by split.
  have [Hlo0 Hhi0] := Hall s r0 Hin0.
  rewrite rproj_join /agg_join /=. split.
  - exact: (min_lo_of op w W n s (a_lo (rproj r0)) (a_lo (rproj r))).
  - exact: (max_hi_of op w W n s (a_hi (rproj r0)) (a_hi (rproj r))).
Qed.

(** The merge keeps every aggregate bit witnessed: a set bit of the joined
   [OR] is a set bit of one of the two parts, and a clear bit of the joined
   [AND] is clear in one of them, and either part's witness still serves. Only
   this half of the aggregate invariant survives a merge in isolation; the
   covering half is recovered at [step_dp]. *)
Lemma table_add_agg_attained (op : nat -> bool -> bool -> bool) (w : BitWin)
  (W n : nat) (s : BitFlags) (r : Reach) (t : Table) :
  agg_attained op w W n t ->
  (forall k, Z.testbit (a_or (rproj r)) k = true ->
     exists v, Reaches op w W n s v /\ Z.testbit v k = true) ->
  (forall k, Z.testbit (a_and (rproj r)) k = false ->
     exists v, Reaches op w W n s v /\ Z.testbit v k = false) ->
  agg_attained op w W n (table_add s r t).
Proof.
  move=> Hall Hor Hand s' r' Hin.
  case: (In_table_add s' r' r s t Hin) => [[-> Hb] | Hold]; last exact: Hall Hold.
  case: Hb => [-> | [r0 [Hin0 ->]]]; first by split; [exact: Hor | exact: Hand].
  have [Hor0 Hand0] := Hall s r0 Hin0.
  rewrite rproj_join /agg_join /=. split.
  - move=> k. rewrite Z.lor_spec => /orP [Hk | Hk]; [exact: Hor0 | exact: Hor].
  - move=> k. rewrite Z.land_spec. case E: (Z.testbit (a_and (rproj r0)) k) => /=.
    + move=> Hk. exact: Hand k Hk.
    + move=> _. exact: Hand0 k E.
Qed.

(** * Appending a digit is a disjoint [Z.lor].

   A prefix reached at depth [n] is a multiple of [2 ^ (W - n)]
   ([Reaches_low_bits_zero]) and the digit's place [W - 1 - n] is strictly
   below that, so no carry crosses it and the extension's bits are read off
   independently. This is the one arithmetic fact the aggregates need and the
   bounds do not. Stated on the digit as a value rather than on the [if], so
   callers never have to reduce it. *)
Lemma ext_disjoint (v d : Z) (j : nat) :
  (exists m, 0 <= m /\ v = m * 2 ^ Z.of_nat (S j)) ->
  (d = 2 ^ Z.of_nat j \/ d = 0) ->
  v + d = Z.lor v d.
Proof.
  move=> [m [Hm ->]] Hd.
  have Hno : Z.land (m * 2 ^ Z.of_nat (S j)) d = 0.
  { case: Hd => ->; last exact: Z.land_0_r.
    apply: Z.bits_inj' => k Hk. rewrite Z.land_spec Z.bits_0.
    rewrite (Z.pow2_bits_eqb _ _ (ltac:(lia) : 0 <= Z.of_nat j)).
    case E: (Z.of_nat j =? k); last by rewrite Bool.andb_false_r.
    rewrite Bool.andb_true_r. move: E => /Z.eqb_eq <-.
    apply: Z.mul_pow2_bits_low. lia. }
  by rewrite (Z.add_nocarry_lxor _ _ Hno) (Z.lxor_lor _ _ Hno).
Qed.

(** The digit is one of the two values [ext_disjoint] accepts. Stated as a
   lemma rather than a [case: b2], which the DP's callers cannot do: the digit
   is fixed by the feasibility hypothesis on the same [b2]. *)
Lemma digit_val (pv : Z) (b : bool) :
  (if b then pv else 0) = pv \/ (if b then pv else 0) = 0.
Proof. by case: b; [left | right]. Qed.

(** * [trans_pair]: one digit pair from one source entry. *)

(** It preserves the accumulator. *)
Lemma trans_pair_preserves (op : bool -> bool -> bool) (d : BitDigits)
  (s : BitFlags) (r : Reach) (pv : Z) (b2 b1 : bool) (acc : Table) :
  forall s' r0, In (s', r0) acc ->
  exists r'', In (s', r'') (trans_pair op d s r pv b2 b1 acc) /\ reach_le r0 r''.
Proof.
  move=> s' r0 Hin. rewrite /trans_pair.
  case: (three_step op s d b2 b1) => [s1 |];
    last by exists r0; split; [| exact: reach_le_refl].
  exact: table_add_preserves.
Qed.

(** It keeps every endpoint attained. *)
Lemma trans_pair_attained (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (s : BitFlags) (r : Reach) (b2 b1 : bool) (acc : Table) :
  k = (W - 1 - n)%nat ->
  attained op w W (S n) acc ->
  Reaches op w W n s (a_lo (rproj r)) -> Reaches op w W n s (a_hi (rproj r)) ->
  attained op w W (S n) (trans_pair (op k) (wdigits w k) s r (2^Z.of_nat k) b2 b1 acc).
Proof.
  move=> Hk Hacc Hlo Hhi. rewrite /trans_pair.
  case Hstep: (three_step (op k) s (wdigits w k) b2 b1) => [s1 |]; last exact Hacc.
  have [He1 He2] := Reaches_ext_of op w W n k s s1 r b2 b1 Hk Hstep Hlo Hhi.
  exact: (table_add_attained op w W (S n) s1 (ext_of (2^Z.of_nat k) b2 b1 r) acc).
Qed.

(** It keeps every aggregate bit witnessed. The [OR] gains the digit's own
   place, whose witness is any reachable value extended by the digit — the
   lower endpoint serves; every other set bit already had a witness at depth
   [n], and extending it cannot clear a bit. The [AND] side is the mirror: a
   bit clear in the extension is clear in [a_and (rproj r)] and is not the digit's, so
   the witness for it at depth [n] extends with that bit still clear. *)
Lemma trans_pair_agg_attained (op : nat -> bool -> bool -> bool) (w : BitWin)
  (W n k : nat) (s : BitFlags) (r : Reach) (b2 b1 : bool) (acc : Table) :
  k = (W - 1 - n)%nat -> (S n <= W)%nat ->
  agg_attained op w W (S n) acc ->
  Reaches op w W n s (a_lo (rproj r)) ->
  (forall i, Z.testbit (a_or (rproj r)) i = true ->
     exists v, Reaches op w W n s v /\ Z.testbit v i = true) ->
  (forall i, Z.testbit (a_and (rproj r)) i = false ->
     exists v, Reaches op w W n s v /\ Z.testbit v i = false) ->
  agg_attained op w W (S n)
    (trans_pair (op k) (wdigits w k) s r (2^Z.of_nat k) b2 b1 acc).
Proof.
  move=> Hk HnW Hacc Hlo Hor Hand. rewrite /trans_pair.
  case Hstep: (three_step (op k) s (wdigits w k) b2 b1) => [s1 |]; last exact Hacc.
  have Hk1 : (W - n = S k)%nat by lia.
  pose d := (if sel b2 b1 then 2 ^ Z.of_nat k else 0).
  have Hdc := digit_val (2 ^ Z.of_nat k) (sel b2 b1).
  (* every reachable [v] at [s] extends, and its bits survive the extension *)
  have Hext : forall v, Reaches op w W n s v ->
      Reaches op w W (S n) s1 (v + d)
      /\ forall i, 0 <= i ->
           Z.testbit (v + d) i = (Z.testbit v i || Z.testbit d i)%bool.
  { move=> v Hv. split;
      first exact: (Reaches_digit op w W n k s s1 v b2 b1 Hk Hv Hstep).
    move=> i Hi.
    have Hm := Reaches_low_bits_zero op w W n s v (ltac:(lia) : (n <= W)%nat) Hv.
    rewrite Hk1 in Hm. by rewrite (ext_disjoint v d k Hm Hdc) Z.lor_spec. }
  apply: (table_add_agg_attained op w W (S n) s1
            (ext_of (2^Z.of_nat k) b2 b1 r) acc Hacc);
    rewrite rproj_ext /agg_ext /= -/d.
  - move=> i Hi.
    have {}Hi : (Z.testbit (a_or (rproj r)) i || Z.testbit d i)%bool = true
      by rewrite -Z.lor_spec; exact: Hi.
    move: Hi => /orP [Hi | Hi].
    + have [v [Hv Hbv]] := Hor i Hi. have [HR Hb] := Hext v Hv.
      exists (v + d). split; first exact HR.
      by rewrite (Hb i (testbit_true_nonneg _ _ Hbv)) Hbv.
    + have [HR Hb] := Hext (a_lo (rproj r)) Hlo.
      exists (a_lo (rproj r) + d). split; first exact HR.
      by rewrite (Hb i (testbit_true_nonneg _ _ Hi)) Hi Bool.orb_true_r.
  - move=> i Hi.
    have {}Hi : (Z.testbit (a_and (rproj r)) i || Z.testbit d i)%bool = false
      by rewrite -Z.lor_spec; exact: Hi.
    case: (Z.le_gt_cases 0 i) => Hi0; last first.
    + have [HR _] := Hext (a_lo (rproj r)) Hlo. exists (a_lo (rproj r) + d). split; first exact HR.
      exact: Z.testbit_neg_r _ _ (ltac:(lia) : i < 0).
    + move: Hi => /Bool.orb_false_elim [Ha Hd].
      have [v [Hv Hbv]] := Hand i Ha. have [HR Hb] := Hext v Hv.
      exists (v + d). split; first exact HR. by rewrite (Hb i Hi0) Hbv Hd.
Qed.

(** When the pair is feasible, the digit-extension is recorded at the successor. *)
Lemma trans_pair_has (op : bool -> bool -> bool) (d : BitDigits) (s s1 : BitFlags)
  (r : Reach) (pv : Z) (b2 b1 : bool) (acc : Table) :
  three_step op s d b2 b1 = Some s1 ->
  exists r'', In (s1, r'') (trans_pair op d s r pv b2 b1 acc)
    /\ reach_le (ext_of pv b2 b1 r) r''.
Proof.
  move=> Hstep. rewrite /trans_pair Hstep. exact: table_add_has.
Qed.

(** * [trans_digits]: the four pairs, as four [trans_pair]s. *)

Lemma trans_digits_preserves (op : bool -> bool -> bool) (d : BitDigits)
  (s : BitFlags) (r : Reach) (pv : Z) (acc : Table) :
  forall s' r0, In (s', r0) acc ->
  exists r'', In (s', r'') (trans_digits op d s r pv acc) /\ reach_le r0 r''.
Proof.
  move=> s' r0 Hin. rewrite /trans_digits.
  case: (trans_pair_preserves op d s r pv false false acc s' r0 Hin) => [r1 [H1 K1]].
  case: (trans_pair_preserves op d s r pv false true _ s' r1 H1) => [r2 [H2 K2]].
  case: (trans_pair_preserves op d s r pv true false _ s' r2 H2) => [r3 [H3 K3]].
  case: (trans_pair_preserves op d s r pv true true _ s' r3 H3) => [r4 [H4 K4]].
  exists r4. split; first exact H4.
  exact: reach_le_trans (reach_le_trans (reach_le_trans K1 K2) K3) K4.
Qed.

Lemma trans_digits_attained (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (s : BitFlags) (r : Reach) (acc : Table) :
  k = (W - 1 - n)%nat ->
  attained op w W (S n) acc ->
  Reaches op w W n s (a_lo (rproj r)) -> Reaches op w W n s (a_hi (rproj r)) ->
  attained op w W (S n) (trans_digits (op k) (wdigits w k) s r (2^Z.of_nat k) acc).
Proof.
  move=> Hk Hacc Hlo Hhi. rewrite /trans_digits.
  by do 4! (apply: (trans_pair_attained op w W n k s r _ _ _ Hk _ Hlo Hhi)).
Qed.

Lemma trans_digits_agg_attained (op : nat -> bool -> bool -> bool) (w : BitWin)
  (W n k : nat) (s : BitFlags) (r : Reach) (acc : Table) :
  k = (W - 1 - n)%nat -> (S n <= W)%nat ->
  agg_attained op w W (S n) acc ->
  Reaches op w W n s (a_lo (rproj r)) ->
  (forall i, Z.testbit (a_or (rproj r)) i = true ->
     exists v, Reaches op w W n s v /\ Z.testbit v i = true) ->
  (forall i, Z.testbit (a_and (rproj r)) i = false ->
     exists v, Reaches op w W n s v /\ Z.testbit v i = false) ->
  agg_attained op w W (S n)
    (trans_digits (op k) (wdigits w k) s r (2^Z.of_nat k) acc).
Proof.
  move=> Hk HnW Hacc Hlo Hor Hand. rewrite /trans_digits.
  by do 4! (apply: (trans_pair_agg_attained op w W n k s r _ _ _ Hk HnW _
                      Hlo Hor Hand)).
Qed.

(** A feasible pair's digit-extension survives all four merges. *)
Lemma trans_digits_has (op : bool -> bool -> bool) (d : BitDigits)
  (s s1 : BitFlags) (r : Reach) (pv : Z) (b2 b1 : bool) (acc : Table) :
  three_step op s d b2 b1 = Some s1 ->
  exists r', In (s1, r') (trans_digits op d s r pv acc)
    /\ reach_le (ext_of pv b2 b1 r) r'.
Proof.
  move=> Hstep. rewrite /trans_digits.
  (* The pair (b2,b1) is one of the four; its own [trans_pair] records the
     extension, and every later [trans_pair] preserves it. *)
  have step := trans_pair_has op d s s1 r pv _ _ _ Hstep.
  have keep := trans_pair_preserves op d s r pv.
  case: b2 Hstep step => Hstep step; case: b1 Hstep step => Hstep step.
  - (* (true,true): the outermost pair records it; nothing runs after. *)
    case: (step (trans_pair op d s r pv true false
             (trans_pair op d s r pv false true
               (trans_pair op d s r pv false false acc)))) => [r0 [H0 K0]].
    by exists r0.
  - (* (true,false): one later pair to survive. *)
    case: (step (trans_pair op d s r pv false true
             (trans_pair op d s r pv false false acc))) => [r0 [H0 K0]].
    case: (keep true true _ s1 r0 H0) => [r1 [H1 K1]].
    exists r1. by split; [| exact: reach_le_trans K0 K1].
  - (* (false,true): two later pairs. *)
    case: (step (trans_pair op d s r pv false false acc)) => [r0 [H0 K0]].
    case: (keep true false _ s1 r0 H0) => [r1 [H1 K1]].
    case: (keep true true _ s1 r1 H1) => [r2 [H2 K2]].
    exists r2. by split; [| exact: reach_le_trans (reach_le_trans K0 K1) K2].
  - (* (false,false): the innermost pair; three later pairs. *)
    case: (step acc) => [r0 [H0 K0]].
    case: (keep false true _ s1 r0 H0) => [r1 [H1 K1]].
    case: (keep true false _ s1 r1 H1) => [r2 [H2 K2]].
    case: (keep true true _ s1 r2 H2) => [r3 [H3 K3]].
    exists r3.
    by split; [| exact: reach_le_trans
                   (reach_le_trans (reach_le_trans K0 K1) K2) K3].
Qed.

(** * [step_dp]: one DP transition over the whole table. *)

Lemma step_dp_attained (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (t : Table) :
  k = (W - 1 - n)%nat ->
  attained op w W n t -> attained op w W (S n) (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk. elim: t => [| [s r] tl IH] Hall /=; first by move=> ? ? [].
  have [Hlo Hhi] : Reaches op w W n s (a_lo (rproj r)) /\ Reaches op w W n s (a_hi (rproj r))
    by apply: Hall; left.
  apply: (trans_digits_attained op w W n k s r _ Hk) => //.
  apply: IH => s' r' Hin. by apply: Hall; right.
Qed.

Lemma step_dp_agg_attained (op : nat -> bool -> bool -> bool) (w : BitWin)
  (W n k : nat) (t : Table) :
  k = (W - 1 - n)%nat -> (S n <= W)%nat ->
  attained op w W n t -> agg_attained op w W n t ->
  agg_attained op w W (S n) (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk HnW. elim: t => [| [s r] tl IH] Hatt Hagg /=; first by move=> ? ? [].
  have Hhd : In (s, r) ((s, r) :: tl) by left.
  have [Hlo _] := Hatt s r Hhd.
  have [Hor Hand] := Hagg s r Hhd.
  apply: (trans_digits_agg_attained op w W n k s r _ Hk HnW _ Hlo Hor Hand).
  apply: IH.
  - move=> s' r' Hin. by apply: Hatt; right.
  - move=> s' r' Hin. by apply: Hagg; right.
Qed.

(** Every entry of the source table contributes, through every feasible pair,
   an entry at the successor state that contains its digit-extension. *)
Lemma step_dp_has (op : nat -> bool -> bool -> bool) (w : BitWin) (W k : nat)
  (t : Table) (s s1 : BitFlags) (r : Reach) (b2 b1 : bool) :
  In (s, r) t ->
  three_step (op k) s (wdigits w k) b2 b1 = Some s1 ->
  exists r', In (s1, r') (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t)
    /\ reach_le (ext_of (2^Z.of_nat k) b2 b1 r) r'.
Proof.
  elim: t => [| [s0 r0] tl IH] //= [Heq | Htl] Hstep.
  - (* head: its own [trans_digits] records the extension *)
    case: Heq => Hs Hr. subst s0 r0.
    exact: (trans_digits_has (op k) (wdigits w k) s s1 r _ b2 b1 _ Hstep).
  - (* tail: recorded in the accumulator, preserved by the head's merges *)
    case: (IH Htl Hstep) => [r' [Hin K]].
    case: (trans_digits_preserves (op k) (wdigits w k) s0 r0 (2^Z.of_nat k)
             (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) tl) s1 r' Hin)
      => [r'' [Hin'' K'']].
    exists r''. by split; [| exact: reach_le_trans K K''].
Qed.

(** The digit extension is a *translation*, so it carries containment: if [v]
   is inside [r], its extension is inside [r]'s extension. Stated with [pv] a
   variable — with [2 ^ Z.of_nat k] in its place [lia] gives up. *)
Lemma ext_between (pv v : Z) (b2 b1 : bool) (r : Reach) :
  a_lo (rproj r) <= v <= a_hi (rproj r) ->
  a_lo (rproj (ext_of pv b2 b1 r)) <= v + (if sel b2 b1 then pv else 0)
  /\ v + (if sel b2 b1 then pv else 0) <= a_hi (rproj (ext_of pv b2 b1 r)).
Proof. rewrite rproj_ext /agg_ext /=. case: (sel b2 b1); lia. Qed.

Lemma step_dp_covered (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (t : Table) :
  k = (W - 1 - n)%nat ->
  covered op w W n t -> covered op w W (S n) (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk Hcov s' v' Hv'.
  have [s [v [b2 [b1 [Hv [Hstep Heq]]]]]] := Reaches_inv op w W n s' v' Hv'.
  rewrite -Hk in Hstep.
  case: (Hcov s v Hv) => [r [Hin [Hl Hh]]].
  case: (step_dp_has op w W k t s s' r b2 b1 Hin Hstep) => [r' [Hin' [[Hl' Hh'] _]]].
  have [Hb1 Hb2] := ext_between (2^Z.of_nat k) v b2 b1 r (conj Hl Hh).
  exists r'. split; first exact Hin'.
  rewrite Heq -Hk.
  by split; [exact: Z.le_trans Hl' Hb1 | exact: Z.le_trans Hb2 Hh'].
Qed.

Lemma step_dp_ok (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (t : Table) :
  k = (W - 1 - n)%nat ->
  table_ok op w W n t -> table_ok op w W (S n) (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk [Ha Hc]. split.
  - exact: (step_dp_attained op w W n k t Hk).
  - exact: (step_dp_covered op w W n k t Hk).
Qed.

(** The covering half of the aggregates, recovered exactly the way [covered]
   is: invert the reached value to its predecessor, take the entry that covered
   the predecessor, and follow the entry the step records for it. Both masks
   then travel by [reach_le], since the digit joins into [v] and into both
   aggregates alike — which is what [ext_disjoint] makes true. *)
Lemma step_dp_agg_covered (op : nat -> bool -> bool -> bool) (w : BitWin)
  (W n k : nat) (t : Table) :
  k = (W - 1 - n)%nat -> (S n <= W)%nat ->
  agg_covered op w W n t ->
  agg_covered op w W (S n) (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk HnW Hcov s' v' Hv'.
  have [s [v [b2 [b1 [Hv [Hstep Heq]]]]]] := Reaches_inv op w W n s' v' Hv'.
  rewrite -Hk in Hstep. rewrite -Hk in Heq.
  have [r [Hin [Ho Ha]]] := Hcov s v Hv.
  have [r' [Hin' [_ [Ho' Ha']]]] :=
    step_dp_has op w W k t s s' r b2 b1 Hin Hstep.
  exists r'. split; first exact Hin'.
  pose d := (if sel b2 b1 then 2 ^ Z.of_nat k else 0).
  have Hdc := digit_val (2 ^ Z.of_nat k) (sel b2 b1).
  move: Ho' Ha'. rewrite rproj_ext /agg_ext /= -/d => Ho' Ha'.
  have Hk1 : (W - n = S k)%nat by lia.
  have Hm := Reaches_low_bits_zero op w W n s v (ltac:(lia) : (n <= W)%nat) Hv.
  rewrite Hk1 in Hm.
  have Hv'E : v' = Z.lor v d.
  { rewrite Heq. exact: (ext_disjoint v d k Hm Hdc). }
  rewrite Hv'E. split.
  - apply: submask_trans _ Ho'.
    exact: submask_lor_mono Ho (submask_refl d).
  - apply: submask_trans Ha' _.
    exact: submask_lor_mono Ha (submask_refl d).
Qed.

(** One DP step preserves the four-component invariant. *)
Lemma step_dp_ok4 (op : nat -> bool -> bool -> bool) (w : BitWin) (W n k : nat)
  (t : Table) :
  k = (W - 1 - n)%nat -> (S n <= W)%nat ->
  table_ok4 op w W n t ->
  table_ok4 op w W (S n) (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk HnW [[Ha Hc] [Hagg Hacov]].
  split; first exact: (step_dp_ok op w W n k t Hk (conj Ha Hc)).
  split.
  - exact: (step_dp_agg_attained op w W n k t Hk HnW Ha Hagg).
  - exact: (step_dp_agg_covered op w W n k t Hk HnW Hacov).
Qed.

(** * [dp_fold]: the [W] digits, high to low.

   [dp_fold op m w t] consumes bits [m-1 .. 0]. Started at [m = W] on a table
   that is [table_ok] at depth [0], it ends [table_ok] at depth [W]. The
   induction runs on [m] with the depth [W - m], which is exactly the bit index
   bookkeeping [Reaches] uses: the step at [dp_fold op (S m)] consumes bit [m], and
   [m = W - 1 - (W - S m)] whenever [S m <= W]. *)
(** One step of the DP, with the threaded place value presented at the index's
   own [2 ^ Z.of_nat k]. This is what [/=] did before [dp_scan] carried it. *)
Lemma dp_fold_S (op : nat -> bool -> bool -> bool) (k : nat) (w : BitWin)
  (t : Table) :
  dp_fold op (S k) w t
  = match t with
    | nil => nil
    | _ :: _ => dp_fold op k w (step_dp (op k) (wdigits w k) (2 ^ Z.of_nat k) t)
    end.
Proof. by rewrite /dp_fold /pow2_nat -[2 ^ Z.of_nat k]pow2_of_nat_div2. Qed.

Lemma dp_fold_ok (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) :
  forall m t, (m <= W)%nat ->
  table_ok op w W (W - m) t -> table_ok op w W W (dp_fold op m w t).
Proof.
  elim=> [| m IH] t Hle Hok.
  - by rewrite Nat.sub_0_r in Hok.
  - rewrite dp_fold_S; case: t Hok => [| e tl] Hok.
    + (* The table is empty, so nothing reaches depth [W - S m] and a fortiori
         nothing reaches depth [W]: the empty table is already right for every
         remaining bit. *)
      case: Hok => _ Hcov0; split; first by move=> s r [].
      move=> s v Hv.
      have [s' [v' Hv']] :=
        Reaches_prefix op w W W (W - S m) s v (Nat.le_sub_l W (S m)) Hv.
      by case: (Hcov0 s' v' Hv') => [r [[] _]].
    + apply: IH; first lia.
      have -> : (W - m = S (W - S m))%nat by lia.
      apply: (step_dp_ok op w W (W - S m) m (e :: tl)); last exact Hok. lia.
Qed.

(** The same fold, carrying all four components. The empty-table case is the
   same argument twice over: nothing reaches the depth the table has emptied
   at, so nothing reaches [W], and every clause quantified over reachable
   values is vacuous. *)
Lemma dp_fold_ok4 (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) :
  forall m t, (m <= W)%nat ->
  table_ok4 op w W (W - m) t -> table_ok4 op w W W (dp_fold op m w t).
Proof.
  elim=> [| m IH] t Hle Hok.
  - by rewrite Nat.sub_0_r in Hok.
  - rewrite dp_fold_S; case: t Hok => [| e tl] Hok.
    + case: Hok => [[_ Hcov0] _].
      have Hnone : forall s v, ~ Reaches op w W W s v.
      { move=> s v Hv.
        have [s' [v' Hv']] :=
          Reaches_prefix op w W W (W - S m) s v (Nat.le_sub_l W (S m)) Hv.
        by case: (Hcov0 s' v' Hv') => [r [[] _]]. }
      split; last split.
      * by split; [move=> s r [] | move=> s v /Hnone []].
      * by move=> s r [].
      * by move=> s v /Hnone [].
    + apply: IH; first lia.
      have -> : (W - m = S (W - S m))%nat by lia.
      apply: (step_dp_ok4 op w W (W - S m) m (e :: tl)); [lia | lia | exact Hok].
Qed.

(** * [reach_extremes]: the global min, max, OR and AND over the terminal states. *)

(** Emptiness: [None] exactly when the table is empty. *)
Lemma reach_extremes_none (t : Table) : reach_extremes t = None -> t = nil.
Proof.
  case: t => [| [s0 r0] tl] //= H.
  destruct (reach_extremes tl) as [q |] eqn:E.
  discriminate H.
  discriminate H.
Qed.

(** Soundness and attainment of the four reported aggregates, in one induction
    over the table. The two extremes are attained by two *different* entries in
    general — of two singleton entries neither spans both — so [min] and [max]
    get an existential each. Every component's proof stays [min]/[max]/[lor]/
    [land] algebra; the record's projections are read directly, no injection
    anywhere. *)
Lemma reach_extremes_ok (t : Table) (qF : Result) :
  reach_extremes t = Some qF ->
  (forall s r, In (s, r) t -> a_lo (qproj qF) <= a_lo (rproj r) /\ a_hi (rproj r) <= a_hi (qproj qF))
  /\ (exists s r, In (s, r) t /\ a_lo (qproj qF) = a_lo (rproj r))
  /\ (exists s r, In (s, r) t /\ a_hi (qproj qF) = a_hi (rproj r))
  /\ (forall s r, In (s, r) t ->
        submask (a_or (rproj r)) (a_or (qproj qF)) /\ submask (a_and (qproj qF)) (a_and (rproj r)))
  /\ (forall k, Z.testbit (a_or (qproj qF)) k = true ->
        exists s r, In (s, r) t /\ Z.testbit (a_or (rproj r)) k = true)
  /\ (forall k, Z.testbit (a_and (qproj qF)) k = false ->
        exists s r, In (s, r) t /\ Z.testbit (a_and (rproj r)) k = false).
Proof.
  move: qF. elim: t => [| [s0 r0] tl IH] qF /=; first by [].
  destruct (reach_extremes tl) as [p |] eqn:E; move=> [<-].
  - have [Hb [[sa [ra [Hina Hla]]] [[sb [rb [Hinb Hhb]]] [Hag [Hwo Hwa]]]]] :=
      IH p erefl.
    rewrite qproj_join !qproj_of /agg_join /=.
    split; last split; last split; last split.
    + move=> s r [[_ <-] | Hin]; first lia.
      have [H1 H2] := Hb _ _ Hin. lia.
    + case: (Z.le_gt_cases (a_lo (rproj r0)) (a_lo (qproj p))) => H.
      * exists s0, r0. split; [by left | lia].
      * exists sa, ra. split; [by right | lia].
    + case: (Z.le_gt_cases (a_hi (rproj r0)) (a_hi (qproj p))) => H.
      * exists sb, rb. split; [by right | lia].
      * exists s0, r0. split; [by left | lia].
    + move=> s r [[_ <-] | Hin].
      * by split; [exact: submask_lor_l | exact: submask_land_l].
      * have [H1 H2] := Hag _ _ Hin. split.
        -- exact: submask_trans H1 (submask_lor_r _ _).
        -- exact: submask_trans (submask_land_r _ _) H2.
    + split.
      * move=> k. rewrite Z.lor_spec => /orP [Hk | Hk].
        -- by exists s0, r0; split; [left |].
        -- have [s [r [Hin Hr]]] := Hwo k Hk. by exists s, r; split; [right |].
      * move=> k. rewrite Z.land_spec. case Ek: (Z.testbit (a_and (rproj r0)) k) => /=.
        -- move=> Hk. have [s [r [Hin Hr]]] := Hwa k Hk.
           by exists s, r; split; [right |].
        -- move=> _. by exists s0, r0; split; [left |].
  - move: (reach_extremes_none _ E) => ->. rewrite !qproj_of /=.
    split; last split; last split; last split.
    + by move=> s r [[_ <-] | []]; lia.
    + by exists s0, r0; split; [left |].
    + by exists s0, r0; split; [left |].
    + by move=> s r [[_ <-] | []]; split; exact: submask_refl.
    + split.
      * by move=> k Hk; exists s0, r0; split; [left |].
      * by move=> k Hk; exists s0, r0; split; [left |].
Qed.

(** * The specification of the executable core, on the DP's own terms.

   [bitop_backward] returns [Some (lo, hi)] exactly when some prefix of this
   side's operand is reachable at depth [W], and then [lo] and [hi] are
   reachable and bracket every reachable value. In other words it returns the
   *exact* extremes of

       { v | exists s, Reaches op w W W s v }

   which is the hull of the set of feasible values of that operand once the
   bridge from [Reaches] to integers (below) is in place. *)
Theorem bitop_backward_extremes
  (op : nat -> bool -> bool -> bool) (W : nat) (w : BitWin) (lo hi : Z) :
  bitop_backward op W w = Some (lo, hi) ->
  (exists s, Reaches op w W W s lo) /\ (exists s, Reaches op w W W s hi)
  /\ (forall s v, Reaches op w W W s v -> lo <= v <= hi).
Proof.
  rewrite /bitop_backward /bitop_backward_full.
  have [Hatt Hcov] : table_ok op w W W
      (dp_fold op W w dp_init).
  { apply: (dp_fold_ok op w W W); first lia.
    rewrite Nat.sub_diag. exact: table_ok_init. }
  destruct (reach_extremes (dp_fold op W w dp_init)) as [q |] eqn:E;
    last by [].
  move=> [<- <-].
  have [Hb [[sa [ra [Hina Hla]]] [[sb [rb [Hinb Hhb]]] _]]] :=
    reach_extremes_ok _ _ E.
  split; last split.
  - exists sa. rewrite Hla. exact: (proj1 (Hatt _ _ Hina)).
  - exists sb. rewrite Hhb. exact: (proj2 (Hatt _ _ Hinb)).
  - move=> s v Hv. case: (Hcov s v Hv) => [r [Hin [Hl Hh]]].
    have [H1 H2] := Hb s r Hin. lia.
Qed.

(** And [None] means nothing is reachable at all. *)
Theorem bitop_backward_none
  (op : nat -> bool -> bool -> bool) (W : nat) (w : BitWin) :
  bitop_backward op W w = None -> forall s v, ~ Reaches op w W W s v.
Proof.
  rewrite /bitop_backward /bitop_backward_full.
  have [_ Hcov] : table_ok op w W W
      (dp_fold op W w dp_init).
  { apply: (dp_fold_ok op w W W); first lia.
    rewrite Nat.sub_diag. exact: table_ok_init. }
  destruct (reach_extremes (dp_fold op W w dp_init)) as [q |] eqn:E;
    first by [].
  move=> _ s v Hv. case: (Hcov s v Hv) => [r [Hin _]].
  by rewrite (reach_extremes_none _ E) in Hin.
Qed.

(** * The aggregates, on the DP's own terms.

   [bitop_backward_full] reads the same table as [bitop_backward], with all
   four fields of this side instead of two, and the masks are the [OR] and the
   [AND] of the very set the bounds bracket. Both halves of [masks_of] cross
   the two layers of the invariant: the bound half goes [agg_covered] then
   [reach_extremes_ok], the witness half goes [reach_extremes_ok] then
   [agg_attained]. *)
Theorem bitop_backward_full_aggregates
  (op : nat -> bool -> bool -> bool) (W : nat) (w : BitWin) (q : Result) :
  bitop_backward_full op W w = Some q ->
  masks_of (fun v => exists s, Reaches op w W W s v) (qproj q).
Proof.
  rewrite /bitop_backward_full.
  have [_ [Hagg Hcov]] : table_ok4 op w W W
      (dp_fold op W w dp_init).
  { apply: (dp_fold_ok4 op w W W); first lia.
    rewrite Nat.sub_diag. exact: table_ok4_init. }
  move=> Hres.
  have [_ [_ [_ [Hag [Hwo Hwa]]]]] := reach_extremes_ok _ _ Hres.
  split; last split; last split.
  - move=> v [s Hv]. have [r [Hin [Ho _]]] := Hcov s v Hv.
    exact: submask_trans Ho (proj1 (Hag s r Hin)).
  - move=> k Hk. have [s [r [Hin Hr]]] := Hwo k Hk.
    have [v [Hv Hbv]] := proj1 (Hagg s r Hin) k Hr.
    by exists v; split; [exists s |].
  - move=> v [s Hv]. have [r [Hin [_ Ha]]] := Hcov s v Hv.
    exact: submask_trans (proj2 (Hag s r Hin)) Ha.
  - move=> k Hk. have [s [r [Hin Hr]]] := Hwa k Hk.
    have [v [Hv Hbv]] := proj2 (Hagg s r Hin) k Hr.
    by exists v; split; [exists s |].
Qed.

(** The two entry points read the same table: the bounds pair is the
   projection of the eight-field result. *)
Lemma bitop_backward_fullE (op : nat -> bool -> bool -> bool) (W : nat)
  (w : BitWin) (q : Result) :
  bitop_backward_full op W w = Some q ->
  bitop_backward op W w = Some (a_lo (qproj q), a_hi (qproj q)).
Proof. rewrite /bitop_backward. by move=> ->. Qed.

(** * The bridge: from the automaton's flags to actual integers.

   Everything above is about [Reaches], a relation on flag states and prefix values.
   This section says what the flags *mean*.

   Write [pre k x] for [x / 2^k], the value of the bits of [x] at position [k]
   and above — the "prefix" the automaton has consumed once it is about to read
   bit [k]. The whole correspondence is one identity,

       pre k x = 2 * pre (S k) x + bit x k                      ([pre_S])

   plus the observation that [one_step] is exactly the guard that keeps the
   prefix between the bounds' prefixes:

       accepted at bit k  <->  pre k lo <= pre k x <= pre k hi

   and that the two flags it carries are the two equality tests

       el = (pre k x =? pre k lo)      eh = (pre k x =? pre k hi).

   At [k = 0] the prefix is the number itself, so acceptance all the way down
   is [lo <= x <= hi]. No bit-level reasoning beyond [pre_S] is needed. *)

Definition pre (k : nat) (x : Z) : Z := x / 2 ^ Z.of_nat k.

Lemma pow2_pos (k : nat) : 0 < 2 ^ Z.of_nat k.
Proof. apply: Z.pow_pos_nonneg; lia. Qed.

Lemma pre_0 (x : Z) : pre 0 x = x.
Proof. by rewrite /pre /= Z.div_1_r. Qed.

(** The recurrence that drives everything: one more bit consumed doubles the
   prefix and appends the bit. *)
Lemma pre_S (k : nat) (x : Z) :
  pre k x = 2 * pre (S k) x + (if testbit_nat x k then 1 else 0).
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
  rewrite /pre Hdd Hbit -Z.div2_div. exact: Z.div2_odd.
Qed.

(** Above the window every prefix is [0], which is where the automaton starts. *)
Lemma pre_top (W : nat) (x : Z) : 0 <= x < 2 ^ Z.of_nat W -> pre W x = 0.
Proof. move=> [H1 H2]. by rewrite /pre Z.div_small. Qed.

(** Division is monotone, so a number inside the bounds has its prefix inside
   the bounds' prefixes, at every level. *)
Lemma pre_mono (k : nat) (x y : Z) : x <= y -> pre k x <= pre k y.
Proof.
  move=> H. rewrite /pre. apply: Z.div_le_mono; [exact: pow2_pos | exact H].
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
Lemma step_lower (L P : Z) (lb b : bool) : L <= P ->
  (2*L + (if lb then 1 else 0) <=? 2*P + (if b then 1 else 0))
  = negb ((P =? L) && negb b && lb).
Proof.
  move=> HLP. case: (Z.eqb_spec P L) => [->|Hne];
    case: lb; case: b; cbn [negb andb];
    case: Z.leb_spec0 => Hc; first [by [] | lia].
Qed.

(** Dually for the upper bound and [one_step]'s second rejection clause. *)
Lemma step_upper (H P : Z) (hb b : bool) : P <= H ->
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
Lemma step_flag (A P : Z) (ab b : bool) :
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
  by case: ((P =? L) && negb b && lb); case: ((P =? H) && b && negb hb).
Qed.

(** The instance for the prefixes of an actual number. *)
Lemma one_step_char (lo hi x : Z) (k : nat) :
  pre (S k) lo <= pre (S k) x -> pre (S k) x <= pre (S k) hi ->
  if (pre k lo <=? pre k x) && (pre k x <=? pre k hi)
  then one_step (pre (S k) x =? pre (S k) lo) (pre (S k) x =? pre (S k) hi)
                (testbit_nat lo k) (testbit_nat hi k) (testbit_nat x k)
       = Some (pre k x =? pre k lo, pre k x =? pre k hi)
  else one_step (pre (S k) x =? pre (S k) lo) (pre (S k) x =? pre (S k) hi)
                (testbit_nat lo k) (testbit_nat hi k) (testbit_nat x k)
       = None.
Proof.
  move=> HL HH.
  by rewrite (pre_S k lo) (pre_S k hi) (pre_S k x); apply: one_step_abs.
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
  one_step (pre (S k) x =? pre (S k) lo) (pre (S k) x =? pre (S k) hi)
           (testbit_nat lo k) (testbit_nat hi k) (testbit_nat x k)
  = Some (pre k x =? pre k lo, pre k x =? pre k hi).
Proof.
  move=> H1 H2.
  have HL : pre (S k) lo <= pre (S k) x := pre_mono (S k) _ _ H1.
  have HH : pre (S k) x <= pre (S k) hi := pre_mono (S k) _ _ H2.
  have E1 : (pre k lo <=? pre k x) = true.
  { apply: (proj2 (Z.leb_le _ _)). exact: pre_mono. }
  have E2 : (pre k x <=? pre k hi) = true.
  { apply: (proj2 (Z.leb_le _ _)). exact: pre_mono. }
  have := one_step_char lo hi x k HL HH. by rewrite E1 E2.
Qed.

(** * The three numbers at once. *)

(** The flag state a triple of *prefixes* occupies at level [k]: each flag is
   the test "my prefix equals that bound's prefix". *)
Definition pre_flags (w : BitWin) (k : nat) (p2 p1 p0 : Z) : BitFlags :=
  {| f2_lo := p2 =? pre k (w_lo2 w); f2_hi := p2 =? pre k (w_hi2 w);
     f1_lo := p1 =? pre k (w_lo1 w); f1_hi := p1 =? pre k (w_hi1 w);
     f0_lo := p0 =? pre k (w_lo0 w); f0_hi := p0 =? pre k (w_hi0 w) |}.

(** The flag state a triple of numbers occupies at level [k]. *)
Definition flags_at (w : BitWin) (k : nat) (x2 x1 x0 : Z) : BitFlags :=
  pre_flags w k (pre k x2) (pre k x1) (pre k x0).

(** The triple lies in the window's three intervals. *)
Definition in_win (w : BitWin) (x2 x1 x0 : Z) : Prop :=
  w_lo2 w <= x2 <= w_hi2 w /\ w_lo1 w <= x1 <= w_hi1 w /\ w_lo0 w <= x0 <= w_hi0 w.

(** * The known-bits half of the window.

   Where the interval bounds need the tight-prefix flags — they relate a digit
   to every digit above it — the masks constrain each position on its own. So
   they never appear in [BitFlags], never appear in the DP layer, and enter the
   bridge as one extra conjunct that the induction carries along untouched. *)

(** Three digits at one position, against the three mask pairs. *)
Definition kb_digit (w : BitWin) (k : nat) (b2 b1 b0 : bool) : bool :=
  digit_ok (testbit_nat (w_may2 w) k) (testbit_nat (w_mst2 w) k) b2
  && digit_ok (testbit_nat (w_may1 w) k) (testbit_nat (w_mst1 w) k) b1
  && digit_ok (testbit_nat (w_may0 w) k) (testbit_nat (w_mst0 w) k) b0.

(** A triple of numbers, read at position [k]. *)
Definition kb_at (w : BitWin) (k : nat) (x2 x1 x0 : Z) : bool :=
  kb_digit w k (testbit_nat x2 k) (testbit_nat x1 k) (testbit_nat x0 k).

(** ... at every position of the window. *)
Definition win_kb (W : nat) (w : BitWin) (x2 x1 x0 : Z) : Prop :=
  forall k, (k < W)%nat -> kb_at w k x2 x1 x0 = true.

(** Every bound of the window is a [W]-bit non-negative number. This is what the
   sign / [Top] layer above will have to establish by truncation; the DP itself
   never looks outside the window. *)
Definition win_fits (w : BitWin) (W : nat) : Prop :=
  0 <= w_lo2 w < 2 ^ Z.of_nat W /\ 0 <= w_hi2 w < 2 ^ Z.of_nat W /\
  0 <= w_lo1 w < 2 ^ Z.of_nat W /\ 0 <= w_hi1 w < 2 ^ Z.of_nat W /\
  0 <= w_lo0 w < 2 ^ Z.of_nat W /\ 0 <= w_hi0 w < 2 ^ Z.of_nat W.

(** One transition of the automaton, on a triple that really satisfies the
   constraint at this bit: it always succeeds, and lands on the triple's own
   flag state one level down. *)
Lemma three_step_in (op : nat -> bool -> bool -> bool) (w : BitWin) (k : nat)
  (x2 x1 x0 : Z) :
  in_win w x2 x1 x0 ->
  kb_at w k x2 x1 x0 = true ->
  testbit_nat x0 k = op k (testbit_nat x2 k) (testbit_nat x1 k) ->
  three_step (op k) (flags_at w (S k) x2 x1 x0) (wdigits w k) (testbit_nat x2 k) (testbit_nat x1 k)
  = Some (flags_at w k x2 x1 x0).
Proof.
  move=> [[L2 H2] [[L1 H1] [L0 H0]]] Hkb Hbit.
  move: Hkb. rewrite /kb_at /kb_digit /three_step /flags_at /pre_flags /wdigits /=.
  rewrite -Hbit => ->.
  rewrite (one_step_in _ _ _ k L2 H2) (one_step_in _ _ _ k L1 H1).
  by rewrite (one_step_in _ _ _ k L0 H0).
Qed.

(** A prefix is non-negative, which the place value gives at once. *)
Corollary Reaches_ge0 (op : nat -> bool -> bool -> bool) (w : BitWin) (W n : nat)
  (s : BitFlags) (v : Z) : (n <= W)%nat -> Reaches op w W n s v -> 0 <= v.
Proof.
  move=> Hle HR. have [m [Hm0 ->]] := Reaches_low_bits_zero op w W n s v Hle HR.
  have := pow2_pos (W - n). nia.
Qed.

(** * Soundness of the DP: every genuine solution is reachable.

   The prefix of this side's operand at level [k], scaled back to its place, is
   exactly the value the DP accumulates after consuming [W - k] bits. *)
Theorem Reaches_of_window (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat)
  (c2 c1 c0 : Z) :
  win_fits w W ->
  in_win w c2 c1 c0 ->
  win_kb W w c2 c1 c0 ->
  0 <= c2 < 2 ^ Z.of_nat W ->
  0 <= c1 < 2 ^ Z.of_nat W ->
  0 <= c0 < 2 ^ Z.of_nat W ->
  (forall k, (k < W)%nat -> testbit_nat c0 k = op k (testbit_nat c2 k) (testbit_nat c1 k)) ->
  forall n, (n <= W)%nat ->
    Reaches op w W n (flags_at w (W - n) c2 c1 c0)
      (pre (W - n) (selZ c2 c1) * 2 ^ Z.of_nat (W - n)).
Proof.
  move=> Hfit Hin Hkb Hc2 Hc1 Hc0 Hbits.
  move: Hfit => [F1 [F2 [F3 [F4 [F5 F6]]]]].
  have Hcs : 0 <= selZ c2 c1 < 2 ^ Z.of_nat W by case: (selZ_cases c2 c1) => ->.
  elim=> [_ | n IH Hle].
  - (* depth 0: every prefix above the window is 0, so the state is the
       initial one and the accumulated value is 0. *)
    rewrite Nat.sub_0_r /flags_at /pre_flags.
    have E : forall x, 0 <= x < 2 ^ Z.of_nat W -> pre W x = 0 := pre_top W.
    rewrite !E // Z.mul_0_l. by apply: Reaches0.
  - (* depth S n: one more bit, at index [W - S n]. *)
    have Hn : (n < W)%nat by lia.
    set k := (W - S n)%nat.
    have Hk1 : (W - n = S k)%nat by rewrite /k; lia.
    have Hk2 : (W - 1 - n = k)%nat by rewrite /k; lia.
    have IHn := IH (ltac:(lia) : (n <= W)%nat).
    rewrite Hk1 in IHn.
    apply: (ReachesS op w W n (flags_at w (S k) c2 c1 c0) (flags_at w k c2 c1 c0)
              _ _ (testbit_nat c2 k) (testbit_nat c1 k) IHn).
    + rewrite Hk2. apply: three_step_in; first exact Hin.
      * apply: Hkb. rewrite /k; lia.
      * apply: Hbits. rewrite /k; lia.
    + rewrite Hk2 (pre_S k (selZ c2 c1)) pow2_S -sel_bit.
      case: (sel (testbit_nat c2 k) (testbit_nat c1 k)); lia.
Qed.

(** * Completeness of the DP: every reachable value is a genuine solution.

   Read backwards, one transition says: the extended prefixes are still inside
   the bounds' prefixes, and the successor state is their flag state. *)
Lemma three_step_inv (op : nat -> bool -> bool -> bool) (w : BitWin) (k : nat)
  (p2 p1 p0 : Z) (b2 b1 : bool) (s' : BitFlags) :
  pre (S k) (w_lo2 w) <= p2 <= pre (S k) (w_hi2 w) ->
  pre (S k) (w_lo1 w) <= p1 <= pre (S k) (w_hi1 w) ->
  pre (S k) (w_lo0 w) <= p0 <= pre (S k) (w_hi0 w) ->
  three_step (op k) (pre_flags w (S k) p2 p1 p0) (wdigits w k) b2 b1 = Some s' ->
  kb_digit w k b2 b1 (op k b2 b1) = true
  /\ pre k (w_lo2 w) <= 2*p2 + (if b2 then 1 else 0) <= pre k (w_hi2 w)
  /\ pre k (w_lo1 w) <= 2*p1 + (if b1 then 1 else 0) <= pre k (w_hi1 w)
  /\ pre k (w_lo0 w) <= 2*p0 + (if op k b2 b1 then 1 else 0) <= pre k (w_hi0 w)
  /\ s' = pre_flags w k (2*p2 + (if b2 then 1 else 0))
                        (2*p1 + (if b1 then 1 else 0))
                        (2*p0 + (if op k b2 b1 then 1 else 0)).
Proof.
  move=> [L2 H2] [L1 H1] [L0 H0].
  rewrite /three_step /pre_flags /wdigits /=.
  (* The known-bits guard must have passed, which is the first conclusion. *)
  case Hg: (digit_ok (testbit_nat (w_may2 w) k) (testbit_nat (w_mst2 w) k) b2
            && digit_ok (testbit_nat (w_may1 w) k) (testbit_nat (w_mst1 w) k) b1
            && digit_ok (testbit_nat (w_may0 w) k) (testbit_nat (w_mst0 w) k) (op k b2 b1)) => //=.
  case E2: (one_step (p2 =? pre (S k) (w_lo2 w)) (p2 =? pre (S k) (w_hi2 w))
              (testbit_nat (w_lo2 w) k) (testbit_nat (w_hi2 w) k) b2) => [[e2 h2] |] //.
  case E1: (one_step (p1 =? pre (S k) (w_lo1 w)) (p1 =? pre (S k) (w_hi1 w))
              (testbit_nat (w_lo1 w) k) (testbit_nat (w_hi1 w) k) b1) => [[e1 h1] |] //.
  case E0: (one_step (p0 =? pre (S k) (w_lo0 w)) (p0 =? pre (S k) (w_hi0 w))
              (testbit_nat (w_lo0 w) k) (testbit_nat (w_hi0 w) k) (op k b2 b1)) => [[e0 h0] |] //.
  move=> [] Hs.
  have [A2 [B2 [C2 D2]]] := one_step_inv _ _ _ _ _ _ _ _ L2 H2 E2.
  have [A1 [B1 [C1 D1]]] := one_step_inv _ _ _ _ _ _ _ _ L1 H1 E1.
  have [A0 [B0 [C0 D0]]] := one_step_inv _ _ _ _ _ _ _ _ L0 H0 E0.
  rewrite -(pre_S k (w_lo2 w)) -(pre_S k (w_hi2 w)) in A2 B2 C2 D2.
  rewrite -(pre_S k (w_lo1 w)) -(pre_S k (w_hi1 w)) in A1 B1 C1 D1.
  rewrite -(pre_S k (w_lo0 w)) -(pre_S k (w_hi0 w)) in A0 B0 C0 D0.
  split; first by rewrite /kb_digit.
  split; [done | split; [done | split; [done |]]].
  by rewrite -Hs C2 D2 C1 D1 C0 D0.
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

(** The main completeness statement. At depth [n] the DP's state and value come
   from a triple of prefixes that is inside the bounds' prefixes, whose bottom
   [n] digits satisfy the constraint, and whose bottom [n] digits are consistent
   with the three masks. At [n = W] the prefixes are the numbers themselves.

   Bit [j] of a level-[k] prefix is bit [k + j] of the number, which is why the
   mask conjunct is read at [W - n + j]. *)
Theorem Reaches_witness (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) :
  win_fits w W ->
  forall n s v, (n <= W)%nat -> Reaches op w W n s v ->
  exists p2 p1 p0 : Z,
    v = selZ p2 p1 * 2 ^ Z.of_nat (W - n)
    /\ s = pre_flags w (W - n) p2 p1 p0
    /\ pre (W - n) (w_lo2 w) <= p2 <= pre (W - n) (w_hi2 w)
    /\ pre (W - n) (w_lo1 w) <= p1 <= pre (W - n) (w_hi1 w)
    /\ pre (W - n) (w_lo0 w) <= p0 <= pre (W - n) (w_hi0 w)
    /\ (forall j, (j < n)%nat ->
          testbit_nat p0 j = op (W - n + j)%nat (testbit_nat p2 j) (testbit_nat p1 j))
    /\ (forall j, (j < n)%nat ->
          kb_digit w (W - n + j) (testbit_nat p2 j) (testbit_nat p1 j) (testbit_nat p0 j) = true).
Proof.
  move=> Hfit. move: (Hfit) => [F1 [F2 [F3 [F4 [F5 F6]]]]].
  elim=> [| n IH] s v Hle HR.
  - (* depth 0: all six bound prefixes are 0 above the window, so the initial
       state is the flag state of the all-zero prefix triple. Both digit
       conjuncts are vacuous. *)
    have [Hs Hv] := Reaches_O op w W s v HR.
    have E : forall x, 0 <= x < 2 ^ Z.of_nat W -> pre W x = 0 := pre_top W.
    exists 0, 0, 0. rewrite Nat.sub_0_r Hs Hv /pre_flags !E //.
    split; first by rewrite selZ_00 Z.mul_0_l.
    by split; [| split; [| split; [| split; [| split; move=> j; lia]]]].
  - (* depth S n: peel one transition and append one digit to each prefix. *)
    have Hn : (n < W)%nat by lia.
    set k := (W - S n)%nat.
    have Hk1 : (W - n = S k)%nat by rewrite /k; lia.
    have Hk2 : (W - 1 - n = k)%nat by rewrite /k; lia.
    have [s0 [v0 [b2 [b1 [HR0 [Hstep Hv]]]]]] := Reaches_inv op w W n s v HR.
    have [p2 [p1 [p0 [Hv0 [Hs0 [G2 [G1 [G0 [Gb Gkb]]]]]]]]] :=
      IH s0 v0 (ltac:(lia) : (n <= W)%nat) HR0.
    rewrite Hk1 in Hv0 Hs0 G2 G1 G0.
    rewrite Hk2 Hs0 in Hstep.
    have [Hkb [A2 [A1 [A0 Hs']]]] :=
      three_step_inv op w k p2 p1 p0 b2 b1 s G2 G1 G0 Hstep.
    exists (2*p2 + (if b2 then 1 else 0)), (2*p1 + (if b1 then 1 else 0)),
           (2*p0 + (if op k b2 b1 then 1 else 0)).
    split.
    + rewrite Hv Hv0 Hk2 selZ_double pow2_S. by destruct (sel b2 b1); ring.
    + split; first exact Hs'.
      split; first exact A2. split; first exact A1. split; first exact A0.
      split.
      * case=> [_ | j Hj].
        -- rewrite !bitw_double_0.
           by have -> : (k + 0 = k)%nat by lia.
        -- rewrite !bitw_double_S.
           have -> : (k + S j = W - n + j)%nat by rewrite Hk1 /k; lia.
           apply: Gb. lia.
      * case=> [_ | j Hj].
        -- rewrite !bitw_double_0.
           have -> : (k + 0 = k)%nat by lia.
           exact Hkb.
        -- rewrite !bitw_double_S.
           have -> : (k + S j = W - n + j)%nat by rewrite Hk1 /k; lia.
           apply: Gkb. lia.
Qed.

(** * The two directions, together.

   At depth [W] the level is [0], where a prefix *is* the number ([pre_0]). So
   the reachable values at full depth are exactly the feasible values of this
   side's operand. The triple is existentially quantified in full — the side
   reads its own component off it with [selZ] — which is what makes the
   statement, and everything above it, symmetric in the two operands. *)
Theorem Reaches_full_iff (op : nat -> bool -> bool -> bool) (w : BitWin) (W : nat) (v : Z) :
  win_fits w W ->
  ((exists s, Reaches op w W W s v)
   <-> (exists c2 c1 c0, in_win w c2 c1 c0 /\ win_kb W w c2 c1 c0
          /\ (forall j, (j < W)%nat ->
                testbit_nat c0 j = op j (testbit_nat c2 j) (testbit_nat c1 j))
          /\ v = selZ c2 c1)).
Proof.
  move=> Hfit. move: (Hfit) => [F1 [F2 [F3 [F4 [F5 F6]]]]].
  have E0 : 2 ^ Z.of_nat 0 = 1 by [].
  split.
  - move=> [s HR].
    have [p2 [p1 [p0 [Hv [Hs [G2 [G1 [G0 [Gb Gkb]]]]]]]]] :=
      Reaches_witness op w W Hfit W s v (Nat.le_refl W) HR.
    rewrite Nat.sub_diag !pre_0 E0 Z.mul_1_r in Hv G2 G1 G0.
    rewrite Nat.sub_diag in Gkb Gb.
    exists p2, p1, p0.
    split; first by split; [| split].
    split.
    + move=> j Hj. rewrite /kb_at. have := Gkb j Hj. by rewrite Nat.add_0_l.
    + split; last exact Hv.
      move=> j Hj. have := Gb j Hj. by rewrite Nat.add_0_l.
  - move=> [c2 [c1 [c0 [Hin [Hkb [Hbits Hv]]]]]].
    have [[L2 H2] [[L1 H1] [L0 H0]]] := Hin.
    have Hv2 : 0 <= c2 < 2 ^ Z.of_nat W by lia.
    have Hv1 : 0 <= c1 < 2 ^ Z.of_nat W by lia.
    have Hv0 : 0 <= c0 < 2 ^ Z.of_nat W by lia.
    have H := Reaches_of_window op w W c2 c1 c0 Hfit Hin Hkb Hv2 Hv1 Hv0 Hbits W
                (Nat.le_refl W).
    rewrite Nat.sub_diag E0 Z.mul_1_r pre_0 in H.
    by exists (flags_at w 0 c2 c1 c0); rewrite Hv.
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
Lemma land_op_ff : land_op false false = false. Proof. by []. Qed.
Lemma lor_op_ff  : lor_op  false false = false. Proof. by []. Qed.
Lemma lxor_op_ff : lxor_op false false = false. Proof. by []. Qed.

(** * The window-level specification of the executable core.

   For a window all of whose bounds fit in [W] non-negative bits, the DP
   returns exactly the least and greatest [c2] for which the constraint
   [opZ c2 c1 = c0] has a solution inside the window — where "inside the
   window" now means both the interval bounds and the known-bits masks. This is
   [ternary_best] on the window's *interval* component, with the masks used as
   input; the sign and [Top] handling is what remains between here and the
   [ZInterval] statement. *)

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

(** [win_kb] is the conjunction of the three operands' constraints. *)
Lemma win_kb_split (W : nat) (w : BitWin) (x2 x1 x0 : Z) :
  win_kb W w x2 x1 x0
  <-> kb_val W (w_may2 w) (w_mst2 w) x2
      /\ kb_val W (w_may1 w) (w_mst1 w) x1
      /\ kb_val W (w_may0 w) (w_mst0 w) x0.
Proof.
  rewrite /win_kb /kb_at /kb_digit /kb_val. split.
  - move=> H. split; [| split]; move=> k Hk;
      by move: (H k Hk) => /andP [/andP [A B] C].
  - move=> [H2 [H1 H0]] k Hk. by rewrite (H2 k Hk) (H1 k Hk) (H0 k Hk).
Qed.

(** The feasible values of *this side's* operand in the window: a solution
   triple, of which the side reads its own component. The two readings of one
   definition are what makes the single scan answer both operands — there is
   no second, swapped, window anywhere. *)
Definition win_solutions (opZ : Z -> Z -> Z) (W : nat) (w : BitWin) (c : Z)
  : Prop :=
  exists c2 c1 c0,
       (w_lo2 w <= c2 <= w_hi2 w /\ kb_val W (w_may2 w) (w_mst2 w) c2)
    /\ (w_lo1 w <= c1 <= w_hi1 w /\ kb_val W (w_may1 w) (w_mst1 w) c1)
    /\ (w_lo0 w <= c0 <= w_hi0 w /\ kb_val W (w_may0 w) (w_mst0 w) c0)
    /\ opZ c2 c1 = c0
    /\ c = selZ c2 c1.

(** [Reaches] at full depth is exactly [win_solutions], modulo
   [bits_determine]: the digit constraint pins [c0] to [opZ c2 c1]. Both
   halves of the window specification, the bounds and the masks, cross from
   the DP to the operation through this one equivalence. *)
Lemma Reaches_win_solutions
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : BitWin) (c : Z) :
  bitop_agree opZ op -> op false false = false -> win_fits w W ->
  ((exists s, Reaches (const_table op) w W W s c) <-> win_solutions opZ W w c).
Proof.
  move=> Hag Hff Hfit. have [F1 [F2 [F3 [F4 [F5 F6]]]]] := Hfit.
  rewrite (Reaches_full_iff (const_table op) w W c Hfit) /win_solutions.
  rewrite /const_table. split.
  - move=> [c2 [c1 [c0 [Hin [Hkb [Hbits Hc]]]]]].
    move: (Hin) => [[L2 H2] [[L1 H1] [L0 H0]]].
    move: (proj1 (win_kb_split W w c2 c1 c0) Hkb) => [K2 [K1 K0]].
    exists c2, c1, c0. split; first by split. split; first by split.
    split; first by split.
    split; last exact Hc.
    symmetry. apply: (bits_determine opZ op W c2 c1 c0 Hag Hff _ _ _ Hbits); lia.
  - move=> [c2 [c1 [c0 [[[L2 H2] K2] [[[L1 H1] K1] [[[L0 H0] K0] [Heq Hc]]]]]]].
    exists c2, c1, c0. split; first by split; [| split].
    split; first by apply: (proj2 (win_kb_split W w c2 c1 c0)).
    split; last exact Hc.
    move=> j Hj. by rewrite /testbit_nat -Heq Hag.
Qed.

Theorem bitop_backward_spec
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : BitWin)
  (lo hi : Z) :
  bitop_agree opZ op -> op false false = false ->
  win_fits w W ->
  bitop_backward (const_table op) W w = Some (lo, hi) ->
  win_solutions opZ W w lo
  /\ win_solutions opZ W w hi
  /\ (forall c, win_solutions opZ W w c -> lo <= c <= hi).
Proof.
  move=> Hag Hff Hfit Hres.
  have [Hlo [Hhi Hbd]] := bitop_backward_extremes (const_table op) W w lo hi Hres.
  have Key := fun c => Reaches_win_solutions opZ op W w c Hag Hff Hfit.
  split; first by apply: (proj1 (Key lo)).
  split; first by apply: (proj1 (Key hi)).
  move=> c Hc. have [s Hs] := proj2 (Key c) Hc. exact: Hbd s c Hs.
Qed.

(** The aggregate half of the window specification: the two masks the DP
   returns for this side are exactly the [OR] and the [AND] of its solution
   set. Together with [bitop_backward_spec] this is [α] of that set on the
   interval × known-bits *product* — which is what makes the answer reduced by
   construction, with no reduction step to tighten bounds against mask or the
   other way round. It is *not* [α]-completeness: no abstraction of the
   operands records their interiors, so [best] stays the ceiling on the product
   exactly as it does on the interval component
   ([todo/bitop_backward_product.md]). *)
Theorem bitop_backward_full_spec
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : BitWin)
  (q : Result) :
  bitop_agree opZ op -> op false false = false ->
  win_fits w W ->
  bitop_backward_full (const_table op) W w = Some q ->
  masks_of (win_solutions opZ W w) (qproj q).
Proof.
  move=> Hag Hff Hfit Hres.
  apply: (masks_of_ext (fun v => exists s, Reaches (const_table op) w W W s v)).
  - move=> c. exact: Reaches_win_solutions opZ op W w c Hag Hff Hfit.
  - exact: bitop_backward_full_aggregates (const_table op) W w q Hres.
Qed.

(** [None] is reported exactly when the window has no solution at all. *)
Theorem bitop_backward_spec_none
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : BitWin) :
  bitop_agree opZ op -> op false false = false ->
  win_fits w W ->
  bitop_backward (const_table op) W w = None ->
  forall c, ~ win_solutions opZ W w c.
Proof.
  move=> Hag Hff Hfit Hres c Hc.
  have Hnone := bitop_backward_none (const_table op) W w Hres.
  have [s Hs] := proj2 (Reaches_win_solutions opZ op W w c Hag Hff Hfit) Hc.
  exact: (Hnone s c Hs).
Qed.

(** * The three concrete operations.

   [Z.land], [Z.lor] and [Z.lxor] are bitwise and all three tables send
   [false false] to [false], so each is an instance of the window
   specification. *)
Corollary backward_land_win (W : nat) (w : BitWin) (lo hi : Z) :
  win_fits w W ->
  bitop_backward (const_table land_op) W w = Some (lo, hi) ->
  win_solutions Z.land W w lo /\ win_solutions Z.land W w hi
  /\ (forall c, win_solutions Z.land W w c -> lo <= c <= hi).
Proof. exact: (bitop_backward_spec _ _ _ _ _ _ land_op_agree land_op_ff). Qed.

Corollary backward_lor_win (W : nat) (w : BitWin) (lo hi : Z) :
  win_fits w W ->
  bitop_backward (const_table lor_op) W w = Some (lo, hi) ->
  win_solutions Z.lor W w lo /\ win_solutions Z.lor W w hi
  /\ (forall c, win_solutions Z.lor W w c -> lo <= c <= hi).
Proof. exact: (bitop_backward_spec _ _ _ _ _ _ lor_op_agree lor_op_ff). Qed.

Corollary backward_lxor_win (W : nat) (w : BitWin) (lo hi : Z) :
  win_fits w W ->
  bitop_backward (const_table lxor_op) W w = Some (lo, hi) ->
  win_solutions Z.lxor W w lo /\ win_solutions Z.lxor W w hi
  /\ (forall c, win_solutions Z.lxor W w c -> lo <= c <= hi).
Proof. exact: (bitop_backward_spec _ _ _ _ _ _ lxor_op_agree lxor_op_ff). Qed.

(** The same three, on the four-field result. *)
Corollary backward_land_win_full (W : nat) (w : BitWin) (q : Result) :
  win_fits w W ->
  bitop_backward_full (const_table land_op) W w = Some q ->
  masks_of (win_solutions Z.land W w) (qproj q).
Proof. exact: (bitop_backward_full_spec _ _ _ _ _ land_op_agree land_op_ff). Qed.

Corollary backward_lor_win_full (W : nat) (w : BitWin) (q : Result) :
  win_fits w W ->
  bitop_backward_full (const_table lor_op) W w = Some q ->
  masks_of (win_solutions Z.lor W w) (qproj q).
Proof. exact: (bitop_backward_full_spec _ _ _ _ _ lor_op_agree lor_op_ff). Qed.

Corollary backward_lxor_win_full (W : nat) (w : BitWin) (q : Result) :
  win_fits w W ->
  bitop_backward_full (const_table lxor_op) W w = Some q ->
  masks_of (win_solutions Z.lxor W w) (qproj q).
Proof. exact: (bitop_backward_full_spec _ _ _ _ _ lxor_op_agree lxor_op_ff). Qed.

(** * The signed layer: bias, do not split.

   The forward bitwise development splits each operand at zero and works per
   sign quadrant, because it computes an *image* and the two's-complement
   encoding of a straddling interval is two ranges, not one. A backward query
   does not have to pay that.

   Take [W = S m], so the values in range are [[-2^m, 2^m)], and bias by [2^m]:

       bias x = x + 2^m   maps  [-2^m, 2^m)  onto  [0, 2^(S m))

   [bias] is **monotone**, so a signed interval maps to an interval and the DP
   runs once on the biased window — no split, no quadrant join, none of
   [qoff] / [covers] / [encb_shift].

   The price is one exceptional truth table. [bias x] is the two's-complement
   encoding with bit [m] complemented, and the complement lands on all three
   operands at once, so at bit [m] the operation becomes its De Morgan dual
   ([dual_op]): [land] there is [lor], [lor] is [land], [lxor] is XNOR. That is
   exactly [signed_table], and it is why [dp_fold] indexes its table by
   position. *)

(** A bit is the parity of the prefix it heads. *)
Lemma bitw_odd_pre (v : Z) (k : nat) : testbit_nat v k = Z.odd (pre k v).
Proof.
  rewrite /testbit_nat /pre.
  have Hk : 0 <= Z.of_nat k by lia.
  have H := Z.div_pow2_bits v (Z.of_nat k) 0 Hk (Z.le_refl 0).
  by rewrite Z.add_0_l in H; rewrite -H Z.bit0_odd.
Qed.

(** Above the range every bit is the sign bit: an in-range value is its own
   sign-extension. *)
Lemma bitw_high_sign (m k : nat) (v : Z) :
  - 2 ^ Z.of_nat m <= v < 2 ^ Z.of_nat m -> (m <= k)%nat -> testbit_nat v k = (v <? 0).
Proof.
  move=> [HL HH] Hmk. rewrite bitw_odd_pre /pre.
  have Hp : 0 < 2 ^ Z.of_nat m := pow2_pos m.
  have Hq : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hle : 2 ^ Z.of_nat m <= 2 ^ Z.of_nat k
    by apply: Z.pow_le_mono_r; lia.
  case: (Z.ltb_spec v 0) => Hv.
  - have -> : v / 2 ^ Z.of_nat k = -1.
    { have H1 : -1 <= v / 2 ^ Z.of_nat k
        by apply: Z.div_le_lower_bound; lia.
      have H2 : v / 2 ^ Z.of_nat k < 0
        by apply: Z.div_lt_upper_bound; lia.
      lia. }
    by [].
  - have -> : v / 2 ^ Z.of_nat k = 0 by apply: Z.div_small; lia.
    by [].
Qed.

(** Biasing leaves the bits below the sign bit alone... *)
Lemma bias_bit_low (m k : nat) (x : Z) : (k < m)%nat ->
  testbit_nat (x + 2 ^ Z.of_nat m) k = testbit_nat x k.
Proof.
  move=> Hk. rewrite /testbit_nat.
  have Hm : 0 < 2 ^ Z.of_nat m := pow2_pos m.
  have Hlt : Z.of_nat k < Z.of_nat m by lia.
  have E : (x + 2 ^ Z.of_nat m) mod 2 ^ Z.of_nat m = x mod 2 ^ Z.of_nat m.
  { have -> : x + 2 ^ Z.of_nat m = x + 1 * 2 ^ Z.of_nat m by ring.
    apply: Z.mod_add. lia. }
  have Hk0 : 0 <= Z.of_nat k by lia.
  have Hm0 : 0 <= Z.of_nat m by lia.
  rewrite -(Z.mod_pow2_bits_low (x + 2 ^ Z.of_nat m) _ _ Hlt) E.
  by rewrite (Z.mod_pow2_bits_low x _ _ Hlt).
Qed.

(** ... and complements the sign bit. *)
Lemma bias_bit_sign (m : nat) (x : Z) :
  - 2 ^ Z.of_nat m <= x < 2 ^ Z.of_nat m ->
  testbit_nat (x + 2 ^ Z.of_nat m) m = negb (testbit_nat x m).
Proof.
  move=> [HL HH]. rewrite !bitw_odd_pre /pre.
  have Hm : 0 < 2 ^ Z.of_nat m := pow2_pos m.
  case: (Z.le_gt_cases 0 x) => Hx.
  - have -> : x / 2 ^ Z.of_nat m = 0 by apply: Z.div_small; lia.
    have -> : (x + 2 ^ Z.of_nat m) / 2 ^ Z.of_nat m = 1.
    { have H1 : 1 <= (x + 2 ^ Z.of_nat m) / 2 ^ Z.of_nat m
        by apply: Z.div_le_lower_bound; lia.
      have H2 : (x + 2 ^ Z.of_nat m) / 2 ^ Z.of_nat m < 2
        by apply: Z.div_lt_upper_bound; lia.
      lia. }
    by [].
  - have -> : x / 2 ^ Z.of_nat m = -1.
    { have H1 : -1 <= x / 2 ^ Z.of_nat m
        by apply: Z.div_le_lower_bound; lia.
      have H2 : x / 2 ^ Z.of_nat m < 0
        by apply: Z.div_lt_upper_bound; lia.
      lia. }
    have -> : (x + 2 ^ Z.of_nat m) / 2 ^ Z.of_nat m = 0
      by apply: Z.div_small; lia.
    by [].
Qed.

(** The digit correspondence. On biased operands, [opZ x y = z] is exactly the
   [signed_table] digit constraint: [op] below the sign bit, its dual at it. *)
Lemma signed_digits (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (m : nat)
  (x y z : Z) :
  bitop_agree opZ op ->
  - 2 ^ Z.of_nat m <= x < 2 ^ Z.of_nat m ->
  - 2 ^ Z.of_nat m <= y < 2 ^ Z.of_nat m ->
  - 2 ^ Z.of_nat m <= z < 2 ^ Z.of_nat m ->
  z = opZ x y ->
  forall k, (k < S m)%nat ->
    testbit_nat (bias m z) k
    = signed_table op (S m) k (testbit_nat (bias m x) k) (testbit_nat (bias m y) k).
Proof.
  move=> Hag Hx Hy Hz Heq k Hk.
  have Hbits : forall j, testbit_nat z j = op (testbit_nat x j) (testbit_nat y j)
    by move=> j; rewrite /testbit_nat Heq Hag.
  rewrite /signed_table /bias.
  case E: (Nat.eqb (S k) (S m)).
  - have Hkm : k = m by move: E => /Nat.eqb_eq [].
    subst k.
    rewrite (bias_bit_sign m x Hx) (bias_bit_sign m y Hy) (bias_bit_sign m z Hz).
    by rewrite /dual_op !Bool.negb_involutive Hbits.
  - have Hkm : (k < m)%nat by move: E => /Nat.eqb_neq E; lia.
    by rewrite !bias_bit_low // Hbits.
Qed.

(** And back: the digit constraint pins [z]. Above the sign bit all three are
   sign-extensions ([bitw_high_sign]), so agreement inside the window is
   agreement everywhere. *)
Lemma bits_determine_signed (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (m : nat) (x y z : Z) :
  bitop_agree opZ op ->
  - 2 ^ Z.of_nat m <= x < 2 ^ Z.of_nat m ->
  - 2 ^ Z.of_nat m <= y < 2 ^ Z.of_nat m ->
  - 2 ^ Z.of_nat m <= z < 2 ^ Z.of_nat m ->
  (forall k, (k < S m)%nat ->
     testbit_nat (bias m z) k
     = signed_table op (S m) k (testbit_nat (bias m x) k) (testbit_nat (bias m y) k)) ->
  z = opZ x y.
Proof.
  move=> Hag Hx Hy Hz Hd.
  (* First, the unbiased digits agree at every position of the window. *)
  have Hlow : forall k, (k < S m)%nat -> testbit_nat z k = op (testbit_nat x k) (testbit_nat y k).
  { move=> k Hk. move: (Hd k Hk). rewrite /signed_table /bias.
    case E: (Nat.eqb (S k) (S m)).
    - have Hkm : k = m by move: E => /Nat.eqb_eq [].
      subst k.
      rewrite (bias_bit_sign m x Hx) (bias_bit_sign m y Hy) (bias_bit_sign m z Hz).
      rewrite /dual_op !Bool.negb_involutive => H.
      by move: H => /(f_equal negb); rewrite !Bool.negb_involutive.
    - have Hkm : (k < m)%nat by move: E => /Nat.eqb_neq E; lia.
      by rewrite !bias_bit_low. }
  (* Above the window they are all sign-extensions, so agreement persists. *)
  have Hall : forall k : nat, testbit_nat z k = op (testbit_nat x k) (testbit_nat y k).
  { move=> k. case: (Nat.lt_ge_cases k (S m)) => Hk; first exact: Hlow.
    rewrite (bitw_high_sign m k x Hx (ltac:(lia) : (m <= k)%nat))
            (bitw_high_sign m k y Hy (ltac:(lia) : (m <= k)%nat))
            (bitw_high_sign m k z Hz (ltac:(lia) : (m <= k)%nat)).
    have := Hlow m (ltac:(lia) : (m < S m)%nat).
    by rewrite (bitw_high_sign m m x Hx (Nat.le_refl m))
               (bitw_high_sign m m y Hy (Nat.le_refl m))
               (bitw_high_sign m m z Hz (Nat.le_refl m)). }
  apply: Z.bits_inj' => n Hn.
  have Hj : n = Z.of_nat (Z.to_nat n) by rewrite Z2Nat.id.
  rewrite Hj Hag. have := Hall (Z.to_nat n). by rewrite /testbit_nat.
Qed.

(** * The signed backward transfer function.

   [ternary_best] on three *signed* intervals inside [[-2^m, 2^m)], from one DP
   run on the biased window. *)
(** The feasible values of this side's operand in a *signed* window: as in
   [win_solutions], one solution triple with the side reading its own
   component off it. *)
Definition signed_solutions (opZ : Z -> Z -> Z) (a2 b2 a1 b1 a0 b0 c : Z)
  : Prop :=
  exists c2 c1 c0, a2 <= c2 <= b2 /\ a1 <= c1 <= b1 /\ a0 <= c0 <= b0
                   /\ opZ c2 c1 = c0 /\ c = selZ c2 c1.

Definition win_signed_fits (m : nat) (a2 b2 a1 b1 a0 b0 : Z) : Prop :=
  - 2 ^ Z.of_nat m <= a2 < 2 ^ Z.of_nat m /\ - 2 ^ Z.of_nat m <= b2 < 2 ^ Z.of_nat m
  /\ - 2 ^ Z.of_nat m <= a1 < 2 ^ Z.of_nat m /\ - 2 ^ Z.of_nat m <= b1 < 2 ^ Z.of_nat m
  /\ - 2 ^ Z.of_nat m <= a0 < 2 ^ Z.of_nat m /\ - 2 ^ Z.of_nat m <= b0 < 2 ^ Z.of_nat m.

Lemma signed_win_fits (m : nat) (a2 b2 a1 b1 a0 b0 : Z) :
  win_signed_fits m a2 b2 a1 b1 a0 b0 ->
  win_fits (signed_win m a2 b2 a1 b1 a0 b0) (S m).
Proof.
  move=> [A2 [B2 [A1 [B1 [A0 B0]]]]].
  have HS : 2 ^ Z.of_nat (S m) = 2 * 2 ^ Z.of_nat m := pow2_S m.
  rewrite /win_fits /signed_win /mkwin /bias.
  cbn [w_lo2 w_hi2 w_lo1 w_hi1 w_lo0 w_hi0].
  rewrite /pow2_nat HS. by repeat split; lia.
Qed.

(** Reachability at full depth is exactly solvability, after unbiasing. Both
   the [Some] and the [None] specifications below are this one equivalence. *)
Lemma Reaches_signed_solutions
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (m : nat)
  (a2 b2 a1 b1 a0 b0 v : Z) :
  bitop_agree opZ op ->
  win_signed_fits m a2 b2 a1 b1 a0 b0 ->
  ((exists s, Reaches (signed_table op (S m)) (signed_win m a2 b2 a1 b1 a0 b0)
                (S m) (S m) s v)
   <-> signed_solutions opZ a2 b2 a1 b1 a0 b0 (v - 2 ^ Z.of_nat m)).
Proof.
  move=> Hag Hsf.
  set T := 2 ^ Z.of_nat m.
  set w := signed_win m a2 b2 a1 b1 a0 b0.
  have Hfit : win_fits w (S m) := signed_win_fits m _ _ _ _ _ _ Hsf.
  move: (Hsf) => [A2 [B2 [A1 [B1 [A0 B0]]]]].
  rewrite (Reaches_full_iff _ w (S m) v Hfit) /signed_solutions.
  rewrite /w /signed_win /in_win /mkwin /bias /=.
  split.
  - move=> [c2 [c1 [c0 [[[L2 H2] [[L1 H1] [L0 H0]]] [_ [Hbits Hv]]]]]].
    rewrite /pow2_nat in L2 H2 L1 H1 L0 H0.
    exists (c2 - T), (c1 - T), (c0 - T).
    split; first lia. split; first lia. split; first lia.
    split; last by rewrite selZ_sub Hv.
    symmetry.
    apply: (bits_determine_signed opZ op m (c2 - T) (c1 - T) (c0 - T) Hag);
      rewrite /bias; try lia.
    move=> k Hk. have := Hbits k Hk.
    by rewrite /bias !(Z.sub_add).
  - move=> [c2 [c1 [c0 [[L2 H2] [[L1 H1] [[L0 H0] [Heq Hv]]]]]]].
    rewrite /pow2_nat.
    exists (c2 + T), (c1 + T), (c0 + T).
    split; first by split; [lia | split; lia].
    split.
    + apply: (proj2 (win_kb_split (S m) _ _ _ _)).
      by split; [| split]; rewrite /=; exact: kb_val_top.
    + split; last by rewrite selZ_add -Hv; lia.
      move=> k Hk.
      have := signed_digits opZ op m c2 c1 c0 Hag
                (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (esym Heq) k Hk.
      by rewrite /bias.
Qed.

Theorem bitop_backward_signed
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (m : nat)
  (a2 b2 a1 b1 a0 b0 lo hi : Z) :
  bitop_agree opZ op ->
  win_signed_fits m a2 b2 a1 b1 a0 b0 ->
  bitop_backward (signed_table op (S m)) (S m)
      (signed_win m a2 b2 a1 b1 a0 b0) = Some (lo, hi) ->
  signed_solutions opZ a2 b2 a1 b1 a0 b0 (lo - 2 ^ Z.of_nat m)
  /\ signed_solutions opZ a2 b2 a1 b1 a0 b0 (hi - 2 ^ Z.of_nat m)
  /\ (forall c, signed_solutions opZ a2 b2 a1 b1 a0 b0 c ->
        lo - 2 ^ Z.of_nat m <= c <= hi - 2 ^ Z.of_nat m).
Proof.
  move=> Hag Hsf Hres.
  set T := 2 ^ Z.of_nat m.
  have Key := fun v => Reaches_signed_solutions opZ op m a2 b2 a1 b1 a0 b0 v Hag Hsf.
  have [Hlo [Hhi Hbd]] :=
    bitop_backward_extremes (signed_table op (S m)) (S m)
      (signed_win m a2 b2 a1 b1 a0 b0) lo hi Hres.
  split; first by apply: (proj1 (Key lo)).
  split; first by apply: (proj1 (Key hi)).
  move=> c Hc.
  have [s Hs] : exists s, Reaches (signed_table op (S m))
                            (signed_win m a2 b2 a1 b1 a0 b0) (S m) (S m) s (c + T).
  { apply: (proj2 (Key (c + T))). by rewrite Z.add_simpl_r. }
  have := Hbd s (c + T) Hs. rewrite -/T. lia.
Qed.

(** [None] is reported exactly when the signed window has no solution. *)
Theorem bitop_backward_signed_none
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (m : nat)
  (a2 b2 a1 b1 a0 b0 : Z) :
  bitop_agree opZ op ->
  win_signed_fits m a2 b2 a1 b1 a0 b0 ->
  bitop_backward (signed_table op (S m)) (S m)
      (signed_win m a2 b2 a1 b1 a0 b0) = None ->
  forall c, ~ signed_solutions opZ a2 b2 a1 b1 a0 b0 c.
Proof.
  move=> Hag Hsf Hres c Hc.
  have Hnone := bitop_backward_none (signed_table op (S m)) (S m)
                  (signed_win m a2 b2 a1 b1 a0 b0) Hres.
  have [s Hs] : exists s, Reaches (signed_table op (S m))
                            (signed_win m a2 b2 a1 b1 a0 b0) (S m) (S m) s
                            (c + 2 ^ Z.of_nat m).
  { apply: (proj2 (Reaches_signed_solutions opZ op m a2 b2 a1 b1 a0 b0 _ Hag Hsf)).
    by rewrite Z.add_simpl_r. }
  exact: (Hnone s _ Hs).
Qed.

(** * The [Top] layer: operands with unbounded bounds.

   Everything above runs on a *finite* window. A [ZInterval] operand may have
   [Top] on either side, and then no window contains it. The way out is not a
   boundedness table like the forward development's ([lor_low_top],
   [lxor_high_top] and friends in [ZIntervalOps.v]): it is one observation
   about bitwise operations, from which both halves of the problem follow.

   Split a number at a bit position [k] into a high part and a low part,
   [x = 2^k * (x / 2^k) + x mod 2^k]. Because the operation is bitwise, the
   split is a *homomorphism*: the high parts satisfy the same equation
   [h0 = op h2 h1] and so do the low parts. Now suppose [2^k] exceeds every
   finite bound of the three operands. Then the constraints see the high part
   only through which of four **regions** it lies in:
<<
       h <= -2     x < -2^k     : below every finite bound, so the operand is
                                  in range iff its lower bound is [Top]
       h = -1      -2^k <= x < 0
       h = 0       0 <= x < 2^k
       h >= 1      2^k <= x     : above every finite bound, so in range iff
                                  its upper bound is [Top]
>>
   In the two outer regions the value is *unconstrained*: a bound that could
   have excluded it is not there. So any map on the high parts that commutes
   with [op] and preserves regions carries solutions to solutions, and any
   such map is free to move a value as far as it likes inside an outer region.

   Two such maps settle the whole layer, and both are pointwise on bits —
   which is why they commute with every bitwise operation for free
   ([bit_reindex_op]):

   - [contract] keeps one witness bit per operand and discards the rest, so
     the high part lands in [[-8, 8)]. It maps *any* solution to a solution
     with all three values inside [[-2^(k+3), 2^(k+3))], in the same regions
     and with the same low parts. This is what makes a finite window enough.
   - [grow] duplicates the bit at position [k] ([h ↦ 2h + h mod 2]), which
     fixes the two inner regions and pushes an outer one strictly further
     out. Iterated, it turns one solution beyond [±2^k] into solutions beyond
     every bound.

   Together they give the detection rule the packaged transfer function uses:
   the answer's bound is [Top] exactly when the DP's extreme, computed on a
   window a few bits wider than the data, escapes [±2^n]. No per-operation
   case analysis, and the answer is still best. *)

(** ** Every integer is its own sign extension, eventually. *)

Lemma bitw_sign_high (x : Z) :
  exists M : nat, forall j, (M <= j)%nat -> testbit_nat x j = (x <? 0).
Proof.
  exists (Z.to_nat (Z.abs x)) => j Hj.
  have Hlin : Z.abs x < 2 ^ Z.abs x by apply: Z.pow_gt_lin_r; lia.
  have HM : Z.of_nat (Z.to_nat (Z.abs x)) = Z.abs x by rewrite Z2Nat.id; lia.
  apply: (bitw_high_sign (Z.to_nat (Z.abs x)) j x _ Hj).
  rewrite HM. lia.
Qed.

(** The sign of a bitwise operation is the operation on the signs: it is the
   value of a bit above all three operands. *)
Lemma bitop_sign (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (x y : Z) :
  bitop_agree opZ op -> op (x <? 0) (y <? 0) = (opZ x y <? 0).
Proof.
  move=> Hag.
  have [Mx HMx] := bitw_sign_high x.
  have [My HMy] := bitw_sign_high y.
  have [Mz HMz] := bitw_sign_high (opZ x y).
  set M := (Mx + My + Mz)%nat.
  rewrite -(HMx M (ltac:(lia))) -(HMy M (ltac:(lia))) -(HMz M (ltac:(lia))).
  by rewrite /testbit_nat Hag.
Qed.

(** ** Bit reindexing.

   [bit_reindex f x y] says [y] is [x] with its bits permuted, duplicated or
   dropped according to [f]. Every such map commutes with every bitwise
   operation, and the proof does not look at [f] at all. *)
Definition bit_reindex (f : nat -> nat) (x y : Z) : Prop :=
  forall j, testbit_nat y j = testbit_nat x (f j).

Lemma bit_reindex_op (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
  (f : nat -> nat) (x2 x1 x0 y2 y1 y0 : Z) :
  bitop_agree opZ op -> opZ x2 x1 = x0 ->
  bit_reindex f x2 y2 -> bit_reindex f x1 y1 -> bit_reindex f x0 y0 ->
  opZ y2 y1 = y0.
Proof.
  move=> Hag Heq H2 H1 H0. apply: Z.bits_inj' => n Hn.
  have Hj : n = Z.of_nat (Z.to_nat n) by rewrite Z2Nat.id.
  rewrite Hj Hag -/(testbit_nat y2 _) -/(testbit_nat y1 _) -/(testbit_nat y0 _).
  rewrite H2 H1 H0 /testbit_nat -Hag Heq. done.
Qed.

(** ** Splitting at a position, and reassembling. *)

Definition splice (k : nat) (x H : Z) : Z :=
  x mod 2 ^ Z.of_nat k + 2 ^ Z.of_nat k * H.

Lemma splice_hi (k : nat) (x H : Z) : splice k x H / 2 ^ Z.of_nat k = H.
Proof.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hm := Z.mod_pos_bound x (2 ^ Z.of_nat k) Hp.
  rewrite /splice (Z.mul_comm _ H) Z.div_add; first by lia.
  by rewrite (Z.div_small _ _ Hm).
Qed.

Lemma splice_lo (k : nat) (x H : Z) :
  splice k x H mod 2 ^ Z.of_nat k = x mod 2 ^ Z.of_nat k.
Proof.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  rewrite /splice (Z.mul_comm _ H) Z.mod_add; first by lia.
  by rewrite Z.mod_mod; first by lia.
Qed.

Lemma bitw_splice (k : nat) (x H : Z) (j : nat) :
  testbit_nat (splice k x H) j = if (j <? k)%nat then testbit_nat x j else testbit_nat H (j - k)%nat.
Proof.
  case Hj: (j <? k)%nat.
  - have Hlt : Z.of_nat j < Z.of_nat k by move: Hj => /Nat.ltb_lt; lia.
    rewrite /testbit_nat -(Z.mod_pow2_bits_low (splice k x H) _ _ Hlt) splice_lo.
    exact: Z.mod_pow2_bits_low.
  - have Hge : (k <= j)%nat by move: Hj => /Nat.ltb_ge; lia.
    have Hk0 : 0 <= Z.of_nat k by lia.
    have Hd : 0 <= Z.of_nat (j - k)%nat by lia.
    have := Z.div_pow2_bits (splice k x H) (Z.of_nat k) (Z.of_nat (j - k)) Hk0 Hd.
    rewrite splice_hi -Nat2Z.inj_add.
    have -> : (j - k + k)%nat = j by lia.
    by rewrite /testbit_nat => ->.
Qed.

(** ** A short signed value: sign [s] repeated above [d] bits, [v] below. *)

Definition sgnv (d : nat) (s : bool) (v : Z) : Z :=
  (if s then - 2 ^ Z.of_nat d else 0) + v.

Lemma sgnv_range (d : nat) (s : bool) (v : Z) :
  0 <= v < 2 ^ Z.of_nat d ->
  - 2 ^ Z.of_nat d <= sgnv d s v < 2 ^ Z.of_nat d.
Proof. move=> Hv. rewrite /sgnv. case: s; lia. Qed.

Lemma bitw_sgnv (d : nat) (s : bool) (v : Z) (j : nat) :
  0 <= v < 2 ^ Z.of_nat d ->
  testbit_nat (sgnv d s v) j = if (j <? d)%nat then testbit_nat v j else s.
Proof.
  move=> Hv.
  have Hpd : 0 < 2 ^ Z.of_nat d := pow2_pos d.
  case Hj: (j <? d)%nat.
  - have Hlt : Z.of_nat j < Z.of_nat d by move: Hj => /Nat.ltb_lt; lia.
    have Hmod : sgnv d s v mod 2 ^ Z.of_nat d = v mod 2 ^ Z.of_nat d.
    { rewrite /sgnv. case: s; last by rewrite Z.add_0_l.
      have -> : - 2 ^ Z.of_nat d + v = v + (-1) * 2 ^ Z.of_nat d by ring.
      by rewrite Z.mod_add; first by lia. }
    rewrite /testbit_nat -(Z.mod_pow2_bits_low (sgnv d s v) _ _ Hlt) Hmod.
    exact: Z.mod_pow2_bits_low.
  - have Hge : (d <= j)%nat by move: Hj => /Nat.ltb_ge; lia.
    have Hple : 2 ^ Z.of_nat d <= 2 ^ Z.of_nat j
      by apply: Z.pow_le_mono_r; lia.
    rewrite bitw_odd_pre /pre.
    have Hpj : 0 < 2 ^ Z.of_nat j := pow2_pos j.
    case: s => /=.
    + have -> : sgnv d true v / 2 ^ Z.of_nat j = -1.
      { have H1 : -1 <= sgnv d true v / 2 ^ Z.of_nat j
          by apply: Z.div_le_lower_bound; rewrite /sgnv; lia.
        have H2 : sgnv d true v / 2 ^ Z.of_nat j < 0
          by apply: Z.div_lt_upper_bound; rewrite /sgnv; lia.
        lia. }
      by [].
    + have -> : sgnv d false v / 2 ^ Z.of_nat j = 0
        by apply: Z.div_small; rewrite /sgnv; lia.
      by [].
Qed.

(** ** Three bits packed into a value in [[0, 8)]. *)

Definition triple_val (b2 b1 b0 : bool) : Z :=
  (if b2 then 4 else 0) + (if b1 then 2 else 0) + (if b0 then 1 else 0).

Lemma triple_val_range (b2 b1 b0 : bool) :
  0 <= triple_val b2 b1 b0 < 2 ^ Z.of_nat 3.
Proof. rewrite /triple_val /=. by case: b2; case: b1; case: b0; lia. Qed.

Lemma triple_val_pos (b2 b1 b0 : bool) :
  (b2 || b1 || b0)%bool = true -> 1 <= triple_val b2 b1 b0.
Proof. rewrite /triple_val. by case: b2; case: b1; case: b0 => //=; lia. Qed.

Lemma triple_val_lt (b2 b1 b0 : bool) :
  (b2 && b1 && b0)%bool = false -> triple_val b2 b1 b0 <= 6.
Proof. rewrite /triple_val. by case: b2; case: b1; case: b0 => //=; lia. Qed.

Lemma bitw_triple_val (b2 b1 b0 : bool) (j : nat) : (j < 3)%nat ->
  testbit_nat (triple_val b2 b1 b0) j
  = if (j =? 0)%nat then b0 else if (j =? 1)%nat then b1 else b2.
Proof.
  move=> Hj.
  have H3 : (j = 0 \/ j = 1 \/ j = 2)%nat by lia.
  rewrite /triple_val /testbit_nat.
  by case: H3 => [->|[->|->]]; case: b2; case: b1; case: b0.
Qed.

(** A bit of the high part is a bit of the number. *)
Lemma bitw_hi (k q : nat) (x : Z) :
  testbit_nat x (k + q)%nat = Z.testbit (x / 2 ^ Z.of_nat k) (Z.of_nat q).
Proof.
  have Hk : 0 <= Z.of_nat k by lia.
  have Hq : 0 <= Z.of_nat q by lia.
  rewrite (Z.div_pow2_bits x (Z.of_nat k) (Z.of_nat q) Hk Hq) /testbit_nat.
  by rewrite Nat2Z.inj_add Z.add_comm.
Qed.

Lemma bitw_hi' (k q : nat) (x : Z) :
  testbit_nat (x / 2 ^ Z.of_nat k) q = testbit_nat x (k + q)%nat.
Proof. by rewrite bitw_hi. Qed.

(** The high part's four regions, read off the number. *)
Lemma hpart_up (k : nat) (x : Z) :
  2 ^ Z.of_nat k <= x -> 1 <= x / 2 ^ Z.of_nat k.
Proof.
  move=> Hx. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  apply: Z.div_le_lower_bound; lia.
Qed.

Lemma hpart_down (k : nat) (x : Z) :
  x < - 2 ^ Z.of_nat k -> x / 2 ^ Z.of_nat k <= -2.
Proof.
  move=> Hx. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have H : x / 2 ^ Z.of_nat k < -1 by apply: Z.div_lt_upper_bound; lia.
  lia.
Qed.

Lemma hpart_inner (k : nat) (x : Z) :
  - 2 ^ Z.of_nat k <= x < 2 ^ Z.of_nat k ->
  x / 2 ^ Z.of_nat k = (if x <? 0 then -1 else 0).
Proof.
  move=> [HL HH]. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  case: (Z.ltb_spec x 0) => Hx.
  - have H1 : -1 <= x / 2 ^ Z.of_nat k by apply: Z.div_le_lower_bound; lia.
    have H2 : x / 2 ^ Z.of_nat k < 0 by apply: Z.div_lt_upper_bound; lia.
    lia.
  - by apply: Z.div_small; lia.
Qed.

(** ** The witness position.

   Outside the two inner regions the high part has a bit that differs from
   its sign — a set bit when it is at least [1], a clear one when it is at
   most [-2]. That bit is what [contract] must keep to stay in the region. *)

Definition witpos (k : nat) (x : Z) : nat :=
  Z.to_nat (Z.log2 (if x <? 0 then Z.lnot (x / 2 ^ Z.of_nat k)
                    else x / 2 ^ Z.of_nat k)).

Lemma witpos_spec (k : nat) (x : Z) :
  2 ^ Z.of_nat k <= x \/ x < - 2 ^ Z.of_nat k ->
  testbit_nat x (k + witpos k x)%nat = negb (x <? 0).
Proof.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  move=> Hcase. rewrite bitw_hi /witpos.
  set h := x / 2 ^ Z.of_nat k.
  case: (Z.ltb_spec x 0) => Hx /=.
  - (* [x < 0]: the case above must be the lower one, so [h <= -2]. *)
    have Hh : h <= -2.
    { case: Hcase => [Hup | Hdn]; last exact: hpart_down.
      have := hpart_up k x Hup. rewrite -/h. lia. }
    have Hn : 0 < Z.lnot h by rewrite /Z.lnot; lia.
    have Hlog : 0 <= Z.log2 (Z.lnot h) := Z.log2_nonneg _.
    rewrite Z2Nat.id //.
    have := Z.bit_log2 (Z.lnot h) Hn.
    rewrite (Z.lnot_spec h _ Hlog).
    by case: (Z.testbit h (Z.log2 (Z.lnot h))).
  - have Hh : 1 <= h.
    { case: Hcase => [Hup | Hdn]; first exact: hpart_up. lia. }
    have Hlog : 0 <= Z.log2 h := Z.log2_nonneg _.
    rewrite Z2Nat.id //. apply: Z.bit_log2. lia.
Qed.

(** ** [contract]: three bits of the high part, and its sign.

   The result's high part is in [[-8, 8)], so the value is in
   [[-2^(k+3), 2^(k+3))] whatever [x] was. Each operand supplies one of the
   three positions, which is what keeps every operand in its own region. *)

Definition contract (k q2 q1 q0 : nat) (x : Z) : Z :=
  splice k x (sgnv 3 (x <? 0)
                (triple_val (testbit_nat x (k + q2)) (testbit_nat x (k + q1))
                            (testbit_nat x (k + q0)))).

Definition cidx (k q2 q1 q0 M : nat) (j : nat) : nat :=
  if (j <? k)%nat then j
  else if (j =? k)%nat then (k + q0)%nat
  else if (j =? S k)%nat then (k + q1)%nat
  else if (j =? S (S k))%nat then (k + q2)%nat
  else M.

Lemma bit_reindex_contract (k q2 q1 q0 M : nat) (x : Z) :
  testbit_nat x M = (x <? 0) ->
  bit_reindex (cidx k q2 q1 q0 M) x (contract k q2 q1 q0 x).
Proof.
  move=> HM j. rewrite /contract bitw_splice /cidx.
  case Hj: (j <? k)%nat => //.
  have Hge : (k <= j)%nat by move: Hj => /Nat.ltb_ge.
  rewrite (bitw_sgnv 3 _ _ _ (triple_val_range _ _ _)).
  case Hd: ((j - k) <? 3)%nat.
  - have Hlt : (j - k < 3)%nat by move: Hd => /Nat.ltb_lt.
    rewrite (bitw_triple_val _ _ _ _ Hlt).
    have H3 : (j = k \/ j = S k \/ j = S (S k))%nat by lia.
    case: H3 => [->|[->|->]].
    + by rewrite Nat.sub_diag (Nat.eqb_refl k).
    + have -> : (S k - k = 1)%nat by lia.
      have -> : (S k =? k)%nat = false by apply/Nat.eqb_neq; lia.
      by rewrite (Nat.eqb_refl (S k)).
    + have -> : (S (S k) - k = 2)%nat by lia.
      have -> : (S (S k) =? k)%nat = false by apply/Nat.eqb_neq; lia.
      have -> : (S (S k) =? S k)%nat = false by apply/Nat.eqb_neq; lia.
      by rewrite (Nat.eqb_refl (S (S k))).
  - have H3 : (k + 3 <= j)%nat by move: Hd => /Nat.ltb_ge; lia.
    have -> : (j =? k)%nat = false by apply/Nat.eqb_neq; lia.
    have -> : (j =? S k)%nat = false by apply/Nat.eqb_neq; lia.
    have -> : (j =? S (S k))%nat = false by apply/Nat.eqb_neq; lia.
    by rewrite HM.
Qed.


(** The three arithmetic shapes the region lemmas below reduce to, stated on
   plain variables: [nia] does not see through [2 ^ Z.of_nat k]. *)
Lemma splice_range (P r V B : Z) :
  0 < P -> 0 <= r < P -> - B <= V < B -> - (P * B) <= r + P * V < P * B.
Proof. nia. Qed.

Lemma splice_up (P r V : Z) : 0 < P -> 0 <= r -> 1 <= V -> P <= r + P * V.
Proof. nia. Qed.

Lemma splice_down (P r V : Z) : 0 < P -> 0 <= r < P -> V <= -2 -> r + P * V < - P.
Proof. nia. Qed.

Lemma splice_shift_up (P x t : Z) : 0 < P -> 1 <= t -> x + P <= x + P * t.
Proof. nia. Qed.

Lemma splice_shift_down (P x t : Z) : 0 < P -> t <= -1 -> x + P * t <= x - P.
Proof. nia. Qed.

(** The value facts. All four come from the same decomposition: [contract] is
   [x mod 2^k] plus [2^k] times a high part in [[-8, 8)], so its region is the
   high part's. *)

Lemma contract_eq (k q2 q1 q0 : nat) (x : Z) :
  contract k q2 q1 q0 x
  = x mod 2 ^ Z.of_nat k
    + 2 ^ Z.of_nat k * sgnv 3 (x <? 0)
        (triple_val (testbit_nat x (k + q2)) (testbit_nat x (k + q1)) (testbit_nat x (k + q0))).
Proof. by []. Qed.

Lemma contract_bounds (k q2 q1 q0 : nat) (x : Z) :
  - 2 ^ Z.of_nat (k + 3) <= contract k q2 q1 q0 x < 2 ^ Z.of_nat (k + 3).
Proof.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hm := Z.mod_pos_bound x (2 ^ Z.of_nat k) Hp.
  have Hs := sgnv_range 3 (x <? 0)
               (triple_val (testbit_nat x (k + q2)) (testbit_nat x (k + q1)) (testbit_nat x (k + q0)))
               (triple_val_range _ _ _).
  have Hknn : 0 <= Z.of_nat k by lia.
  have H3nn : 0 <= Z.of_nat 3 by lia.
  have Hpow : 2 ^ Z.of_nat (k + 3) = 2 ^ Z.of_nat k * 2 ^ Z.of_nat 3
    by rewrite Nat2Z.inj_add (Z.pow_add_r 2 _ _ Hknn H3nn).
  rewrite contract_eq Hpow.
  exact: (splice_range _ _ _ _ Hp Hm Hs).
Qed.

Lemma contract_inner (k q2 q1 q0 : nat) (x : Z) :
  - 2 ^ Z.of_nat k <= x < 2 ^ Z.of_nat k -> contract k q2 q1 q0 x = x.
Proof.
  move=> Hx. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hbit : forall q : nat, testbit_nat x (k + q)%nat = (x <? 0)
    by move=> q; apply: (bitw_high_sign k _ x Hx); lia.
  have Hdiv := hpart_inner k x Hx.
  have Hmod : x mod 2 ^ Z.of_nat k = x - 2 ^ Z.of_nat k * (x / 2 ^ Z.of_nat k)
    by rewrite Z.mod_eq; lia.
  rewrite contract_eq !Hbit Hmod Hdiv /sgnv /triple_val /=.
  by case: (Z.ltb_spec x 0) => _; lia.
Qed.

Lemma contract_up (k q2 q1 q0 q : nat) (x : Z) :
  2 ^ Z.of_nat k <= x -> (q = q2 \/ q = q1 \/ q = q0)%nat ->
  testbit_nat x (k + q)%nat = true ->
  2 ^ Z.of_nat k <= contract k q2 q1 q0 x.
Proof.
  move=> Hx Hq Hb. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hm := Z.mod_pos_bound x (2 ^ Z.of_nat k) Hp.
  have Hneg : (x <? 0) = false by apply/Z.ltb_ge; lia.
  have Hor : (testbit_nat x (k + q2) || testbit_nat x (k + q1) || testbit_nat x (k + q0))%bool = true
    by case: Hq => [Hq|[Hq|Hq]]; subst q; rewrite Hb; rewrite ?orbT.
  have H1 := triple_val_pos _ _ _ Hor.
  rewrite contract_eq Hneg /sgnv Z.add_0_l.
  exact: (splice_up _ _ _ Hp (proj1 Hm) H1).
Qed.

Lemma contract_down (k q2 q1 q0 q : nat) (x : Z) :
  x < - 2 ^ Z.of_nat k -> (q = q2 \/ q = q1 \/ q = q0)%nat ->
  testbit_nat x (k + q)%nat = false ->
  contract k q2 q1 q0 x < - 2 ^ Z.of_nat k.
Proof.
  move=> Hx Hq Hb. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hm := Z.mod_pos_bound x (2 ^ Z.of_nat k) Hp.
  have Hneg : (x <? 0) = true by apply/Z.ltb_lt; lia.
  have Hand : (testbit_nat x (k + q2) && testbit_nat x (k + q1) && testbit_nat x (k + q0))%bool = false
    by case: Hq => [Hq|[Hq|Hq]]; subst q; rewrite Hb; rewrite ?andbF.
  have H6 := triple_val_lt _ _ _ Hand.
  have H0 : 0 <= triple_val (testbit_nat x (k + q2)) (testbit_nat x (k + q1)) (testbit_nat x (k + q0))
    by have := triple_val_range (testbit_nat x (k + q2)) (testbit_nat x (k + q1)) (testbit_nat x (k + q0)); lia.
  have E8 : 2 ^ Z.of_nat 3 = 8 by [].
  have HV : sgnv 3 (x <? 0)
              (triple_val (testbit_nat x (k + q2)) (testbit_nat x (k + q1)) (testbit_nat x (k + q0))) <= -2
    by rewrite /sgnv Hneg E8; lia.
  rewrite contract_eq.
  exact: (splice_down _ _ _ Hp Hm HV).
Qed.

(** ** [grow]: duplicate the bit at position [k].

   On the high part this is [h ↦ 2h + h mod 2], which fixes [0] and [-1] and
   pushes [h >= 1] up and [h <= -2] down, by at least [2^k] on the value. *)

Definition grow (k : nat) (x : Z) : Z :=
  splice k x (2 * (x / 2 ^ Z.of_nat k) + (if testbit_nat x k then 1 else 0)).

Definition gidx (k : nat) (j : nat) : nat :=
  if (j <=? k)%nat then j else (j - 1)%nat.

Lemma bit_reindex_grow (k : nat) (x : Z) : bit_reindex (gidx k) x (grow k x).
Proof.
  move=> j. rewrite /grow bitw_splice /gidx.
  case Hj: (j <? k)%nat.
  - by have -> : (j <=? k)%nat = true by apply/Nat.leb_le; move: Hj => /Nat.ltb_lt; lia.
  - have Hge : (k <= j)%nat by move: Hj => /Nat.ltb_ge.
    case Hjk: (j =? k)%nat.
    + have Hj0 : j = k by move: Hjk => /Nat.eqb_eq.
      subst j. rewrite Nat.sub_diag bitw_double_0.
      by have -> : (k <=? k)%nat = true by apply/Nat.leb_le.
    + have Hlt : (k < j)%nat by move: Hjk => /Nat.eqb_neq; lia.
      have -> : (j <=? k)%nat = false by apply/Nat.leb_gt; lia.
      have -> : (j - k)%nat = S (j - 1 - k) by lia.
      rewrite bitw_double_S bitw_hi'.
      by have -> : (k + (j - 1 - k))%nat = (j - 1)%nat by lia.
Qed.

Lemma grow_eq (k : nat) (x : Z) :
  grow k x = x + 2 ^ Z.of_nat k * (x / 2 ^ Z.of_nat k + (if testbit_nat x k then 1 else 0)).
Proof.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hmod : x mod 2 ^ Z.of_nat k = x - 2 ^ Z.of_nat k * (x / 2 ^ Z.of_nat k)
    by rewrite Z.mod_eq; lia.
  rewrite /grow /splice Hmod. ring.
Qed.

Lemma grow_inner (k : nat) (x : Z) :
  - 2 ^ Z.of_nat k <= x < 2 ^ Z.of_nat k -> grow k x = x.
Proof.
  move=> Hx. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hbk : testbit_nat x k = (x <? 0) by apply: (bitw_high_sign k k x Hx); lia.
  rewrite grow_eq (hpart_inner k x Hx) Hbk.
  by case: (Z.ltb_spec x 0) => _; lia.
Qed.

Lemma grow_up (k : nat) (x : Z) :
  2 ^ Z.of_nat k <= x -> x + 2 ^ Z.of_nat k <= grow k x.
Proof.
  move=> Hx. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hh := hpart_up k x Hx.
  rewrite grow_eq. apply: (splice_shift_up _ _ _ Hp). case: (testbit_nat x k); lia.
Qed.

Lemma grow_down (k : nat) (x : Z) :
  x < - 2 ^ Z.of_nat k -> grow k x <= x - 2 ^ Z.of_nat k.
Proof.
  move=> Hx. have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hh := hpart_down k x Hx.
  rewrite grow_eq. apply: (splice_shift_down _ _ _ Hp). case: (testbit_nat x k); lia.
Qed.

(** ** From the region maps to the interval abstraction.

   An interval *fits* [k] when each of its two bounds is either [Top] or a
   finite number inside [[-2^k, 2^k)]. Then a value in one of the two outer
   regions is beyond every finite bound it could have, so the bound on that
   side must be [Top] — and any other value of the same region is in [γ] too.
   That is the only property of intervals the [Top] layer uses. *)

Definition bnd_fits (k : nat) (b : WithTop.with_top Z) : Prop :=
  match b with
  | WithTop.Top => True
  | WithTop.NotTop z => - 2 ^ Z.of_nat k <= z < 2 ^ Z.of_nat k
  end.

Definition itv_fits (k : nat) (i : interval) : Prop :=
  bnd_fits k (fst i) /\ bnd_fits k (snd i).

Lemma itv_fits_le (k k' : nat) (i : interval) :
  (k <= k')%nat -> itv_fits k i -> itv_fits k' i.
Proof.
  move=> Hk. have Hle : 2 ^ Z.of_nat k <= 2 ^ Z.of_nat k'
    by apply: Z.pow_le_mono_r; lia.
  by case: i => [l h] [Hl Hh]; split; move: Hl Hh; case: l => [|l]; case: h => [|h] /=; lia.
Qed.

Lemma itv_region_mem (k : nat) (i : interval) (x y : Z) :
  itv_fits k i ->
  (- 2 ^ Z.of_nat k <= x < 2 ^ Z.of_nat k -> y = x) ->
  (2 ^ Z.of_nat k <= x -> 2 ^ Z.of_nat k <= y) ->
  (x < - 2 ^ Z.of_nat k -> y < - 2 ^ Z.of_nat k) ->
  x ∈ γ[itv] i -> y ∈ γ[itv] i.
Proof.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  case: i => [l h] [Hl Hh]; move: Hl Hh.
  by case: l => [|l]; case: h => [|h] /=; unfold_set; simpl; lia.
Qed.

(** The backward set, spelled out. *)
Lemma in_bsol (opZ : Z -> Z -> Z) (i2 i1 i0 : interval) (c2 : Z) :
  c2 ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)
  <-> c2 ∈ γ[itv] i2
      /\ exists c1 c0, c1 ∈ γ[itv] i1 /\ c0 ∈ γ[itv] i0 /\ opZ c2 c1 = c0.
Proof.
  split.
  - move=> [c1 [c0 [H2 [H1 [H0 Heq]]]]]. split=> //. by exists c1, c0.
  - move=> [H2 [c1 [c0 [H1 [H0 Heq]]]]]. by exists c1, c0.
Qed.

Section Normalise.

Context (opZ : Z -> Z -> Z) (op : bool -> bool -> bool).
Hypothesis Hag : bitop_agree opZ op.

(* Every lemma below is about this [opZ]/[op] pair, and most use [Hag]. *)
Set Default Proof Using "All".

(** *** Every solution has a small companion.

   [contract] at a [k] that all three intervals fit: the three values come
   back inside [[-2^(k+3), 2^(k+3))], still in their [γ]s, still satisfying
   the equation, and [c2]'s region is preserved — so a [c2] that was already
   inside [[-2^k, 2^k)] is returned untouched. *)
Lemma solution_contract (k : nat) (i2 i1 i0 : interval) (c2 c1 c0 : Z) :
  itv_fits k i2 -> itv_fits k i1 -> itv_fits k i0 ->
  c2 ∈ γ[itv] i2 -> c1 ∈ γ[itv] i1 -> c0 ∈ γ[itv] i0 -> opZ c2 c1 = c0 ->
  exists d2 d1 d0,
    d2 ∈ γ[itv] i2 /\ d1 ∈ γ[itv] i1 /\ d0 ∈ γ[itv] i0 /\ opZ d2 d1 = d0
    /\ - 2 ^ Z.of_nat (k + 3) <= d2 < 2 ^ Z.of_nat (k + 3)
    /\ - 2 ^ Z.of_nat (k + 3) <= d1 < 2 ^ Z.of_nat (k + 3)
    /\ - 2 ^ Z.of_nat (k + 3) <= d0 < 2 ^ Z.of_nat (k + 3)
    /\ (- 2 ^ Z.of_nat k <= c2 < 2 ^ Z.of_nat k -> d2 = c2)
    /\ (2 ^ Z.of_nat k <= c2 -> 2 ^ Z.of_nat k <= d2)
    /\ (c2 < - 2 ^ Z.of_nat k -> d2 < - 2 ^ Z.of_nat k).
Proof.
  move=> F2 F1 F0 H2 H1 H0 Heq.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have [M2 HM2] := bitw_sign_high c2.
  have [M1 HM1] := bitw_sign_high c1.
  have [M0 HM0] := bitw_sign_high c0.
  set M := (M2 + M1 + M0)%nat.
  set q2 := witpos k c2. set q1 := witpos k c1. set q0 := witpos k c0.
  have Hb2 : testbit_nat c2 M = (c2 <? 0) by apply: HM2; rewrite /M; lia.
  have Hb1 : testbit_nat c1 M = (c1 <? 0) by apply: HM1; rewrite /M; lia.
  have Hb0 : testbit_nat c0 M = (c0 <? 0) by apply: HM0; rewrite /M; lia.
  (* Membership is the same three-region argument for each operand; the only
     thing that differs is which of the three positions is its witness. *)
  have Hmem : forall (i : interval) (c : Z) (q : nat),
      itv_fits k i -> c ∈ γ[itv] i -> q = witpos k c ->
      (q = q2 \/ q = q1 \/ q = q0)%nat ->
      contract k q2 q1 q0 c ∈ γ[itv] i.
  { move=> i c q Fi Hc Hq Hor.
    apply: (itv_region_mem k i c _ Fi) => // [Hin | Hup | Hdn].
    - exact: contract_inner.
    - apply: (contract_up k q2 q1 q0 q c Hup Hor).
      have Hw := witpos_spec k c (or_introl Hup).
      have Hs : (c <? 0) = false by apply/Z.ltb_ge; lia.
      by rewrite Hq Hw Hs.
    - apply: (contract_down k q2 q1 q0 q c Hdn Hor).
      have Hw := witpos_spec k c (or_intror Hdn).
      have Hs : (c <? 0) = true by apply/Z.ltb_lt; lia.
      by rewrite Hq Hw Hs. }
  exists (contract k q2 q1 q0 c2), (contract k q2 q1 q0 c1), (contract k q2 q1 q0 c0).
  split; first exact: (Hmem i2 c2 q2 F2 H2 erefl (or_introl erefl)).
  split; first exact: (Hmem i1 c1 q1 F1 H1 erefl (or_intror (or_introl erefl))).
  split; first exact: (Hmem i0 c0 q0 F0 H0 erefl (or_intror (or_intror erefl))).
  split.
  { apply: (bit_reindex_op opZ op (cidx k q2 q1 q0 M) c2 c1 c0 _ _ _ Hag Heq);
      exact: bit_reindex_contract. }
  split; first exact: contract_bounds.
  split; first exact: contract_bounds.
  split; first exact: contract_bounds.
  split; first exact: contract_inner.
  split.
  - move=> Hup. apply: (contract_up k q2 q1 q0 q2 c2 Hup (or_introl erefl)).
    have Hw := witpos_spec k c2 (or_introl Hup).
    have Hs : (c2 <? 0) = false by apply/Z.ltb_ge; lia.
    by rewrite /q2 Hw Hs.
  - move=> Hdn. apply: (contract_down k q2 q1 q0 q2 c2 Hdn (or_introl erefl)).
    have Hw := witpos_spec k c2 (or_intror Hdn).
    have Hs : (c2 <? 0) = true by apply/Z.ltb_lt; lia.
    by rewrite /q2 Hw Hs.
Qed.

(** *** A solution beyond the data can be pushed further out. *)
Lemma solution_grow (k : nat) (i2 i1 i0 : interval) (c2 c1 c0 : Z) :
  itv_fits k i2 -> itv_fits k i1 -> itv_fits k i0 ->
  c2 ∈ γ[itv] i2 -> c1 ∈ γ[itv] i1 -> c0 ∈ γ[itv] i0 -> opZ c2 c1 = c0 ->
  exists d2 d1 d0,
    d2 ∈ γ[itv] i2 /\ d1 ∈ γ[itv] i1 /\ d0 ∈ γ[itv] i0 /\ opZ d2 d1 = d0
    /\ (2 ^ Z.of_nat k <= c2 -> c2 + 2 ^ Z.of_nat k <= d2)
    /\ (c2 < - 2 ^ Z.of_nat k -> d2 <= c2 - 2 ^ Z.of_nat k).
Proof.
  move=> F2 F1 F0 H2 H1 H0 Heq.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hmem : forall (i : interval) (c : Z),
      itv_fits k i -> c ∈ γ[itv] i -> grow k c ∈ γ[itv] i.
  { move=> i c Fi Hc.
    apply: (itv_region_mem k i c _ Fi) => // [Hin | Hup | Hdn].
    - exact: grow_inner.
    - have := grow_up k c Hup. lia.
    - have := grow_down k c Hdn. lia. }
  exists (grow k c2), (grow k c1), (grow k c0).
  split; first exact: Hmem.
  split; first exact: Hmem.
  split; first exact: Hmem.
  split.
  { apply: (bit_reindex_op opZ op (gidx k) c2 c1 c0 _ _ _ Hag Heq);
      exact: bit_reindex_grow. }
  split; [exact: grow_up | exact: grow_down].
Qed.

(** *** Hence: one solution beyond [±2^k] means solutions arbitrarily far out. *)

Lemma bsol_grow_iter (k : nat) (i2 i1 i0 : interval) (n : nat) (c2 : Z) :
  itv_fits k i2 -> itv_fits k i1 -> itv_fits k i0 ->
  2 ^ Z.of_nat k <= c2 ->
  c2 ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0) ->
  exists d, d ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)
            /\ 2 ^ Z.of_nat k <= d /\ c2 + Z.of_nat n * 2 ^ Z.of_nat k <= d.
Proof.
  move=> F2 F1 F0. elim: n c2 => [|n IH] c2 Hc2 Hin.
  { exists c2. split=> //. split=> //. lia. }
  have [Hg2 [c1 [c0 [Hg1 [Hg0 Heq]]]]] := proj1 (in_bsol opZ i2 i1 i0 c2) Hin.
  have [d2 [d1 [d0 [K2 [K1 [K0 [Keq [Kup _]]]]]]]] :=
    solution_grow k i2 i1 i0 c2 c1 c0 F2 F1 F0 Hg2 Hg1 Hg0 Heq.
  have Hd2 : 2 ^ Z.of_nat k <= d2 by have := Kup Hc2; lia.
  have Hdin : d2 ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)
    by apply/(in_bsol opZ i2 i1 i0 d2); split=> //; exists d1, d0.
  have [e [He1 [He2 He3]]] := IH d2 Hd2 Hdin.
  exists e. split=> //. split=> //.
  have := Kup Hc2. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma bsol_unbounded_up (k : nat) (i2 i1 i0 : interval) (c2 : Z) :
  itv_fits k i2 -> itv_fits k i1 -> itv_fits k i0 ->
  2 ^ Z.of_nat k <= c2 ->
  c2 ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0) ->
  forall N, exists d,
    d ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)
    /\ N < d.
Proof.
  move=> F2 F1 F0 Hc2 Hin N.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have [d [Hd [_ Hge]]] :=
    bsol_grow_iter k i2 i1 i0 (Z.to_nat (N - c2 + 1)) c2 F2 F1 F0 Hc2 Hin.
  exists d. split=> //.
  have Ht : 0 <= Z.of_nat (Z.to_nat (N - c2 + 1)) by lia.
  have Hn : N - c2 + 1 <= Z.of_nat (Z.to_nat (N - c2 + 1)) by lia.
  move: Hge. nia.
Qed.

Lemma bsol_grow_iter_down (k : nat) (i2 i1 i0 : interval) (n : nat) (c2 : Z) :
  itv_fits k i2 -> itv_fits k i1 -> itv_fits k i0 ->
  c2 < - 2 ^ Z.of_nat k ->
  c2 ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0) ->
  exists d, d ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)
            /\ d < - 2 ^ Z.of_nat k /\ d <= c2 - Z.of_nat n * 2 ^ Z.of_nat k.
Proof.
  move=> F2 F1 F0. elim: n c2 => [|n IH] c2 Hc2 Hin.
  { exists c2. split=> //. split=> //. lia. }
  have [Hg2 [c1 [c0 [Hg1 [Hg0 Heq]]]]] := proj1 (in_bsol opZ i2 i1 i0 c2) Hin.
  have [d2 [d1 [d0 [K2 [K1 [K0 [Keq [_ Kdn]]]]]]]] :=
    solution_grow k i2 i1 i0 c2 c1 c0 F2 F1 F0 Hg2 Hg1 Hg0 Heq.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have Hd2 : d2 < - 2 ^ Z.of_nat k by have := Kdn Hc2; lia.
  have Hdin : d2 ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)
    by apply/(in_bsol opZ i2 i1 i0 d2); split=> //; exists d1, d0.
  have [e [He1 [He2 He3]]] := IH d2 Hd2 Hdin.
  exists e. split=> //. split=> //.
  have := Kdn Hc2. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma bsol_unbounded_down (k : nat) (i2 i1 i0 : interval) (c2 : Z) :
  itv_fits k i2 -> itv_fits k i1 -> itv_fits k i0 ->
  c2 < - 2 ^ Z.of_nat k ->
  c2 ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0) ->
  forall N, exists d,
    d ∈ collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)
    /\ d < N.
Proof.
  move=> F2 F1 F0 Hc2 Hin N.
  have Hp : 0 < 2 ^ Z.of_nat k := pow2_pos k.
  have [d [Hd [_ Hle]]] :=
    bsol_grow_iter_down k i2 i1 i0 (Z.to_nat (c2 - N + 1)) c2 F2 F1 F0 Hc2 Hin.
  exists d. split=> //.
  have Ht : 0 <= Z.of_nat (Z.to_nat (c2 - N + 1)) by lia.
  have Hn : c2 - N + 1 <= Z.of_nat (Z.to_nat (c2 - N + 1)) by lia.
  move: Hle. nia.
Qed.

End Normalise.

(** ** The window chosen from the operands.

   [bitop_width] returns an [n] with [2^n] strictly above every finite bound
   of the three intervals, which is exactly [itv_fits n]. *)

Lemma itv_fits_absmax (k : nat) (i : interval) :
  itv_absmax i < 2 ^ Z.of_nat k -> itv_fits k i.
Proof.
  rewrite /itv_fits /itv_absmax /bound_absmax /bnd_fits.
  by case: (fst i) => [|z]; case: (snd i) => [|z']; lia.
Qed.

(** The spec form: one named step to the shape the proofs below work in,
    where unfolding reaches it only through the [log2_nat_positive] chain. *)
Lemma bitop_width_E (i2 i1 i0 : interval) :
  bitop_width i2 i1 i0
  = S (Z.to_nat (Z.log2 (Z.max (itv_absmax i2)
                           (Z.max (itv_absmax i1) (itv_absmax i0)) + 1))).
Proof. by []. Qed.

Lemma bitop_width_spec (i2 i1 i0 : interval) :
  Z.max (itv_absmax i2) (Z.max (itv_absmax i1) (itv_absmax i0))
  < 2 ^ Z.of_nat (bitop_width i2 i1 i0).
Proof.
  have H2 := itv_absmax_nonneg i2.
  have H1 := itv_absmax_nonneg i1.
  have H0 := itv_absmax_nonneg i0.
  rewrite bitop_width_E.
  set A := Z.max (itv_absmax i2) (Z.max (itv_absmax i1) (itv_absmax i0)).
  have HA : 0 <= A by rewrite /A; lia.
  have Hpos : 0 < A + 1 by lia.
  have Hlog := Z.log2_nonneg (A + 1).
  rewrite Nat2Z.inj_succ Z2Nat.id //.
  have := Z.log2_spec (A + 1) Hpos. lia.
Qed.

(** ** Truncating a bound to a window. *)

Lemma trunc_lo_fits (p q : nat) (b : WithTop.with_top Z) :
  bnd_fits q b -> (q <= p)%nat ->
  - 2 ^ Z.of_nat p <= trunc_lo_pow p b < 2 ^ Z.of_nat p.
Proof.
  move=> Hb Hq. have Hp : 0 < 2 ^ Z.of_nat p := pow2_pos p.
  have Hle : 2 ^ Z.of_nat q <= 2 ^ Z.of_nat p by apply: Z.pow_le_mono_r; lia.
  rewrite /trunc_lo_pow /pow2_nat.
  by move: Hb; case: b => [|z] /=; lia.
Qed.

Lemma trunc_hi_fits (p q : nat) (b : WithTop.with_top Z) :
  bnd_fits q b -> (q <= p)%nat ->
  - 2 ^ Z.of_nat p <= trunc_hi_pow p b < 2 ^ Z.of_nat p.
Proof.
  move=> Hb Hq. have Hp : 0 < 2 ^ Z.of_nat p := pow2_pos p.
  have Hle : 2 ^ Z.of_nat q <= 2 ^ Z.of_nat p by apply: Z.pow_le_mono_r; lia.
  rewrite /trunc_hi_pow /pow2_nat.
  by move: Hb; case: b => [|z] /=; lia.
Qed.

(** Inside the truncation is inside [γ] ... *)
Lemma trunc_gamma (p : nat) (i : interval) (c : Z) :
  trunc_lo_pow p (fst i) <= c -> c <= trunc_hi_pow p (snd i) -> c ∈ γ[itv] i.
Proof.
  by case: i => [l h]; case: l => [|l]; case: h => [|h]; unfold_set; simpl; lia.
Qed.

(** ... and conversely, for a value the window can hold. *)
Lemma gamma_trunc (p : nat) (i : interval) (c : Z) :
  c ∈ γ[itv] i -> - 2 ^ Z.of_nat p <= c < 2 ^ Z.of_nat p ->
  trunc_lo_pow p (fst i) <= c <= trunc_hi_pow p (snd i).
Proof.
  rewrite /trunc_lo_pow /trunc_hi_pow /pow2_nat.
  by case: i => [l h]; case: l => [|l]; case: h => [|h]; unfold_set; simpl; lia.
Qed.

(** A γ-empty answer is the most precise one when there is nothing to
    abstract. [IsAlpha] would be *false* here — [⊑[itv]] is the pointwise
    bound order and has no least element — but [MostPrecise] compares
    concretizations, and [γ ⊥] is empty. *)
Lemma most_precise_bottom (S : ℘ Z) :
  (forall c, c ∈ S -> False) -> MostPrecise (A:=itv) ZInterval.bottom S.
Proof.
  move=> HS. split.
  - by move=> c Hc; exfalso; exact: HS c Hc.
  - move=> a _ c Hc. exfalso. by move: Hc; unfold_set; simpl; lia.
Qed.

(** ** The packaged refinement is best, [Top] bounds included. *)

(** The interval this side reads out of one scan. *)
Definition itv_bitop_backward (op : bool -> bool -> bool) (i2 i1 i0 : interval)
  : interval :=
  selP (fst (itv_bitop_backward_pair op i2 i1 i0))
       (snd (itv_bitop_backward_pair op i2 i1 i0)).

(** ... which is the sided DP entry point under [bitop_unpack]. Both halves of
   [bitop_backward_pair] come from one [bitop_backward_full], so projecting the
   pair and projecting the eight-field answer are the same thing. *)
Lemma itv_bitop_backward_E (op : bool -> bool -> bool) (i2 i1 i0 : interval)
  (n : nat) :
  n = bitop_width i2 i1 i0 ->
  itv_bitop_backward op i2 i1 i0
  = match bitop_backward (signed_table op (S (n + 6))) (S (n + 6))
            (signed_win (n + 6)
               (trunc_lo_pow (n + 6) (fst i2)) (trunc_hi_pow (n + 6) (snd i2))
               (trunc_lo_pow (n + 6) (fst i1)) (trunc_hi_pow (n + 6) (snd i1))
               (trunc_lo_pow (n + 6) (fst i0)) (trunc_hi_pow (n + 6) (snd i0))) with
    | None => ZInterval.bottom
    | Some p => bitop_unpack n p
    end.
Proof.
  move=> ->.
  rewrite /itv_bitop_backward /itv_bitop_backward_pair /bitop_pack
          /bitop_backward_pair /bitop_backward /qproj /selP.
  by case: (bitop_backward_full _ _ _) => [q |]; case: side.
Qed.

(** The window's solution set, with this side's operand first — which is the
   order the [Top] layer argues in, since it is the operand being refined. The
   two orders are the same set of triples read two ways ([selZ]), so the
   translation is one [case: side]. *)
Definition sig_AB (opZ : Z -> Z -> Z) (aA bA aB bB a0 b0 c : Z) : Prop :=
  aA <= c <= bA
  /\ exists y z, aB <= y <= bB /\ a0 <= z <= b0 /\ opZ c y = z.

Lemma signed_solutions_AB (opZ : Z -> Z -> Z) (a2 b2 a1 b1 a0 b0 c : Z) :
  (forall x y, opZ x y = opZ y x) ->
  (signed_solutions opZ a2 b2 a1 b1 a0 b0 c
   <-> sig_AB opZ (selP a2 a1) (selP b2 b1) (selP a1 a2) (selP b1 b2) a0 b0 c).
Proof.
  move=> Hcomm. rewrite /signed_solutions /sig_AB /selZ /selP. case: side.
  - split.
    + move=> [c2 [c1 [c0 [H2 [H1 [H0 [Heq ->]]]]]]].
      split; first exact H1. exists c2, c0. by rewrite Hcomm.
    + move=> [Hc [y [z [Hy [Hz Heq]]]]]. exists y, c, z.
      by rewrite -Hcomm.
  - split.
    + move=> [c2 [c1 [c0 [H2 [H1 [H0 [Heq ->]]]]]]].
      split; first exact H2. by exists c1, c0.
    + move=> [Hc [y [z [Hy [Hz Heq]]]]]. by exists c, y, z.
Qed.

(** The theorem. Compared with the one-operand-at-a-time version it differs in
   two places, both consequences of the one symmetric window:

   - all three operands are truncated at [m = n + 6], so [mid = n + 3] is no
     longer a truncation width but only the range in which a solution is its
     own witness ([Hin]);
   - [Hrep] additionally reports that the representative lands inside
     [±2^mid]. That is what the tighter truncation of the refined operand used
     to give for free — [a2 >= -2^mid] bounded the reported [h] from below —
     and it comes out of [solution_contract] at [n] with no extra work. *)
Theorem itv_bitop_backward_most_precise
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (i2 i1 i0 : interval) :
  bitop_agree opZ op -> (forall x y, opZ x y = opZ y x) ->
  MostPrecise (A:=itv) (itv_bitop_backward op i2 i1 i0)
    (collecting_binary_backward_left opZ
       (γ[itv] (selP i2 i1)) (γ[itv] (selP i1 i2)) (γ[itv] i0)).
Proof.
  move=> Hag Hcomm.
  set iA := selP i2 i1. set iB := selP i1 i2.
  set Sol := collecting_binary_backward_left opZ
               (γ[itv] iA) (γ[itv] iB) (γ[itv] i0).
  set n := bitop_width i2 i1 i0.
  set mid := (n + 3)%nat. set m := (n + 6)%nat.
  rewrite (itv_bitop_backward_E op i2 i1 i0 n erefl) -/m.
  have Hnmid : (n <= mid)%nat by rewrite /mid; lia.
  have Hmidm : (mid <= m)%nat by rewrite /mid /m; lia.
  have Hnm : (n <= m)%nat by rewrite /m; lia.
  have Hmid3 : (mid + 3)%nat = m by rewrite /mid /m; lia.
  have Hpn : 0 < 2 ^ Z.of_nat n := pow2_pos n.
  have Hpmid : 0 < 2 ^ Z.of_nat mid := pow2_pos mid.
  have Hnmid_le : 2 ^ Z.of_nat n <= 2 ^ Z.of_nat mid
    by apply: Z.pow_le_mono_r; lia.
  have Hmidm_le : 2 ^ Z.of_nat mid <= 2 ^ Z.of_nat m
    by apply: Z.pow_le_mono_r; lia.
  (* The three intervals fit the chosen width, hence every wider one. *)
  have Hw := bitop_width_spec i2 i1 i0. rewrite -/n in Hw.
  have F2 : itv_fits n i2 by apply: itv_fits_absmax; lia.
  have F1 : itv_fits n i1 by apply: itv_fits_absmax; lia.
  have F0 : itv_fits n i0 by apply: itv_fits_absmax; lia.
  have FA : itv_fits n iA by rewrite /iA /selP; case: side.
  have FB : itv_fits n iB by rewrite /iB /selP; case: side.
  have FAmid : itv_fits mid iA := itv_fits_le n mid iA Hnmid FA.
  have FBmid : itv_fits mid iB := itv_fits_le n mid iB Hnmid FB.
  have F0mid : itv_fits mid i0 := itv_fits_le n mid i0 Hnmid F0.
  set a2 := trunc_lo_pow m (fst i2). set b2 := trunc_hi_pow m (snd i2).
  set a1 := trunc_lo_pow m (fst i1). set b1 := trunc_hi_pow m (snd i1).
  set a0 := trunc_lo_pow m (fst i0). set b0 := trunc_hi_pow m (snd i0).
  set aA := trunc_lo_pow m (fst iA). set bA := trunc_hi_pow m (snd iA).
  set aB := trunc_lo_pow m (fst iB). set bB := trunc_hi_pow m (snd iB).
  have EaA : selP a2 a1 = aA by rewrite /aA /a2 /a1 /iA /selP; case: side.
  have EbA : selP b2 b1 = bA by rewrite /bA /b2 /b1 /iA /selP; case: side.
  have EaB : selP a1 a2 = aB by rewrite /aB /a2 /a1 /iB /selP; case: side.
  have EbB : selP b1 b2 = bB by rewrite /bB /b2 /b1 /iB /selP; case: side.
  have HaA := trunc_lo_fits m n (fst iA) (proj1 FA) Hnm.
  have HbA := trunc_hi_fits m n (snd iA) (proj2 FA) Hnm.
  have HaB := trunc_lo_fits m n (fst iB) (proj1 FB) Hnm.
  have HbB := trunc_hi_fits m n (snd iB) (proj2 FB) Hnm.
  have Ha0 := trunc_lo_fits m n (fst i0) (proj1 F0) Hnm.
  have Hb0 := trunc_hi_fits m n (snd i0) (proj2 F0) Hnm.
  have Hfit : win_signed_fits m a2 b2 a1 b1 a0 b0.
  { have K2l := trunc_lo_fits m n (fst i2) (proj1 F2) Hnm.
    have K2h := trunc_hi_fits m n (snd i2) (proj2 F2) Hnm.
    have K1l := trunc_lo_fits m n (fst i1) (proj1 F1) Hnm.
    have K1h := trunc_hi_fits m n (snd i1) (proj2 F1) Hnm.
    rewrite /win_signed_fits. by repeat split; lia. }
  (* The DP speaks in window order; this side reads it in its own. *)
  have Key : forall c, signed_solutions opZ a2 b2 a1 b1 a0 b0 c
                       <-> sig_AB opZ aA bA aB bB a0 b0 c.
  { move=> c. rewrite (signed_solutions_AB opZ a2 b2 a1 b1 a0 b0 c Hcomm).
    by rewrite EaA EbA EaB EbB. }
  (* Truncated solutions are genuine solutions. *)
  have Hsub : forall c, sig_AB opZ aA bA aB bB a0 b0 c -> c ∈ Sol.
  { move=> c [[HlA HhA] [y [z [[HlB HhB] [[Hl0 Hh0] Heq]]]]].
    apply/(in_bsol opZ iA iB i0 c). split; first exact: (trunc_gamma m).
    exists y, z.
    split; first exact: (trunc_gamma m). by split; first exact: (trunc_gamma m). }
  (* A solution the window can hold is a truncated solution: only its two
     witnesses need to be brought in, which costs three bits. *)
  have Hin : forall c, c ∈ Sol -> - 2 ^ Z.of_nat mid <= c < 2 ^ Z.of_nat mid ->
                  sig_AB opZ aA bA aB bB a0 b0 c.
  { move=> c Hc Hrange.
    have [HcA [y [z [Hy [Hz Heq]]]]] := proj1 (in_bsol opZ iA iB i0 c) Hc.
    have [d2 [d1 [d0 [K2 [K1 [K0 [Keq [B2 [B1 [B0 [Kin [_ _]]]]]]]]]]]] :=
      solution_contract opZ op Hag mid iA iB i0 c y z
        FAmid FBmid F0mid HcA Hy Hz Heq.
    rewrite Hmid3 in B1 B0.
    have Hd2 : d2 = c := Kin Hrange.
    split; first by apply: (gamma_trunc m); [exact HcA | lia].
    exists d1, d0.
    split; first exact: (gamma_trunc m).
    split; first exact: (gamma_trunc m).
    by rewrite -Hd2. }
  (* Any solution has a representative inside the window, in the same region —
     and inside [±2^mid], which is what the tighter truncation used to give. *)
  have Hrep : forall c, c ∈ Sol ->
      exists d, sig_AB opZ aA bA aB bB a0 b0 d
                /\ - 2 ^ Z.of_nat mid <= d < 2 ^ Z.of_nat mid
                /\ (2 ^ Z.of_nat n <= c -> 2 ^ Z.of_nat n <= d)
                /\ (c < - 2 ^ Z.of_nat n -> d < - 2 ^ Z.of_nat n).
  { move=> c Hc.
    have [HcA [y [z [Hy [Hz Heq]]]]] := proj1 (in_bsol opZ iA iB i0 c) Hc.
    have [d2 [d1 [d0 [K2 [K1 [K0 [Keq [B2 [B1 [B0 [_ [Kup Kdn]]]]]]]]]]]] :=
      solution_contract opZ op Hag n iA iB i0 c y z FA FB F0 HcA Hy Hz Heq.
    rewrite -/mid in B2 B1 B0.
    exists d2. split; last by split; [exact B2 | split].
    split; first by apply: (gamma_trunc m); [exact K2 | lia].
    exists d1, d0.
    split; first by apply: (gamma_trunc m); [exact K1 | lia].
    split; first by apply: (gamma_trunc m); [exact K0 | lia].
    exact: Keq. }
  case Hres: (bitop_backward (signed_table op (S m)) (S m)
                (signed_win m a2 b2 a1 b1 a0 b0)) => [[lo hi]|]; last first.
  { (* Unsatisfiable: no representative, so no solution at all. *)
    apply: most_precise_bottom => c Hc.
    have [d [Hd _]] := Hrep c Hc.
    exact: (bitop_backward_signed_none opZ op m a2 b2 a1 b1 a0 b0
              Hag Hfit Hres d (proj2 (Key d) Hd)). }
  have [Hl0' [Hh0' Hbd0']] :=
    bitop_backward_signed opZ op m a2 b2 a1 b1 a0 b0 lo hi Hag Hfit Hres.
  set l := lo - 2 ^ Z.of_nat m. set h := hi - 2 ^ Z.of_nat m.
  rewrite -/l in Hl0'. rewrite -/h in Hh0'.
  have Hl : sig_AB opZ aA bA aB bB a0 b0 l := proj1 (Key l) Hl0'.
  have Hh : sig_AB opZ aA bA aB bB a0 b0 h := proj1 (Key h) Hh0'.
  have Hbd : forall c, sig_AB opZ aA bA aB bB a0 b0 c -> l <= c <= h.
  { move=> c Hc. rewrite -/l -/h. exact: Hbd0' c (proj2 (Key c) Hc). }
  have HlSol : l ∈ Sol := Hsub l Hl.
  have HhSol : h ∈ Sol := Hsub h Hh.
  (* The two bounds, each conditioned on its [Top] test not firing. *)
  have Hbound : forall c, c ∈ Sol ->
      (- 2 ^ Z.of_nat n <= l -> l <= c) /\ (h < 2 ^ Z.of_nat n -> c <= h).
  { move=> c Hc.
    case: (Z.lt_ge_cases c (- 2 ^ Z.of_nat mid)) => Hc1.
    - have [d [Hd [Hdr [_ Hdn]]]] := Hrep c Hc.
      have Hdlt : d < - 2 ^ Z.of_nat n by apply: Hdn; lia.
      have [Hld Hdh] := Hbd d Hd. by split; lia.
    - case: (Z.lt_ge_cases c (2 ^ Z.of_nat mid)) => Hc2.
      + have [X Y] := Hbd c (Hin c Hc (conj Hc1 Hc2)). by split.
      + have [d [Hd [Hdr [Hup _]]]] := Hrep c Hc.
        have Hdge : 2 ^ Z.of_nat n <= d by apply: Hup; lia.
        have [Hld Hdh] := Hbd d Hd. by split; lia. }
  rewrite /bitop_unpack -/m -/l -/h.
  apply: is_alpha_is_most_precise.
  apply/Conjunction.is_alpha_pair_iff; split.
  - case Hlt: (l <? - 2 ^ Z.of_nat n).
    + apply: glbtop_top_of_unbounded => N.
      apply: (bsol_unbounded_down opZ op Hag n iA iB i0 l FA FB F0) => //.
      by apply/Z.ltb_lt.
    + apply: glbtop_of_min => // z Hz.
      apply: (proj1 (Hbound z Hz)). by apply/Z.ltb_ge.
  - case Hgt: (2 ^ Z.of_nat n <=? h).
    + apply: lubtop_top_of_unbounded => N.
      apply: (bsol_unbounded_up opZ op Hag n iA iB i0 h FA FB F0) => //.
      by apply/Z.leb_le.
    + apply: lubtop_of_max => // z Hz.
      apply: (proj2 (Hbound z Hz)). by apply/Z.leb_gt.
Qed.

(** The answer never grows its operand: it is [MostPrecise] for a set that is
   a subset of [γ] of the operand it refines, so its own [γ] is below that. No
   case analysis on the bounds is needed — this is the optimality half of
   [MostPrecise] at that operand. *)
Corollary itv_bitop_backward_below
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (i2 i1 i0 : interval) :
  bitop_agree opZ op -> (forall x y, opZ x y = opZ y x) ->
  γ[itv] (itv_bitop_backward op i2 i1 i0) ⊆ γ[itv] (selP i2 i1).
Proof.
  move=> Hag Hcomm.
  have [_ Hopt] := itv_bitop_backward_most_precise opZ op i2 i1 i0 Hag Hcomm.
  apply: (Hopt (selP i2 i1)).
  by move=> c /(in_bsol opZ (selP i2 i1) (selP i1 i2) i0) [Hc _].
Qed.

End Side.

(** * The two sides, named.

   [side = false] is the left operand and [side = true] the right, and the two
   are the two projections of the one pair the scan returns. The right one's
   solution set is the left one's with the operands exchanged, which is
   [collecting_binary_backward_left_comm] — the only place commutativity is
   used, and all three operations have it. *)
Definition itv_bitop_backward_left (op : bool -> bool -> bool)
  (i2 i1 i0 : interval) : interval :=
  fst (itv_bitop_backward_pair op i2 i1 i0).

Definition itv_bitop_backward_right (op : bool -> bool -> bool)
  (i2 i1 i0 : interval) : interval :=
  snd (itv_bitop_backward_pair op i2 i1 i0).

Theorem itv_bitop_backward_left_most_precise
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (i2 i1 i0 : interval) :
  bitop_agree opZ op -> (forall x y, opZ x y = opZ y x) ->
  MostPrecise (A:=itv) (itv_bitop_backward_left op i2 i1 i0)
    (collecting_binary_backward_left opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof. exact: (itv_bitop_backward_most_precise false opZ op i2 i1 i0). Qed.

Corollary itv_bitop_backward_left_below
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (i2 i1 i0 : interval) :
  bitop_agree opZ op -> (forall x y, opZ x y = opZ y x) ->
  γ[itv] (itv_bitop_backward_left op i2 i1 i0) ⊆ γ[itv] i2.
Proof. exact: (itv_bitop_backward_below false opZ op i2 i1 i0). Qed.

Theorem itv_bitop_backward_right_most_precise
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (i2 i1 i0 : interval) :
  bitop_agree opZ op -> (forall x y, opZ x y = opZ y x) ->
  MostPrecise (A:=itv) (itv_bitop_backward_right op i2 i1 i0)
    (collecting_binary_backward_right opZ (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hag Hcomm.
  apply: (most_precise_set_equiv _ _ _
            (collecting_binary_backward_left_comm opZ Hcomm
               (γ[itv] i1) (γ[itv] i2) (γ[itv] i0))).
  exact: (itv_bitop_backward_most_precise true opZ op i2 i1 i0).
Qed.

Corollary itv_bitop_backward_right_below
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (i2 i1 i0 : interval) :
  bitop_agree opZ op -> (forall x y, opZ x y = opZ y x) ->
  γ[itv] (itv_bitop_backward_right op i2 i1 i0) ⊆ γ[itv] i1.
Proof. exact: (itv_bitop_backward_below true opZ op i2 i1 i0). Qed.

(** ** The three concrete operations.

   [Z.land], [Z.lor] and [Z.lxor] are bitwise and commutative, so each is an
   instance of both theorems above. *)

Corollary itv_backward_land_left_most_precise (i2 i1 i0 : interval) :
  MostPrecise (A:=itv) (itv_bitop_backward_left land_op i2 i1 i0)
    (collecting_binary_backward_left Z.land (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  exact: (itv_bitop_backward_left_most_precise _ _ _ _ _ land_op_agree Z.land_comm).
Qed.

Corollary itv_backward_lor_left_most_precise (i2 i1 i0 : interval) :
  MostPrecise (A:=itv) (itv_bitop_backward_left lor_op i2 i1 i0)
    (collecting_binary_backward_left Z.lor (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  exact: (itv_bitop_backward_left_most_precise _ _ _ _ _ lor_op_agree Z.lor_comm).
Qed.

Corollary itv_backward_lxor_left_most_precise (i2 i1 i0 : interval) :
  MostPrecise (A:=itv) (itv_bitop_backward_left lxor_op i2 i1 i0)
    (collecting_binary_backward_left Z.lxor (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  exact: (itv_bitop_backward_left_most_precise _ _ _ _ _ lxor_op_agree Z.lxor_comm).
Qed.

Corollary itv_backward_land_right_most_precise (i2 i1 i0 : interval) :
  MostPrecise (A:=itv) (itv_bitop_backward_right land_op i2 i1 i0)
    (collecting_binary_backward_right Z.land (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  exact: (itv_bitop_backward_right_most_precise _ _ _ _ _ land_op_agree Z.land_comm).
Qed.

Corollary itv_backward_lor_right_most_precise (i2 i1 i0 : interval) :
  MostPrecise (A:=itv) (itv_bitop_backward_right lor_op i2 i1 i0)
    (collecting_binary_backward_right Z.lor (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  exact: (itv_bitop_backward_right_most_precise _ _ _ _ _ lor_op_agree Z.lor_comm).
Qed.

Corollary itv_backward_lxor_right_most_precise (i2 i1 i0 : interval) :
  MostPrecise (A:=itv) (itv_bitop_backward_right lxor_op i2 i1 i0)
    (collecting_binary_backward_right Z.lxor (γ[itv] i2) (γ[itv] i1) (γ[itv] i0)).
Proof.
  exact: (itv_bitop_backward_right_most_precise _ _ _ _ _ lxor_op_agree Z.lxor_comm).
Qed.

(** * The low-level refinement interface.

   The last step, identical for the three operations: package the two
   refinements as one [itv_binary_result] through [Backward.pair], at [most_precise].
   [BackwardInterfaceTheory.v] does all the work; what has to be supplied per
   operation is (i) each raw backward function never grows its operand and
   (ii) each is [ternary_best] at γ.

   (i) is generic here — both refinements end in a [refine_by], so
   [itv_meet_lower_bound_l] gives it — and (ii) is the [Top]-layer theorem
   above, at each side, transported across the meet. The transport is free of content: the
   DP's answer is already inside [γ i2] ([itv_bitop_backward_left_below]), so
   the meet does not change the concretization at all, and [MostPrecise] only
   reads its abstract argument through γ. *)

(** One operation's four obligations, from the two [Top]-layer theorems. Stated
   on an arbitrary [opZ]/[op] pair so the three instances are one line each. *)
Section Interface.

Context (opZ : Z -> Z -> Z) (op : bool -> bool -> bool).
Hypothesis Hag : bitop_agree opZ op.
Hypothesis Hcomm : forall x y, opZ x y = opZ y x.

Lemma bitop_backward_itv_left_best :
  ternary_best nbitv nbitv nbitv itv
    (fun i2 i1 i0 => refine_by i2 (itv_bitop_backward_left op (`i2) (`i1) (`i0)))
    (collecting_binary_backward_left opZ).
Proof using Hag Hcomm op opZ.
  move=> [i2 H2] [i1 H1] [i0 H0].
  apply: (most_precise_gamma_equiv (A:=itv) _ _ _
            (refine_by_gamma_eq (exist _ i2 H2) _
               (itv_bitop_backward_left_below opZ op i2 i1 i0 Hag Hcomm))).
  exact: itv_bitop_backward_left_most_precise.
Qed.

Lemma bitop_backward_itv_right_best :
  ternary_best nbitv nbitv nbitv itv
    (fun i2 i1 i0 => refine_by i1 (itv_bitop_backward_right op (`i2) (`i1) (`i0)))
    (collecting_binary_backward_right opZ).
Proof using Hag Hcomm op opZ.
  move=> [i2 H2] [i1 H1] [i0 H0].
  apply: (most_precise_gamma_equiv (A:=itv) _ _ _
            (refine_by_gamma_eq (exist _ i1 H1) _
               (itv_bitop_backward_right_below opZ op i2 i1 i0 Hag Hcomm))).
  exact: itv_bitop_backward_right_most_precise.
Qed.

End Interface.

(** Both refinements are a meet, so "never grows its operand" is the generic
   fact, for every [op] at once. *)
Lemma bitop_refine_by_lower_bound (i : nb_interval) (r : interval) :
  refine_by i r ⊑[itv] (`i).
Proof. exact: itv_meet_lower_bound_l. Qed.

(** ** The three packaged transfer functions. *)

Lemma impl_backward_interval_iand_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.land) (collecting_binary_backward_right Z.land)
    impl_backward_interval_iand.
Proof.
  move=> i2 i1 i0.
  rewrite /impl_backward_interval_iand impl_backward_itv_pair_eq. move: i2 i1 i0.
  apply: (impl_backward_itv_most_precise nbitv
            (fun i2 i1 i0 => refine_by i2 (fst (solve_iand i2 i1 i0)))
            (fun i2 i1 i0 => refine_by i1 (snd (solve_iand i2 i1 i0))) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.land)).
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - exact: (bitop_backward_itv_left_best Z.land land_op land_op_agree Z.land_comm).
  - exact: (bitop_backward_itv_right_best Z.land land_op land_op_agree Z.land_comm).
Qed.

Lemma impl_backward_interval_ior_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.lor) (collecting_binary_backward_right Z.lor)
    impl_backward_interval_ior.
Proof.
  move=> i2 i1 i0.
  rewrite /impl_backward_interval_ior impl_backward_itv_pair_eq. move: i2 i1 i0.
  apply: (impl_backward_itv_most_precise nbitv
            (fun i2 i1 i0 => refine_by i2 (fst (solve_ior i2 i1 i0)))
            (fun i2 i1 i0 => refine_by i1 (snd (solve_ior i2 i1 i0))) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.lor)).
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - exact: (bitop_backward_itv_left_best Z.lor lor_op lor_op_agree Z.lor_comm).
  - exact: (bitop_backward_itv_right_best Z.lor lor_op lor_op_agree Z.lor_comm).
Qed.

Lemma impl_backward_interval_ixor_most_precise :
  backward_itv_most_precise
    (collecting_binary_backward_left Z.lxor) (collecting_binary_backward_right Z.lxor)
    impl_backward_interval_ixor.
Proof.
  move=> i2 i1 i0.
  rewrite /impl_backward_interval_ixor impl_backward_itv_pair_eq. move: i2 i1 i0.
  apply: (impl_backward_itv_most_precise nbitv
            (fun i2 i1 i0 => refine_by i2 (fst (solve_ixor i2 i1 i0)))
            (fun i2 i1 i0 => refine_by i1 (snd (solve_ixor i2 i1 i0))) _ _
            (@collecting_binary_backward_empty_iff _ _ _ Z.lxor)).
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - move=> i2 i1 i0. exact: bitop_refine_by_lower_bound.
  - exact: (bitop_backward_itv_left_best Z.lxor lxor_op lxor_op_agree Z.lxor_comm).
  - exact: (bitop_backward_itv_right_best Z.lxor lxor_op lxor_op_agree Z.lxor_comm).
Qed.


(** * Why not solve-then-meet: the [Z.lxor] witness.

    The record of what the DP above buys, kept here because it is the reason
    the DP exists. Solve-then-meet — approximate the solve set, then meet it
    with the incoming operand — is best only when the solve set is exactly
    representable; the gap is [hull(γ i2 ∩ hull T) ≠ hull(γ i2 ∩ T)] for a
    non-convex [T], and it is not specific to [Z.lxor]: backward mul has it
    too ([backward_interval_mul_not_best], [MulBackwardTheory.v]).

    [Z.lxor] is the clean instance. It is its own inverse in each argument, so
    the solve set *is* a forward image and the solve step is best for free
    ([interval_lxor_solve_left_best] below); all the loss is therefore in the
    meet, with no second cause to disentangle — where mul also loses to
    divisibility and to a fuel. The transfer function this section refers to
    is the one that route would give, kept local since nothing calls it. *)

(** * The inverse laws.

    The only arithmetic content of the file. [Z.lxor] recovers either argument
    from the result and the other one, being its own inverse in each — the
    counterpart of the [lia]-discharged [Zadd_inverse_left] and friends. *)

Lemma Zlxor_inverse_left c2 c1 c0 : Z.lxor c2 c1 = c0 <-> Z.lxor c0 c1 = c2.
Proof. split=> <-; by rewrite Z.lxor_assoc Z.lxor_nilpotent Z.lxor_0_r. Qed.

Lemma Zlxor_inverse_right c2 c1 c0 : Z.lxor c2 c1 = c0 <-> Z.lxor c0 c2 = c1.
Proof. rewrite (Z.lxor_comm c2 c1). exact: Zlxor_inverse_left. Qed.

(** * The solve step, which is best.

    [collecting_binary_solve_left Z.lxor S1 S0] is
    [{c2 | ∃ c1 ∈ S1, c0 ∈ S0, c2 ^ c1 = c0}]; the inverse law turns it into
    the forward image of [Z.lxor] over [S0 × S1], which [interval_lxor_alpha]
    abstracts as well as an interval can. Nothing sharper can be returned
    here: a congruence or known-bits refinement of backward lxor has to act on
    the meet below, not on this step. *)

Lemma interval_lxor_solve_left_alpha (i1 i0 : interval) :
  non_bottom i1 -> non_bottom i0 ->
  IsAlpha (A:=itv) (interval_lxor i0 i1)
    (collecting_binary_solve_left Z.lxor (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hnb1 Hnb0.
  apply: (is_alpha_set_equiv (A:=itv) _
            (collecting_binary_forward Z.lxor (γ[itv] i0) (γ[itv] i1))).
  - symmetry.
    exact: (collecting_binary_solve_left_inverse Z.lxor Z.lxor Zlxor_inverse_left).
  - exact: (interval_lxor_alpha i0 i1 Hnb0 Hnb1).
Qed.

Lemma interval_lxor_solve_left_best (i1 i0 : interval) :
  non_bottom i1 -> non_bottom i0 ->
  BestAbstraction (A:=itv) (interval_lxor i0 i1)
    (collecting_binary_solve_left Z.lxor (γ[itv] i1) (γ[itv] i0)).
Proof.
  move=> Hnb1 Hnb0.
  apply: is_alpha_is_best_abstraction. exact: interval_lxor_solve_left_alpha.
Qed.



Local Definition backward_interval_lxor_left (i2 i1 i0 : nb_interval) : interval :=
  ZInterval.meet (`i2) (interval_lxor (`i0) (`i1)).

(** * Precision: sound, not exact, not best.

    One witness settles both, and it isolates the structural gap: the solve
    step is *best* here (proved just above), so any loss must come from the
    meet, and it does.

    [i1 = [1,1]] against [i0 = [0,2]] solves to [{1} ^ {0,1,2} = {0,1,3}],
    whose best interval is [[0,3]] — the hole at [2] is exactly what an
    interval cannot record. Meeting with [i2 = [2,2]] therefore keeps
    [[2,2]], while the concrete backward set is empty: [2 ^ 1 = 3 ∉ γ i0].

    Cf. [MulBackwardTheory.v], where the same shape loses for a second,
    independent reason (divisibility) that has no analogue here. *)

(** The operands' non-bottomness is part of their type, so the examples have
    to supply it. [nb i] is [i] with that proof found by [lia] (or by [done],
    for the [Top] bounds where [non_bottom] is [True]). *)
Local Definition nbI (i : interval) (H : non_bottom i) : nb_interval := exist _ i H.
Local Notation nb i := (nbI i ltac:(by simpl; try lia)) (only parsing).
Local Notation N := WithTop.NotTop.

Example backward_interval_lxor_hull_only :
  backward_interval_lxor_left (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2))
  = (N 2, N 2).
Proof. reflexivity. Qed.

(** The concrete backward set of that witness is empty. Both statements below
    are this fact against the non-empty [[2,2]] the function returns. *)
Lemma backward_interval_lxor_witness_empty (c2 : Z) :
  c2 ∈ collecting_binary_backward_left Z.lxor
         (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2)) -> False.
Proof.
  unfold_set. move=> [c1 [c0 [H2 [H1 [H0 Heq]]]]].
  unfold_set in H2; unfold_set in H1; unfold_set in H0; simpl in *.
  have Hc2e : c2 = 2 by lia.
  have Hc1e : c1 = 1 by lia.
  move: Heq. rewrite Hc2e Hc1e.
  have -> : Z.lxor 2 1 = 3 by reflexivity.
  lia.
Qed.

Example backward_interval_lxor_not_exact :
  ~ ExactlyRepresents (A:=itv)
      (backward_interval_lxor_left (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2)))
      (collecting_binary_backward_left Z.lxor
         (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2))).
Proof.
  move=> [Hunder _].
  (* [2] is in the abstract result … *)
  have H2 : 2 ∈ γ[itv] (backward_interval_lxor_left
                          (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2)))
    by rewrite backward_interval_lxor_hull_only; apply/itv_gammaP; reflexivity.
  (* … and the concrete backward set it would have to belong to is empty. *)
  exact: (backward_interval_lxor_witness_empty _ (Hunder _ H2)).
Qed.

(** The bestness statement. [IsAlpha αS S] is the Galois-connection form of
    "αS is the best abstraction of S" (cf. [is_alpha_iff_best_abstraction]);
    it fails because the backward set is empty while the result is the
    non-empty [[2,2]], so the γ-empty [[5,4]] is a strictly better answer. *)
Example backward_interval_lxor_not_best :
  ~ IsAlpha (A:=itv)
      (backward_interval_lxor_left (nb (N 2, N 2)) (nb (N 1, N 1)) (nb (N 0, N 2)))
      (collecting_binary_backward_left Z.lxor
         (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2))).
Proof.
  move=> /(_ (N 5, N 4)) [Hle _].
  have Hsub : collecting_binary_backward_left Z.lxor
                (γ[itv] (N 2, N 2)) (γ[itv] (N 1, N 1)) (γ[itv] (N 0, N 2))
              ⊆ γ[itv] (N 5, N 4).
  { move=> c2 Hc2. exfalso. exact: backward_interval_lxor_witness_empty Hc2. }
  (* [IsAlpha] would force the result ⊑ [[5,4]]; it computes to [[2,2]], and
     [[5,4]] is γ-empty ([5 > 4]), so that inclusion is false. *)
  have Hle' : (N 2, N 2) ⊑[itv] (N 5, N 4)
    by rewrite -backward_interval_lxor_hull_only; exact: Hle Hsub.
  move: Hle' => /is_includedP. simpl. done.
Qed.
