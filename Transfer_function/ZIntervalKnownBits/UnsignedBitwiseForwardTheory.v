(* UnsignedBitwiseForwardTheory.v - Correctness and bestness of the forward bitwise
   digit DP of [UnsignedBitwiseForwardOps.v], on interval x known-bits.

   The executable core ([bitop_forward], one digit-DP parameterised by the
   4-bit truth table [op]) computes, for a window of width [W], the exact
   least and greatest value of
<<
       { opZ c2 c1 | lo2 <= c2 <= hi2 /\ kb2 c2 /\ lo1 <= c1 <= hi1 /\ kb1 c1 }
>>
   (and [None] when no such pair exists). This file proves that, and reads the
   answer as the best interval abstraction of that set.

   The automaton is [BitOpBackwardOps.v]'s with two operands instead of three
   and one aggregate instead of eight, so the whole DP layer below is that
   file's theory transposed: [FReaches] for [Reaches], [fattained] /
   [fcovered] for [attained] / [covered], and the same three facts about the
   merge. The *bridge* — [prefix], [one_step_abs] and its instances, [prefix_S],
   [bits_determine] — is not transposed but reused verbatim from
   [BitOpBackwardTheory.v]: it is a statement about one operand against one
   bound pair and knows nothing of the arity.

   What differs, and is the only genuinely new thing here, is which value the
   table aggregates. Backward it is a *selected operand's* prefix, constrained
   by that operand's own bound pair; forward it is the *result's* prefix,
   constrained by nothing — [two_step] has no [one_step] for it. So the
   accumulated value carries no flags, and the completeness statement has to
   supply its range ([0 <= v < 2^n] at depth [n]) itself, where backward it
   came from the operand's window.

   The table is [BitOpBackwardOps.v]'s sparse association list. A flat 16-slot
   record is the shape that should ship ([todo/prove_dpe_route.md] measures it
   at 3-8x); it changes only the four merge lemmas below, since nothing after
   [step_ftable_ok] mentions [In]. *)

Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia ZArith List Bool.
Require Import Abstraction AbstractLattice AbstractionCombination.
Require Import Primitives.
Require Import ZIntervalKnownBits.
Require Import ZTheory.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.BitwiseOps.
Require Import Transfer_function.ZInterval.BitAutomatonOps.
Require Import Transfer_function.ZInterval.BitAutomatonTheory.
Require Import Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps.
Open Scope Z_scope.

(** * Reachability of result prefixes.

   [FReaches op w W n s v]: the window has width [W]; [n] high bits have been
   consumed (bits [W-1 .. W-n]); the tight-prefix state of the two operands is
   [s] and the accumulated prefix of the *result* — the value of its bits
   [W-1 .. W-n] — is [v]. The next step consumes bit [W-1-n]. *)
Inductive FReaches (op : bool -> bool -> bool) (w : FWin) (W : nat)
  : nat -> FFlags -> Z -> Prop :=
| FReaches0 : FReaches op w W O fflags_init 0
| FReachesS (n : nat) (s s' : FFlags) (v v' : Z) (b2 b1 : bool) :
    FReaches op w W n s v ->
    two_step s (fwdigits w (W - 1 - n)) b2 b1 = Some s' ->
    v' = v + (if op b2 b1 then 2 ^ Z.of_nat (W - 1 - n) else 0) ->
    FReaches op w W (S n) s' v'.

Lemma FReaches_O (op : bool -> bool -> bool) (w : FWin) (W : nat)
  (s : FFlags) (v : Z) :
  FReaches op w W O s v -> s = fflags_init /\ v = 0.
Proof. by move=> H; inversion H; subst. Qed.

Lemma FReaches_inv (op : bool -> bool -> bool) (w : FWin) (W n : nat)
    (s' : FFlags) (v' : Z) :
  FReaches op w W (S n) s' v' ->
  exists s v b2 b1, FReaches op w W n s v
     /\ two_step s (fwdigits w (W - 1 - n)) b2 b1 = Some s'
     /\ v' = v + (if op b2 b1 then 2^Z.of_nat (W - 1 - n) else 0).
Proof.
  move=> H. inversion H. subst.
  eexists. eexists. eexists. eexists. split. exact H1. split. exact H2. done.
Qed.

(** [FReachesS] with the bit index supplied as an equation, which is how every
   caller has it. *)
Lemma FReaches_digit (op : bool -> bool -> bool) (w : FWin) (W n k : nat)
  (s s' : FFlags) (v : Z) (b2 b1 : bool) :
  k = (W - 1 - n)%nat ->
  FReaches op w W n s v -> two_step s (fwdigits w k) b2 b1 = Some s' ->
  FReaches op w W (S n) s' (v + (if op b2 b1 then 2^Z.of_nat k else 0)).
Proof. move=> Hk H H1. subst k. by apply: (FReachesS op w W n s s' v _ b2 b1 H H1). Qed.

(** Reachability is prefix-closed, which is what turns "the table is empty at
   depth [n]" into "nothing reaches depth [W]" and lets the fold stop. *)
Lemma FReaches_prefix (op : bool -> bool -> bool) (w : FWin) (W m n : nat)
  (s : FFlags) (v : Z) :
  (n <= m)%nat -> FReaches op w W m s v -> exists s' v', FReaches op w W n s' v'.
Proof.
  move=> Hnm H; elim: H n Hnm => [| k s0 s' v0 v' b2 b1 H IH Hstep Heq] n Hnm.
  - have -> : n = O by lia.
    by exists fflags_init, 0; apply: FReaches0.
  - case: (Nat.eq_dec n (S k)) => [->|Hne].
    + by exists s', v'; apply: (FReachesS op w W k s0 s' v0 v' b2 b1).
    + by apply: (IH n); lia.
Qed.

(** * The reached value's range.

   A prefix reached at depth [n] has consumed [n] digits, so it lies in
   [[0, 2^n)] and is a multiple of [2 ^ (W - n)]. Backward this came from the
   result operand's own window; here nothing constrains the accumulator but
   the digits themselves, so it is proved from the recurrence. *)
Lemma FReaches_range (op : bool -> bool -> bool) (w : FWin) (W : nat) :
  forall n s v, (n <= W)%nat -> FReaches op w W n s v ->
    exists m, 0 <= m < 2 ^ Z.of_nat n /\ v = m * 2 ^ Z.of_nat (W - n).
Proof.
  elim=> [| n IH] s v Hle HR.
  - have [_ Hv] := FReaches_O op w W s v HR. exists 0. rewrite Hv /=. by split; lia.
  - have Hk1 : (W - n = S (W - S n))%nat by lia.
    have Hk2 : (W - 1 - n = W - S n)%nat by lia.
    have [s0 [v0 [b2 [b1 [HR0 [_ Hv]]]]]] := FReaches_inv op w W n s v HR.
    have [m [Hm0 Hm]] := IH s0 v0 (ltac:(lia) : (n <= W)%nat) HR0.
    rewrite Hk1 pow2_S in Hm.
    exists (2*m + (if op b2 b1 then 1 else 0)).
    split; first by rewrite pow2_S; destruct (op b2 b1); lia.
    rewrite Hv Hm Hk2. by destruct (op b2 b1); ring.
Qed.

Corollary FReaches_ge0 (op : bool -> bool -> bool) (w : FWin) (W n : nat)
  (s : FFlags) (v : Z) : (n <= W)%nat -> FReaches op w W n s v -> 0 <= v.
Proof.
  move=> Hle HR. have [m [Hm0 ->]] := FReaches_range op w W n s v Hle HR.
  have := pow2_pos (W - n). nia.
Qed.

(** [min] and [max] of two reachable values are reachable: the reachable set of
   a state may have holes, but it is closed under choosing between two of its
   own elements. This is what makes the merge keep exact endpoints. *)
Lemma fmin_lo_of (op : bool -> bool -> bool) (w : FWin) (W n : nat)
  (s : FFlags) (v1 v2 : Z) :
  FReaches op w W n s v1 -> FReaches op w W n s v2 ->
  FReaches op w W n s (Z.min v1 v2).
Proof.
  move=> H1 H2.
  by have [-> | ->] : Z.min v1 v2 = v1 \/ Z.min v1 v2 = v2 by lia.
Qed.

Lemma fmax_hi_of (op : bool -> bool -> bool) (w : FWin) (W n : nat)
  (s : FFlags) (v1 v2 : Z) :
  FReaches op w W n s v1 -> FReaches op w W n s v2 ->
  FReaches op w W n s (Z.max v1 v2).
Proof.
  move=> H1 H2.
  by have [-> | ->] : Z.max v1 v2 = v1 \/ Z.max v1 v2 = v2 by lia.
Qed.

(** * The table invariant.

   [fattained]: every recorded endpoint is a genuinely reachable prefix.
   [fcovered] : every reachable prefix lies inside some recorded entry.

   Together they say the endpoints are exactly the extremes, without claiming
   the recorded interval has no holes — which it does have. *)
Definition fattained (op : bool -> bool -> bool) (w : FWin) (W n : nat)
  (t : FTable) : Prop :=
  forall s r, In (s, r) t ->
    FReaches op w W n s (fr_lo r) /\ FReaches op w W n s (fr_hi r).

Definition fcovered (op : bool -> bool -> bool) (w : FWin) (W n : nat)
  (t : FTable) : Prop :=
  forall s v, FReaches op w W n s v ->
    exists r, In (s, r) t /\ fr_lo r <= v <= fr_hi r.

Definition ftable_ok (op : bool -> bool -> bool) (w : FWin) (W n : nat)
  (t : FTable) : Prop :=
  fattained op w W n t /\ fcovered op w W n t.

Lemma ftable_ok_init (op : bool -> bool -> bool) (w : FWin) (W : nat) :
  ftable_ok op w W O fdp_init.
Proof.
  split.
  - move=> s r [Heq | []]. case: Heq => <- <- /=. by split; exact: FReaches0.
  - move=> s v Hv. have [Hs HEq] := FReaches_O op w W s v Hv.
    exists freach_zero. rewrite Hs HEq /=. split; [by left | by split].
Qed.

(** * [fflags_eqb] is a decision procedure for equality of [FFlags]. *)
Lemma fflags_eqb_true (s1 s2 : FFlags) : fflags_eqb s1 s2 = true -> s1 = s2.
Proof.
  case: s1 s2 => a1 a2 a3 a4 [] b1 b2 b3 b4.
  rewrite /fflags_eqb /= => H.
  move: H; case: a1; case: b1; case: a2; case: b2;
    case: a3; case: b3; case: a4; case: b4; by [].
Qed.

(** * [ftable_add]: the three facts the DP needs.

   [freach_le r0 r] is containment of reaches: the bounds widen. Every merge
   moves the entry it touches up this order, and that is all the covering
   arguments need to know about merges. *)
Definition freach_le (r0 r : FReach) : Prop :=
  fr_lo r <= fr_lo r0 /\ fr_hi r0 <= fr_hi r.

Lemma freach_le_refl (r : FReach) : freach_le r r.
Proof. by split; lia. Qed.

Lemma freach_le_trans {r0 r1 r2 : FReach} :
  freach_le r0 r1 -> freach_le r1 r2 -> freach_le r0 r2.
Proof. move=> [L1 H1] [L2 H2]. by split; lia. Qed.

Lemma freach_le_join_l (r0 r : FReach) : freach_le r0 (freach_join r0 r).
Proof. rewrite /freach_le /freach_join /=. lia. Qed.

Lemma freach_le_join_r (r0 r : FReach) : freach_le r (freach_join r0 r).
Proof. rewrite /freach_le /freach_join /=. lia. Qed.

(** Where an entry of the merged table can have come from. *)
Lemma In_ftable_add (a : FFlags) (b r : FReach) (s : FFlags) (t : FTable) :
  In (a, b) (ftable_add s r t) ->
  (a = s /\ (b = r \/ exists r0, In (s, r0) t /\ b = freach_join r0 r))
  \/ In (a, b) t.
Proof.
  elim: t => [| [s0f r0] tl IH] /=.
  - move=> [Heq | []]. left. case: Heq => <- <-. by split; [| left].
  - case E: (fflags_eqb s0f s) => Hin.
    + move: (fflags_eqb_true s0f s E) => Es. move: Hin => [Heq | Htl].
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

Lemma ftable_add_has (s : FFlags) (r : FReach) (t : FTable) :
  exists r'', In (s, r'') (ftable_add s r t) /\ freach_le r r''.
Proof.
  elim: t => [| [s0 r0] tl IH] /=.
  - exists r. by split; [left | exact: freach_le_refl].
  - case Hf: (fflags_eqb s0 s).
    + move: (fflags_eqb_true s0 s Hf) => <-.
      exists (freach_join r0 r). by split; [left | exact: freach_le_join_r].
    + case: IH => [r' [Hin Hle]]. exists r'. by split; [right |].
Qed.

Lemma ftable_add_preserves (s : FFlags) (r : FReach) (t : FTable) :
  forall s' r0, In (s', r0) t ->
  exists r'', In (s', r'') (ftable_add s r t) /\ freach_le r0 r''.
Proof.
  elim: t => [| [s0 r0] tl IH] /=; first by move=> s' ? [].
  case Hf: (fflags_eqb s0 s).
  - move=> s' r1 [Heq | Htl].
    + case: Heq => <- <-.
      by exists (freach_join r0 r); split; [left | exact: freach_le_join_l].
    + exists r1. by split; [right | exact: freach_le_refl].
  - move=> s' r1 [Heq | Htl].
    + case: Heq => <- <-. exists r0. by split; [left | exact: freach_le_refl].
    + case: (IH s' r1 Htl) => [r'' [Hin Hle]]. exists r''. by split; [right |].
Qed.

Lemma ftable_add_attained (op : bool -> bool -> bool) (w : FWin) (W n : nat)
  (s : FFlags) (r : FReach) (t : FTable) :
  fattained op w W n t ->
  FReaches op w W n s (fr_lo r) -> FReaches op w W n s (fr_hi r) ->
  fattained op w W n (ftable_add s r t).
Proof.
  move=> Hall Hlo Hhi s' r' Hin.
  case: (In_ftable_add s' r' r s t Hin) => [[-> Hb] | Hold]; last exact: Hall Hold.
  case: Hb => [-> | [r0 [Hin0 ->]]]; first by split.
  have [Hlo0 Hhi0] := Hall s r0 Hin0.
  rewrite /freach_join /=. split.
  - exact: (fmin_lo_of op w W n s (fr_lo r0) (fr_lo r)).
  - exact: (fmax_hi_of op w W n s (fr_hi r0) (fr_hi r)).
Qed.

(** * [push]: one digit pair from one source entry.

   [fext pv a r] is the translation the DP performs on a reach: both endpoints
   move by the place value when the result digit [a] is set. Naming it keeps
   [push]'s [let] out of every statement below. *)
Definition fext (pv : Z) (a : bool) (r : FReach) : FReach :=
  {| fr_lo := fr_lo r + (if a then pv else 0);
     fr_hi := fr_hi r + (if a then pv else 0) |}.

Lemma pushE (op : bool -> bool -> bool) (d : FDigits) (pv : Z)
  (s : FFlags) (r : FReach) (b2 b1 : bool) (t : FTable) :
  push op d pv s r b2 b1 t
  = match two_step s d b2 b1 with
    | None => t
    | Some s' => ftable_add s' (fext pv (op b2 b1) r) t
    end.
Proof. by []. Qed.

Lemma push_preserves (op : bool -> bool -> bool) (d : FDigits) (pv : Z)
  (s : FFlags) (r : FReach) (b2 b1 : bool) (acc : FTable) :
  forall s' r0, In (s', r0) acc ->
  exists r'', In (s', r'') (push op d pv s r b2 b1 acc) /\ freach_le r0 r''.
Proof.
  move=> s' r0 Hin. rewrite pushE.
  case: (two_step s d b2 b1) => [s1 |];
    last by exists r0; split; [| exact: freach_le_refl].
  exact: ftable_add_preserves.
Qed.

(** The digit extension of a reach is reached at both endpoints. *)
Lemma FReaches_fext (op : bool -> bool -> bool) (w : FWin) (W n k : nat)
  (s s' : FFlags) (r : FReach) (b2 b1 : bool) :
  k = (W - 1 - n)%nat ->
  two_step s (fwdigits w k) b2 b1 = Some s' ->
  FReaches op w W n s (fr_lo r) -> FReaches op w W n s (fr_hi r) ->
  FReaches op w W (S n) s' (fr_lo (fext (2^Z.of_nat k) (op b2 b1) r))
  /\ FReaches op w W (S n) s' (fr_hi (fext (2^Z.of_nat k) (op b2 b1) r)).
Proof.
  move=> Hk Hstep Hlo Hhi. rewrite /fext /=.
  by split; apply: (FReaches_digit op w W n k s s' _ b2 b1 Hk).
Qed.

Lemma push_attained (op : bool -> bool -> bool) (w : FWin) (W n k : nat)
  (s : FFlags) (r : FReach) (b2 b1 : bool) (acc : FTable) :
  k = (W - 1 - n)%nat ->
  fattained op w W (S n) acc ->
  FReaches op w W n s (fr_lo r) -> FReaches op w W n s (fr_hi r) ->
  fattained op w W (S n) (push op (fwdigits w k) (2^Z.of_nat k) s r b2 b1 acc).
Proof.
  move=> Hk Hacc Hlo Hhi. rewrite pushE.
  case Hstep: (two_step s (fwdigits w k) b2 b1) => [s1 |]; last exact Hacc.
  have [He1 He2] := FReaches_fext op w W n k s s1 r b2 b1 Hk Hstep Hlo Hhi.
  exact: (ftable_add_attained op w W (S n) s1 (fext (2^Z.of_nat k) (op b2 b1) r) acc).
Qed.

Lemma push_has (op : bool -> bool -> bool) (d : FDigits) (s s1 : FFlags)
  (r : FReach) (pv : Z) (b2 b1 : bool) (acc : FTable) :
  two_step s d b2 b1 = Some s1 ->
  exists r'', In (s1, r'') (push op d pv s r b2 b1 acc)
    /\ freach_le (fext pv (op b2 b1) r) r''.
Proof. move=> Hstep. rewrite pushE Hstep. exact: ftable_add_has. Qed.

(** * [step_entry]: the four digit pairs, as four [push]es. *)

Lemma step_entry_preserves (op : bool -> bool -> bool) (d : FDigits)
  (s : FFlags) (r : FReach) (pv : Z) (acc : FTable) :
  forall s' r0, In (s', r0) acc ->
  exists r'', In (s', r'') (step_entry op d pv (s, r) acc) /\ freach_le r0 r''.
Proof.
  move=> s' r0 Hin. rewrite /step_entry.
  case: (push_preserves op d pv s r false false acc s' r0 Hin) => [r1 [H1 K1]].
  case: (push_preserves op d pv s r false true _ s' r1 H1) => [r2 [H2 K2]].
  case: (push_preserves op d pv s r true false _ s' r2 H2) => [r3 [H3 K3]].
  case: (push_preserves op d pv s r true true _ s' r3 H3) => [r4 [H4 K4]].
  exists r4. split; first exact H4.
  exact: freach_le_trans (freach_le_trans (freach_le_trans K1 K2) K3) K4.
Qed.

Lemma step_entry_attained (op : bool -> bool -> bool) (w : FWin) (W n k : nat)
  (s : FFlags) (r : FReach) (acc : FTable) :
  k = (W - 1 - n)%nat ->
  fattained op w W (S n) acc ->
  FReaches op w W n s (fr_lo r) -> FReaches op w W n s (fr_hi r) ->
  fattained op w W (S n) (step_entry op (fwdigits w k) (2^Z.of_nat k) (s, r) acc).
Proof.
  move=> Hk Hacc Hlo Hhi. rewrite /step_entry.
  by do 4! (apply: (push_attained op w W n k s r _ _ _ Hk _ Hlo Hhi)).
Qed.

(** A feasible pair's digit-extension survives all four merges. *)
Lemma step_entry_has (op : bool -> bool -> bool) (d : FDigits)
  (s s1 : FFlags) (r : FReach) (pv : Z) (b2 b1 : bool) (acc : FTable) :
  two_step s d b2 b1 = Some s1 ->
  exists r', In (s1, r') (step_entry op d pv (s, r) acc)
    /\ freach_le (fext pv (op b2 b1) r) r'.
Proof.
  move=> Hstep. rewrite /step_entry.
  have step := push_has op d s s1 r pv _ _ _ Hstep.
  have keep := push_preserves op d pv s r.
  case: b2 Hstep step => Hstep step; case: b1 Hstep step => Hstep step.
  - case: (step (push op d pv s r true false
             (push op d pv s r false true
               (push op d pv s r false false acc)))) => [r0 [H0 K0]].
    by exists r0.
  - case: (step (push op d pv s r false true
             (push op d pv s r false false acc))) => [r0 [H0 K0]].
    case: (keep true true _ s1 r0 H0) => [r1 [H1 K1]].
    exists r1. by split; [| exact: freach_le_trans K0 K1].
  - case: (step (push op d pv s r false false acc)) => [r0 [H0 K0]].
    case: (keep true false _ s1 r0 H0) => [r1 [H1 K1]].
    case: (keep true true _ s1 r1 H1) => [r2 [H2 K2]].
    exists r2. by split; [| exact: freach_le_trans (freach_le_trans K0 K1) K2].
  - case: (step acc) => [r0 [H0 K0]].
    case: (keep false true _ s1 r0 H0) => [r1 [H1 K1]].
    case: (keep true false _ s1 r1 H1) => [r2 [H2 K2]].
    case: (keep true true _ s1 r2 H2) => [r3 [H3 K3]].
    exists r3.
    by split; [| exact: freach_le_trans
                   (freach_le_trans (freach_le_trans K0 K1) K2) K3].
Qed.

(** * [step_ftable]: one DP transition over the whole table. *)

Lemma step_ftable_attained (op : bool -> bool -> bool) (w : FWin) (W n k : nat)
  (t : FTable) :
  k = (W - 1 - n)%nat ->
  fattained op w W n t ->
  fattained op w W (S n) (step_ftable op (fwdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk. elim: t => [| [s r] tl IH] Hall /=; first by move=> ? ? [].
  have [Hlo Hhi] : FReaches op w W n s (fr_lo r) /\ FReaches op w W n s (fr_hi r)
    by apply: Hall; left.
  apply: (step_entry_attained op w W n k s r _ Hk) => //.
  apply: IH => s' r' Hin. by apply: Hall; right.
Qed.

Lemma step_ftable_has (op : bool -> bool -> bool) (w : FWin) (W k : nat)
  (t : FTable) (s s1 : FFlags) (r : FReach) (b2 b1 : bool) :
  In (s, r) t ->
  two_step s (fwdigits w k) b2 b1 = Some s1 ->
  exists r', In (s1, r') (step_ftable op (fwdigits w k) (2 ^ Z.of_nat k) t)
    /\ freach_le (fext (2^Z.of_nat k) (op b2 b1) r) r'.
Proof.
  elim: t => [| [s0 r0] tl IH] //= [Heq | Htl] Hstep.
  - case: Heq => Hs Hr. subst s0 r0.
    exact: (step_entry_has op (fwdigits w k) s s1 r _ b2 b1 _ Hstep).
  - case: (IH Htl Hstep) => [r' [Hin K]].
    case: (step_entry_preserves op (fwdigits w k) s0 r0 (2^Z.of_nat k)
             (step_ftable op (fwdigits w k) (2 ^ Z.of_nat k) tl) s1 r' Hin)
      => [r'' [Hin'' K'']].
    exists r''. by split; [| exact: freach_le_trans K K''].
Qed.

(** The digit extension is a translation, so it carries containment. Stated
   with [pv] a variable — with [2 ^ Z.of_nat k] in its place [lia] gives up. *)
Lemma fext_between (pv v : Z) (a : bool) (r : FReach) :
  fr_lo r <= v <= fr_hi r ->
  fr_lo (fext pv a r) <= v + (if a then pv else 0)
  /\ v + (if a then pv else 0) <= fr_hi (fext pv a r).
Proof. rewrite /fext /=. case: a; lia. Qed.

Lemma step_ftable_covered (op : bool -> bool -> bool) (w : FWin) (W n k : nat)
  (t : FTable) :
  k = (W - 1 - n)%nat ->
  fcovered op w W n t ->
  fcovered op w W (S n) (step_ftable op (fwdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk Hcov s' v' Hv'.
  have [s [v [b2 [b1 [Hv [Hstep Heq]]]]]] := FReaches_inv op w W n s' v' Hv'.
  rewrite -Hk in Hstep.
  case: (Hcov s v Hv) => [r [Hin [Hl Hh]]].
  case: (step_ftable_has op w W k t s s' r b2 b1 Hin Hstep) => [r' [Hin' [Hl' Hh']]].
  have [Hb1 Hb2] := fext_between (2^Z.of_nat k) v (op b2 b1) r (conj Hl Hh).
  exists r'. split; first exact Hin'.
  rewrite Heq -Hk.
  by split; [exact: Z.le_trans Hl' Hb1 | exact: Z.le_trans Hb2 Hh'].
Qed.

Lemma step_ftable_ok (op : bool -> bool -> bool) (w : FWin) (W n k : nat)
  (t : FTable) :
  k = (W - 1 - n)%nat ->
  ftable_ok op w W n t ->
  ftable_ok op w W (S n) (step_ftable op (fwdigits w k) (2 ^ Z.of_nat k) t).
Proof.
  move=> Hk [Ha Hc]. split.
  - exact: (step_ftable_attained op w W n k t Hk).
  - exact: (step_ftable_covered op w W n k t Hk).
Qed.

(** * The fold over the [W] digits, high to low.

   [ffold op m w t] consumes bits [m-1 .. 0]; [fdp_fold] is it at [m = nbits]
   on [fdp_init]. The place value is threaded, so the step is presented at the
   index's own [2 ^ Z.of_nat k]. *)
Definition ffold (op : bool -> bool -> bool) (m : nat) (w : FWin) (t : FTable)
  : FTable := fdp_scan op m w (pow2_nat m) t.

Lemma ffold_S (op : bool -> bool -> bool) (k : nat) (w : FWin) (t : FTable) :
  ffold op (S k) w t
  = match t with
    | nil => nil
    | _ :: _ => ffold op k w (step_ftable op (fwdigits w k) (2 ^ Z.of_nat k) t)
    end.
Proof. by rewrite /ffold /pow2_nat -[2 ^ Z.of_nat k]pow2_of_nat_div2. Qed.

Lemma fdp_foldE (op : bool -> bool -> bool) (nbits : nat) (w : FWin) :
  fdp_fold op nbits w = ffold op nbits w fdp_init.
Proof. by []. Qed.

Lemma ffold_ok (op : bool -> bool -> bool) (w : FWin) (W : nat) :
  forall m t, (m <= W)%nat ->
  ftable_ok op w W (W - m) t -> ftable_ok op w W W (ffold op m w t).
Proof.
  elim=> [| m IH] t Hle Hok.
  - by rewrite Nat.sub_0_r in Hok.
  - rewrite ffold_S; case: t Hok => [| e tl] Hok.
    + (* The table is empty, so nothing reaches depth [W - S m] and a fortiori
         nothing reaches depth [W]. *)
      case: Hok => _ Hcov0; split; first by move=> s r [].
      move=> s v Hv.
      have [s' [v' Hv']] :=
        FReaches_prefix op w W W (W - S m) s v (Nat.le_sub_l W (S m)) Hv.
      by case: (Hcov0 s' v' Hv') => [r [[] _]].
    + apply: IH; first lia.
      have -> : (W - m = S (W - S m))%nat by lia.
      apply: (step_ftable_ok op w W (W - S m) m (e :: tl)); last exact Hok. lia.
Qed.

(** * [freach_extremes]: the global min and max over the terminal states. *)

Lemma freach_extremes_none (t : FTable) : freach_extremes t = None -> t = nil.
Proof.
  case: t => [| [s0 r0] tl] //=.
  by case: (freach_extremes tl) => [[p q] |].
Qed.

(** Soundness and attainment of the two reported extremes, in one induction
    over the table. The two are attained by two *different* entries in general
    — of two singleton entries neither spans both — so each gets its own
    existential. *)
Lemma freach_extremes_ok (t : FTable) (lo hi : Z) :
  freach_extremes t = Some (lo, hi) ->
  (forall s r, In (s, r) t -> lo <= fr_lo r /\ fr_hi r <= hi)
  /\ (exists s r, In (s, r) t /\ lo = fr_lo r)
  /\ (exists s r, In (s, r) t /\ hi = fr_hi r).
Proof.
  move: lo hi. elim: t => [| [s0 r0] tl IH] lo hi /=; first by [].
  destruct (freach_extremes tl) as [[p q] |] eqn:E; move=> [Hlo Hhi].
  - have [Hb [[sa [ra [Hina Hla]]] [sb [rb [Hinb Hhb]]]]] := IH p q erefl.
    subst lo hi. split; last split.
    + move=> s r [[_ <-] | Hin]; first lia.
      have [H1 H2] := Hb _ _ Hin. lia.
    + case: (Z.le_gt_cases (fr_lo r0) p) => H.
      * exists s0, r0. split; [by left | lia].
      * exists sa, ra. split; [by right | lia].
    + case: (Z.le_gt_cases (fr_hi r0) q) => H.
      * exists sb, rb. split; [by right | lia].
      * exists s0, r0. split; [by left | lia].
  - move: (freach_extremes_none _ E) => ->. subst lo hi.
    split; last split.
    + by move=> s r [[_ <-] | []]; lia.
    + by exists s0, r0; split; [left |].
    + by exists s0, r0; split; [left |].
Qed.

(** * The specification of the executable core, on the DP's own terms.

   [bitop_forward] returns [Some (lo, hi)] exactly when some result prefix is
   reachable at depth [W], and then [lo] and [hi] are reachable and bracket
   every reachable value. *)
Theorem bitop_forward_extremes
  (op : bool -> bool -> bool) (W : nat) (w : FWin) (lo hi : Z) :
  bitop_forward op W w = Some (lo, hi) ->
  (exists s, FReaches op w W W s lo) /\ (exists s, FReaches op w W W s hi)
  /\ (forall s v, FReaches op w W W s v -> lo <= v <= hi).
Proof.
  rewrite /bitop_forward fdp_foldE.
  have [Hatt Hcov] : ftable_ok op w W W (ffold op W w fdp_init).
  { apply: (ffold_ok op w W W); first lia.
    rewrite Nat.sub_diag. exact: ftable_ok_init. }
  move=> Hres.
  have [Hb [[sa [ra [Hina Hla]]] [sb [rb [Hinb Hhb]]]]] := freach_extremes_ok _ _ _ Hres.
  split; last split.
  - exists sa. rewrite Hla. exact: (proj1 (Hatt _ _ Hina)).
  - exists sb. rewrite Hhb. exact: (proj2 (Hatt _ _ Hinb)).
  - move=> s v Hv. case: (Hcov s v Hv) => [r [Hin [Hl Hh]]].
    have [H1 H2] := Hb s r Hin. lia.
Qed.

Theorem bitop_forward_none
  (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_forward op W w = None -> forall s v, ~ FReaches op w W W s v.
Proof.
  rewrite /bitop_forward fdp_foldE.
  have [_ Hcov] : ftable_ok op w W W (ffold op W w fdp_init).
  { apply: (ffold_ok op w W W); first lia.
    rewrite Nat.sub_diag. exact: ftable_ok_init. }
  destruct (freach_extremes (ffold op W w fdp_init)) as [q |] eqn:E;
    first by [].
  move=> _ s v Hv. case: (Hcov s v Hv) => [r [Hin _]].
  by rewrite (freach_extremes_none _ E) in Hin.
Qed.

(** * The bridge: from the automaton's flags to actual integers.

   Everything above is about [FReaches], a relation on flag states and prefix
   values. What the flags *mean* is [BitOpBackwardTheory.v]'s account,
   unchanged: [prefix k x] is [x / 2^k], [prefix_S] is the recurrence, and
   [one_step_in] / [one_step_inv] read the guard in both directions. Those are
   statements about one operand against one bound pair and are reused verbatim;
   only their assembly into a *pair* of operands is new. *)

(** The flag state a pair of prefixes occupies at level [k]. *)
Definition fprefix_flags (w : FWin) (k : nat) (p2 p1 : Z) : FFlags :=
  {| g2_lo := p2 =? prefix k (fw_lo2 w); g2_hi := p2 =? prefix k (fw_hi2 w);
     g1_lo := p1 =? prefix k (fw_lo1 w); g1_hi := p1 =? prefix k (fw_hi1 w) |}.

(** The flag state a pair of numbers occupies at level [k]. *)
Definition fflags_at (w : FWin) (k : nat) (x2 x1 : Z) : FFlags :=
  fprefix_flags w k (prefix k x2) (prefix k x1).

(** The pair lies in the window's two intervals. *)
Definition in_fwin (w : FWin) (x2 x1 : Z) : Prop :=
  fw_lo2 w <= x2 <= fw_hi2 w /\ fw_lo1 w <= x1 <= fw_hi1 w.

(** Two digits at one position, against the two mask pairs. *)
Definition fkb_digit (w : FWin) (k : nat) (b2 b1 : bool) : bool :=
  digit_ok (testbit_nat (fw_may2 w) k) (testbit_nat (fw_mst2 w) k) b2
  && digit_ok (testbit_nat (fw_may1 w) k) (testbit_nat (fw_mst1 w) k) b1.

Definition fwin_kb (W : nat) (w : FWin) (x2 x1 : Z) : Prop :=
  forall k, (k < W)%nat ->
    fkb_digit w k (testbit_nat x2 k) (testbit_nat x1 k) = true.

(** Every bound of the window is a [W]-bit non-negative number: what the sign /
   [Top] layer has to establish by truncation. The DP never looks outside. *)
Definition fwin_fits (w : FWin) (W : nat) : Prop :=
  0 <= fw_lo2 w < 2 ^ Z.of_nat W /\ 0 <= fw_hi2 w < 2 ^ Z.of_nat W /\
  0 <= fw_lo1 w < 2 ^ Z.of_nat W /\ 0 <= fw_hi1 w < 2 ^ Z.of_nat W.

Lemma fwin_kb_split (W : nat) (w : FWin) (x2 x1 : Z) :
  fwin_kb W w x2 x1
  <-> kb_val W (fw_may2 w) (fw_mst2 w) x2 /\ kb_val W (fw_may1 w) (fw_mst1 w) x1.
Proof.
  rewrite /fwin_kb /fkb_digit /kb_val. split.
  - move=> H. split; move=> k Hk; by move: (H k Hk) => /andP [A B].
  - move=> [H2 H1] k Hk. by rewrite (H2 k Hk) (H1 k Hk).
Qed.

(** One transition, on a pair that really satisfies the window at this bit: it
   always succeeds, and lands on the pair's own flag state one level down. *)
Lemma two_step_in (w : FWin) (k : nat) (x2 x1 : Z) :
  in_fwin w x2 x1 ->
  fkb_digit w k (testbit_nat x2 k) (testbit_nat x1 k) = true ->
  two_step (fflags_at w (S k) x2 x1) (fwdigits w k)
           (testbit_nat x2 k) (testbit_nat x1 k)
  = Some (fflags_at w k x2 x1).
Proof.
  move=> [[L2 H2] [L1 H1]] Hkb.
  move: Hkb. rewrite /fkb_digit /two_step /fflags_at /fprefix_flags /fwdigits /=.
  move=> ->.
  by rewrite (one_step_in _ _ _ k L2 H2) (one_step_in _ _ _ k L1 H1).
Qed.

(** Read backwards: a step that succeeded had its extended prefixes inside the
   bounds' prefixes, its digits legal against the masks, and its successor is
   the extended pair's flag state. *)
Lemma two_step_inv (w : FWin) (k : nat) (p2 p1 : Z) (b2 b1 : bool)
  (s' : FFlags) :
  prefix (S k) (fw_lo2 w) <= p2 <= prefix (S k) (fw_hi2 w) ->
  prefix (S k) (fw_lo1 w) <= p1 <= prefix (S k) (fw_hi1 w) ->
  two_step (fprefix_flags w (S k) p2 p1) (fwdigits w k) b2 b1 = Some s' ->
  fkb_digit w k b2 b1 = true
  /\ prefix k (fw_lo2 w) <= 2*p2 + (if b2 then 1 else 0) <= prefix k (fw_hi2 w)
  /\ prefix k (fw_lo1 w) <= 2*p1 + (if b1 then 1 else 0) <= prefix k (fw_hi1 w)
  /\ s' = fprefix_flags w k (2*p2 + (if b2 then 1 else 0))
                         (2*p1 + (if b1 then 1 else 0)).
Proof.
  move=> [L2 H2] [L1 H1].
  rewrite /two_step /fprefix_flags /fwdigits /=.
  (* The known-bits guard must have passed, which is the first conclusion. *)
  case Hg: (digit_ok (testbit_nat (fw_may2 w) k) (testbit_nat (fw_mst2 w) k) b2
            && digit_ok (testbit_nat (fw_may1 w) k) (testbit_nat (fw_mst1 w) k) b1) => //=.
  case E2: (one_step (p2 =? prefix (S k) (fw_lo2 w)) (p2 =? prefix (S k) (fw_hi2 w))
              (testbit_nat (fw_lo2 w) k) (testbit_nat (fw_hi2 w) k) b2) => [[e2 h2] |] //.
  case E1: (one_step (p1 =? prefix (S k) (fw_lo1 w)) (p1 =? prefix (S k) (fw_hi1 w))
              (testbit_nat (fw_lo1 w) k) (testbit_nat (fw_hi1 w) k) b1) => [[e1 h1] |] //.
  move=> [] Hs.
  have [A2 [B2 [C2 D2]]] := one_step_inv _ _ _ _ _ _ _ _ L2 H2 E2.
  have [A1 [B1 [C1 D1]]] := one_step_inv _ _ _ _ _ _ _ _ L1 H1 E1.
  rewrite -(prefix_S k (fw_lo2 w)) -(prefix_S k (fw_hi2 w)) in A2 B2 C2 D2.
  rewrite -(prefix_S k (fw_lo1 w)) -(prefix_S k (fw_hi1 w)) in A1 B1 C1 D1.
  split; first by rewrite /fkb_digit.
  split; [done | split; [done |]].
  by rewrite -Hs C2 D2 C1 D1.
Qed.

(** * Soundness of the DP: every genuine pair is reachable.

   The result's prefix at level [k], scaled back to its place, is exactly the
   value the DP accumulates after consuming [W - k] bits. The result is
   presented as a third number [c0] pinned by the digit constraint rather than
   as [opZ c2 c1], so that the DP layer never mentions a concrete operation;
   [bits_determine] identifies the two at the end. *)
Theorem FReaches_of_window (op : bool -> bool -> bool) (w : FWin) (W : nat)
  (c2 c1 c0 : Z) :
  fwin_fits w W ->
  in_fwin w c2 c1 ->
  fwin_kb W w c2 c1 ->
  0 <= c2 < 2 ^ Z.of_nat W ->
  0 <= c1 < 2 ^ Z.of_nat W ->
  0 <= c0 < 2 ^ Z.of_nat W ->
  (forall k, (k < W)%nat ->
     testbit_nat c0 k = op (testbit_nat c2 k) (testbit_nat c1 k)) ->
  forall n, (n <= W)%nat ->
    FReaches op w W n (fflags_at w (W - n) c2 c1)
      (prefix (W - n) c0 * 2 ^ Z.of_nat (W - n)).
Proof.
  move=> Hfit Hin Hkb Hc2 Hc1 Hc0 Hbits.
  move: Hfit => [F1 [F2 [F3 F4]]].
  elim=> [_ | n IH Hle].
  - rewrite Nat.sub_0_r /fflags_at /fprefix_flags.
    have E : forall x, 0 <= x < 2 ^ Z.of_nat W -> prefix W x = 0 := prefix_top W.
    rewrite !E // Z.mul_0_l. by apply: FReaches0.
  - have Hn : (n < W)%nat by lia.
    set k := (W - S n)%nat.
    have Hk1 : (W - n = S k)%nat by rewrite /k; lia.
    have Hk2 : (W - 1 - n = k)%nat by rewrite /k; lia.
    have IHn := IH (ltac:(lia) : (n <= W)%nat).
    rewrite Hk1 in IHn.
    apply: (FReachesS op w W n (fflags_at w (S k) c2 c1) (fflags_at w k c2 c1)
              _ _ (testbit_nat c2 k) (testbit_nat c1 k) IHn).
    + rewrite Hk2. apply: two_step_in; first exact Hin.
      apply: Hkb. rewrite /k; lia.
    + rewrite Hk2 (prefix_S k c0) pow2_S -(Hbits k (ltac:(rewrite /k; lia) : (k < W)%nat)).
      case: (testbit_nat c0 k); lia.
Qed.

(** * Completeness of the DP: every reachable value is a genuine result.

   At depth [n] the state and the accumulated value come from a pair of
   prefixes inside the bounds' prefixes, together with the value's own prefix,
   whose bottom [n] digits are the operation of theirs and are legal against
   the masks. The value's *range* is proved here rather than assumed: unlike
   the operands it has no bound pair in the window to inherit it from. *)
Theorem FReaches_witness (op : bool -> bool -> bool) (w : FWin) (W : nat) :
  fwin_fits w W ->
  forall n s v, (n <= W)%nat -> FReaches op w W n s v ->
  exists p2 p1 p0 : Z,
    v = p0 * 2 ^ Z.of_nat (W - n)
    /\ s = fprefix_flags w (W - n) p2 p1
    /\ prefix (W - n) (fw_lo2 w) <= p2 <= prefix (W - n) (fw_hi2 w)
    /\ prefix (W - n) (fw_lo1 w) <= p1 <= prefix (W - n) (fw_hi1 w)
    /\ 0 <= p0 < 2 ^ Z.of_nat n
    /\ (forall j, (j < n)%nat ->
          testbit_nat p0 j = op (testbit_nat p2 j) (testbit_nat p1 j))
    /\ (forall j, (j < n)%nat ->
          fkb_digit w (W - n + j) (testbit_nat p2 j) (testbit_nat p1 j) = true).
Proof.
  move=> Hfit. move: (Hfit) => [F1 [F2 [F3 F4]]].
  elim=> [| n IH] s v Hle HR.
  - have [Hs Hv] := FReaches_O op w W s v HR.
    have E : forall x, 0 <= x < 2 ^ Z.of_nat W -> prefix W x = 0 := prefix_top W.
    exists 0, 0, 0. rewrite Nat.sub_0_r Hs Hv /fprefix_flags !E //.
    split; first by rewrite Z.mul_0_l.
    split; first by [].
    split; first by lia.
    split; first by lia.
    split; first by (rewrite /=; lia).
    by split; move=> j; lia.
  - have Hn : (n < W)%nat by lia.
    set k := (W - S n)%nat.
    have Hk1 : (W - n = S k)%nat by rewrite /k; lia.
    have Hk2 : (W - 1 - n = k)%nat by rewrite /k; lia.
    have [s0 [v0 [b2 [b1 [HR0 [Hstep Hv]]]]]] := FReaches_inv op w W n s v HR.
    have [p2 [p1 [p0 [Hv0 [Hs0 [G2 [G1 [Grng [Gb Gkb]]]]]]]]] :=
      IH s0 v0 (ltac:(lia) : (n <= W)%nat) HR0.
    rewrite Hk1 in Hv0 Hs0 G2 G1.
    rewrite Hk2 Hs0 in Hstep.
    have [Hkb [A2 [A1 Hs']]] := two_step_inv w k p2 p1 b2 b1 s G2 G1 Hstep.
    exists (2*p2 + (if b2 then 1 else 0)), (2*p1 + (if b1 then 1 else 0)),
           (2*p0 + (if op b2 b1 then 1 else 0)).
    split.
    + rewrite Hv Hv0 Hk2 pow2_S. by destruct (op b2 b1); ring.
    + split; first exact Hs'.
      split; first exact A2. split; first exact A1.
      split; first by rewrite pow2_S; destruct (op b2 b1); lia.
      split.
      * case=> [_ | j Hj].
        -- rewrite !bitw_double_0. by [].
        -- rewrite !bitw_double_S. apply: Gb. lia.
      * case=> [_ | j Hj].
        -- rewrite !bitw_double_0.
           have -> : (k + 0 = k)%nat by lia.
           exact Hkb.
        -- rewrite !bitw_double_S.
           have -> : (k + S j = W - n + j)%nat by rewrite Hk1 /k; lia.
           apply: Gkb. lia.
Qed.

(** * The two directions, together.

   At depth [W] the level is [0], where a prefix *is* the number ([prefix_0]). *)
Theorem FReaches_full_iff (op : bool -> bool -> bool) (w : FWin) (W : nat) (v : Z) :
  fwin_fits w W ->
  ((exists s, FReaches op w W W s v)
   <-> (exists c2 c1, in_fwin w c2 c1 /\ fwin_kb W w c2 c1
          /\ 0 <= v < 2 ^ Z.of_nat W
          /\ (forall j, (j < W)%nat ->
                testbit_nat v j = op (testbit_nat c2 j) (testbit_nat c1 j)))).
Proof.
  move=> Hfit. move: (Hfit) => [F1 [F2 [F3 F4]]].
  have E0 : 2 ^ Z.of_nat 0 = 1 by [].
  split.
  - move=> [s HR].
    have [p2 [p1 [p0 [Hv [Hs [G2 [G1 [Grng [Gb Gkb]]]]]]]]] :=
      FReaches_witness op w W Hfit W s v (Nat.le_refl W) HR.
    rewrite Nat.sub_diag !prefix_0 E0 Z.mul_1_r in Hv G2 G1.
    rewrite Nat.sub_diag in Gkb.
    exists p2, p1.
    split; first by split.
    split.
    + move=> j Hj. have := Gkb j Hj. by rewrite Nat.add_0_l.
    + split; first by rewrite Hv.
      move=> j Hj. by rewrite Hv; apply: Gb.
  - move=> [c2 [c1 [Hin [Hkb [Hrng Hbits]]]]].
    have [[L2 H2] [L1 H1]] := Hin.
    have Hv2 : 0 <= c2 < 2 ^ Z.of_nat W by lia.
    have Hv1 : 0 <= c1 < 2 ^ Z.of_nat W by lia.
    have H := FReaches_of_window op w W c2 c1 v Hfit Hin Hkb Hv2 Hv1 Hrng Hbits W
                (Nat.le_refl W).
    rewrite Nat.sub_diag E0 Z.mul_1_r prefix_0 in H.
    by exists (fflags_at w 0 c2 c1).
Qed.

(** * From digit agreement to the concrete operation.

   A bitwise operation of two [W]-bit non-negative numbers is a [W]-bit
   non-negative number, whatever the table, as long as it maps [false false]
   to [false] — which is what "no bit out of nothing" means and what all three
   concrete tables satisfy. This is the fact the *forward* direction needs and
   the backward one did not: there the result's range came from its own
   window. *)
Lemma bitop_fits (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
  (x y : Z) :
  bitop_agree opZ op -> op false false = false ->
  0 <= x < 2 ^ Z.of_nat W -> 0 <= y < 2 ^ Z.of_nat W ->
  0 <= opZ x y < 2 ^ Z.of_nat W.
Proof.
  move=> Hag Hff Hx Hy.
  have Hhigh : forall i, Z.of_nat W <= i -> Z.testbit (opZ x y) i = false.
  { move=> i Hi. by rewrite Hag (bits_high W x i Hx Hi) (bits_high W y i Hy Hi). }
  have Hnn : 0 <= opZ x y.
  { apply/Z.bits_iff_nonneg_ex. exists (Z.of_nat W) => m Hm.
    apply: Hhigh. lia. }
  split; first exact Hnn.
  case: (Z.eq_dec (opZ x y) 0) => [->|Hnz]; first exact: pow2_pos W.
  apply/Z.log2_lt_pow2; first lia.
  case: (Z.le_gt_cases (Z.of_nat W) (Z.log2 (opZ x y))) => Hcmp; last lia.
  have := Z.bit_log2 (opZ x y) (ltac:(lia) : 0 < opZ x y).
  by rewrite (Hhigh _ Hcmp).
Qed.

(** * The window-level specification of the executable core.

   For a window all of whose bounds fit in [W] non-negative bits, the DP
   returns exactly the least and greatest value of [opZ] over the pairs the
   window admits — bounds and masks alike. *)
Definition fwin_solutions (opZ : Z -> Z -> Z) (W : nat) (w : FWin) (v : Z)
  : Prop :=
  exists c2 c1,
       (fw_lo2 w <= c2 <= fw_hi2 w /\ kb_val W (fw_may2 w) (fw_mst2 w) c2)
    /\ (fw_lo1 w <= c1 <= fw_hi1 w /\ kb_val W (fw_may1 w) (fw_mst1 w) c1)
    /\ v = opZ c2 c1.

Lemma FReaches_fwin_solutions
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) (v : Z) :
  bitop_agree opZ op -> op false false = false -> fwin_fits w W ->
  ((exists s, FReaches op w W W s v) <-> fwin_solutions opZ W w v).
Proof.
  move=> Hag Hff Hfit. have [F1 [F2 [F3 F4]]] := Hfit.
  rewrite (FReaches_full_iff op w W v Hfit) /fwin_solutions. split.
  - move=> [c2 [c1 [Hin [Hkb [Hrng Hbits]]]]].
    move: (Hin) => [[L2 H2] [L1 H1]].
    move: (proj1 (fwin_kb_split W w c2 c1) Hkb) => [K2 K1].
    exists c2, c1. split; first by split. split; first by split.
    apply: (bits_determine opZ op W c2 c1 v Hag Hff _ _ _ Hbits); lia.
  - move=> [c2 [c1 [[[L2 H2] K2] [[[L1 H1] K1] Hv]]]].
    have Hv2 : 0 <= c2 < 2 ^ Z.of_nat W by lia.
    have Hv1 : 0 <= c1 < 2 ^ Z.of_nat W by lia.
    exists c2, c1. split; first by split.
    split; first by apply: (proj2 (fwin_kb_split W w c2 c1)).
    split; first by rewrite Hv; exact: (bitop_fits opZ op W c2 c1).
    move=> j Hj. by rewrite /testbit_nat Hv Hag.
Qed.

Theorem bitop_forward_spec
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin)
  (lo hi : Z) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w W ->
  bitop_forward op W w = Some (lo, hi) ->
  fwin_solutions opZ W w lo
  /\ fwin_solutions opZ W w hi
  /\ (forall c, fwin_solutions opZ W w c -> lo <= c <= hi).
Proof.
  move=> Hag Hff Hfit Hres.
  have [Hlo [Hhi Hbd]] := bitop_forward_extremes op W w lo hi Hres.
  have Key := fun c => FReaches_fwin_solutions opZ op W w c Hag Hff Hfit.
  split; first by apply: (proj1 (Key lo)).
  split; first by apply: (proj1 (Key hi)).
  move=> c Hc. have [s Hs] := proj2 (Key c) Hc. exact: Hbd s c Hs.
Qed.

Theorem bitop_forward_spec_none
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w W ->
  bitop_forward op W w = None ->
  forall c, ~ fwin_solutions opZ W w c.
Proof.
  move=> Hag Hff Hfit Hres c Hc.
  have Hnone := bitop_forward_none op W w Hres.
  have [s Hs] := proj2 (FReaches_fwin_solutions opZ op W w c Hag Hff Hfit) Hc.
  exact: (Hnone s c Hs).
Qed.

(** * The answer as an interval abstraction.

   The window's two operand sets, as sets: an interval bound met with a
   known-bits mask pair. Nothing here is an abstract *domain* — the window is
   not one — so the statement is at the level the window lives at: best
   abstraction of the collecting set over those two sets. A caller with a
   domain whose γ is [fwin_operand2] / [fwin_operand1] (or contained in it)
   gets [binary_best] by rewriting the sets, which is where the derived-mask
   layer lands, and where [BitwiseForwardProductTheory.v] lands [nbzikb]. *)
Definition fwin_operand2 (W : nat) (w : FWin) : ℘ Z :=
  {[ c | fw_lo2 w <= c <= fw_hi2 w /\ kb_val W (fw_may2 w) (fw_mst2 w) c ]}.

Definition fwin_operand1 (W : nat) (w : FWin) : ℘ Z :=
  {[ c | fw_lo1 w <= c <= fw_hi1 w /\ kb_val W (fw_may1 w) (fw_mst1 w) c ]}.

Lemma fwin_solutions_collectingE (opZ : Z -> Z -> Z) (W : nat) (w : FWin) (v : Z) :
  fwin_solutions opZ W w v
  <-> v ∈ collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w).
Proof.
  rewrite /fwin_solutions /collecting_binary_forward /fwin_operand2 /fwin_operand1.
  unfold_set. split.
  - move=> [c2 [c1 [H2 [H1 ->]]]]. by exists c2, c1.
  - move=> [c2 [c1 [H2 [H1 <-]]]]. by exists c2, c1.
Qed.

(** The bestness theorem. Both extremes are attained by genuine pairs and
   bracket every attainable value, which is [is_alpha_itv_attained]'s
   hypothesis exactly. *)
Theorem bitop_forward_itv_is_alpha
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin)
  (lo hi : Z) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w W ->
  bitop_forward op W w = Some (lo, hi) ->
  IsAlpha (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w)).
Proof.
  move=> Hag Hff Hfit Hres.
  have [Hlo [Hhi Hbd]] := bitop_forward_spec opZ op W w lo hi Hag Hff Hfit Hres.
  apply: is_alpha_itv_attained.
  - exact: (proj1 (fwin_solutions_collectingE opZ W w lo)).
  - exact: (proj1 (fwin_solutions_collectingE opZ W w hi)).
  - move=> c Hc. apply: Hbd. exact: (proj2 (fwin_solutions_collectingE opZ W w c)).
Qed.

Corollary bitop_forward_itv_best
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin)
  (lo hi : Z) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w W ->
  bitop_forward op W w = Some (lo, hi) ->
  BestAbstraction (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward opZ (fwin_operand2 W w) (fwin_operand1 W w)).
Proof.
  move=> Hag Hff Hfit Hres. apply: is_alpha_is_best_abstraction.
  exact: bitop_forward_itv_is_alpha.
Qed.

(** [None] is the γ-empty answer, stated as emptiness of the set rather than
   as an interval: [itv] has no best abstraction of the empty set, so there is
   nothing to say at the abstract level here — the caller's bottom does it. *)
Theorem bitop_forward_itv_empty
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w W ->
  bitop_forward op W w = None ->
  forall c, ~ (c ∈ collecting_binary_forward opZ
                 (fwin_operand2 W w) (fwin_operand1 W w)).
Proof.
  move=> Hag Hff Hfit Hres c Hc.
  apply: (bitop_forward_spec_none opZ op W w Hag Hff Hfit Hres c).
  exact: (proj2 (fwin_solutions_collectingE opZ W w c)).
Qed.

(** * The three concrete operations.

   One theorem, three instantiations: the automaton takes the truth table as
   an argument and is indifferent to it, so [Z.lxor] costs exactly what
   [Z.lor] and [Z.land] do. No De Morgan transport — that trick belongs to the
   closed-form scans, which have no [lxor] analogue. *)

Corollary lor_forward_itv_best (W : nat) (w : FWin) (lo hi : Z) :
  fwin_fits w W ->
  lor_forward W w = Some (lo, hi) ->
  BestAbstraction (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward Z.lor (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_best _ _ _ _ _ _ orb_agree orb_ff). Qed.

Corollary land_forward_itv_best (W : nat) (w : FWin) (lo hi : Z) :
  fwin_fits w W ->
  land_forward W w = Some (lo, hi) ->
  BestAbstraction (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward Z.land (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_best _ _ _ _ _ _ andb_agree andb_ff). Qed.

Corollary lxor_forward_itv_best (W : nat) (w : FWin) (lo hi : Z) :
  fwin_fits w W ->
  lxor_forward W w = Some (lo, hi) ->
  BestAbstraction (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward Z.lxor (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_best _ _ _ _ _ _ xorb_agree xorb_ff). Qed.

Corollary lor_forward_itv_empty (W : nat) (w : FWin) :
  fwin_fits w W -> lor_forward W w = None ->
  forall c, ~ (c ∈ collecting_binary_forward Z.lor
                 (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_empty _ _ _ _ orb_agree orb_ff). Qed.

Corollary land_forward_itv_empty (W : nat) (w : FWin) :
  fwin_fits w W -> land_forward W w = None ->
  forall c, ~ (c ∈ collecting_binary_forward Z.land
                 (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_empty _ _ _ _ andb_agree andb_ff). Qed.

Corollary lxor_forward_itv_empty (W : nat) (w : FWin) :
  fwin_fits w W -> lxor_forward W w = None ->
  forall c, ~ (c ∈ collecting_binary_forward Z.lxor
                 (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_empty _ _ _ _ xorb_agree xorb_ff). Qed.

(** The mask-free window: [kb_top] on both operands. It has no computational
   caller and is not meant to acquire one — a window with no known bits is the
   case the Warren scans of [ZInterval/BitwiseOps.v] already handle best and
   far more cheaply. It exists so the results below can be read at [kb_top],
   where the early start is unconditional ([bitop_forward_early_E_itv]). *)
Definition mkfwin_itv (lo2 hi2 lo1 hi1 : Z) : FWin :=
  {| fw_lo2 := lo2; fw_hi2 := hi2; fw_may2 := -1; fw_mst2 := 0;
     fw_lo1 := lo1; fw_hi1 := hi1; fw_may1 := -1; fw_mst1 := 0 |}.

(** The mask-free window is the pure-interval problem: [mkfwin_itv] is
   [kb_top] on both operands, which constrains nothing ([kb_val_top]). *)
Lemma fwin_operand2_itv (W : nat) (lo2 hi2 lo1 hi1 : Z) :
  fwin_operand2 W (mkfwin_itv lo2 hi2 lo1 hi1) ⊆⊇ {[ c | lo2 <= c <= hi2 ]}.
Proof.
  rewrite /fwin_operand2 /mkfwin_itv. unfold_set_equiv => c; unfold_set; split.
  - by move=> [H _].
  - move=> H. by split; [| exact: kb_val_top].
Qed.

Lemma fwin_operand1_itv (W : nat) (lo2 hi2 lo1 hi1 : Z) :
  fwin_operand1 W (mkfwin_itv lo2 hi2 lo1 hi1) ⊆⊇ {[ c | lo1 <= c <= hi1 ]}.
Proof.
  rewrite /fwin_operand1 /mkfwin_itv. unfold_set_equiv => c; unfold_set; split.
  - by move=> [H _].
  - move=> H. by split; [| exact: kb_val_top].
Qed.

(** * The early start.

   Above the highest bit at which either operand's bounds differ, no digit
   choice is available: both tight flags stay set, the table stays the single
   initial state, and its reach is exactly [op] of the two constant prefixes.
   So starting the scan there is *exact*, not an approximation, and this
   section says so as an equality of results — it disturbs nothing proved
   above and can be read on its own.

   The proof is at the level of [fwin_solutions], not of the table: the two
   solution sets differ by a translation, and an [option] of exact extremes is
   determined by its set. Nothing below inspects a flag, which is why the
   argument survives any change to the table representation. *)

(** The same window read as a [k]-bit one: the bounds lose their constant high
   part, the masks are untouched ([kb_val k] reads only bits below [k]). *)
Definition wlow (k : nat) (w : FWin) : FWin :=
  {| fw_lo2 := fw_lo2 w mod 2 ^ Z.of_nat k;
     fw_hi2 := fw_hi2 w mod 2 ^ Z.of_nat k;
     fw_may2 := fw_may2 w; fw_mst2 := fw_mst2 w;
     fw_lo1 := fw_lo1 w mod 2 ^ Z.of_nat k;
     fw_hi1 := fw_hi1 w mod 2 ^ Z.of_nat k;
     fw_may1 := fw_may1 w; fw_mst1 := fw_mst1 w |}.

(** The constant the skipped bits contribute. *)
Definition fconst (opZ : Z -> Z -> Z) (k : nat) (w : FWin) : Z :=
  2 ^ Z.of_nat k * prefix k (opZ (fw_lo2 w) (fw_lo1 w)).

(** What makes the top [nbits - k] bits skippable: both operands' bounds agree
   there — so the operand is constant — and the constant digit is legal
   against that operand's mask. The mask clause is not decoration: without it
   the wide window can be empty where the narrow one is not, and the two
   answers part company. *)
Definition fhigh_forced (nbits k : nat) (w : FWin) : Prop :=
  prefix k (fw_lo2 w) = prefix k (fw_hi2 w)
  /\ prefix k (fw_lo1 w) = prefix k (fw_hi1 w)
  /\ (forall j, (k <= j < nbits)%nat ->
        digit_ok (testbit_nat (fw_may2 w) j) (testbit_nat (fw_mst2 w) j)
                 (testbit_nat (fw_lo2 w) j) = true)
  /\ (forall j, (k <= j < nbits)%nat ->
        digit_ok (testbit_nat (fw_may1 w) j) (testbit_nat (fw_mst1 w) j)
                 (testbit_nat (fw_lo1 w) j) = true).

(** ** The DP reads only the bits it scans.

   [fdp_scan] touches the window solely through [fwdigits w j] for [j < m], so
   masking the bounds above [m] changes nothing. This is what lets the narrow
   run be given the *original* window — no masking step at run time. *)
Lemma fdp_scan_ext (op : bool -> bool -> bool) (m : nat) (w w' : FWin) :
  (forall j, (j < m)%nat -> fwdigits w j = fwdigits w' j) ->
  forall pv t, fdp_scan op m w pv t = fdp_scan op m w' pv t.
Proof.
  elim: m => [| m IH] Hd pv t //=.
  case: t => [| e tl] //.
  rewrite (Hd m (ltac:(lia) : (m < S m)%nat)).
  apply: IH => j Hj. apply: Hd. lia.
Qed.

Lemma fwdigits_wlow (k : nat) (w : FWin) (j : nat) :
  (j < k)%nat -> fwdigits (wlow k w) j = fwdigits w j.
Proof.
  move=> Hj. rewrite /fwdigits /wlow /testbit_nat /=.
  by rewrite !Z.mod_pow2_bits_low //; lia.
Qed.

Lemma bitop_forward_wlow (op : bool -> bool -> bool) (k : nat) (w : FWin) :
  bitop_forward op k (wlow k w) = bitop_forward op k w.
Proof.
  rewrite /bitop_forward /fdp_fold. congr freach_extremes.
  apply: fdp_scan_ext => j Hj. exact: fwdigits_wlow.
Qed.

(** ** Splitting a number, and a bitwise operation, at bit [k]. *)

Lemma prefix_mod_split (k : nat) (x : Z) :
  x = 2 ^ Z.of_nat k * prefix k x + x mod 2 ^ Z.of_nat k.
Proof. rewrite /prefix. have := Z_div_mod_eq_full x (2 ^ Z.of_nat k). lia. Qed.

Lemma glue_pre (k : nat) (P d : Z) : 0 <= d < 2 ^ Z.of_nat k ->
  prefix k (2 ^ Z.of_nat k * P + d) = P
  /\ (2 ^ Z.of_nat k * P + d) mod 2 ^ Z.of_nat k = d.
Proof.
  move=> Hd. have Hp := pow2_pos k. rewrite /prefix. split.
  - have E : 2 ^ Z.of_nat k * P + d = P * 2 ^ Z.of_nat k + d by ring.
    have H1 : (P * 2 ^ Z.of_nat k + d) / 2 ^ Z.of_nat k = P + d / 2 ^ Z.of_nat k
      by apply: Z.div_add_l; lia.
    have H0 : d / 2 ^ Z.of_nat k = 0 by apply: Z.div_small; lia.
    rewrite E H1 H0. lia.
  - have E : 2 ^ Z.of_nat k * P + d = d + P * 2 ^ Z.of_nat k by ring.
    rewrite E Z_mod_plus_full. apply: Z.mod_small. lia.
Qed.

(** Equal prefixes at level [k] is agreement on every bit from [k] up. *)
Lemma prefix_eq_bits (k : nat) (x y : Z) (j : nat) :
  prefix k x = prefix k y -> (k <= j)%nat -> testbit_nat x j = testbit_nat y j.
Proof.
  move=> Hpre Hj.
  have Hk : 0 <= Z.of_nat k by lia.
  have Hd : 0 <= Z.of_nat j - Z.of_nat k by lia.
  have E : forall z, testbit_nat z j
             = Z.testbit (prefix k z) (Z.of_nat j - Z.of_nat k).
  { move=> z. rewrite /prefix /testbit_nat (Z.div_pow2_bits z _ _ Hk Hd).
    congr Z.testbit. lia. }
  by rewrite !E Hpre.
Qed.

(** A bitwise operation commutes with both halves of the split. Neither needs
   the DP; [bitop_agree] is the whole content. The [mod] half additionally
   needs [op false false = false] — above the cut both truncations read
   [false], and only then does the operation. *)
Lemma bitop_pre (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (k : nat)
  (x y : Z) :
  bitop_agree opZ op -> prefix k (opZ x y) = opZ (prefix k x) (prefix k y).
Proof.
  move=> Hag. apply: Z.bits_inj' => n Hn.
  have Hk : 0 <= Z.of_nat k by lia.
  rewrite /prefix !(Z.div_pow2_bits _ _ _ Hk Hn) !Hag. by rewrite !Z.div_pow2_bits.
Qed.

Lemma bitop_mod (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (k : nat)
  (x y : Z) :
  bitop_agree opZ op -> op false false = false ->
  (opZ x y) mod 2 ^ Z.of_nat k
  = opZ (x mod 2 ^ Z.of_nat k) (y mod 2 ^ Z.of_nat k).
Proof.
  move=> Hag Hff. apply: Z.bits_inj' => n Hn.
  case: (Z.lt_ge_cases n (Z.of_nat k)) => Hcmp.
  - have HL : Z.testbit (opZ x y mod 2 ^ Z.of_nat k) n = Z.testbit (opZ x y) n
      by apply: Z.mod_pow2_bits_low; lia.
    have H2 : Z.testbit (x mod 2 ^ Z.of_nat k) n = Z.testbit x n
      by apply: Z.mod_pow2_bits_low; lia.
    have H1 : Z.testbit (y mod 2 ^ Z.of_nat k) n = Z.testbit y n
      by apply: Z.mod_pow2_bits_low; lia.
    by rewrite HL !Hag H2 H1.
  - have HL : Z.testbit (opZ x y mod 2 ^ Z.of_nat k) n = false
      by apply: Z.mod_pow2_bits_high; lia.
    have H2 : Z.testbit (x mod 2 ^ Z.of_nat k) n = false
      by apply: Z.mod_pow2_bits_high; lia.
    have H1 : Z.testbit (y mod 2 ^ Z.of_nat k) n = false
      by apply: Z.mod_pow2_bits_high; lia.
    by rewrite HL Hag H2 H1.
Qed.

(** ** One operand, split.

   Membership of the wide window is membership of the narrow one, shifted by
   the operand's own constant prefix. *)
Lemma operand_low_iff (W k : nat) (lo hi may mst : Z) :
  (k <= W)%nat ->
  prefix k lo = prefix k hi ->
  (forall j, (k <= j < W)%nat ->
     digit_ok (testbit_nat may j) (testbit_nat mst j) (testbit_nat lo j) = true) ->
  forall c, (lo <= c <= hi /\ kb_val W may mst c)
    <-> exists d, (lo mod 2 ^ Z.of_nat k <= d <= hi mod 2 ^ Z.of_nat k
                   /\ kb_val k may mst d)
                  /\ c = 2 ^ Z.of_nat k * prefix k lo + d.
Proof.
  move=> HkW Hpre Hdig c. have Hp := pow2_pos k.
  have Slo := prefix_mod_split k lo. have Shi := prefix_mod_split k hi.
  have Blo := Z.mod_pos_bound lo _ Hp. have Bhi := Z.mod_pos_bound hi _ Hp.
  split.
  - move=> [[Hl Hh] Hkb].
    have Hpc : prefix k c = prefix k lo.
    { have H1 := prefix_mono k lo c Hl. have H2 := prefix_mono k c hi Hh. lia. }
    have Sc := prefix_mod_split k c. have Bc := Z.mod_pos_bound c _ Hp.
    exists (c mod 2 ^ Z.of_nat k). split; last lia.
    split; first lia.
    move=> j Hj.
    have E : testbit_nat (c mod 2 ^ Z.of_nat k) j = testbit_nat c j
      by rewrite /testbit_nat; apply: Z.mod_pow2_bits_low; lia.
    rewrite E. apply: Hkb. lia.
  - move=> [d [[Hd Hkbd] Hc]].
    have Hd0 : 0 <= d < 2 ^ Z.of_nat k by lia.
    have [Hpc Hmc] := glue_pre k (prefix k lo) d Hd0.
    rewrite -Hc in Hpc Hmc.
    split; first lia.
    move=> j Hj.
    case: (Nat.lt_ge_cases j k) => Hjk.
    + have E : testbit_nat c j = testbit_nat d j.
      { rewrite /testbit_nat -Hmc. symmetry. apply: Z.mod_pow2_bits_low. lia. }
      rewrite E. by apply: Hkbd.
    + have E : testbit_nat c j = testbit_nat lo j.
      { apply: (prefix_eq_bits k c lo j); [exact: Hpc | lia]. }
      rewrite E. apply: Hdig. lia.
Qed.

(** ** The two solution sets, split. *)
Lemma fwin_solutions_split
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits k : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  (k <= nbits)%nat -> fhigh_forced nbits k w ->
  forall v, fwin_solutions opZ nbits w v
    <-> exists v', fwin_solutions opZ k (wlow k w) v' /\ v = fconst opZ k w + v'.
Proof.
  move=> Hag Hff HkW [Hp2 [Hp1 [Hd2 Hd1]]] v.
  have Hp := pow2_pos k.
  have Op2 := operand_low_iff nbits k (fw_lo2 w) (fw_hi2 w) (fw_may2 w) (fw_mst2 w)
                HkW Hp2 Hd2.
  have Op1 := operand_low_iff nbits k (fw_lo1 w) (fw_hi1 w) (fw_may1 w) (fw_mst1 w)
                HkW Hp1 Hd1.
  rewrite /fwin_solutions /wlow /fconst /=.
  have Bl2 := Z.mod_pos_bound (fw_lo2 w) _ Hp.
  have Bh2 := Z.mod_pos_bound (fw_hi2 w) _ Hp.
  have Bl1 := Z.mod_pos_bound (fw_lo1 w) _ Hp.
  have Bh1 := Z.mod_pos_bound (fw_hi1 w) _ Hp.
  split.
  - move=> [c2 [c1 [H2 [H1 Hv]]]].
    have [d2 [Hd2' Hc2]] := proj1 (Op2 c2) H2.
    have [d1 [Hd1' Hc1]] := proj1 (Op1 c1) H1.
    have Rd2 : 0 <= d2 < 2 ^ Z.of_nat k by move: Hd2' => [[A B] _]; lia.
    have Rd1 : 0 <= d1 < 2 ^ Z.of_nat k by move: Hd1' => [[A B] _]; lia.
    have [G2p G2m] := glue_pre k (prefix k (fw_lo2 w)) d2 Rd2.
    have [G1p G1m] := glue_pre k (prefix k (fw_lo1 w)) d1 Rd1.
    rewrite -Hc2 in G2p G2m. rewrite -Hc1 in G1p G1m.
    exists (opZ d2 d1). split; first by exists d2, d1.
    (* The two halves of the split, recombined: the high half is [op] of the
       two constant prefixes, the low half is [op] of the two remainders. *)
    have Hpre : prefix k (opZ c2 c1) = prefix k (opZ (fw_lo2 w) (fw_lo1 w)).
    { by rewrite !(bitop_pre opZ op _ _ _ Hag) G2p G1p. }
    have Hmod : (opZ c2 c1) mod 2 ^ Z.of_nat k = opZ d2 d1.
    { by rewrite (bitop_mod opZ op _ _ _ Hag Hff) G2m G1m. }
    have Hs := prefix_mod_split k (opZ c2 c1). rewrite Hpre Hmod in Hs.
    by rewrite Hv Hs.
  - move=> [v' [[d2 [d1 [Hd2' [Hd1' Hv']]]] Hv]].
    have Rd2 : 0 <= d2 < 2 ^ Z.of_nat k by move: Hd2' => [A B]; lia.
    have Rd1 : 0 <= d1 < 2 ^ Z.of_nat k by move: Hd1' => [A B]; lia.
    have [G2p G2m] := glue_pre k (prefix k (fw_lo2 w)) d2 Rd2.
    have [G1p G1m] := glue_pre k (prefix k (fw_lo1 w)) d1 Rd1.
    set c2 := (2 ^ Z.of_nat k * prefix k (fw_lo2 w) + d2).
    set c1 := (2 ^ Z.of_nat k * prefix k (fw_lo1 w) + d1).
    exists c2, c1.
    split; first by apply: (proj2 (Op2 c2)); exists d2.
    split; first by apply: (proj2 (Op1 c1)); exists d1.
    have Hpre : prefix k (opZ c2 c1) = prefix k (opZ (fw_lo2 w) (fw_lo1 w)).
    { by rewrite !(bitop_pre opZ op _ _ _ Hag) -/c2 -/c1 G2p G1p. }
    have Hmod : (opZ c2 c1) mod 2 ^ Z.of_nat k = opZ d2 d1.
    { by rewrite (bitop_mod opZ op _ _ _ Hag Hff) -/c2 -/c1 G2m G1m. }
    have Hs := prefix_mod_split k (opZ c2 c1). rewrite Hpre Hmod in Hs.
    by rewrite Hv Hv' Hs.
Qed.

(** ** The equality.

   [bitop_forward] on the full width is the narrow run shifted by the constant
   the skipped bits contribute. Both runs are given the *same* window: the
   narrow one reads only the bits it scans ([bitop_forward_wlow]), so no
   masking step is needed at run time. *)
Theorem bitop_forward_early_start
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits k : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w nbits -> (k <= nbits)%nat -> fhigh_forced nbits k w ->
  bitop_forward op nbits w
  = match bitop_forward op k w with
    | None => None
    | Some (lo, hi) => Some (fconst opZ k w + lo, fconst opZ k w + hi)
    end.
Proof.
  move=> Hag Hff Hfit HkW Hforced.
  have Hp := pow2_pos k.
  have Hfitl : fwin_fits (wlow k w) k.
  { rewrite /fwin_fits /wlow /=.
    have H1 := Z.mod_pos_bound (fw_lo2 w) _ Hp.
    have H2 := Z.mod_pos_bound (fw_hi2 w) _ Hp.
    have H3 := Z.mod_pos_bound (fw_lo1 w) _ Hp.
    have H4 := Z.mod_pos_bound (fw_hi1 w) _ Hp. by repeat split; lia. }
  have Hsplit := fwin_solutions_split opZ op nbits k w Hag Hff HkW Hforced.
  rewrite -(bitop_forward_wlow op k w).
  case Ek: (bitop_forward op k (wlow k w)) => [[lo' hi'] |];
  case En: (bitop_forward op nbits w) => [[lo hi] |].
  - have [Hlo [Hhi Hbd]] := bitop_forward_spec opZ op nbits w lo hi Hag Hff Hfit En.
    have [Hlo' [Hhi' Hbd']] :=
      bitop_forward_spec opZ op k (wlow k w) lo' hi' Hag Hff Hfitl Ek.
    (* Each extreme is attained on both sides, so two applications of the
       bracket give the two inequalities. *)
    have [u [Hu Hlou]] := proj1 (Hsplit lo) Hlo.
    have [u' [Hu' Hhiu]] := proj1 (Hsplit hi) Hhi.
    have HA := Hbd (fconst opZ k w + lo') (proj2 (Hsplit _) (ex_intro _ lo' (conj Hlo' erefl))).
    have HB := Hbd (fconst opZ k w + hi') (proj2 (Hsplit _) (ex_intro _ hi' (conj Hhi' erefl))).
    have HC := Hbd' u Hu. have HD := Hbd' u' Hu'.
    have -> : lo = fconst opZ k w + lo' by lia.
    have -> : hi = fconst opZ k w + hi' by lia.
    by [].
  - have Hno := bitop_forward_spec_none opZ op nbits w Hag Hff Hfit En.
    have [Hlo' _] := bitop_forward_spec opZ op k (wlow k w) lo' hi' Hag Hff Hfitl Ek.
    by case: (Hno (fconst opZ k w + lo')
                (proj2 (Hsplit _) (ex_intro _ lo' (conj Hlo' erefl)))).
  - have Hno := bitop_forward_spec_none opZ op k (wlow k w) Hag Hff Hfitl Ek.
    have [Hlo _] := bitop_forward_spec opZ op nbits w lo hi Hag Hff Hfit En.
    have [u [Hu _]] := proj1 (Hsplit lo) Hlo. by case: (Hno u Hu).
  - by [].
Qed.

(** ** [fwin_weff] is a legal cut.

   The bit-level content of [span_width]: [Z.lxor l h] is below [2 ^ span], so
   [l] and [h] agree on every bit from [span] up, which is exactly one
   [prefix]-equality. *)

Lemma prefix_of_bits_eq (k : nat) (x y : Z) :
  (forall j, (k <= j)%nat -> testbit_nat x j = testbit_nat y j) ->
  prefix k x = prefix k y.
Proof.
  move=> H. apply: Z.bits_inj' => n Hn.
  have Hk : 0 <= Z.of_nat k by lia.
  rewrite /prefix !(Z.div_pow2_bits _ _ _ Hk Hn).
  have Hj : n + Z.of_nat k = Z.of_nat (Z.to_nat (n + Z.of_nat k)) by rewrite Z2Nat.id; lia.
  rewrite Hj. exact: (H (Z.to_nat (n + Z.of_nat k)) (ltac:(lia))).
Qed.

(** Agreement above [k] is agreement above any higher level, so a [prefix]
   equality survives being read at a coarser cut. *)
Lemma prefix_level_mono (k k' : nat) (x y : Z) :
  (k <= k')%nat -> prefix k x = prefix k y -> prefix k' x = prefix k' y.
Proof.
  move=> Hle H. apply: prefix_of_bits_eq => j Hj.
  apply: (prefix_eq_bits k x y j) => //. lia.
Qed.

Lemma lxor_lt_span (l h : Z) (H : 0 <= Z.lxor l h) :
  Z.lxor l h < 2 ^ Z.of_nat (span_width l h H).
Proof.
  rewrite /span_width. case: (Z_lt_le_dec 0 (Z.lxor l h)) => [Hd | Hd].
  - have Hnneg : 0 <= Z.log2 (Z.lxor l h) := Z.log2_nonneg _.
    have HE : Z.of_nat (S (log2_nat_positive (Z.lxor l h) Hd))
              = Z.succ (Z.log2 (Z.lxor l h)).
    { rewrite /log2_nat_positive Nat2Z.inj_succ (Z2Nat.id _ Hnneg). lia. }
    rewrite HE. have := Z.log2_spec (Z.lxor l h) Hd. lia.
  - have Hz : Z.lxor l h = 0 by lia. rewrite Hz /=. lia.
Qed.

Lemma span_width_pre (l h : Z) (H : 0 <= Z.lxor l h) :
  prefix (span_width l h H) l = prefix (span_width l h H) h.
Proof.
  have Hlt := lxor_lt_span l h H.
  apply: prefix_of_bits_eq => j Hj.
  have Hb : Z.testbit (Z.lxor l h) (Z.of_nat j) = false.
  { apply: (bits_above_window (Z.of_nat (span_width l h H))); [lia | lia | lia]. }
  move: Hb. rewrite Z.lxor_spec /testbit_nat.
  by case: (Z.testbit l (Z.of_nat j)); case: (Z.testbit h (Z.of_nat j)).
Qed.

Lemma span_width_le (nbits : nat) (l h : Z) (H : 0 <= Z.lxor l h) :
  0 <= l < 2 ^ Z.of_nat nbits -> 0 <= h < 2 ^ Z.of_nat nbits ->
  (span_width l h H <= nbits)%nat.
Proof.
  move=> Hl Hh.
  have Hfit := bitop_fits Z.lxor xorb nbits l h xorb_agree xorb_ff Hl Hh.
  rewrite /span_width. case: (Z_lt_le_dec 0 (Z.lxor l h)) => [Hd | _]; last lia.
  rewrite /log2_nat_positive.
  have Hlog : Z.log2 (Z.lxor l h) < Z.of_nat nbits
    by apply/Z.log2_lt_pow2; lia.
  have := Z.log2_nonneg (Z.lxor l h). lia.
Qed.

Lemma fwin_weffE (nbits : nat) (w : FWin) :
  fwin_weff nbits w
  = Nat.max
      (span_width (lo_part nbits (fw_lo2 w)) (lo_part nbits (fw_hi2 w))
         (lo_part_lxor_nonneg nbits (fw_lo2 w) (fw_hi2 w)))
      (span_width (lo_part nbits (fw_lo1 w)) (lo_part nbits (fw_hi1 w))
         (lo_part_lxor_nonneg nbits (fw_lo1 w) (fw_hi1 w))).
Proof. reflexivity. Qed.

(** On a fitting window the truncation is the identity. *)
Lemma lo_part_id (k : nat) (x : Z) :
  0 <= x < 2 ^ Z.of_nat k -> lo_part k x = x.
Proof.
  move=> Hx. rewrite /lo_part ones_nat_ones Z.land_ones; first lia.
  exact: Z.mod_small.
Qed.

(** [span_width]'s proof argument does not reach the answer, so a bound can be
   rewritten under it through this rather than by [rewrite], which would
   meet the dependent argument. *)
Lemma span_width_ext (l h l' h' : Z) (H : 0 <= Z.lxor l h) (H' : 0 <= Z.lxor l' h') :
  l = l' -> h = h' -> span_width l h H = span_width l' h' H'.
Proof. move=> El Eh. subst l' h'. by rewrite /span_width. Qed.

Lemma fwin_weff_fits (nbits : nat) (w : FWin) (Hfit : fwin_fits w nbits) :
  exists H2 H1,
    fwin_weff nbits w
    = Nat.max (span_width (fw_lo2 w) (fw_hi2 w) H2) (span_width (fw_lo1 w) (fw_hi1 w) H1).
Proof.
  move: (Hfit) => [F1 [F2 [F3 F4]]].
  have H2 : 0 <= Z.lxor (fw_lo2 w) (fw_hi2 w) by apply/Z.lxor_nonneg; split; lia.
  have H1 : 0 <= Z.lxor (fw_lo1 w) (fw_hi1 w) by apply/Z.lxor_nonneg; split; lia.
  exists H2, H1. rewrite fwin_weffE.
  by rewrite (span_width_ext _ _ (fw_lo2 w) (fw_hi2 w) _ H2 (lo_part_id _ _ F1) (lo_part_id _ _ F2))
             (span_width_ext _ _ (fw_lo1 w) (fw_hi1 w) _ H1 (lo_part_id _ _ F3) (lo_part_id _ _ F4)).
Qed.

Lemma fwin_weff_pre (nbits : nat) (w : FWin) :
  fwin_fits w nbits ->
  prefix (fwin_weff nbits w) (fw_lo2 w) = prefix (fwin_weff nbits w) (fw_hi2 w)
  /\ prefix (fwin_weff nbits w) (fw_lo1 w) = prefix (fwin_weff nbits w) (fw_hi1 w).
Proof.
  move=> Hfit. have [H2 [H1 ->]] := fwin_weff_fits nbits w Hfit. split.
  - apply: (prefix_level_mono (span_width (fw_lo2 w) (fw_hi2 w) H2)); first lia.
    exact: span_width_pre.
  - apply: (prefix_level_mono (span_width (fw_lo1 w) (fw_hi1 w) H1)); first lia.
    exact: span_width_pre.
Qed.

Lemma lo_part_bound (k : nat) (x : Z) : 0 <= lo_part k x < 2 ^ Z.of_nat k.
Proof.
  rewrite /lo_part ones_nat_ones Z.land_ones; first lia.
  apply: Z.mod_pos_bound. apply: Z.pow_pos_nonneg; lia.
Qed.

(** Unconditional: the truncated bounds fit by construction, so the cut never
   exceeds the scan and needs no [Nat.min]. *)
Lemma fwin_weff_le (nbits : nat) (w : FWin) : (fwin_weff nbits w <= nbits)%nat.
Proof.
  rewrite fwin_weffE.
  have A := span_width_le nbits _ _ (lo_part_lxor_nonneg nbits (fw_lo2 w) (fw_hi2 w))
              (lo_part_bound nbits (fw_lo2 w)) (lo_part_bound nbits (fw_hi2 w)).
  have B := span_width_le nbits _ _ (lo_part_lxor_nonneg nbits (fw_lo1 w) (fw_hi1 w))
              (lo_part_bound nbits (fw_lo1 w)) (lo_part_bound nbits (fw_hi1 w)).
  lia.
Qed.

Lemma hi_partE (k : nat) (x : Z) : hi_part k x = 2 ^ Z.of_nat k * prefix k x.
Proof.
  have Hk : 0 <= Z.of_nat k by lia.
  rewrite /hi_part ones_nat_ones (Z.ldiff_ones_r x _ Hk).
  rewrite (Z.shiftr_div_pow2 x _ Hk) (Z.shiftl_mul_pow2 _ _ Hk) /prefix. ring.
Qed.

(** ** The early start is exact.

   The mask obligation is the one thing the cut does not supply itself: a
   window whose masks reject a *forced* digit is empty where the narrow one is
   not. A derived mask satisfies it by construction — it is read off the very
   bounds whose constant prefix it must accept. *)
Theorem bitop_forward_early_E
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits : nat) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w nbits ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may2 w) j) (testbit_nat (fw_mst2 w) j)
              (testbit_nat (fw_lo2 w) j) = true) ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may1 w) j) (testbit_nat (fw_mst1 w) j)
              (testbit_nat (fw_lo1 w) j) = true) ->
  bitop_forward_early opZ op nbits w = bitop_forward op nbits w.
Proof.
  move=> Hag Hff Hfit Hm2 Hm1.
  have Hle := fwin_weff_le nbits w.
  move: (Hfit) => [F1 [F2 [F3 F4]]].
  have [P2 P1] := fwin_weff_pre nbits w Hfit.
  have Hforced : fhigh_forced nbits (fwin_weff nbits w) w by repeat split.
  rewrite /bitop_forward_early.
  rewrite (bitop_forward_early_start opZ op nbits (fwin_weff nbits w) w
             Hag Hff Hfit Hle Hforced) hi_partE.
  by case: (bitop_forward op (fwin_weff nbits w) w) => [[lo hi] |].
Qed.

Corollary lor_forward_early_E (nbits : nat) (w : FWin) :
  fwin_fits w nbits ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may2 w) j) (testbit_nat (fw_mst2 w) j)
              (testbit_nat (fw_lo2 w) j) = true) ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may1 w) j) (testbit_nat (fw_mst1 w) j)
              (testbit_nat (fw_lo1 w) j) = true) ->
  lor_forward_early nbits w = lor_forward nbits w.
Proof. exact: (bitop_forward_early_E _ _ _ _ orb_agree orb_ff). Qed.

Corollary land_forward_early_E (nbits : nat) (w : FWin) :
  fwin_fits w nbits ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may2 w) j) (testbit_nat (fw_mst2 w) j)
              (testbit_nat (fw_lo2 w) j) = true) ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may1 w) j) (testbit_nat (fw_mst1 w) j)
              (testbit_nat (fw_lo1 w) j) = true) ->
  land_forward_early nbits w = land_forward nbits w.
Proof. exact: (bitop_forward_early_E _ _ _ _ andb_agree andb_ff). Qed.

Corollary lxor_forward_early_E (nbits : nat) (w : FWin) :
  fwin_fits w nbits ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may2 w) j) (testbit_nat (fw_mst2 w) j)
              (testbit_nat (fw_lo2 w) j) = true) ->
  (forall j, (fwin_weff nbits w <= j < nbits)%nat ->
     digit_ok (testbit_nat (fw_may1 w) j) (testbit_nat (fw_mst1 w) j)
              (testbit_nat (fw_lo1 w) j) = true) ->
  lxor_forward_early nbits w = lxor_forward nbits w.
Proof. exact: (bitop_forward_early_E _ _ _ _ xorb_agree xorb_ff). Qed.

(** A mask-free window discharges both obligations outright ([kb_top] rejects
   no digit), so there the early start is unconditional. *)
Corollary bitop_forward_early_E_itv
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits : nat)
  (lo2 hi2 lo1 hi1 : Z) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits (mkfwin_itv lo2 hi2 lo1 hi1) nbits ->
  bitop_forward_early opZ op nbits (mkfwin_itv lo2 hi2 lo1 hi1)
  = bitop_forward op nbits (mkfwin_itv lo2 hi2 lo1 hi1).
Proof.
  move=> Hag Hff Hfit.
  apply: (bitop_forward_early_E opZ op nbits _ Hag Hff Hfit) => j Hj.
  - exact: (kb_val_top nbits lo2 j (ltac:(lia))).
  - exact: (kb_val_top nbits lo1 j (ltac:(lia))).
Qed.

(** ** Regression cases.

    Checked against brute force over the window (every [x] in [[lo, hi]] with
    [x land may = x] and [x land mst = mst], both operands, all pairs) on 250
    random windows at [W = 5], all three operations, empty windows included.
    The nine kept here are a sample of that run; the generator is throwaway.
    They predate [UnsignedBitwiseForwardTheory.v] and are kept as a check on the
    *statement* — a bestness theorem about the wrong set would not notice. *)
Example dp_0 : bitop_forward orb 5 {| fw_lo2 := 14; fw_hi2 := 28; fw_may2 := 28; fw_mst2 := 20; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 21; fw_mst1 := 0 |} = Some (20, 29).
Proof. vm_compute. reflexivity. Qed.
Example dp_1 : bitop_forward andb 5 {| fw_lo2 := 14; fw_hi2 := 28; fw_may2 := 28; fw_mst2 := 20; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 21; fw_mst1 := 0 |} = Some (16, 20).
Proof. vm_compute. reflexivity. Qed.
Example dp_2 : bitop_forward xorb 5 {| fw_lo2 := 14; fw_hi2 := 28; fw_may2 := 28; fw_mst2 := 20; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 21; fw_mst1 := 0 |} = Some (0, 13).
Proof. vm_compute. reflexivity. Qed.
Example dp_3 : bitop_forward orb 5 {| fw_lo2 := 2; fw_hi2 := 13; fw_may2 := 9; fw_mst2 := 0; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 31; fw_mst1 := 6 |} = Some (30, 31).
Proof. vm_compute. reflexivity. Qed.
Example dp_4 : bitop_forward andb 5 {| fw_lo2 := 2; fw_hi2 := 13; fw_may2 := 9; fw_mst2 := 0; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 31; fw_mst1 := 6 |} = Some (0, 8).
Proof. vm_compute. reflexivity. Qed.
Example dp_5 : bitop_forward xorb 5 {| fw_lo2 := 2; fw_hi2 := 13; fw_may2 := 9; fw_mst2 := 0; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 31; fw_mst1 := 6 |} = Some (22, 31).
Proof. vm_compute. reflexivity. Qed.
Example dp_empty_0 : bitop_forward orb 5 {| fw_lo2 := 17; fw_hi2 := 18; fw_may2 := 20; fw_mst2 := 20; fw_lo1 := 6; fw_hi1 := 31; fw_may1 := 14; fw_mst1 := 2 |} = None.
Proof. vm_compute. reflexivity. Qed.
Example dp_empty_1 : bitop_forward andb 5 {| fw_lo2 := 17; fw_hi2 := 18; fw_may2 := 20; fw_mst2 := 20; fw_lo1 := 6; fw_hi1 := 31; fw_may1 := 14; fw_mst1 := 2 |} = None.
Proof. vm_compute. reflexivity. Qed.
Example dp_empty_2 : bitop_forward xorb 5 {| fw_lo2 := 17; fw_hi2 := 18; fw_may2 := 20; fw_mst2 := 20; fw_lo1 := 6; fw_hi1 := 31; fw_may1 := 14; fw_mst1 := 2 |} = None.
Proof. vm_compute. reflexivity. Qed.

(** The early start, on a window narrow in a wide word — the case it exists
    for: three bits scanned of eight, same answer. *)
Example dp_early_lor : lor_forward_early 8 (mkfwin_itv 40 47 200 203) = lor_forward 8 (mkfwin_itv 40 47 200 203).
Proof. vm_compute. reflexivity. Qed.
Example dp_early_land : land_forward_early 8 (mkfwin_itv 40 47 200 203) = land_forward 8 (mkfwin_itv 40 47 200 203).
Proof. vm_compute. reflexivity. Qed.
Example dp_early_lxor : lxor_forward_early 8 (mkfwin_itv 40 47 200 203) = lxor_forward 8 (mkfwin_itv 40 47 200 203).
Proof. vm_compute. reflexivity. Qed.
Example dp_early_weff : fwin_weff 8 (mkfwin_itv 40 47 200 203) = 3%nat.
Proof. vm_compute. reflexivity. Qed.

(** ** The run of the header of [UnsignedBitwiseForwardOps.v], checked.

    [c2 in [3, 12]] with bit 1 known set, [c1] fixed at [5], [op = orb],
    four bits. These are the intermediate tables of [fdp_fold orb 4],
    then the answer — and the answer the same window gives with the mask
    dropped, which is sound but not best: the interval-only minimum
    witness [4 | 5 = 5] has bit 1 clear. *)
Definition dp_run_ff (a b c d : bool) : FFlags :=
  {| g2_lo := a; g2_hi := b; g1_lo := c; g1_hi := d |}.
Definition dp_run_fr (x y : Z) : FReach := {| fr_lo := x; fr_hi := y |}.

Definition dp_run_w : FWin :=
  {| fw_lo2 := 3; fw_hi2 := 12; fw_may2 := -1; fw_mst2 := 2;
     fw_lo1 := 5; fw_hi1 := 5; fw_may1 := -1; fw_mst1 := 0 |}.

Definition dp_run_t1 := step_ftable orb (fwdigits dp_run_w 3) 8 fdp_init.
Definition dp_run_t2 := step_ftable orb (fwdigits dp_run_w 2) 4 dp_run_t1.
Definition dp_run_t3 := step_ftable orb (fwdigits dp_run_w 1) 2 dp_run_t2.
Definition dp_run_t4 := step_ftable orb (fwdigits dp_run_w 0) 1 dp_run_t3.

Example dp_run_tables :
  dp_run_t1 = (dp_run_ff true false true true, dp_run_fr 0 0)
            :: (dp_run_ff false true true true, dp_run_fr 8 8) :: nil
  /\ dp_run_t2 = (dp_run_ff false false true true, dp_run_fr 4 12)
            :: (dp_run_ff false true true true, dp_run_fr 12 12)
            :: (dp_run_ff true false true true, dp_run_fr 4 4) :: nil
  /\ dp_run_t3 = (dp_run_ff true false true true, dp_run_fr 6 6)
            :: (dp_run_ff false false true true, dp_run_fr 6 14) :: nil
  /\ dp_run_t4 = (dp_run_ff false false true true, dp_run_fr 7 15)
            :: (dp_run_ff true false true true, dp_run_fr 7 7) :: nil.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example dp_run_answer :
  bitop_forward orb 4 dp_run_w = Some (7, 15)
  /\ bitop_forward orb 4 (mkfwin_itv 3 12 5 5) = Some (5, 15).
Proof. vm_compute. repeat split; reflexivity. Qed.
