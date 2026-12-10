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
   record is the shape that should ship (measured at 3-8x); it changes only the four merge lemmas below, since nothing after
   [step_ftable_ok] mentions [In]. *)

Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia ZArith List Bool.
Require Import Abstraction AbstractLattice AbstractionCombination.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import ZIntervalKnownBits ZIntervalKnownBitsTheory.
Require Import ZTheory.
Require Import ZInterval.
Require Import ZIntervalTheory.
Require Import Transfer_function.ZInterval.BitwiseOps.
Require Import Transfer_function.ZInterval.BitAutomatonOps.
Require Import Transfer_function.ZInterval.BitAutomatonTheory.
Require Import Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps.
Import UnsignedBitwiseForwardOps.Private.

Open Scope Z_scope.

(** * Reachability of result prefixes.

   [FReaches op w W j s v]: the window has width [W]; the bits [W-1 .. j] have
   been consumed, so the boundary is at [j]; the tight-prefix state of the two
   operands is [s] and the accumulated prefix of the *result* — the value of
   its bits [W-1 .. j] — is [v]. The next step consumes bit [j-1]. *)
Inductive FReaches (op : bool -> bool -> bool) (w : FWin) (W : InBits.t)
  : InBits.t -> FFlags -> Z -> Prop :=
| FReaches0 : FReaches op w W W fflags_init 0
| FReachesS (k : InBits.t) (s s' : FFlags) (v v' : Z) (b2 b1 : bool) :
    FReaches op w W (InBits.succ k) s v ->
    two_step s (fwdigits w k) b2 b1 = Some s' ->
    v' = v + (if op b2 b1 then ZInBits.pow2 k else 0) ->
    FReaches op w W k s' v'.

(** The boundary is never above the window. *)
Lemma FReaches_le (op : bool -> bool -> bool) (w : FWin) (W j : InBits.t)
  (s : FFlags) (v : Z) :
  FReaches op w W j s v -> InBits.le j W.
Proof.
  move=> HR; elim: HR => [| k s0 s' v0 v' b2 b1 _ H _ _]; first lia.
  lia.
Qed.

Lemma FReaches_top (op : bool -> bool -> bool) (w : FWin) (W : InBits.t)
  (s : FFlags) (v : Z) :
  FReaches op w W W s v -> s = fflags_init /\ v = 0.
Proof.
  move=> H. inversion H; subst; first done.
  have := FReaches_le op w W _ _ _ H0. lia.
Qed.

Lemma FReaches_inv (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
    (s' : FFlags) (v' : Z) :
  InBits.lt k W ->
  FReaches op w W k s' v' ->
  exists s v b2 b1, FReaches op w W (InBits.succ k) s v
     /\ two_step s (fwdigits w k) b2 b1 = Some s'
     /\ v' = v + (if op b2 b1 then ZInBits.pow2 k else 0).
Proof.
  move=> Hk H. inversion H; subst; first lia.
  by eexists _, _, _, _; repeat split; eassumption.
Qed.

(** [FReachesS] with the sum already formed. *)
Lemma FReaches_digit (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (s s' : FFlags) (v : Z) (b2 b1 : bool) :
  FReaches op w W (InBits.succ k) s v -> two_step s (fwdigits w k) b2 b1 = Some s' ->
  FReaches op w W k s' (v + (if op b2 b1 then ZInBits.pow2 k else 0)).
Proof. move=> H H1. by apply: (FReachesS op w W k s s' v _ b2 b1 H H1). Qed.

(** Reachability is prefix-closed, which is what turns "the table is empty at
   boundary [i]" into "nothing reaches boundary [0]" and lets the fold stop. *)
Lemma FReaches_prefix (op : bool -> bool -> bool) (w : FWin) (W j i : InBits.t)
  (s : FFlags) (v : Z) :
  InBits.le j i -> InBits.le i W -> FReaches op w W j s v ->
  exists s' v', FReaches op w W i s' v'.
Proof.
  move=> Hji HiW H; elim: H i Hji HiW => [| k s0 s' v0 v' b2 b1 H IH Hstep Heq] i Hji HiW.
  - have -> : i = W by lia.
    by exists fflags_init, 0; apply: FReaches0.
  - case: (InBits.eq_dec i k) => [->|Hne].
    + by exists s', v'; apply: (FReachesS op w W k s0 s' v0 v' b2 b1).
    + by apply: (IH i); lia.
Qed.

(** * The reached value's range.

   A prefix reached at boundary [j] has consumed only bits [W-1 .. j], so it is
   a multiple of [2 ^ j] and, with the bits still to come, fits in [W] bits.
   Backward this came from the result operand's own window; here nothing
   constrains the accumulator but the digits themselves, so it is proved from
   the recurrence. *)
Lemma FReaches_range (op : bool -> bool -> bool) (w : FWin) (W : InBits.t)
  (j : InBits.t) (s : FFlags) (v : Z) :
  FReaches op w W j s v ->
  (exists m, 0 <= m /\ v = m * ZInBits.pow2 j) /\ v + ZInBits.pow2 j <= ZInBits.pow2 W.
Proof.
  move=> HR; elim: HR => [| k s0 s' v0 v' b2 b1 _ [[m [Hm0 Hm]] Hb] _ Hv].
  - split; last lia.
    by exists 0; split; lia.
  - rewrite pow2S in Hm Hb. split.
    + exists (2*m + (if op b2 b1 then 1 else 0)).
      split; first by destruct (op b2 b1); lia.
      rewrite Hv Hm. by destruct (op b2 b1); ring.
    + have := ZInBits.pow2_pos k. rewrite Hv. by destruct (op b2 b1); lia.
Qed.

Corollary FReaches_ge0 (op : bool -> bool -> bool) (w : FWin) (W j : InBits.t)
  (s : FFlags) (v : Z) : FReaches op w W j s v -> 0 <= v.
Proof.
  move=> HR. have [[m [Hm0 ->]] _] := FReaches_range op w W j s v HR.
  have := ZInBits.pow2_pos j. nia.
Qed.

(** [min] and [max] of two reachable values are reachable: the reachable set of
   a state may have holes, but it is closed under choosing between two of its
   own elements. This is what makes the merge keep exact endpoints. *)
Lemma fmin_lo_of (op : bool -> bool -> bool) (w : FWin) (W n : InBits.t)
  (s : FFlags) (v1 v2 : Z) :
  FReaches op w W n s v1 -> FReaches op w W n s v2 ->
  FReaches op w W n s (Z.min v1 v2).
Proof.
  move=> H1 H2.
  by have [-> | ->] : Z.min v1 v2 = v1 \/ Z.min v1 v2 = v2 by lia.
Qed.

Lemma fmax_hi_of (op : bool -> bool -> bool) (w : FWin) (W n : InBits.t)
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
Definition fattained (op : bool -> bool -> bool) (w : FWin) (W n : InBits.t)
  (t : FTable) : Prop :=
  forall s r, In (s, r) t ->
    FReaches op w W n s (fr_lo r) /\ FReaches op w W n s (fr_hi r).

Definition fcovered (op : bool -> bool -> bool) (w : FWin) (W n : InBits.t)
  (t : FTable) : Prop :=
  forall s v, FReaches op w W n s v ->
    exists r, In (s, r) t /\ fr_lo r <= v <= fr_hi r.

Definition ftable_ok (op : bool -> bool -> bool) (w : FWin) (W n : InBits.t)
  (t : FTable) : Prop :=
  fattained op w W n t /\ fcovered op w W n t.

Lemma ftable_ok_init (op : bool -> bool -> bool) (w : FWin) (W : InBits.t) :
  ftable_ok op w W W fdp_init.
Proof.
  split.
  - move=> s r [Heq | []]. case: Heq => <- <- /=. by split; exact: FReaches0.
  - move=> s v Hv. have [Hs HEq] := FReaches_top op w W s v Hv.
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

Lemma ftable_add_attained (op : bool -> bool -> bool) (w : FWin) (W n : InBits.t)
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
Lemma FReaches_fext (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (s s' : FFlags) (r : FReach) (b2 b1 : bool) :
  two_step s (fwdigits w k) b2 b1 = Some s' ->
  FReaches op w W (InBits.succ k) s (fr_lo r) -> FReaches op w W (InBits.succ k) s (fr_hi r) ->
  FReaches op w W k s' (fr_lo (fext (ZInBits.pow2 k) (op b2 b1) r))
  /\ FReaches op w W k s' (fr_hi (fext (ZInBits.pow2 k) (op b2 b1) r)).
Proof.
  move=> Hstep Hlo Hhi. rewrite /fext /=.
  by split; apply: (FReaches_digit op w W k s s' _ b2 b1).
Qed.

Lemma push_attained (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (s : FFlags) (r : FReach) (b2 b1 : bool) (acc : FTable) :
  fattained op w W k acc ->
  FReaches op w W (InBits.succ k) s (fr_lo r) -> FReaches op w W (InBits.succ k) s (fr_hi r) ->
  fattained op w W k (push op (fwdigits w k) (ZInBits.pow2 k) s r b2 b1 acc).
Proof.
  move=> Hacc Hlo Hhi. rewrite pushE.
  case Hstep: (two_step s (fwdigits w k) b2 b1) => [s1 |]; last exact Hacc.
  have [He1 He2] := FReaches_fext op w W k s s1 r b2 b1 Hstep Hlo Hhi.
  exact: (ftable_add_attained op w W k s1 (fext (ZInBits.pow2 k) (op b2 b1) r) acc).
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

Lemma step_entry_attained (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (s : FFlags) (r : FReach) (acc : FTable) :
  fattained op w W k acc ->
  FReaches op w W (InBits.succ k) s (fr_lo r) -> FReaches op w W (InBits.succ k) s (fr_hi r) ->
  fattained op w W k (step_entry op (fwdigits w k) (ZInBits.pow2 k) (s, r) acc).
Proof.
  move=> Hacc Hlo Hhi. rewrite /step_entry.
  by do 4! (apply: (push_attained op w W k s r _ _ _ _ Hlo Hhi)).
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

Lemma step_ftable_attained (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (t : FTable) :
  fattained op w W (InBits.succ k) t ->
  fattained op w W k (step_ftable op (fwdigits w k) (ZInBits.pow2 k) t).
Proof.
  elim: t => [| [s r] tl IH] Hall /=; first by move=> ? ? [].
  have [Hlo Hhi] := Hall s r (or_introl erefl).
  apply: (step_entry_attained op w W k s r _) => //.
  apply: IH => s' r' Hin. by apply: Hall; right.
Qed.

Lemma step_ftable_has (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (t : FTable) (s s1 : FFlags) (r : FReach) (b2 b1 : bool) :
  In (s, r) t ->
  two_step s (fwdigits w k) b2 b1 = Some s1 ->
  exists r', In (s1, r') (step_ftable op (fwdigits w k) (ZInBits.pow2 k) t)
    /\ freach_le (fext (ZInBits.pow2 k) (op b2 b1) r) r'.
Proof.
  elim: t => [| [s0 r0] tl IH] //= [Heq | Htl] Hstep.
  - case: Heq => Hs Hr. subst s0 r0.
    exact: (step_entry_has op (fwdigits w k) s s1 r _ b2 b1 _ Hstep).
  - case: (IH Htl Hstep) => [r' [Hin K]].
    case: (step_entry_preserves op (fwdigits w k) s0 r0 (ZInBits.pow2 k)
             (step_ftable op (fwdigits w k) (ZInBits.pow2 k) tl) s1 r' Hin)
      => [r'' [Hin'' K'']].
    exists r''. by split; [| exact: freach_le_trans K K''].
Qed.

(** The digit extension is a translation, so it carries containment. Stated
   with [pv] a variable — with [ZInBits.pow2 k] in its place [lia] gives up. *)
Lemma fext_between (pv v : Z) (a : bool) (r : FReach) :
  fr_lo r <= v <= fr_hi r ->
  fr_lo (fext pv a r) <= v + (if a then pv else 0)
  /\ v + (if a then pv else 0) <= fr_hi (fext pv a r).
Proof. rewrite /fext /=. case: a; lia. Qed.

Lemma step_ftable_covered (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (t : FTable) :
  InBits.lt k W ->
  fcovered op w W (InBits.succ k) t ->
  fcovered op w W k (step_ftable op (fwdigits w k) (ZInBits.pow2 k) t).
Proof.
  move=> Hk Hcov s' v' Hv'.
  have [s [v [b2 [b1 [Hv [Hstep Heq]]]]]] := FReaches_inv op w W k s' v' Hk Hv'.
  case: (Hcov s v Hv) => [r [Hin [Hl Hh]]].
  case: (step_ftable_has op w W k t s s' r b2 b1 Hin Hstep) => [r' [Hin' [Hl' Hh']]].
  have [Hb1 Hb2] := fext_between (ZInBits.pow2 k) v (op b2 b1) r (conj Hl Hh).
  exists r'. split; first exact Hin'.
  rewrite Heq.
  by split; [exact: Z.le_trans Hl' Hb1 | exact: Z.le_trans Hb2 Hh'].
Qed.

Lemma step_ftable_ok (op : bool -> bool -> bool) (w : FWin) (W k : InBits.t)
  (t : FTable) :
  InBits.lt k W ->
  ftable_ok op w W (InBits.succ k) t ->
  ftable_ok op w W k (step_ftable op (fwdigits w k) (ZInBits.pow2 k) t).
Proof.
  move=> Hk [Ha Hc]. split.
  - exact: (step_ftable_attained op w W k t Ha).
  - exact: (step_ftable_covered op w W k t Hk Hc).
Qed.

(** * The fold over the [W] digits, high to low.

   [ffold op m w t] consumes bits [m-1 .. 0]; [fdp_fold] is it at [m = nbits]
   on [fdp_init]. The step is presented at the index's own [ZInBits.pow2 k]. *)
Definition ffold (op : bool -> bool -> bool) (m : InBits.t) (w : FWin) (t : FTable)
  : FTable := InBits.for_down m (fdp_step op w) t.

Lemma ffold_S (op : bool -> bool -> bool) (k : InBits.t) (w : FWin) (t : FTable) :
  ffold op (InBits.succ k) w t
  = match t with
    | nil => nil
    | _ :: _ => ffold op k w (step_ftable op (fwdigits w k) (ZInBits.pow2 k) t)
    end.
Proof.
  rewrite /ffold InBits.for_down_succ. case: t => [| e tl] //.
  by elim/InBits.ind: k => [| k IH]; rewrite ?InBits.for_down_zero ?InBits.for_down_succ.
Qed.

Lemma fdp_foldE (op : bool -> bool -> bool) (nbits : InBits.t) (w : FWin) :
  fdp_fold op nbits w = ffold op nbits w fdp_init.
Proof. by []. Qed.

Lemma ffold_ok (op : bool -> bool -> bool) (w : FWin) (W : InBits.t) :
  forall m t, InBits.le m W ->
  ftable_ok op w W m t -> ftable_ok op w W InBits.zero (ffold op m w t).
Proof.
  elim/InBits.ind=> [| m IH] t Hle Hok.
  - by rewrite /ffold InBits.for_down_zero.
  - rewrite ffold_S; case: t Hok => [| e tl] Hok.
    + (* The table is empty, so nothing reaches boundary [S m] and a fortiori
         nothing reaches boundary [0]. *)
      case: Hok => _ Hcov0; split; first by move=> s r [].
      move=> s v Hv.
      have [s' [v' Hv']] :=
        FReaches_prefix op w W InBits.zero (InBits.succ m) s v ltac:(lia) Hle Hv.
      by case: (Hcov0 s' v' Hv') => [r [[] _]].
    + apply: IH; first lia.
      apply: (step_ftable_ok op w W m (e :: tl)); last exact Hok. lia.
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
  (op : bool -> bool -> bool) (W : InBits.t) (w : FWin) (lo hi : Z) :
  bitop_forward op W w = Some (lo, hi) ->
  (exists s, FReaches op w W InBits.zero s lo)
  /\ (exists s, FReaches op w W InBits.zero s hi)
  /\ (forall s v, FReaches op w W InBits.zero s v -> lo <= v <= hi).
Proof.
  rewrite /bitop_forward fdp_foldE.
  have [Hatt Hcov] : ftable_ok op w W InBits.zero (ffold op W w fdp_init).
  { apply: (ffold_ok op w W W); first lia.
    exact: ftable_ok_init. }
  move=> Hres.
  have [Hb [[sa [ra [Hina Hla]]] [sb [rb [Hinb Hhb]]]]] := freach_extremes_ok _ _ _ Hres.
  split; last split.
  - exists sa. rewrite Hla. exact: (proj1 (Hatt _ _ Hina)).
  - exists sb. rewrite Hhb. exact: (proj2 (Hatt _ _ Hinb)).
  - move=> s v Hv. case: (Hcov s v Hv) => [r [Hin [Hl Hh]]].
    have [H1 H2] := Hb s r Hin. lia.
Qed.

Theorem bitop_forward_none
  (op : bool -> bool -> bool) (W : InBits.t) (w : FWin) :
  bitop_forward op W w = None -> forall s v, ~ FReaches op w W InBits.zero s v.
Proof.
  rewrite /bitop_forward fdp_foldE.
  have [_ Hcov] : ftable_ok op w W InBits.zero (ffold op W w fdp_init).
  { apply: (ffold_ok op w W W); first lia.
    exact: ftable_ok_init. }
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
Definition fprefix_flags (w : FWin) (k : InBits.t) (p2 p1 : Z) : FFlags :=
  {| g2_lo := p2 =? prefix k (fw_lo2 w); g2_hi := p2 =? prefix k (fw_hi2 w);
     g1_lo := p1 =? prefix k (fw_lo1 w); g1_hi := p1 =? prefix k (fw_hi1 w) |}.

(** The flag state a pair of numbers occupies at level [k]. *)
Definition fflags_at (w : FWin) (k : InBits.t) (x2 x1 : Z) : FFlags :=
  fprefix_flags w k (prefix k x2) (prefix k x1).

(** The pair lies in the window's two intervals. *)
Definition in_fwin (w : FWin) (x2 x1 : Z) : Prop :=
  fw_lo2 w <= x2 <= fw_hi2 w /\ fw_lo1 w <= x1 <= fw_hi1 w.

(** Two digits at one position, against the two mask pairs. *)
Definition fkb_digit (w : FWin) (k : InBits.t) (b2 b1 : bool) : bool :=
  digit_ok (fw_may2 w).[k] (fw_mst2 w).[k] b2
  && digit_ok (fw_may1 w).[k] (fw_mst1 w).[k] b1.

Definition fwin_kb (W : InBits.t) (w : FWin) (x2 x1 : Z) : Prop :=
  forall k, InBits.lt k W ->
    fkb_digit w k x2.[k] x1.[k] = true.

(** Every bound of the window is a [W]-bit non-negative number: what the sign /
   [Top] layer has to establish by truncation. The DP never looks outside. *)
Definition fwin_fits (w : FWin) (W : InBits.t) : Prop :=
  0 <= fw_lo2 w < ZInBits.pow2 W /\ 0 <= fw_hi2 w < ZInBits.pow2 W /\
  0 <= fw_lo1 w < ZInBits.pow2 W /\ 0 <= fw_hi1 w < ZInBits.pow2 W.

Lemma fwin_kb_split (W : InBits.t) (w : FWin) (x2 x1 : Z) :
  fwin_kb W w x2 x1
  <-> kb_val W (fw_may2 w) (fw_mst2 w) x2 /\ kb_val W (fw_may1 w) (fw_mst1 w) x1.
Proof.
  rewrite /fwin_kb /fkb_digit /kb_val. split.
  - move=> H. split; move=> k Hk; by move: (H k Hk) => /andP [A B].
  - move=> [H2 H1] k Hk. by rewrite (H2 k Hk) (H1 k Hk).
Qed.

(** One transition, on a pair that really satisfies the window at this bit: it
   always succeeds, and lands on the pair's own flag state one level down. *)
Lemma two_step_in (w : FWin) (k : InBits.t) (x2 x1 : Z) :
  in_fwin w x2 x1 ->
  fkb_digit w k x2.[k] x1.[k] = true ->
  two_step (fflags_at w (InBits.succ k) x2 x1) (fwdigits w k)
           (x2.[k]) x1.[k]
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
Lemma two_step_inv (w : FWin) (k : InBits.t) (p2 p1 : Z) (b2 b1 : bool)
  (s' : FFlags) :
  prefix (InBits.succ k) (fw_lo2 w) <= p2 <= prefix (InBits.succ k) (fw_hi2 w) ->
  prefix (InBits.succ k) (fw_lo1 w) <= p1 <= prefix (InBits.succ k) (fw_hi1 w) ->
  two_step (fprefix_flags w (InBits.succ k) p2 p1) (fwdigits w k) b2 b1 = Some s' ->
  fkb_digit w k b2 b1 = true
  /\ prefix k (fw_lo2 w) <= 2*p2 + (if b2 then 1 else 0) <= prefix k (fw_hi2 w)
  /\ prefix k (fw_lo1 w) <= 2*p1 + (if b1 then 1 else 0) <= prefix k (fw_hi1 w)
  /\ s' = fprefix_flags w k (2*p2 + (if b2 then 1 else 0))
                         (2*p1 + (if b1 then 1 else 0)).
Proof.
  move=> [L2 H2] [L1 H1].
  rewrite /two_step /fprefix_flags /fwdigits /=.
  (* The known-bits guard must have passed, which is the first conclusion. *)
  case Hg: (digit_ok (fw_may2 w).[k] (fw_mst2 w).[k] b2
            && digit_ok (fw_may1 w).[k] (fw_mst1 w).[k] b1) => //=.
  case E2: (one_step (p2 =? prefix (InBits.succ k) (fw_lo2 w)) (p2 =? prefix (InBits.succ k) (fw_hi2 w))
              ((fw_lo2 w).[k]) (fw_hi2 w).[k] b2) => [[e2 h2] |] //.
  case E1: (one_step (p1 =? prefix (InBits.succ k) (fw_lo1 w)) (p1 =? prefix (InBits.succ k) (fw_hi1 w))
              ((fw_lo1 w).[k]) (fw_hi1 w).[k] b1) => [[e1 h1] |] //.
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
Theorem FReaches_of_window (op : bool -> bool -> bool) (w : FWin) (W : InBits.t)
  (c2 c1 c0 : Z) :
  fwin_fits w W ->
  in_fwin w c2 c1 ->
  fwin_kb W w c2 c1 ->
  0 <= c2 < ZInBits.pow2 W ->
  0 <= c1 < ZInBits.pow2 W ->
  0 <= c0 < ZInBits.pow2 W ->
  (forall k, InBits.lt k W ->
     c0.[k] = op c2.[k] c1.[k]) ->
  forall j, InBits.le j W ->
    FReaches op w W j (fflags_at w j c2 c1) (prefix j c0 * ZInBits.pow2 j).
Proof.
  move=> Hfit Hin Hkb Hc2 Hc1 Hc0 Hbits.
  move: Hfit => [F1 [F2 [F3 F4]]].
  apply: down_ind.
  - rewrite /fflags_at /fprefix_flags.
    have E' : forall x, 0 <= x < ZInBits.pow2 W -> prefix W x = 0 := prefix_top W.
    rewrite !E' // Z.mul_0_l. by apply: FReaches0.
  - move=> k Hlt IHk.
    have H := FReaches_digit op w W k _ _ _ c2.[k] c1.[k] IHk
                (two_step_in w k c2 c1 Hin (Hkb k Hlt)).
    have -> : prefix k c0 * ZInBits.pow2 k
              = prefix (InBits.succ k) c0 * ZInBits.pow2 (InBits.succ k)
                + (if op c2.[k] c1.[k] then ZInBits.pow2 k else 0).
    { rewrite (prefix_S k c0) pow2S -(Hbits k Hlt). case: (c0.[k]); lia. }
    exact H.
Qed.

(** * Completeness of the DP: every reachable value is a genuine result.

   At boundary [j] the state and the accumulated value come from a pair of
   prefixes inside the bounds' prefixes, together with the value's own prefix,
   whose bottom [W - j] digits are the operation of theirs and are legal against
   the masks. *)
Theorem FReaches_witness (op : bool -> bool -> bool) (w : FWin) (W : InBits.t) :
  fwin_fits w W ->
  forall j s v, FReaches op w W j s v ->
  exists p2 p1 p0 : Z,
    v = p0 * ZInBits.pow2 j
    /\ s = fprefix_flags w j p2 p1
    /\ prefix j (fw_lo2 w) <= p2 <= prefix j (fw_hi2 w)
    /\ prefix j (fw_lo1 w) <= p1 <= prefix j (fw_hi1 w)
    /\ (forall i, InBits.lt (InBits.add j i) W ->
          p0.[i] = op p2.[i] p1.[i])
    /\ (forall i, InBits.lt (InBits.add j i) W ->
          fkb_digit w (InBits.add j i) p2.[i] p1.[i] = true).
Proof.
  move=> Hfit. move: (Hfit) => [F1 [F2 [F3 F4]]].
  move=> j s v HR; elim: HR => [| k s0 s' v0 v' b2 b1 HR0 IH Hstep Hv].
  - have E : forall x, 0 <= x < ZInBits.pow2 W -> prefix W x = 0 := prefix_top W.
    exists 0, 0, 0. rewrite /fprefix_flags !E //.
    split; first by rewrite Z.mul_0_l.
    split; first by [].
    split; first by lia.
    split; first by lia.
    by split; move=> i; lia.
  - have [p2 [p1 [p0 [Hv0 [Hs0 [G2 [G1 [Gb Gkb]]]]]]]] := IH.
    rewrite Hs0 in Hstep.
    have [Hkb [A2 [A1 Hs']]] := two_step_inv w k p2 p1 b2 b1 s' G2 G1 Hstep.
    exists (2*p2 + (if b2 then 1 else 0)), (2*p1 + (if b1 then 1 else 0)),
           (2*p0 + (if op b2 b1 then 1 else 0)).
    split.
    + rewrite Hv Hv0 pow2S. by destruct (op b2 b1); ring.
    + split; first exact Hs'.
      split; first exact A2. split; first exact A1.
      split.
      * elim/InBits.ind=> [| i _] Hi.
        -- by rewrite !bitw_double_0.
        -- rewrite !bitw_double_S.
           apply: Gb. lia.
      * elim/InBits.ind=> [| i _] Hi.
        -- rewrite !bitw_double_0.
           have -> : InBits.add k InBits.zero = k by lia.
           exact Hkb.
        -- rewrite !bitw_double_S.
           have -> : InBits.add k (InBits.succ i) = InBits.add (InBits.succ k) i by lia.
           apply: Gkb. lia.
Qed.

(** * The two directions, together.

   At full depth the boundary is [0], where a prefix *is* the number ([prefix_0]). *)
Theorem FReaches_full_iff (op : bool -> bool -> bool) (w : FWin) (W : InBits.t) (v : Z) :
  fwin_fits w W ->
  ((exists s, FReaches op w W InBits.zero s v)
   <-> (exists c2 c1, in_fwin w c2 c1 /\ fwin_kb W w c2 c1
          /\ 0 <= v < ZInBits.pow2 W
          /\ (forall j, InBits.lt j W ->
                v.[j] = op c2.[j] c1.[j]))).
Proof.
  move=> Hfit. move: (Hfit) => [F1 [F2 [F3 F4]]].
  split.
  - move=> [s HR].
    have [p2 [p1 [p0 [Hv [Hs [G2 [G1 [Gb Gkb]]]]]]]] :=
      FReaches_witness op w W Hfit InBits.zero s v HR.
    have [_ Hr] := FReaches_range op w W InBits.zero s v HR.
    have H0 := FReaches_ge0 op w W InBits.zero s v HR.
    rewrite pow2_0 in Hr.
    rewrite !prefix_0 pow2_0 Z.mul_1_r in Hv G2 G1.
    exists p2, p1.
    split; first by split.
    split.
    + move=> j Hj. have := Gkb j ltac:(lia). by have -> : InBits.add InBits.zero j = j by lia.
    + split; first by lia.
      move=> j Hj. rewrite Hv. exact: Gb j ltac:(lia).
  - move=> [c2 [c1 [Hin [Hkb [Hrng Hbits]]]]].
    have [[L2 H2] [L1 H1]] := Hin.
    have Hv2 : 0 <= c2 < ZInBits.pow2 W by lia.
    have Hv1 : 0 <= c1 < ZInBits.pow2 W by lia.
    have H := FReaches_of_window op w W c2 c1 v Hfit Hin Hkb Hv2 Hv1 Hrng Hbits
                InBits.zero (ltac:(lia)).
    rewrite pow2_0 Z.mul_1_r prefix_0 in H.
    by exists (fflags_at w InBits.zero c2 c1).
Qed.

(** * From digit agreement to the concrete operation.

   A bitwise operation of two [W]-bit non-negative numbers is a [W]-bit
   non-negative number, whatever the table, as long as it maps [false false]
   to [false] — which is what "no bit out of nothing" means and what all three
   concrete tables satisfy. This is the fact the *forward* direction needs and
   the backward one did not: there the result's range came from its own
   window. *)
Lemma bitop_fits (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : InBits.t)
  (x y : Z) :
  bitop_agree opZ op -> op false false = false ->
  0 <= x < ZInBits.pow2 W -> 0 <= y < ZInBits.pow2 W ->
  0 <= opZ x y < ZInBits.pow2 W.
Proof.
  move=> Hag Hff Hx Hy.
  have Hhigh : forall i, InBits.to_Z W <= i -> Z.testbit (opZ x y) i = false.
  { move=> i Hi.
    by rewrite (bitop_agreeZ Hag _ _ i ltac:(have := InBits.to_Z_nonneg W; lia)) (bits_high W x i Hx Hi) (bits_high W y i Hy Hi). }
  have Hnn : 0 <= opZ x y.
  { apply/Z.bits_iff_nonneg_ex. exists (InBits.to_Z W) => m Hm.
    apply: Hhigh. lia. }
  split; first exact Hnn.
  case: (Z.eq_dec (opZ x y) 0) => [->|Hnz]; first exact: ZInBits.pow2_pos W.
  rewrite ZInBits.pow2E. apply/Z.log2_lt_pow2; first lia.
  case: (Z.le_gt_cases (InBits.to_Z W) (Z.log2 (opZ x y))) => Hcmp; last lia.
  have := Z.bit_log2 (opZ x y) (ltac:(lia) : 0 < opZ x y).
  by rewrite (Hhigh _ Hcmp).
Qed.

(** * The window-level specification of the executable core.

   For a window all of whose bounds fit in [W] non-negative bits, the DP
   returns exactly the least and greatest value of [opZ] over the pairs the
   window admits — bounds and masks alike. *)
Definition fwin_solutions (opZ : Z -> Z -> Z) (W : InBits.t) (w : FWin) (v : Z)
  : Prop :=
  exists c2 c1,
       (fw_lo2 w <= c2 <= fw_hi2 w /\ kb_val W (fw_may2 w) (fw_mst2 w) c2)
    /\ (fw_lo1 w <= c1 <= fw_hi1 w /\ kb_val W (fw_may1 w) (fw_mst1 w) c1)
    /\ v = opZ c2 c1.

Lemma FReaches_fwin_solutions
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : InBits.t) (w : FWin) (v : Z) :
  bitop_agree opZ op -> op false false = false -> fwin_fits w W ->
  ((exists s, FReaches op w W InBits.zero s v) <-> fwin_solutions opZ W w v).
Proof.
  move=> Hag Hff Hfit. have [F1 [F2 [F3 F4]]] := Hfit.
  rewrite (FReaches_full_iff op w W v Hfit) /fwin_solutions. split.
  - move=> [c2 [c1 [Hin [Hkb [Hrng Hbits]]]]].
    move: (Hin) => [[L2 H2] [L1 H1]].
    move: (proj1 (fwin_kb_split W w c2 c1) Hkb) => [K2 K1].
    exists c2, c1. split; first by split. split; first by split.
    apply: (bits_determine opZ op W c2 c1 v Hag Hff _ _ _ Hbits); lia.
  - move=> [c2 [c1 [[[L2 H2] K2] [[[L1 H1] K1] Hv]]]].
    have Hv2 : 0 <= c2 < ZInBits.pow2 W by lia.
    have Hv1 : 0 <= c1 < ZInBits.pow2 W by lia.
    exists c2, c1. split; first by split.
    split; first by apply: (proj2 (fwin_kb_split W w c2 c1)).
    split; first by rewrite Hv; exact: (bitop_fits opZ op W c2 c1).
    move=> j Hj. by rewrite Hv Hag.
Qed.

Theorem bitop_forward_spec
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : InBits.t) (w : FWin)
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
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : InBits.t) (w : FWin) :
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
Definition fwin_operand2 (W : InBits.t) (w : FWin) : ℘ Z :=
  {[ c | fw_lo2 w <= c <= fw_hi2 w /\ kb_val W (fw_may2 w) (fw_mst2 w) c ]}.

Definition fwin_operand1 (W : InBits.t) (w : FWin) : ℘ Z :=
  {[ c | fw_lo1 w <= c <= fw_hi1 w /\ kb_val W (fw_may1 w) (fw_mst1 w) c ]}.

Lemma fwin_solutions_collectingE (opZ : Z -> Z -> Z) (W : InBits.t) (w : FWin) (v : Z) :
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
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : InBits.t) (w : FWin)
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
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : InBits.t) (w : FWin)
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
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : InBits.t) (w : FWin) :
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

Corollary lor_forward_itv_best (W : InBits.t) (w : FWin) (lo hi : Z) :
  fwin_fits w W ->
  lor_forward W w = Some (lo, hi) ->
  BestAbstraction (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward Z.lor (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_best _ _ _ _ _ _ orb_agree orb_ff). Qed.

Corollary land_forward_itv_best (W : InBits.t) (w : FWin) (lo hi : Z) :
  fwin_fits w W ->
  land_forward W w = Some (lo, hi) ->
  BestAbstraction (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward Z.land (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_best _ _ _ _ _ _ andb_agree andb_ff). Qed.

Corollary lxor_forward_itv_best (W : InBits.t) (w : FWin) (lo hi : Z) :
  fwin_fits w W ->
  lxor_forward W w = Some (lo, hi) ->
  BestAbstraction (A:=itv) (WithTop.NotTop lo, WithTop.NotTop hi)
    (collecting_binary_forward Z.lxor (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_best _ _ _ _ _ _ xorb_agree xorb_ff). Qed.

Corollary lor_forward_itv_empty (W : InBits.t) (w : FWin) :
  fwin_fits w W -> lor_forward W w = None ->
  forall c, ~ (c ∈ collecting_binary_forward Z.lor
                 (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_empty _ _ _ _ orb_agree orb_ff). Qed.

Corollary land_forward_itv_empty (W : InBits.t) (w : FWin) :
  fwin_fits w W -> land_forward W w = None ->
  forall c, ~ (c ∈ collecting_binary_forward Z.land
                 (fwin_operand2 W w) (fwin_operand1 W w)).
Proof. exact: (bitop_forward_itv_empty _ _ _ _ andb_agree andb_ff). Qed.

Corollary lxor_forward_itv_empty (W : InBits.t) (w : FWin) :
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
Lemma fwin_operand2_itv (W : InBits.t) (lo2 hi2 lo1 hi1 : Z) :
  fwin_operand2 W (mkfwin_itv lo2 hi2 lo1 hi1) ⊆⊇ {[ c | lo2 <= c <= hi2 ]}.
Proof.
  rewrite /fwin_operand2 /mkfwin_itv. unfold_set_equiv => c; unfold_set; split.
  - by move=> [H _].
  - move=> H. by split; [| exact: kb_val_top].
Qed.

Lemma fwin_operand1_itv (W : InBits.t) (lo2 hi2 lo1 hi1 : Z) :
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
Definition wlow (k : InBits.t) (w : FWin) : FWin :=
  {| fw_lo2 := low_bits k (fw_lo2 w);
     fw_hi2 := low_bits k (fw_hi2 w);
     fw_may2 := fw_may2 w; fw_mst2 := fw_mst2 w;
     fw_lo1 := low_bits k (fw_lo1 w);
     fw_hi1 := low_bits k (fw_hi1 w);
     fw_may1 := fw_may1 w; fw_mst1 := fw_mst1 w |}.

(** The constant the skipped bits contribute. *)
Definition fconst (opZ : Z -> Z -> Z) (k : InBits.t) (w : FWin) : Z :=
  ZInBits.pow2 k * prefix k (opZ (fw_lo2 w) (fw_lo1 w)).

(** What makes the top [nbits - k] bits skippable: both operands' bounds agree
   there — so the operand is constant — and the constant digit is legal
   against that operand's mask. The mask clause is not decoration: without it
   the wide window can be empty where the narrow one is not, and the two
   answers part company. *)
Definition fhigh_forced (nbits k : InBits.t) (w : FWin) : Prop :=
  prefix k (fw_lo2 w) = prefix k (fw_hi2 w)
  /\ prefix k (fw_lo1 w) = prefix k (fw_hi1 w)
  /\ (forall j, InBits.le k j /\ InBits.lt j nbits ->
        digit_ok (fw_may2 w).[j] (fw_mst2 w).[j]
                 ((fw_lo2 w).[j]) = true)
  /\ (forall j, InBits.le k j /\ InBits.lt j nbits ->
        digit_ok (fw_may1 w).[j] (fw_mst1 w).[j]
                 ((fw_lo1 w).[j]) = true).

(** ** The DP reads only the bits it scans.

   [ffold] touches the window solely through [fwdigits w j] for [j < m], so
   masking the bounds above [m] changes nothing. This is what lets the narrow
   run be given the *original* window — no masking step at run time. *)
Lemma ffold_ext (op : bool -> bool -> bool) (m : InBits.t) (w w' : FWin) :
  (forall j, InBits.lt j m -> fwdigits w j = fwdigits w' j) ->
  forall t, ffold op m w t = ffold op m w' t.
Proof.
  elim/InBits.ind: m => [| m IH] Hd t; first by rewrite /ffold !InBits.for_down_zero.
  rewrite !ffold_S. case: t => [| e tl] //.
  rewrite (Hd m (ltac:(lia) : InBits.lt m (InBits.succ m))).
  apply: IH => j Hj. apply: Hd. lia.
Qed.

Lemma fwdigits_wlow (k : InBits.t) (w : FWin) (j : InBits.t) :
  InBits.lt j k -> fwdigits (wlow k w) j = fwdigits w j.
Proof.
  move=> Hj. by rewrite /fwdigits /wlow /= !(ZBitSeq.low_bits_lt _ _ _ Hj).
Qed.

Lemma bitop_forward_wlow (op : bool -> bool -> bool) (k : InBits.t) (w : FWin) :
  bitop_forward op k (wlow k w) = bitop_forward op k w.
Proof.
  rewrite /bitop_forward !fdp_foldE. congr freach_extremes.
  apply: ffold_ext => j Hj. exact: fwdigits_wlow.
Qed.

(** ** Splitting a number, and a bitwise operation, at bit [k]. *)

Lemma prefix_mod_split (k : InBits.t) (x : Z) :
  x = ZInBits.pow2 k * prefix k x + low_bits k x.
Proof. rewrite /prefix low_bits_mod_pow2. have := Z_div_mod_eq_full x (ZInBits.pow2 k). lia. Qed.

Lemma glue_pre (k : InBits.t) (P d : Z) : 0 <= d < ZInBits.pow2 k ->
  prefix k (ZInBits.pow2 k * P + d) = P
  /\ low_bits k (ZInBits.pow2 k * P + d) = d.
Proof.
  move=> Hd. have Hp := ZInBits.pow2_pos k. rewrite /prefix. split.
  - have E : ZInBits.pow2 k * P + d = P * ZInBits.pow2 k + d by ring.
    have H1 : (P * ZInBits.pow2 k + d) / ZInBits.pow2 k = P + d / ZInBits.pow2 k
      by apply: Z.div_add_l; lia.
    have H0 : d / ZInBits.pow2 k = 0 by apply: Z.div_small; lia.
    rewrite E H1 H0. lia.
  - rewrite Z.add_comm ZBitSeq.low_bits_add_mul. exact: ZBitSeq.low_bits_small.
Qed.

(** Equal prefixes at level [k] is agreement on every bit from [k] up. *)
Lemma prefix_eq_bits (k : InBits.t) (x y : Z) (j : InBits.t) :
  prefix k x = prefix k y -> InBits.le k j -> x.[j] = y.[j].
Proof.
  move=> Hpre Hj.
  have E : forall z, z.[j] = (prefix k z).[tsub j k].
  { move=> z. rewrite testbit_prefix. congr (z.[_]). lia. }
  by rewrite !E Hpre.
Qed.

(** A bitwise operation commutes with both halves of the split. Neither needs
   the DP; [bitop_agree] is the whole content. The [mod] half additionally
   needs [op false false = false] — above the cut both truncations read
   [false], and only then does the operation. *)
Lemma bitop_pre (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (k : InBits.t)
  (x y : Z) :
  bitop_agree opZ op -> prefix k (opZ x y) = opZ (prefix k x) (prefix k y).
Proof.
  move=> Hag. apply: Z_testbit_ext => i.
  by rewrite !Hag !testbit_prefix.
Qed.

Lemma bitop_mod (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (k : InBits.t)
  (x y : Z) :
  bitop_agree opZ op -> op false false = false ->
  low_bits k (opZ x y) = opZ (low_bits k x) (low_bits k y).
Proof.
  move=> Hag Hff. apply: Z_testbit_ext => i.
  rewrite !Hag !ZBitSeq.low_bits_spec Hag.
  by case: (InBits.ltb i k) => //=; rewrite Hff.
Qed.

(** ** One operand, split.

   Membership of the wide window is membership of the narrow one, shifted by
   the operand's own constant prefix. *)
Lemma operand_low_iff (W k : InBits.t) (lo hi may mst : Z) :
  InBits.le k W ->
  prefix k lo = prefix k hi ->
  (forall j, InBits.le k j /\ InBits.lt j W ->
     digit_ok may.[j] mst.[j] lo.[j] = true) ->
  forall c, (lo <= c <= hi /\ kb_val W may mst c)
    <-> exists d, (low_bits k lo <= d <= low_bits k hi
                   /\ kb_val k may mst d)
                  /\ c = ZInBits.pow2 k * prefix k lo + d.
Proof.
  move=> HkW Hpre Hdig c. have Hp := ZInBits.pow2_pos k.
  have Slo := prefix_mod_split k lo. have Shi := prefix_mod_split k hi.
  have Blo := ZBitSeq.low_bits_bounds k (x := lo).
  have Bhi := ZBitSeq.low_bits_bounds k (x := hi).
  split.
  - move=> [[Hl Hh] Hkb].
    have Hpc : prefix k c = prefix k lo.
    { have H1 := prefix_mono k lo c Hl. have H2 := prefix_mono k c hi Hh. lia. }
    have Sc := prefix_mod_split k c. have Bc := ZBitSeq.low_bits_bounds k (x := c).
    exists (low_bits k c). split; last lia.
    split; first lia.
    move=> j Hj. rewrite ZBitSeq.low_bits_lt //. apply: Hkb. lia.
  - move=> [d [[Hd Hkbd] Hc]].
    have Hd0 : 0 <= d < ZInBits.pow2 k by lia.
    have [Hpc Hmc] := glue_pre k (prefix k lo) d Hd0.
    rewrite -Hc in Hpc Hmc.
    split; first lia.
    move=> j Hj.
    have [Hjk|Hjk] : InBits.lt j k \/ InBits.le k j by lia.
    + have E : c.[j] = d.[j].
      { by rewrite -Hmc ZBitSeq.low_bits_lt. }
      rewrite E. by apply: Hkbd.
    + have E : c.[j] = lo.[j].
      { apply: (prefix_eq_bits k c lo j); [exact: Hpc | lia]. }
      rewrite E. apply: Hdig. lia.
Qed.

(** ** The two solution sets, split. *)
Lemma fwin_solutions_split
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits k : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  InBits.le k nbits -> fhigh_forced nbits k w ->
  forall v, fwin_solutions opZ nbits w v
    <-> exists v', fwin_solutions opZ k (wlow k w) v' /\ v = fconst opZ k w + v'.
Proof.
  move=> Hag Hff HkW [Hp2 [Hp1 [Hd2 Hd1]]] v.
  have Hp := ZInBits.pow2_pos k.
  have Op2 := operand_low_iff nbits k (fw_lo2 w) (fw_hi2 w) (fw_may2 w) (fw_mst2 w)
                HkW Hp2 Hd2.
  have Op1 := operand_low_iff nbits k (fw_lo1 w) (fw_hi1 w) (fw_may1 w) (fw_mst1 w)
                HkW Hp1 Hd1.
  rewrite /fwin_solutions /wlow /fconst /=.
  have Bl2 := ZBitSeq.low_bits_bounds k (x := fw_lo2 w).
  have Bh2 := ZBitSeq.low_bits_bounds k (x := fw_hi2 w).
  have Bl1 := ZBitSeq.low_bits_bounds k (x := fw_lo1 w).
  have Bh1 := ZBitSeq.low_bits_bounds k (x := fw_hi1 w).
  split.
  - move=> [c2 [c1 [H2 [H1 Hv]]]].
    have [d2 [Hd2' Hc2]] := proj1 (Op2 c2) H2.
    have [d1 [Hd1' Hc1]] := proj1 (Op1 c1) H1.
    have Rd2 : 0 <= d2 < ZInBits.pow2 k by move: Hd2' => [[A B] _]; lia.
    have Rd1 : 0 <= d1 < ZInBits.pow2 k by move: Hd1' => [[A B] _]; lia.
    have [G2p G2m] := glue_pre k (prefix k (fw_lo2 w)) d2 Rd2.
    have [G1p G1m] := glue_pre k (prefix k (fw_lo1 w)) d1 Rd1.
    rewrite -Hc2 in G2p G2m. rewrite -Hc1 in G1p G1m.
    exists (opZ d2 d1). split; first by exists d2, d1.
    (* The two halves of the split, recombined: the high half is [op] of the
       two constant prefixes, the low half is [op] of the two remainders. *)
    have Hpre : prefix k (opZ c2 c1) = prefix k (opZ (fw_lo2 w) (fw_lo1 w)).
    { by rewrite !(bitop_pre opZ op _ _ _ Hag) G2p G1p. }
    have Hmod : low_bits k (opZ c2 c1) = opZ d2 d1.
    { by rewrite (bitop_mod opZ op _ _ _ Hag Hff) G2m G1m. }
    have Hs := prefix_mod_split k (opZ c2 c1). rewrite Hpre Hmod in Hs.
    by rewrite Hv Hs.
  - move=> [v' [[d2 [d1 [Hd2' [Hd1' Hv']]]] Hv]].
    have Rd2 : 0 <= d2 < ZInBits.pow2 k by move: Hd2' => [A B]; lia.
    have Rd1 : 0 <= d1 < ZInBits.pow2 k by move: Hd1' => [A B]; lia.
    have [G2p G2m] := glue_pre k (prefix k (fw_lo2 w)) d2 Rd2.
    have [G1p G1m] := glue_pre k (prefix k (fw_lo1 w)) d1 Rd1.
    set c2 := (ZInBits.pow2 k * prefix k (fw_lo2 w) + d2).
    set c1 := (ZInBits.pow2 k * prefix k (fw_lo1 w) + d1).
    exists c2, c1.
    split; first by apply: (proj2 (Op2 c2)); exists d2.
    split; first by apply: (proj2 (Op1 c1)); exists d1.
    have Hpre : prefix k (opZ c2 c1) = prefix k (opZ (fw_lo2 w) (fw_lo1 w)).
    { by rewrite !(bitop_pre opZ op _ _ _ Hag) -/c2 -/c1 G2p G1p. }
    have Hmod : low_bits k (opZ c2 c1) = opZ d2 d1.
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
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits k : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w nbits -> InBits.le k nbits -> fhigh_forced nbits k w ->
  bitop_forward op nbits w
  = match bitop_forward op k w with
    | None => None
    | Some (lo, hi) => Some (fconst opZ k w + lo, fconst opZ k w + hi)
    end.
Proof.
  move=> Hag Hff Hfit HkW Hforced.
  have Hp := ZInBits.pow2_pos k.
  have Hfitl : fwin_fits (wlow k w) k.
  { rewrite /fwin_fits /wlow /=.
    have H1 := ZBitSeq.low_bits_bounds k (x := fw_lo2 w).
    have H2 := ZBitSeq.low_bits_bounds k (x := fw_hi2 w).
    have H3 := ZBitSeq.low_bits_bounds k (x := fw_lo1 w).
    have H4 := ZBitSeq.low_bits_bounds k (x := fw_hi1 w). by repeat split; lia. }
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

Lemma prefix_of_bits_eq (k : InBits.t) (x y : Z) :
  (forall j, InBits.le k j -> x.[j] = y.[j]) ->
  prefix k x = prefix k y.
Proof.
  move=> H. apply: Z_testbit_ext => i. rewrite !testbit_prefix.
  apply: H. lia.
Qed.

(** Agreement above [k] is agreement above any higher level, so a [prefix]
   equality survives being read at a coarser cut. *)
Lemma prefix_level_mono (k k' : InBits.t) (x y : Z) :
  InBits.le k k' -> prefix k x = prefix k y -> prefix k' x = prefix k' y.
Proof.
  move=> Hle H. apply: prefix_of_bits_eq => j Hj.
  apply: (prefix_eq_bits k x y j) => //. lia.
Qed.

Lemma span_width_pre (l h : Z) (H : 0 <= Z.lxor l h) :
  prefix (span_width l h H) l = prefix (span_width l h H) h.
Proof.
  have Hlt := lxor_lt_span l h H.
  apply: prefix_of_bits_eq => j Hj.
  have Hb : (Z.lxor l h).[j] = false
    by rewrite ZInBits.testbitE; apply: (bits_high (span_width l h H) _ _ (conj H Hlt)); lia.
  move: Hb. rewrite xorb_agree.
  by case: (l.[j]); case: (h.[j]).
Qed.

Lemma span_width_le (nbits : InBits.t) (l h : Z) (H : 0 <= Z.lxor l h) :
  0 <= l < ZInBits.pow2 nbits -> 0 <= h < ZInBits.pow2 nbits ->
  InBits.le (span_width l h H) nbits.
Proof.
  move=> Hl Hh.
  have Hfit := bitop_fits Z.lxor xorb nbits l h xorb_agree xorb_ff Hl Hh.
  have Hs := span_width_E l h H.
  case: (Z.eqb_spec (Z.lxor l h) 0) Hs => [_|Hd] Hs /=; first lia.
  have Hlog : Z.log2 (Z.lxor l h) < InBits.to_Z nbits.
  { rewrite ZInBits.pow2E in Hfit. apply/Z.log2_lt_pow2; lia. }
  have := Z.log2_nonneg (Z.lxor l h). lia.
Qed.

Lemma fwin_weffE (nbits : InBits.t) (w : FWin) :
  fwin_weff nbits w
  = InBits.max
      (span_width (lo_part nbits (fw_lo2 w)) (lo_part nbits (fw_hi2 w))
         (lo_part_lxor_nonneg nbits (fw_lo2 w) (fw_hi2 w)))
      (span_width (lo_part nbits (fw_lo1 w)) (lo_part nbits (fw_hi1 w))
         (lo_part_lxor_nonneg nbits (fw_lo1 w) (fw_hi1 w))).
Proof. reflexivity. Qed.

(** On a fitting window the truncation is the identity. *)
Lemma lo_part_id (k : InBits.t) (x : Z) :
  0 <= x < ZInBits.pow2 k -> lo_part k x = x.
Proof.
  move=> Hx. rewrite /lo_part land_ones. exact: Z.mod_small.
Qed.

Lemma fwin_weff_fits (nbits : InBits.t) (w : FWin) (Hfit : fwin_fits w nbits) :
  exists H2 H1,
    fwin_weff nbits w
    = InBits.max (span_width (fw_lo2 w) (fw_hi2 w) H2) (span_width (fw_lo1 w) (fw_hi1 w) H1).
Proof.
  move: (Hfit) => [F1 [F2 [F3 F4]]].
  have H2 : 0 <= Z.lxor (fw_lo2 w) (fw_hi2 w) by apply/Z.lxor_nonneg; split; lia.
  have H1 : 0 <= Z.lxor (fw_lo1 w) (fw_hi1 w) by apply/Z.lxor_nonneg; split; lia.
  exists H2, H1. rewrite fwin_weffE.
  by rewrite (span_width_ext _ _ (fw_lo2 w) (fw_hi2 w) _ H2 (lo_part_id _ _ F1) (lo_part_id _ _ F2))
             (span_width_ext _ _ (fw_lo1 w) (fw_hi1 w) _ H1 (lo_part_id _ _ F3) (lo_part_id _ _ F4)).
Qed.

Lemma fwin_weff_pre (nbits : InBits.t) (w : FWin) :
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

Lemma lo_part_bound (k : InBits.t) (x : Z) : 0 <= lo_part k x < ZInBits.pow2 k.
Proof.
  rewrite /lo_part land_ones. apply: Z.mod_pos_bound. exact: ZInBits.pow2_pos.
Qed.

(** Unconditional: the truncated bounds fit by construction, so the cut never
   exceeds the scan and needs no [Nat.min]. *)
Lemma fwin_weff_le (nbits : InBits.t) (w : FWin) : InBits.le (fwin_weff nbits w) nbits.
Proof.
  rewrite fwin_weffE.
  have A := span_width_le nbits _ _ (lo_part_lxor_nonneg nbits (fw_lo2 w) (fw_hi2 w))
              (lo_part_bound nbits (fw_lo2 w)) (lo_part_bound nbits (fw_hi2 w)).
  have B := span_width_le nbits _ _ (lo_part_lxor_nonneg nbits (fw_lo1 w) (fw_hi1 w))
              (lo_part_bound nbits (fw_lo1 w)) (lo_part_bound nbits (fw_hi1 w)).
  lia.
Qed.

Lemma hi_partE (k : InBits.t) (x : Z) : hi_part k x = ZInBits.pow2 k * prefix k x.
Proof.
  have Hk := InBits.to_Z_nonneg k.
  rewrite /hi_part ZInBits.onesE (Z.ldiff_ones_r x _ Hk).
  rewrite (Z.shiftr_div_pow2 x _ Hk) (Z.shiftl_mul_pow2 _ _ Hk) /prefix ZInBits.pow2E. ring.
Qed.

(** ** The early start is exact.

   The mask obligation is the one thing the cut does not supply itself: a
   window whose masks reject a *forced* digit is empty where the narrow one is
   not. A derived mask satisfies it by construction — it is read off the very
   bounds whose constant prefix it must accept. *)
Theorem bitop_forward_early_E
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits : InBits.t) (w : FWin) :
  bitop_agree opZ op -> op false false = false ->
  fwin_fits w nbits ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may2 w).[j] (fw_mst2 w).[j]
              ((fw_lo2 w).[j]) = true) ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may1 w).[j] (fw_mst1 w).[j]
              ((fw_lo1 w).[j]) = true) ->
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

Corollary lor_forward_early_E (nbits : InBits.t) (w : FWin) :
  fwin_fits w nbits ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may2 w).[j] (fw_mst2 w).[j]
              ((fw_lo2 w).[j]) = true) ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may1 w).[j] (fw_mst1 w).[j]
              ((fw_lo1 w).[j]) = true) ->
  lor_forward_early nbits w = lor_forward nbits w.
Proof. exact: (bitop_forward_early_E _ _ _ _ orb_agree orb_ff). Qed.

Corollary land_forward_early_E (nbits : InBits.t) (w : FWin) :
  fwin_fits w nbits ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may2 w).[j] (fw_mst2 w).[j]
              ((fw_lo2 w).[j]) = true) ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may1 w).[j] (fw_mst1 w).[j]
              ((fw_lo1 w).[j]) = true) ->
  land_forward_early nbits w = land_forward nbits w.
Proof. exact: (bitop_forward_early_E _ _ _ _ andb_agree andb_ff). Qed.

Corollary lxor_forward_early_E (nbits : InBits.t) (w : FWin) :
  fwin_fits w nbits ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may2 w).[j] (fw_mst2 w).[j]
              ((fw_lo2 w).[j]) = true) ->
  (forall j, InBits.le (fwin_weff nbits w) j /\ InBits.lt j nbits ->
     digit_ok (fw_may1 w).[j] (fw_mst1 w).[j]
              ((fw_lo1 w).[j]) = true) ->
  lxor_forward_early nbits w = lxor_forward nbits w.
Proof. exact: (bitop_forward_early_E _ _ _ _ xorb_agree xorb_ff). Qed.

(** A mask-free window discharges both obligations outright ([kb_top] rejects
   no digit), so there the early start is unconditional. *)
Corollary bitop_forward_early_E_itv
  (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (nbits : InBits.t)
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
Example dp_0 : bitop_forward orb (InBits.of_N 5) {| fw_lo2 := 14; fw_hi2 := 28; fw_may2 := 28; fw_mst2 := 20; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 21; fw_mst1 := 0 |} = Some (20, 29).
Proof. vm_compute. reflexivity. Qed.
Example dp_1 : bitop_forward andb (InBits.of_N 5) {| fw_lo2 := 14; fw_hi2 := 28; fw_may2 := 28; fw_mst2 := 20; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 21; fw_mst1 := 0 |} = Some (16, 20).
Proof. vm_compute. reflexivity. Qed.
Example dp_2 : bitop_forward xorb (InBits.of_N 5) {| fw_lo2 := 14; fw_hi2 := 28; fw_may2 := 28; fw_mst2 := 20; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 21; fw_mst1 := 0 |} = Some (0, 13).
Proof. vm_compute. reflexivity. Qed.
Example dp_3 : bitop_forward orb (InBits.of_N 5) {| fw_lo2 := 2; fw_hi2 := 13; fw_may2 := 9; fw_mst2 := 0; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 31; fw_mst1 := 6 |} = Some (30, 31).
Proof. vm_compute. reflexivity. Qed.
Example dp_4 : bitop_forward andb (InBits.of_N 5) {| fw_lo2 := 2; fw_hi2 := 13; fw_may2 := 9; fw_mst2 := 0; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 31; fw_mst1 := 6 |} = Some (0, 8).
Proof. vm_compute. reflexivity. Qed.
Example dp_5 : bitop_forward xorb (InBits.of_N 5) {| fw_lo2 := 2; fw_hi2 := 13; fw_may2 := 9; fw_mst2 := 0; fw_lo1 := 17; fw_hi1 := 30; fw_may1 := 31; fw_mst1 := 6 |} = Some (22, 31).
Proof. vm_compute. reflexivity. Qed.
Example dp_empty_0 : bitop_forward orb (InBits.of_N 5) {| fw_lo2 := 17; fw_hi2 := 18; fw_may2 := 20; fw_mst2 := 20; fw_lo1 := 6; fw_hi1 := 31; fw_may1 := 14; fw_mst1 := 2 |} = None.
Proof. vm_compute. reflexivity. Qed.
Example dp_empty_1 : bitop_forward andb (InBits.of_N 5) {| fw_lo2 := 17; fw_hi2 := 18; fw_may2 := 20; fw_mst2 := 20; fw_lo1 := 6; fw_hi1 := 31; fw_may1 := 14; fw_mst1 := 2 |} = None.
Proof. vm_compute. reflexivity. Qed.
Example dp_empty_2 : bitop_forward xorb (InBits.of_N 5) {| fw_lo2 := 17; fw_hi2 := 18; fw_may2 := 20; fw_mst2 := 20; fw_lo1 := 6; fw_hi1 := 31; fw_may1 := 14; fw_mst1 := 2 |} = None.
Proof. vm_compute. reflexivity. Qed.

(** The early start, on a window narrow in a wide word — the case it exists
    for: three bits scanned of eight, same answer. *)
Example dp_early_lor : lor_forward_early (InBits.of_N 8) (mkfwin_itv 40 47 200 203) = lor_forward (InBits.of_N 8) (mkfwin_itv 40 47 200 203).
Proof. vm_compute. reflexivity. Qed.
Example dp_early_land : land_forward_early (InBits.of_N 8) (mkfwin_itv 40 47 200 203) = land_forward (InBits.of_N 8) (mkfwin_itv 40 47 200 203).
Proof. vm_compute. reflexivity. Qed.
Example dp_early_lxor : lxor_forward_early (InBits.of_N 8) (mkfwin_itv 40 47 200 203) = lxor_forward (InBits.of_N 8) (mkfwin_itv 40 47 200 203).
Proof. vm_compute. reflexivity. Qed.
Example dp_early_weff : fwin_weff (InBits.of_N 8) (mkfwin_itv 40 47 200 203) = InBits.of_N 3.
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

Definition dp_run_t1 := step_ftable orb (fwdigits dp_run_w (InBits.of_N 3)) 8 fdp_init.
Definition dp_run_t2 := step_ftable orb (fwdigits dp_run_w (InBits.of_N 2)) 4 dp_run_t1.
Definition dp_run_t3 := step_ftable orb (fwdigits dp_run_w (InBits.of_N 1)) 2 dp_run_t2.
Definition dp_run_t4 := step_ftable orb (fwdigits dp_run_w (InBits.of_N 0)) 1 dp_run_t3.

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
  bitop_forward orb (InBits.of_N 4) dp_run_w = Some (7, 15)
  /\ bitop_forward orb (InBits.of_N 4) (mkfwin_itv 3 12 5 5) = Some (5, 15).
Proof. vm_compute. repeat split; reflexivity. Qed.
