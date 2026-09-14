(* SplitTheory.v - the γ-decomposition a split denotes, and how the answers
   recombine. *)

(** The combinator is in [Split.v]; nothing here is extracted. *)

Require Import base.
Require Import Abstraction.
Require Import AbstractLattice.
Require Import AbstractionCombination.
Require Import Split.
Require Import ssreflect ssrbool ssrfun.
From Stdlib Require Import Lia. (* lia/nia; avoid Psatz which loads Reals axioms *)
Require Import Stdlib.ZArith.ZArith.
Open Scope Z_scope.
Generalizable All Variables.

(** The properties that hold on all the pieces of a split. The two sides get
    _different_ predicates: e.g., a scan asks its negative piece for a negative
    high bound and its non-negative piece for the non-strict twin. *)
Definition split_all {N P : Type} (QN : N -> Prop) (QP : P -> Prop)
    (d : sign_split N P) : Prop :=
  match d with
  | SplitPos p    => QP p
  | SplitNeg n    => QN n
  | SplitNone     => True
  | SplitBoth n p => QN n /\ QP p
  end.

(** ** What a domain owes for its cut points.

    The membership conjunct is load-bearing and not decoration: it is what
    forbids handing over a raw class-level snap. The least member of [r + mℤ]
    at or above [0] always exists for [m > 0], but it need not lie in the
    operand's range, and a uniform-negative operand fed that value would be
    split into two pieces where one was enough — two scans instead of one. A
    domain owes the clamp before it owes the split. *)

Definition is_snap_low (S : ℘ Z) (cb : Z)
    (snap_low : WithBottom.with_bottom Z) : Prop :=
  match snap_low with
  | WithBottom.Bot      => forall c, c ∈ S -> cb < c
  | WithBottom.NotBot x => x ∈ S /\ x <= cb /\ forall c, c ∈ S -> c <= cb -> c <= x
  end.

Definition is_snap_high (S : ℘ Z) (ca : Z)
    (snap_high : WithBottom.with_bottom Z) : Prop :=
  match snap_high with
  | WithBottom.Bot      => forall c, c ∈ S -> c < ca
  | WithBottom.NotBot x => x ∈ S /\ ca <= x /\ forall c, c ∈ S -> ca <= c -> x <= c
  end.

(** A domain states its pieces with its own γ, then transports to
    [restrict_to_bounds] to reach the generic lemmas. *)
Lemma split_gamma_ext {N P C : Type} (gN gN' : N -> propset C)
      (gP gP' : P -> propset C) (d : sign_split N P) :
  (forall n, gN n ⊆⊇ gN' n) -> (forall p, gP p ⊆⊇ gP' p) ->
  split_gamma gN gP d ⊆⊇ split_gamma gN' gP' d.
Proof.
  move=> HN HP. case: d => [p | n | | n p] /=; try reflexivity.
  - exact: HP.
  - exact: HN.
  - exact: (propset_union_proper _ _ (HN n) _ _ (HP p)).
Qed.

Lemma restrict_to_bounds_E (M : ℘ Z) (a b c : Z) :
  c ∈ restrict_to_bounds M (a, b) <-> c ∈ M /\ a <= c <= b.
Proof. rewrite /restrict_to_bounds. unfold_set. by cbn [fst snd]. Qed.

(** The pieces are inside the original bounds, non-crossing, and on the right
    side of their cut point. Everything a scan asks of a piece except what is
    domain-specific — that the ends are members. *)
Lemma split_at_bounds (M : ℘ Z) (l h cb ca : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  is_snap_low  (restrict_to_bounds M (l, h)) cb snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) ca snap_high ->
  split_all
    (fun n => l <= fst n /\ fst n <= snd n /\ snd n <= h /\ snd n <= cb)
    (fun p => l <= fst p /\ fst p <= snd p /\ snd p <= h /\ ca <= fst p)
    (split_at l h snap_low snap_high).
Proof.
  move=> Hd Hu. have rbE := restrict_to_bounds_E M.
  case: snap_low Hd => [| x] Hd; case: snap_high Hu => [| y] Hu;
    rewrite /split_at /split_all; cbn [fst snd] => //.
  - move: Hu => [/rbE [_ Hyb] [Hyc _]]. repeat split; lia.
  - move: Hd => [/rbE [_ Hxb] [Hxc _]]. repeat split; lia.
  - move: Hd Hu => [/rbE [_ Hxb] [Hxc _]] [/rbE [_ Hyb] [Hyc _]].
    repeat split; lia.
Qed.

(** The decomposition is exact, not merely a cover: the cut points being
    members is what keeps each half inside the original bounds.

    [Hgap] is where a cut convention enters, and the only place it does. For a
    partitioning cut ([ca = cb + 1]) it holds outright; for the strict cut,
    whose gap is [{0}], it is the caller's non-zero guard.

    [split_at]'s two sides have the same payload type and the same
    concretization — the cut moves bounds only, leaving [M] (a congruence
    class, a bit mask) shared — so [restrict_to_bounds M] is passed for both,
    each piece contributing its own bounds. *)
Lemma split_at_exact (M : ℘ Z) (l h cb ca : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  (forall c, c ∈ restrict_to_bounds M (l, h) -> c <= cb \/ ca <= c) ->
  is_snap_low  (restrict_to_bounds M (l, h)) cb snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) ca snap_high ->
  restrict_to_bounds M (l, h)
  ⊆⊇ split_gamma (restrict_to_bounds M) (restrict_to_bounds M)
       (split_at l h snap_low snap_high).
Proof.
  move=> Hgap Hd Hu. have rbE := restrict_to_bounds_E M.
  case: snap_low Hd => [| x] Hd; case: snap_high Hu => [| y] Hu;
    rewrite /split_at /split_gamma.
  - split=> c Hc; last by move: Hc; rewrite propset_elem_of_empty.
    have := Hd c Hc; have := Hu c Hc; have := Hgap c Hc; lia.
  - move: Hu => [Hym [Hyc Hyl]]. have [_ [Hyl' Hyh']] := (proj1 (rbE _ _ _)) Hym.
    split=> c Hc.
    + move/rbE: (Hc) => [HcM [Hcl Hch]]. apply/rbE; split=> //; split=> //.
      have := Hd c Hc. have := Hgap c Hc. move=> Hg Hlt.
      by apply: Hyl => //; lia.
    + move/rbE: Hc => [HcM [Hcl Hch]]. apply/rbE; split=> //; split; lia.
  - move: Hd => [Hxm [Hxc Hxg]]. have [_ [Hxl' Hxh']] := (proj1 (rbE _ _ _)) Hxm.
    split=> c Hc.
    + move/rbE: (Hc) => [HcM [Hcl Hch]]. apply/rbE; split=> //; split=> //.
      have := Hu c Hc. have := Hgap c Hc. move=> Hg Hlt.
      by apply: Hxg => //; lia.
    + move/rbE: Hc => [HcM [Hcl Hch]]. apply/rbE; split=> //; split; lia.
  - move: Hd => [Hxm [Hxc Hxg]]. move: Hu => [Hym [Hyc Hyl]].
    have [_ [Hxl' Hxh']] := (proj1 (rbE _ _ _)) Hxm.
    have [_ [Hyl' Hyh']] := (proj1 (rbE _ _ _)) Hym.
    apply/propset_equiv_iff => c. split.
    + move=> Hc. move/rbE: (Hc) => [HcM [Hcl Hch]].
      apply/propset_elem_of_iff. case: (Hgap c Hc) => Hs; [left | right];
        apply/rbE; split=> //; split=> //.
      * exact: Hxg.
      * exact: Hyl.
    + move/propset_elem_of_iff => [] /rbE [HcM [Hcl Hch]];
        apply/rbE; split=> //; split; lia.
Qed.

(** ** Recombination.

    Three plumbing lemmas, none of which mentions a cut point: once the
    decomposition is in hand, how it was obtained is irrelevant.

    The per-piece sets here are the images [collecting ∘ γ] rather than the
    pieces' own γ, so they are passed as bare γ functions; see [Split.v]'s
    TODO on naming them. *)

Lemma split_join_is_alpha {N P : Type} {A : abstract_join_semilattice Z}
      `{!JoinIsLUB A} (fN : N -> A) (fP : P -> A) (empty : A)
      (SN : N -> ℘ Z) (SP : P -> ℘ Z) (d : sign_split N P) (S : ℘ Z) :
  S ⊆⊇ split_gamma SN SP d ->
  split_all (fun n => IsAlpha (A:=A) (fN n) (SN n))
            (fun p => IsAlpha (A:=A) (fP p) (SP p)) d ->
  d <> SplitNone ->
  IsAlpha (A:=A) (split_join (fun a b => a ⊔[A] b) fN fP empty d) S.
Proof.
  case: d => [p | n | | n p] HS /= Hf Hne.
  - by apply: (is_alpha_set_equiv _ _ _ _ Hf); symmetry.
  - by apply: (is_alpha_set_equiv _ _ _ _ Hf); symmetry.
  - by case: Hne.
  - move: Hf => [HfN HfP]. exact: (is_alpha_join_split A _ _ _ _ _ HS HfN HfP).
Qed.

(** Soundness alone needs neither [JoinIsLUB] nor per-piece optimality, which
    is what a transfer function proves before it knows whether its operands
    are reduced. [SplitNone] needs no hypothesis on [empty]: the decomposition
    forces [S ⊆⊇ ∅]. *)
Lemma split_join_over {N P : Type} {A : abstract_join_semilattice Z}
      (fN : N -> A) (fP : P -> A) (empty : A)
      (SN : N -> ℘ Z) (SP : P -> ℘ Z) (d : sign_split N P) (S : ℘ Z) :
  S ⊆⊇ split_gamma SN SP d ->
  split_all (fun n => Overapproximates (A:=A) (fN n) (SN n))
            (fun p => Overapproximates (A:=A) (fP p) (SP p)) d ->
  Overapproximates (A:=A) (split_join (fun a b => a ⊔[A] b) fN fP empty d) S.
Proof.
  case: d => [p | n | | n p] [HS _] /= Hf z Hz.
  - exact: (Hf z (HS z Hz)).
  - exact: (Hf z (HS z Hz)).
  - by move: (HS z Hz); rewrite propset_elem_of_empty.
  - move: Hf => [HfN HfP]. apply: (join_sound A (fN n) (fP p)).
    move: (HS z Hz). unfold_set => -[H | H]; [left | right].
    + exact: (HfN z H).
    + exact: (HfP z H).
Qed.

(** The same decomposition on the collecting set: one operand's split
    distributes through [collecting_binary_forward], the other untouched. The
    conclusion is the split again, over the images. *)
Lemma split_collecting_l {N P : Type} (opZ : Z -> Z -> Z)
      (SN : N -> ℘ Z) (SP : P -> ℘ Z) (d : sign_split N P) (S2 T1 : ℘ Z) :
  S2 ⊆⊇ split_gamma SN SP d ->
  collecting_binary_forward opZ S2 T1
  ⊆⊇ split_gamma (fun n => collecting_binary_forward opZ (SN n) T1)
                 (fun p => collecting_binary_forward opZ (SP p) T1) d.
Proof.
  move=> HE. rewrite HE /split_gamma. clear HE.
  case: d => [p | n | | n p] /=;
    [reflexivity | reflexivity | | exact: collecting_binary_forward_union_l].
  apply/propset_equiv_iff => z; split; last by rewrite propset_elem_of_empty.
  by move=> [c2 [c1 [Hc2 _]]]; move: Hc2; rewrite propset_elem_of_empty.
Qed.

Lemma split_collecting_r {N P : Type} (opZ : Z -> Z -> Z)
      (SN : N -> ℘ Z) (SP : P -> ℘ Z) (d : sign_split N P) (T2 S1 : ℘ Z) :
  S1 ⊆⊇ split_gamma SN SP d ->
  collecting_binary_forward opZ T2 S1
  ⊆⊇ split_gamma (fun n => collecting_binary_forward opZ T2 (SN n))
                 (fun p => collecting_binary_forward opZ T2 (SP p)) d.
Proof.
  move=> HE. rewrite HE /split_gamma. clear HE.
  case: d => [p | n | | n p] /=;
    [reflexivity | reflexivity | | exact: collecting_binary_forward_union_r].
  apply/propset_equiv_iff => z; split; last by rewrite propset_elem_of_empty.
  by move=> [c2 [c1 [_ [Hc1 _]]]]; move: Hc1; rewrite propset_elem_of_empty.
Qed.
