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

Lemma split_all_mono {N P : Type} (QN QN' : N -> Prop) (QP QP' : P -> Prop)
      (d : sign_split N P) :
  (forall n, QN n -> QN' n) -> (forall p, QP p -> QP' p) ->
  split_all QN QP d -> split_all QN' QP' d.
Proof.
  move=> HN HP. case: d => [p | n | | n p] //=; first exact: HP; first exact: HN.
  by move=> [A B]; split; auto.
Qed.

Lemma split_all_and {N P : Type} (QN QN' : N -> Prop) (QP QP' : P -> Prop)
      (d : sign_split N P) :
  split_all QN QP d -> split_all QN' QP' d ->
  split_all (fun n => QN n /\ QN' n) (fun p => QP p /\ QP' p) d.
Proof. by case: d => [p | n | | n p] //= H1 H2; tauto. Qed.

(** ** What a domain owes for its cut points.

    The membership conjunct is load-bearing and not decoration: it is what
    forbids handing over a raw class-level snap. The least member of [r + mℤ]
    at or above [0] always exists for [m > 0], but it need not lie in the
    operand's range, and a uniform-negative operand fed that value would be
    split into two pieces where one was enough — two scans instead of one. A
    domain owes the clamp before it owes the split. *)

Definition is_snap_low (S : ℘ Z) (cut_low : Z)
    (snap_low : WithBottom.with_bottom Z) : Prop :=
  match snap_low with
  | WithBottom.Bot      => forall c, c ∈ S -> cut_low < c
  | WithBottom.NotBot x =>
      x ∈ S /\ x <= cut_low /\ forall c, c ∈ S -> c <= cut_low -> c <= x
  end.

Definition is_snap_high (S : ℘ Z) (cut_high : Z)
    (snap_high : WithBottom.with_bottom Z) : Prop :=
  match snap_high with
  | WithBottom.Bot      => forall c, c ∈ S -> c < cut_high
  | WithBottom.NotBot x =>
      x ∈ S /\ cut_high <= x /\ forall c, c ∈ S -> cut_high <= c -> x <= c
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

(** A snap of the class, restricted to the operand's bounds, is a snap of the
    operand. Only the *outer* bound on the snap's own side is asked to be a
    member: the uniform case reads its answer off that bound, and the crossing
    case decides membership by the [l <=? x] test rather than by reducedness. *)
(** What a domain owes for its *class* snap: that it is the extremal member
    of the class on that side of the cut. Nothing about the operand's bounds,
    and nothing about absence — a class with no member past the cut has no
    snap to describe, and the domain answers [Bot] itself through
    [snap_low_absent] below. So [snap_low] denotes one thing. *)
Definition is_class_snap_low (M : ℘ Z) (cut_low snap_low : Z) : Prop :=
  snap_low ∈ M /\ snap_low <= cut_low
  /\ forall c, c ∈ M -> c <= cut_low -> c <= snap_low.

Definition is_class_snap_high (M : ℘ Z) (cut_high snap_high : Z) : Prop :=
  snap_high ∈ M /\ cut_high <= snap_high
  /\ forall c, c ∈ M -> cut_high <= c -> snap_high <= c.

(** A class snap, restricted to the operand's bounds. Only the *outer* bound
    on the snap's own side is asked to be a member: the uniform case reads its
    answer off that bound, and the crossing case needs only the lower test,
    since [cut_low < h] there while the snap is [<= cut_low]. *)
Lemma snap_low_in_bounds_spec (M : ℘ Z) (l h cut_low snap_low : Z) :
  l <= h -> h ∈ M -> is_class_snap_low M cut_low snap_low ->
  is_snap_low (restrict_to_bounds M (l, h)) cut_low
              (snap_low_in_bounds l h cut_low snap_low).
Proof.
  move=> Hlh HhM [HsM [Hsc Hmax]]. rewrite /snap_low_in_bounds.
  case: (Z.leb_spec h cut_low) => Hhc; cbn [is_snap_low].
  - split; first by apply/restrict_to_bounds_E; split=> //; split; lia.
    split; first exact: Hhc.
    by move=> c /restrict_to_bounds_E [_ [_ Hch]] _.
  - case: (Z.leb_spec l snap_low) => Hls; cbn [is_snap_low].
    + split; first by apply/restrict_to_bounds_E; split=> //; split; lia.
      split; first exact: Hsc.
      by move=> c /restrict_to_bounds_E [HcM _] Hcb; apply: Hmax.
    + move=> c /restrict_to_bounds_E [HcM [Hcl _]]. have := Hmax c HcM. lia.
Qed.

Lemma snap_high_in_bounds_spec (M : ℘ Z) (l h cut_high snap_high : Z) :
  l <= h -> l ∈ M -> is_class_snap_high M cut_high snap_high ->
  is_snap_high (restrict_to_bounds M (l, h)) cut_high
               (snap_high_in_bounds l h cut_high snap_high).
Proof.
  move=> Hlh HlM [HsM [Hcs Hmin]]. rewrite /snap_high_in_bounds.
  case: (Z.leb_spec cut_high l) => Hcl; cbn [is_snap_high].
  - split; first by apply/restrict_to_bounds_E; split=> //; split; lia.
    split; first exact: Hcl.
    by move=> c /restrict_to_bounds_E [_ [Hcl' _]] _.
  - case: (Z.leb_spec snap_high h) => Hsh; cbn [is_snap_high].
    + split; first by apply/restrict_to_bounds_E; split=> //; split; lia.
      split; first exact: Hcs.
      by move=> c /restrict_to_bounds_E [HcM _] Hcb; apply: Hmin.
    + move=> c /restrict_to_bounds_E [HcM [_ Hch]]. have := Hmin c HcM. lia.
Qed.

(** The other answer a domain can give: the class has no member past the cut,
    so neither has the operand. *)
Lemma snap_low_absent (M : ℘ Z) (l h cut_low : Z) :
  (forall c, c ∈ M -> cut_low < c) ->
  is_snap_low (restrict_to_bounds M (l, h)) cut_low WithBottom.Bot.
Proof. by move=> H c /restrict_to_bounds_E [HcM _]; exact: H. Qed.

Lemma snap_high_absent (M : ℘ Z) (l h cut_high : Z) :
  (forall c, c ∈ M -> c < cut_high) ->
  is_snap_high (restrict_to_bounds M (l, h)) cut_high WithBottom.Bot.
Proof. by move=> H c /restrict_to_bounds_E [HcM _]; exact: H. Qed.

(** The same at the three named cut points, so that a caller writes no
    literal. *)
Lemma snap_strictly_negative_spec (M : ℘ Z) (l h : Z)
      (snap : Z) :
  l <= h -> h ∈ M -> is_class_snap_low M (-1) snap ->
  is_snap_low (restrict_to_bounds M (l, h)) (-1) (snap_strictly_negative l h snap).
Proof. exact: snap_low_in_bounds_spec. Qed.

Lemma snap_positive_or_zero_spec (M : ℘ Z) (l h : Z)
      (snap : Z) :
  l <= h -> l ∈ M -> is_class_snap_high M 0 snap ->
  is_snap_high (restrict_to_bounds M (l, h)) 0 (snap_positive_or_zero l h snap).
Proof. exact: snap_high_in_bounds_spec. Qed.

Lemma snap_strictly_positive_spec (M : ℘ Z) (l h : Z)
      (snap : Z) :
  l <= h -> l ∈ M -> is_class_snap_high M 1 snap ->
  is_snap_high (restrict_to_bounds M (l, h)) 1 (snap_strictly_positive l h snap).
Proof. exact: snap_high_in_bounds_spec. Qed.

(** The pieces are inside the original bounds, non-crossing, and on the right
    side of their cut point. Everything a scan asks of a piece except what is
    domain-specific — that the ends are members. *)
Lemma split_at_bounds (M : ℘ Z) (l h cut_low cut_high : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  is_snap_low  (restrict_to_bounds M (l, h)) cut_low  snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) cut_high snap_high ->
  split_all
    (fun n => l <= fst n /\ fst n <= snd n /\ snd n <= h /\ snd n <= cut_low)
    (fun p => l <= fst p /\ fst p <= snd p /\ snd p <= h /\ cut_high <= fst p)
    (split_at l h snap_low snap_high).
Proof.
  move=> Hd Hu.
  case: snap_low Hd => [| x] Hd; case: snap_high Hu => [| y] Hu;
    rewrite /split_at /split_all; cbn [fst snd] => //.
  - move: Hu => [/restrict_to_bounds_E [_ Hyb] [Hyc _]]. repeat split; lia.
  - move: Hd => [/restrict_to_bounds_E [_ Hxb] [Hxc _]]. repeat split; lia.
  - move: Hd Hu => [/restrict_to_bounds_E [_ Hxb] [Hxc _]]
                   [/restrict_to_bounds_E [_ Hyb] [Hyc _]].
    repeat split; lia.
Qed.

(** Both ends of every piece are members of [M]. A scan wants this of its
    pieces — the cut points being legal against the mask or class is what lets
    it start early — and it is not domain-specific: a piece's outer end is an
    original bound and its inner end is a snapped value, which [is_snap_low] /
    [is_snap_high] already place in the set. *)
Lemma split_at_members (M : ℘ Z) (l h cut_low cut_high : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  l ∈ M -> h ∈ M ->
  is_snap_low  (restrict_to_bounds M (l, h)) cut_low snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) cut_high snap_high ->
  split_all (fun n => fst n ∈ M /\ snd n ∈ M)
            (fun p => fst p ∈ M /\ snd p ∈ M)
            (split_at l h snap_low snap_high).
Proof.
  move=> HlM HhM Hd Hu.
  case: snap_low Hd => [| x] Hd; case: snap_high Hu => [| y] Hu;
    rewrite /split_at /split_all; cbn [fst snd] => //.
  - by move: Hu => [/restrict_to_bounds_E [HyM _] _].
  - by move: Hd => [/restrict_to_bounds_E [HxM _] _].
  - move: Hd Hu => [/restrict_to_bounds_E [HxM _] _]
                   [/restrict_to_bounds_E [HyM _] _].
    by split.
Qed.

(** The decomposition is exact, not merely a cover: the cut points being
    members is what keeps each half inside the original bounds.

    [Hgap] is where a cut convention enters, and the only place it does. For a
    partitioning cut ([cut_high = cut_low + 1]) it holds outright; for the strict cut,
    whose gap is [{0}], it is the caller's non-zero guard.

    [split_at]'s two sides have the same payload type and the same
    concretization — the cut moves bounds only, leaving [M] (a congruence
    class, a bit mask) shared — so [restrict_to_bounds M] is passed for both,
    each piece contributing its own bounds. *)
Lemma split_at_exact (M : ℘ Z) (l h cut_low cut_high : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  (forall c, c ∈ restrict_to_bounds M (l, h) -> c <= cut_low \/ cut_high <= c) ->
  is_snap_low  (restrict_to_bounds M (l, h)) cut_low snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) cut_high snap_high ->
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

(** ** The partitioning cut at zero.

    [(-1, 0)] is what a scan needs, and its gap is empty, so [Hgap] is
    arithmetic rather than a caller's obligation. These are the forms the
    scans use; the strict cut [(-1, 1)] keeps the general ones, its gap [{0}]
    being discharged by a non-zero guard. *)
Lemma split_at_zero_exact (M : ℘ Z) (l h : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  is_snap_low  (restrict_to_bounds M (l, h)) (-1) snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) 0   snap_high ->
  restrict_to_bounds M (l, h)
  ⊆⊇ split_gamma (restrict_to_bounds M) (restrict_to_bounds M)
       (split_at l h snap_low snap_high).
Proof. apply: split_at_exact. by move=> z _; lia. Qed.

Lemma split_at_zero_bounds (M : ℘ Z) (l h : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  is_snap_low  (restrict_to_bounds M (l, h)) (-1) snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) 0   snap_high ->
  split_all
    (fun n => l <= fst n /\ fst n <= snd n /\ snd n <= h /\ snd n <= -1)
    (fun p => l <= fst p /\ fst p <= snd p /\ snd p <= h /\ 0 <= fst p)
    (split_at l h snap_low snap_high).
Proof. exact: split_at_bounds. Qed.

Lemma split_at_zero_members (M : ℘ Z) (l h : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  l ∈ M -> h ∈ M ->
  is_snap_low  (restrict_to_bounds M (l, h)) (-1) snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) 0   snap_high ->
  split_all (fun n => fst n ∈ M /\ snd n ∈ M)
            (fun p => fst p ∈ M /\ snd p ∈ M)
            (split_at l h snap_low snap_high).
Proof. exact: split_at_members. Qed.

(** An inhabited operand splits into at least one piece, since at this cut
    every integer is on a side. [split_join_is_alpha] asks for it: [SplitNone]
    would claim ∅ has a best abstraction. *)
Lemma split_at_zero_not_none (M : ℘ Z) (l h c : Z)
      (snap_low snap_high : WithBottom.with_bottom Z) :
  c ∈ restrict_to_bounds M (l, h) ->
  is_snap_low  (restrict_to_bounds M (l, h)) (-1) snap_low ->
  is_snap_high (restrict_to_bounds M (l, h)) 0   snap_high ->
  split_at l h snap_low snap_high <> SplitNone.
Proof.
  move=> Hc. case: snap_low => [| x]; case: snap_high => [| y] //=.
  cbn [is_snap_low is_snap_high] => Hlo Hhi _.
  have := Hlo c Hc. have := Hhi c Hc. lia.
Qed.

(** ** Recombination.

    Three plumbing lemmas, none of which mentions a cut point: once the
    decomposition is in hand, how it was obtained is irrelevant.

    The per-piece sets here are the images [collecting ∘ γ] rather than the
    pieces' own γ, so they are passed as bare γ functions; see [Split.v]'s
    TODO on naming them.

    The join is a parameter with an equation rather than [⊔[A]] itself, so
    that a transfer function can build its answer with the domain's
    computational join and hand over the equation ([itv_join_eq_al_join]) —
    the two are equal but not convertible. *)

Lemma split_join_is_alpha {N P : Type} {A : abstract_join_semilattice Z}
      `{!JoinIsLUB A} (join : A -> A -> A) (fN : N -> A) (fP : P -> A) (empty : A)
      (SN : N -> ℘ Z) (SP : P -> ℘ Z) (d : sign_split N P) (S : ℘ Z) :
  (forall a b, join a b = a ⊔[A] b) ->
  S ⊆⊇ split_gamma SN SP d ->
  split_all (fun n => IsAlpha (A:=A) (fN n) (SN n))
            (fun p => IsAlpha (A:=A) (fP p) (SP p)) d ->
  d <> SplitNone ->
  IsAlpha (A:=A) (split_join join fN fP empty d) S.
Proof.
  case: d => [p | n | | n p] Hj HS /= Hf Hne.
  - by apply: (is_alpha_set_equiv _ _ _ _ Hf); symmetry.
  - by apply: (is_alpha_set_equiv _ _ _ _ Hf); symmetry.
  - by case: Hne.
  - move: Hf => [HfN HfP]. rewrite Hj.
    exact: (is_alpha_join_split A _ _ _ _ _ HS HfN HfP).
Qed.

(** Soundness alone needs neither [JoinIsLUB] nor per-piece optimality, which
    is what a transfer function proves before it knows whether its operands
    are reduced. [SplitNone] needs no hypothesis on [empty]: the decomposition
    forces [S ⊆⊇ ∅]. *)
Lemma split_join_over {N P : Type} {A : abstract_join_semilattice Z}
      (join : A -> A -> A) (fN : N -> A) (fP : P -> A) (empty : A)
      (SN : N -> ℘ Z) (SP : P -> ℘ Z) (d : sign_split N P) (S : ℘ Z) :
  (forall a b, join a b = a ⊔[A] b) ->
  S ⊆⊇ split_gamma SN SP d ->
  split_all (fun n => Overapproximates (A:=A) (fN n) (SN n))
            (fun p => Overapproximates (A:=A) (fP p) (SP p)) d ->
  Overapproximates (A:=A) (split_join join fN fP empty d) S.
Proof.
  case: d => [p | n | | n p] Hj [HS _] /= Hf z Hz.
  - exact: (Hf z (HS z Hz)).
  - exact: (Hf z (HS z Hz)).
  - by move: (HS z Hz); rewrite propset_elem_of_empty.
  - move: Hf => [HfN HfP]. rewrite Hj. apply: (join_sound A (fN n) (fP p)).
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
