(* Correctness and precision of backward known-bits addition and
   subtraction.

   A solution of [x + y = r] gives a path through the allowed transitions.
   The carry into position [i] is bit [i] of [carry_seq x y]. Conversely,
   [path_solution] constructs integer operands for a given path using
   [kb_choice].

   [bw_lo] and [bw_hi] describe the carries reachable from below.
   [bw_coreach_of] describes the carries that can continue through the
   higher bits. Combining these conditions shows exactly which operand and
   result bits occur in solutions. As in the proof of [kb_mul_best],
   [kb_is_alpha_of_perbit] turns exactness at each bit into a best
   abstraction for the whole integer. *)

From Stdlib Require Import ssreflect ssrbool.
Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia. (* Arithmetic tactics without the real-number axioms. *)
Require Import base Abstraction AbstractLattice AbstractionCombination autoreflect.
From FastExtraction Require InBits.
From FastExtraction Require Import ZPrimitives.
Require Import Quadrivalent Transfer_function.Quadrivalent.QuadrivalentOps
  Transfer_function.Quadrivalent.OpsTheory KnownBits KnownBitsTheory.
Require Import ZTheory.
Require Import Transfer_function.KnownBits.KnownBitsOps.
Require Import Transfer_function.KnownBits.AddSubTheory.
Require Import Transfer_function.KnownBits.MulOps Transfer_function.KnownBits.MulTheory.
Require Import Transfer_function.KnownBits.BackwardAddSubOps.

Open Scope Z_scope.

(** Associativity of xor identifies [carry_word] with [carry_seq] from
    [AddSubTheory]. *)
Lemma carry_word_carry_seq (a b : Z) : carry_word a b = carry_seq a b.
Proof. by rewrite /carry_word /carry_seq Z.lxor_assoc. Qed.

(** * Projections of the solution set

    [bw_solutions kb2 kb1 kb0 f] contains the values of [f x y] for pairs
    satisfying all three masks in [x + y = r]. Choosing [x], [y] or [x + y]
    gives the three projections. For subtraction the same sets arise by
    writing [y + r = x]. *)

Definition bw_solutions (kb2 kb1 kb0 : must0_must1) (f : Z -> Z -> Z) : ℘ Z :=
  {[ v | exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                     (x + y) ∈ γ[knownbits] kb0 /\ f x y = v ]}.

Lemma backward_add_left_solutions (kb2 kb1 kb0 : must0_must1) :
  collecting_binary_backward_left Z.add
    (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)
  ⊆⊇ bw_solutions kb2 kb1 kb0 (fun x _ => x).
Proof.
  split => v; unfold_set.
  - move=> [y [r [Hx [Hy [Hr E]]]]]. exists v, y. by rewrite E.
  - move=> [x [y [Hx [Hy [Hr E]]]]]. subst v. by exists y, (x + y).
Qed.

Lemma backward_add_right_solutions (kb2 kb1 kb0 : must0_must1) :
  collecting_binary_backward_right Z.add
    (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)
  ⊆⊇ bw_solutions kb2 kb1 kb0 (fun _ y => y).
Proof.
  split => v; unfold_set.
  - move=> [x [r [Hx [Hy [Hr E]]]]]. exists x, v. by rewrite E.
  - move=> [x [y [Hx [Hy [Hr E]]]]]. subst v. by exists x, (x + y).
Qed.

Lemma add_narrow_solutions (kb2 kb1 kb0 : must0_must1) :
  {[ r | exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                     r ∈ γ[knownbits] kb0 /\ x + y = r ]}
  ⊆⊇ bw_solutions kb2 kb1 kb0 Z.add.
Proof.
  split => v; unfold_set.
  - move=> [x [y [Hx [Hy [Hr E]]]]]. exists x, y. by rewrite E.
  - move=> [x [y [Hx [Hy [Hr E]]]]]. exists x, y. by rewrite -E.
Qed.

Lemma backward_sub_left_solutions (kb2 kb1 kb0 : must0_must1) :
  collecting_binary_backward_left Z.sub
    (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)
  ⊆⊇ bw_solutions kb1 kb0 kb2 Z.add.
Proof.
  split => v; unfold_set.
  - move=> [y [r [Hv [Hy [Hr E]]]]]. exists y, r.
    have -> : y + r = v by lia. by [].
  - move=> [x [y [Hx [Hy [Hv E]]]]]. exists x, y.
    rewrite -E. have -> : x + y - x = y by lia. by [].
Qed.

Lemma backward_sub_right_solutions (kb2 kb1 kb0 : must0_must1) :
  collecting_binary_backward_right Z.sub
    (γ[knownbits] kb2) (γ[knownbits] kb1) (γ[knownbits] kb0)
  ⊆⊇ bw_solutions kb1 kb0 kb2 (fun x _ => x).
Proof.
  split => v; unfold_set.
  - move=> [c2 [c0 [H2 [Hv [H0 E]]]]]. exists v, c0.
    have -> : v + c0 = c2 by lia. by [].
  - move=> [x [y [Hx [Hy [Hv E]]]]]. subst v. exists (x + y), y.
    have -> : x + y - x = y by lia. by [].
Qed.

Lemma sub_narrow_solutions (kb2 kb1 kb0 : must0_must1) :
  {[ r | exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                     r ∈ γ[knownbits] kb0 /\ x - y = r ]}
  ⊆⊇ bw_solutions kb1 kb0 kb2 (fun _ y => y).
Proof.
  split => v; unfold_set.
  - move=> [x [y [Hx [Hy [Hr E]]]]]. exists y, v.
    have -> : y + v = x by lia. by [].
  - move=> [x [y [Hx [Hy [Hv E]]]]]. subst v. exists (x + y), x.
    have -> : x + y - x = y by lia. by [].
Qed.

(** Reading bit [i] after applying [f] gives the same set of booleans as
    reading bit [i] from its image. *)
Lemma bw_solutions_forward (kb2 kb1 kb0 : must0_must1) (f : Z -> Z -> Z)
    (i : InBits.t) :
  {[ b | exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                     (x + y) ∈ γ[knownbits] kb0 /\ (f x y).[i] = b ]}
  ⊆⊇ collecting_forward (fun v => v.[i]) (bw_solutions kb2 kb1 kb0 f).
Proof.
  split => b; unfold_set.
  - move=> [x [y [Hx [Hy [Hr Hb]]]]]. exists (f x y).
    split => //. by exists x, y.
  - move=> [v [[x [y [Hx [Hy [Hr E]]]]] Hb]]. exists x, y. by rewrite E.
Qed.

(** * Allowed transitions

    [bw_edge t i c d] tests whether carry [c] can become [d] at bit [i].
    [bw_edgeP] relates this test to the existence of operand bits satisfying
    all three masks. *)

Definition bw_edge (t : bw_transitions) (i : InBits.t) (c d : bool) : bool :=
  (if c then if d then t.(t11) else t.(t10)
   else if d then t.(t01) else t.(t00)).[i].

(** Check a proposed pair of operand bits for the transition from [c] to [d]
    at position [i]. *)
Definition edge_witnessb (kb2 kb1 kb0 : must0_must1) (i : InBits.t)
    (c d xb yb : bool) : bool :=
  qv_gammab (kb_testbit kb2 i) xb && qv_gammab (kb_testbit kb1 i) yb &&
  qv_gammab (kb_testbit kb0 i) (xorb (xorb xb yb) c) &&
  Bool.eqb (add_bit xb yb c) d.

Lemma bw_edge_witness (kb2 kb1 kb0 : must0_must1) (i : InBits.t) (c d : bool) :
  bw_edge (bw_transitions_of kb2 kb1 kb0) i c d =
  [|| edge_witnessb kb2 kb1 kb0 i c d false false,
      edge_witnessb kb2 kb1 kb0 i c d false true,
      edge_witnessb kb2 kb1 kb0 i c d true false |
      edge_witnessb kb2 kb1 kb0 i c d true true].
Proof.
  rewrite /bw_edge /bw_transitions_of /edge_witnessb /kb_testbit /=.
  case: c; case: d;
    rewrite !(testbit_lor, testbit_land, testbit_lnot);
    by case: ((must0 kb2).[i]); case: ((must1 kb2).[i]);
       case: ((must0 kb1).[i]); case: ((must1 kb1).[i]);
       case: ((must0 kb0).[i]); case: ((must1 kb0).[i]).
Qed.

Lemma bw_edgeP (kb2 kb1 kb0 : must0_must1) (i : InBits.t) (c d : bool) :
  reflect
    (exists xb yb : bool,
        xb ∈ γ[qv] (kb_testbit kb2 i) /\ yb ∈ γ[qv] (kb_testbit kb1 i) /\
        xorb (xorb xb yb) c ∈ γ[qv] (kb_testbit kb0 i) /\
        add_bit xb yb c = d)
    (bw_edge (bw_transitions_of kb2 kb1 kb0) i c d).
Proof.
  rewrite bw_edge_witness. apply: (iffP idP).
  - case/or4P => /andP[]/andP[]/andP[] Hx Hy Hr /Bool.eqb_prop Hd;
      do 2 eexists;
      by split; [apply/qv_gammaP; exact Hx
                |split; [apply/qv_gammaP; exact Hy
                        |split; [apply/qv_gammaP; exact Hr|exact Hd]]].
  - move=> [xb [yb [Hx [Hy [Hr Hd]]]]].
    have W : edge_witnessb kb2 kb1 kb0 i c d xb yb.
    { rewrite /edge_witnessb.
      apply/andP; split; [apply/andP; split; [apply/andP; split|]|].
      - exact/qv_gammaP.
      - exact/qv_gammaP.
      - exact/qv_gammaP.
      - by rewrite Hd Bool.eqb_reflx. }
    by case: xb W {Hx Hy Hr Hd}; case: yb => W; apply/or4P;
      [exact: Or44|exact: Or43|exact: Or42|exact: Or41].
Qed.

(** * The carry path of a concrete solution *)

Lemma solution_edges (kb2 kb1 kb0 : must0_must1) (x y : Z) (j : InBits.t) :
  x ∈ γ[knownbits] kb2 -> y ∈ γ[knownbits] kb1 ->
  (x + y) ∈ γ[knownbits] kb0 ->
  bw_edge (bw_transitions_of kb2 kb1 kb0) j
    ((carry_seq x y).[j]) ((carry_seq x y).[InBits.succ j]).
Proof.
  move=> /kb_gammaE Hx /kb_gammaE Hy /kb_gammaE Hr.
  apply/bw_edgeP. exists x.[j], y.[j].
  split; [exact: Hx|split; [exact: Hy|split]].
  - have := Hr j. by rewrite testbit_add_xor_carry.
  - by rewrite testbit_carry_seq_succ.
Qed.

(** * Paths

    Represent a path by an integer whose bit [j] is the carry into position
    [j]. This representation ensures that the carries are eventually
    constant, as they must be for integer operands. *)

Definition is_path_below (t : bw_transitions) (c : Z) (i : InBits.t) : Prop :=
  c.[InBits.zero] = false /\
  forall j, InBits.lt j i -> bw_edge t j c.[j] c.[InBits.succ j].

Definition is_path_above (t : bw_transitions) (c : Z) (i : InBits.t) : Prop :=
  forall j, InBits.le i j -> bw_edge t j c.[j] c.[InBits.succ j].

Definition is_path (t : bw_transitions) (c : Z) : Prop :=
  c.[InBits.zero] = false /\
  forall j, bw_edge t j c.[j] c.[InBits.succ j].

Lemma solution_path (kb2 kb1 kb0 : must0_must1) (x y : Z) :
  x ∈ γ[knownbits] kb2 -> y ∈ γ[knownbits] kb1 ->
  (x + y) ∈ γ[knownbits] kb0 ->
  is_path (bw_transitions_of kb2 kb1 kb0) (carry_seq x y).
Proof.
  move=> Hx Hy Hr. split; first exact: testbit_carry_seq_0.
  move=> j. exact: solution_edges.
Qed.

(** Given [xb] and the two carries, test a candidate right operand bit [yb].
    The operand and sum bits must satisfy their masks, and the computed
    carry-out must agree with the path. [kb_choice] uses this boolean test
    when choosing operand bits. *)
Definition bw_step_okb (m0p m1p m0r m1r cin cout xb yb : bool) : bool :=
  qv_gammab (qv_of_bits m0p m1p) yb &&
  qv_gammab (qv_of_bits m0r m1r) (xorb (xorb xb yb) cin) &&
  Bool.eqb (add_bit xb yb cin) cout.

(** Use [kb_choice] to construct [x] and then [y] for the given carry path.
    At position [i0] the caller specifies both operand bits. A mask with
    only bit [i0] set lets the choice predicate recognize that position. *)
Lemma path_solution_pinned (kb2 kb1 kb0 : must0_must1) (c : Z)
    (i0 : InBits.t) (xb0 yb0 : bool) :
  is_path (bw_transitions_of kb2 kb1 kb0) c ->
  xb0 ∈ γ[qv] (kb_testbit kb2 i0) ->
  yb0 ∈ γ[qv] (kb_testbit kb1 i0) ->
  xorb (xorb xb0 yb0) c.[i0] ∈ γ[qv] (kb_testbit kb0 i0) ->
  add_bit xb0 yb0 c.[i0] = c.[InBits.succ i0] ->
  exists x y,
    x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
    (x + y) ∈ γ[knownbits] kb0 /\ carry_seq x y = c /\
    x.[i0] = xb0 /\ y.[i0] = yb0.
Proof.
  move=> [Hc0 Hedge] HX0 HY0 HR0 HD0.
  pose hot := setbit_to 0 i0 true.
  have hotI : hot.[i0] = true by rewrite /hot testbit_over_setbit_same.
  have hotO : forall i : InBits.t, i <> i0 -> hot.[i] = false.
  { move=> i Hne.
    rewrite /hot (testbit_over_setbit_different _ _ _ _ (not_eq_sym Hne)).
    exact: testbit_0. }
  clearbody hot.
  pose ms1 := cons c (cons (c / 2) (cons kb1.(must0) (cons kb1.(must1)
                (cons kb0.(must0) (cons kb0.(must1) (cons hot nil)))))).
  pose p1 := fun (l : list bool) (xb : bool) =>
    (bw_step_okb (List.nth 2 l false) (List.nth 3 l false)
                 (List.nth 4 l false) (List.nth 5 l false)
                 (List.nth 0 l false) (List.nth 1 l false) xb false
     || bw_step_okb (List.nth 2 l false) (List.nth 3 l false)
                    (List.nth 4 l false) (List.nth 5 l false)
                    (List.nth 0 l false) (List.nth 1 l false) xb true)
    && (List.nth 6 l false ==> Bool.eqb xb xb0).
  have Hch1 : forall i, exists b, b ∈ γ[qv] (kb_testbit kb2 i) /\
                                  p1 (List.map (fun m => m.[i]) ms1) b.
  { move=> i. case: (InBits.eq_dec i i0) => [-> | Hne].
    - exists xb0. split => //. rewrite /p1 /= hotI /=.
      have OK : bw_step_okb kb1.(must0).[i0] kb1.(must1).[i0]
                  kb0.(must0).[i0] kb0.(must1).[i0] c.[i0] (c / 2).[i0]
                  xb0 yb0.
      { rewrite /bw_step_okb.
        apply/andP; split; [apply/andP; split|].
        - exact/qv_gammaP.
        - exact/qv_gammaP.
        - rewrite -(testbit_succ_div2 c) HD0. exact: Bool.eqb_reflx. }
      rewrite Bool.eqb_reflx andbT.
      by case: yb0 OK {HY0 HR0 HD0} => OK; apply/orP; [right|left].
    - have /bw_edgeP[xb [yb [HX [HY [HR HD]]]]] := Hedge i.
      rewrite (testbit_succ_div2 c) in HD.
      exists xb. split=> //. rewrite /p1 /= (hotO i Hne) /= andbT.
      have OK : bw_step_okb kb1.(must0).[i] kb1.(must1).[i]
                  kb0.(must0).[i] kb0.(must1).[i] c.[i] (c / 2).[i] xb yb.
      { rewrite /bw_step_okb.
        apply/andP; split; [apply/andP; split|].
        - exact/qv_gammaP.
        - exact/qv_gammaP.
        - by rewrite HD Bool.eqb_reflx. }
      by case: yb OK {HY HR HD} => OK; apply/orP; [right|left].
  }
  have [x [Hxg Hx]] := kb_choice kb2 ms1 p1 Hch1.
  have Hxi0 : x.[i0] = xb0.
  { have := Hx i0. rewrite /p1 /= hotI /=.
    by move=> /andP[_ /Bool.eqb_prop]. }
  pose ms2 := cons c (cons (c / 2) (cons x (cons kb0.(must0)
                (cons kb0.(must1) (cons hot nil))))).
  pose p2 := fun (l : list bool) (yb : bool) =>
    (qv_gammab (qv_of_bits (List.nth 3 l false) (List.nth 4 l false))
               (xorb (xorb (List.nth 2 l false) yb) (List.nth 0 l false)) &&
     Bool.eqb (add_bit (List.nth 2 l false) yb (List.nth 0 l false))
              (List.nth 1 l false))
    && (List.nth 5 l false ==> Bool.eqb yb yb0).
  have Hch2 : forall i, exists b, b ∈ γ[qv] (kb_testbit kb1 i) /\
                                  p2 (List.map (fun m => m.[i]) ms2) b.
  { move=> i. case: (InBits.eq_dec i i0) => [-> | Hne].
    - exists yb0. split => //. rewrite /p2 /= hotI Hxi0 /=.
      rewrite Bool.eqb_reflx andbT.
      apply/andP; split; first exact/qv_gammaP.
      rewrite -(testbit_succ_div2 c) HD0. exact: Bool.eqb_reflx.
    - have := Hx i. rewrite /p1 /= (hotO i Hne) /= andbT.
      case/orP => /andP[/andP[HY HR] HD].
      + exists false. split; first exact/qv_gammaP.
        rewrite /p2 /= andbT. by rewrite HR HD.
      + exists true. split; first exact/qv_gammaP.
        rewrite /p2 /= andbT. by rewrite HR HD.
  }
  have [y [Hyg Hy]] := kb_choice kb1 ms2 p2 Hch2.
  have Hyi0 : y.[i0] = yb0.
  { have := Hy i0. rewrite /p2 /= hotI /=.
    by move=> /andP[_ /Bool.eqb_prop]. }
  have Hcs : carry_seq x y = c.
  { apply: Z_testbit_ext. elim/InBits.ind => [|i IH].
    - by rewrite testbit_carry_seq_0 Hc0.
    - rewrite testbit_carry_seq_succ IH (testbit_succ_div2 c).
      have := Hy i. rewrite /p2 /= => /andP[/andP[_ /Bool.eqb_prop H] _].
      by rewrite -H.
  }
  have Hrg : (x + y) ∈ γ[knownbits] kb0.
  { apply/kb_gammaE => i. rewrite testbit_add_xor_carry Hcs.
    have := Hy i. rewrite /p2 /= => /andP[/andP[HR _] _]. exact/qv_gammaP.
  }
  by exists x, y.
Qed.

(** For an unrestricted solution, choose any operand bits witnessing the
    path's transition at position zero. *)
Lemma path_solution (kb2 kb1 kb0 : must0_must1) (c : Z) :
  is_path (bw_transitions_of kb2 kb1 kb0) c ->
  exists x y,
    x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
    (x + y) ∈ γ[knownbits] kb0 /\ carry_seq x y = c.
Proof.
  move=> Hp.
  have /bw_edgeP[xb [yb [HX [HY [HR HD]]]]] := proj2 Hp InBits.zero.
  have [x [y [Hx [Hy [Hr [Hc _]]]]]] :=
    path_solution_pinned kb2 kb1 kb0 c InBits.zero xb yb Hp HX HY HR HD.
  by exists x, y.
Qed.

(** * One-bit carry updates

    The following boolean formulas describe one position of the transition
    and reachability masks. For example, [x0] means that the left operand
    permits 0, and [x1] means that it permits 1. The hypotheses [x0 || x1]
    and their counterparts for the other masks express non-bottomness.
    Enumerating these booleans proves the bounds on the next carry. Section
    [ReachChains] relates the formulas to the integer operations. *)

Definition core_t00 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  (r0 && (x0 && y0)) || (r1 && ((x0 && y1) || (x1 && y0))).
Definition core_t01 (x0 x1 y0 y1 r0 r1 : bool) : bool := r0 && (x1 && y1).
Definition core_t10 (x0 x1 y0 y1 r0 r1 : bool) : bool := r1 && (x0 && y0).
Definition core_t11 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  (r1 && (x1 && y1)) || (r0 && ((x0 && y1) || (x1 && y0))).

Definition core_empty0 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  ~~ (core_t00 x0 x1 y0 y1 r0 r1 || core_t01 x0 x1 y0 y1 r0 r1).
Definition core_empty1 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  ~~ (core_t10 x0 x1 y0 y1 r0 r1 || core_t11 x0 x1 y0 y1 r0 r1).

Definition core_g0 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  (core_empty0 x0 x1 y0 y1 r0 r1 && ~~ core_t10 x0 x1 y0 y1 r0 r1)
  || (~~ core_empty0 x0 x1 y0 y1 r0 r1 && ~~ core_t00 x0 x1 y0 y1 r0 r1).
Definition core_g1 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  (core_empty1 x0 x1 y0 y1 r0 r1 && ~~ core_t00 x0 x1 y0 y1 r0 r1)
  || (~~ core_empty1 x0 x1 y0 y1 r0 r1 && ~~ core_t10 x0 x1 y0 y1 r0 r1).
Definition core_h0 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  (core_empty0 x0 x1 y0 y1 r0 r1 && core_t11 x0 x1 y0 y1 r0 r1)
  || (~~ core_empty0 x0 x1 y0 y1 r0 r1 && core_t01 x0 x1 y0 y1 r0 r1).
Definition core_h1 (x0 x1 y0 y1 r0 r1 : bool) : bool :=
  (core_empty1 x0 x1 y0 y1 r0 r1 && core_t01 x0 x1 y0 y1 r0 r1)
  || (~~ core_empty1 x0 x1 y0 y1 r0 r1 && core_t11 x0 x1 y0 y1 r0 r1).

Definition core_viol (x0 x1 y0 y1 r0 r1 lob hib : bool) : bool :=
  (lob && core_empty1 x0 x1 y0 y1 r0 r1)
  || (~~ hib && core_empty0 x0 x1 y0 y1 r0 r1).

Definition core_edge (x0 x1 y0 y1 r0 r1 cb db : bool) : bool :=
  if cb then (if db then core_t11 x0 x1 y0 y1 r0 r1
              else core_t10 x0 x1 y0 y1 r0 r1)
  else (if db then core_t01 x0 x1 y0 y1 r0 r1
        else core_t00 x0 x1 y0 y1 r0 r1).

(** A nonempty carry interval remains nonempty after a step without a
    violation. *)
Lemma bw_step_nonempty_core (x0 x1 y0 y1 r0 r1 lob hib : bool) :
  (x0 || x1) ==> (y0 || y1) ==> (r0 || r1) ==>
  ~~ core_viol x0 x1 y0 y1 r0 r1 lob hib ==>
  (lob ==> hib) ==>
  (add_bit (core_g1 x0 x1 y0 y1 r0 r1) (core_g0 x0 x1 y0 y1 r0 r1) lob ==>
   add_bit (core_h1 x0 x1 y0 y1 r0 r1) (core_h0 x0 x1 y0 y1 r0 r1) hib).
Proof.
  by case: x0; case: x1; case: y0; case: y1; case: r0; case: r1;
     case: lob; case: hib.
Qed.

(** Every allowed transition from the current interval ends in the next
    interval. *)
Lemma bw_step_sound_core (x0 x1 y0 y1 r0 r1 lob hib cb db : bool) :
  (x0 || x1) ==> (y0 || y1) ==> (r0 || r1) ==>
  ~~ core_viol x0 x1 y0 y1 r0 r1 lob hib ==>
  (lob ==> hib) ==> core_edge x0 x1 y0 y1 r0 r1 cb db ==>
  (lob ==> cb) ==> (cb ==> hib) ==>
  (add_bit (core_g1 x0 x1 y0 y1 r0 r1) (core_g0 x0 x1 y0 y1 r0 r1) lob ==> db)
  && (db ==> add_bit (core_h1 x0 x1 y0 y1 r0 r1) (core_h0 x0 x1 y0 y1 r0 r1) hib).
Proof.
  by case: x0; case: x1; case: y0; case: y1; case: r0; case: r1;
     case: lob; case: hib; case: cb; case: db.
Qed.

(** Each carry in the next interval has a predecessor in the current
    interval. *)
Lemma bw_step_realize_core (x0 x1 y0 y1 r0 r1 lob hib db : bool) :
  (x0 || x1) ==> (y0 || y1) ==> (r0 || r1) ==>
  ~~ core_viol x0 x1 y0 y1 r0 r1 lob hib ==>
  (lob ==> hib) ==>
  (add_bit (core_g1 x0 x1 y0 y1 r0 r1) (core_g0 x0 x1 y0 y1 r0 r1) lob ==> db) ==>
  (db ==> add_bit (core_h1 x0 x1 y0 y1 r0 r1) (core_h0 x0 x1 y0 y1 r0 r1) hib) ==>
  ((~~ lob && core_edge x0 x1 y0 y1 r0 r1 false db)
   || (hib && core_edge x0 x1 y0 y1 r0 r1 true db)).
Proof.
  by case: x0; case: x1; case: y0; case: y1; case: r0; case: r1;
     case: lob; case: hib; case: db.
Qed.

(** An allowed transition from a reachable carry rules out a violation at
    this position. *)
Lemma bw_step_noviol_core (x0 x1 y0 y1 r0 r1 lob hib cb db : bool) :
  (x0 || x1) ==> (y0 || y1) ==> (r0 || r1) ==>
  (lob ==> hib) ==> core_edge x0 x1 y0 y1 r0 r1 cb db ==>
  (lob ==> cb) ==> (cb ==> hib) ==>
  ~~ core_viol x0 x1 y0 y1 r0 r1 lob hib.
Proof.
  by case: x0; case: x1; case: y0; case: y1; case: r0; case: r1;
     case: lob; case: hib; case: cb; case: db.
Qed.

(** The masks cannot force both carries to switch while forbidding both
    self-loops. This rules out a constant tail in which every step would
    have to alternate the carry. *)
Lemma core_noswap (x0 x1 y0 y1 r0 r1 : bool) :
  (x0 || x1) ==> (y0 || y1) ==> (r0 || r1) ==>
  ~~ (core_t01 x0 x1 y0 y1 r0 r1 && core_t10 x0 x1 y0 y1 r0 r1
      && ~~ core_t00 x0 x1 y0 y1 r0 r1 && ~~ core_t11 x0 x1 y0 y1 r0 r1).
Proof. by case: x0; case: x1; case: y0; case: y1; case: r0; case: r1. Qed.

(** * Correctness of the forward carry bounds

    When [bw_viol t = 0], [bw_reach_sound] puts every reachable carry
    between [bw_lo] and [bw_hi]. Conversely, [bw_reach_realize] constructs a
    path prefix for every carry between the bounds. [bw_viol_unsat] shows
    that a violation rules out a full path. *)

(** Convert the two masks of possible bit values to a quadrivalent at
    position [i]. *)
Lemma kb_testbit_can (m0 m1 : Z) (i : InBits.t) :
  kb_testbit {| must0 := m0; must1 := Z.lnot m1 |} i
  = to_quadrivalent m0.[i] m1.[i].
Proof. by rewrite /kb_testbit /qv_of_bits /= testbit_lnot negbK. Qed.

Section ReachChains.
Context (kb2 kb1 kb0 : must0_must1).
Context (Hnb2 : kb_non_bottom kb2) (Hnb1 : kb_non_bottom kb1)
        (Hnb0 : kb_non_bottom kb0).
Local Notation t := (bw_transitions_of kb2 kb1 kb0).

(** The bit values allowed by the two operand masks and the sum mask at [i]. *)
Let xa0 (i : InBits.t) : bool := ~~ kb2.(must1).[i].
Let xa1 (i : InBits.t) : bool := kb2.(must0).[i].
Let ya0 (i : InBits.t) : bool := ~~ kb1.(must1).[i].
Let ya1 (i : InBits.t) : bool := kb1.(must0).[i].
Let ra0 (i : InBits.t) : bool := ~~ kb0.(must1).[i].
Let ra1 (i : InBits.t) : bool := kb0.(must0).[i].

(** Each non-bottom mask permits at least one value at every position. *)
Let xa_nb (i : InBits.t) : xa0 i || xa1 i.
Proof.
  rewrite /xa0 /xa1. case E: (kb2.(must1).[i]) => //=.
  by rewrite (non_bottom_must1_must0 _ _ Hnb2 E).
Qed.
Let ya_nb (i : InBits.t) : ya0 i || ya1 i.
Proof.
  rewrite /ya0 /ya1. case E: (kb1.(must1).[i]) => //=.
  by rewrite (non_bottom_must1_must0 _ _ Hnb1 E).
Qed.
Let ra_nb (i : InBits.t) : ra0 i || ra1 i.
Proof.
  rewrite /ra0 /ra1. case E: (kb0.(must1).[i]) => //=.
  by rewrite (non_bottom_must1_must0 _ _ Hnb0 E).
Qed.

(** Reading a bit of each transition or bound word gives the corresponding
    boolean formula above. *)

Let t00_bit (i : InBits.t) :
  t.(t00).[i] = core_t00 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_transitions_of /core_t00 /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.
Let t01_bit (i : InBits.t) :
  t.(t01).[i] = core_t01 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_transitions_of /core_t01 /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.
Let t10_bit (i : InBits.t) :
  t.(t10).[i] = core_t10 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_transitions_of /core_t10 /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.
Let t11_bit (i : InBits.t) :
  t.(t11).[i] = core_t11 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_transitions_of /core_t11 /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.

Let empty0_bit (i : InBits.t) :
  (bw_empty0 t).[i] = core_empty0 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof. by rewrite /bw_empty0 /core_empty0 testbit_lnot testbit_lor t00_bit t01_bit. Qed.
Let empty1_bit (i : InBits.t) :
  (bw_empty1 t).[i] = core_empty1 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof. by rewrite /bw_empty1 /core_empty1 testbit_lnot testbit_lor t10_bit t11_bit. Qed.

Let g0_bit (i : InBits.t) :
  (bw_g0 t).[i] = core_g0 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_g0 /bw_empty0 /core_g0 /core_empty0 /core_t00 /core_t01 /core_t10 /core_t11
     /bw_transitions_of /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.
Let g1_bit (i : InBits.t) :
  (bw_g1 t).[i] = core_g1 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_g1 /bw_empty1 /core_g1 /core_empty1 /core_t00 /core_t01 /core_t10 /core_t11
     /bw_transitions_of /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.
Let h0_bit (i : InBits.t) :
  (bw_h0 t).[i] = core_h0 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_h0 /bw_empty0 /core_h0 /core_empty0 /core_t00 /core_t01 /core_t10 /core_t11
     /bw_transitions_of /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.
Let h1_bit (i : InBits.t) :
  (bw_h1 t).[i] = core_h1 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i).
Proof.
  by rewrite /bw_h1 /bw_empty1 /core_h1 /core_empty1 /core_t00 /core_t01 /core_t10 /core_t11
     /bw_transitions_of /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.

Let lo_bit0 : (bw_lo t).[InBits.zero] = false.
Proof. by rewrite /bw_lo carry_word_carry_seq testbit_carry_seq_0. Qed.
Let hi_bit0 : (bw_hi t).[InBits.zero] = false.
Proof. by rewrite /bw_hi carry_word_carry_seq testbit_carry_seq_0. Qed.

Let lo_bitS (i : InBits.t) :
  (bw_lo t).[InBits.succ i] =
  add_bit (core_g1 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
          (core_g0 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
          ((bw_lo t).[i]).
Proof.
  by rewrite /bw_lo carry_word_carry_seq testbit_carry_seq_succ
     g1_bit g0_bit /add_bit.
Qed.
Let hi_bitS (i : InBits.t) :
  (bw_hi t).[InBits.succ i] =
  add_bit (core_h1 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
          (core_h0 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
          ((bw_hi t).[i]).
Proof.
  by rewrite /bw_hi carry_word_carry_seq testbit_carry_seq_succ
     h1_bit h0_bit /add_bit.
Qed.

Let viol_bit (i : InBits.t) :
  (bw_viol t).[i] = core_viol (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i)
                      ((bw_lo t).[i]) ((bw_hi t).[i]).
Proof.
  by rewrite /bw_viol /bw_viol_w /bw_empty0 /bw_empty1 /core_viol /core_empty0
     /core_empty1 /core_t00 /core_t01 /core_t10 /core_t11 /bw_transitions_of /xa0 /xa1 /ya0 /ya1 /ra0 /ra1 /=
     !(testbit_lor, testbit_land, testbit_lnot).
Qed.

Let edge_bit (i : InBits.t) (cb db : bool) :
  bw_edge t i cb db =
  core_edge (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i) cb db.
Proof.
  rewrite /bw_edge /core_edge.
  by case: cb; case: db;
     [exact: t11_bit|exact: t10_bit|exact: t01_bit|exact: t00_bit].
Qed.

(** Index inequalities for restricting a path prefix. *)
Let lt_succ (j i : InBits.t) : InBits.lt j i -> InBits.lt j (InBits.succ i).
Proof. lia. Qed.
Let lt_self_succ (i : InBits.t) : InBits.lt i (InBits.succ i).
Proof. lia. Qed.

(** In the absence of violations the lower carry bound is at most the upper
    bound. *)
Lemma bw_reach_nonempty (i : InBits.t) :
  bw_viol t = 0 -> (bw_lo t).[i] -> (bw_hi t).[i].
Proof using All.
  move=> Hv. elim/InBits.ind: i => [|i IH].
  - by rewrite lo_bit0.
  - have Hvb : ~~ (bw_viol t).[i] by rewrite Hv testbit_0.
    rewrite viol_bit in Hvb.
    have IHb : (bw_lo t).[i] ==> (bw_hi t).[i] by apply/implyP.
    have := bw_step_nonempty_core (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i)
              ((bw_lo t).[i]) ((bw_hi t).[i]).
    move=> /implyP/(_ (xa_nb i)) /implyP/(_ (ya_nb i)) /implyP/(_ (ra_nb i))
           /implyP/(_ Hvb) /implyP/(_ IHb) /implyP Hstep.
    rewrite lo_bitS hi_bitS. exact: Hstep.
Qed.

Lemma bw_reach_sound (c : Z) (i : InBits.t) :
  bw_viol t = 0 ->
  is_path_below t c i ->
  ((bw_lo t).[i] -> c.[i]) /\ (c.[i] -> (bw_hi t).[i]).
Proof using All.
  move=> Hv [Hc0 Hedges].
  elim/InBits.ind: i Hedges => [|i IH] Hedges.
  - rewrite lo_bit0 hi_bit0 Hc0. by split.
  - have Hei : bw_edge t i c.[i] c.[InBits.succ i].
    { apply: Hedges. exact: lt_self_succ. }
    have [IH0 IH1] := IH (fun j Hj => Hedges j (lt_succ _ _ Hj)).
    have Hvb : ~~ (bw_viol t).[i] by rewrite Hv testbit_0.
    rewrite viol_bit in Hvb. rewrite edge_bit in Hei.
    have IHb0 : (bw_lo t).[i] ==> c.[i] by apply/implyP.
    have IHb1 : c.[i] ==> (bw_hi t).[i] by apply/implyP.
    have Hne : (bw_lo t).[i] ==> (bw_hi t).[i].
    { apply/implyP => H. exact: bw_reach_nonempty Hv H. }
    have := bw_step_sound_core (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i)
              ((bw_lo t).[i]) ((bw_hi t).[i]) (c.[i]) (c.[InBits.succ i]).
    move=> /implyP/(_ (xa_nb i)) /implyP/(_ (ya_nb i)) /implyP/(_ (ra_nb i))
           /implyP/(_ Hvb) /implyP/(_ Hne) /implyP/(_ Hei)
           /implyP/(_ IHb0) /implyP/(_ IHb1) /andP[S0 S1].
    rewrite lo_bitS hi_bitS.
    by split; [exact: (elimT implyP S0)|exact: (elimT implyP S1)].
Qed.

(** A full path satisfies the bounds at every position. This also proves
    that every violation bit is clear along the path. *)
Lemma bw_path_bounds (c : Z) :
  c.[InBits.zero] = false ->
  (forall j, bw_edge t j c.[j] c.[InBits.succ j]) ->
  forall i, ((bw_lo t).[i] -> c.[i]) /\ (c.[i] -> (bw_hi t).[i]).
Proof using All.
  move=> Hc0 Hedges. elim/InBits.ind => [|i [IH0 IH1]].
  - rewrite lo_bit0 hi_bit0 Hc0. by split.
  - have Hei : bw_edge t i c.[i] c.[InBits.succ i] := Hedges i.
    rewrite edge_bit in Hei.
    have IHb0 : (bw_lo t).[i] ==> c.[i] by apply/implyP.
    have IHb1 : c.[i] ==> (bw_hi t).[i] by apply/implyP.
    have Hne : (bw_lo t).[i] ==> (bw_hi t).[i].
    { apply/implyP => H. exact: (elimT implyP IHb1 (elimT implyP IHb0 H)). }
    have Hvb := bw_step_noviol_core (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i)
              ((bw_lo t).[i]) ((bw_hi t).[i]) (c.[i]) (c.[InBits.succ i]).
    move: Hvb => /implyP/(_ (xa_nb i)) /implyP/(_ (ya_nb i)) /implyP/(_ (ra_nb i))
           /implyP/(_ Hne) /implyP/(_ Hei) /implyP/(_ IHb0) /implyP/(_ IHb1) Hvb.
    have := bw_step_sound_core (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i)
              ((bw_lo t).[i]) ((bw_hi t).[i]) (c.[i]) (c.[InBits.succ i]).
    move=> /implyP/(_ (xa_nb i)) /implyP/(_ (ya_nb i)) /implyP/(_ (ra_nb i))
           /implyP/(_ Hvb) /implyP/(_ Hne) /implyP/(_ Hei)
           /implyP/(_ IHb0) /implyP/(_ IHb1) /andP[S0 S1].
    rewrite lo_bitS hi_bitS.
    by split; [exact: (elimT implyP S0)|exact: (elimT implyP S1)].
Qed.

(** Extend the prefix by setting its next carry to the given carry-out. *)
Let extend_path (c : Z) (i : InBits.t) (cb cv : bool) :
  is_path_below t c i -> c.[i] = cb -> bw_edge t i cb cv ->
  exists c', is_path_below t c' (InBits.succ i) /\ c'.[InBits.succ i] = cv.
Proof.
  move=> [Hc0 Hedges] Hci He.
  have Hnz : InBits.succ i <> InBits.zero by lia.
  have Hni : InBits.succ i <> i by lia.
  exists (setbit_to c (InBits.succ i) cv).
  split; last by rewrite testbit_over_setbit_same.
  split.
  - by rewrite (testbit_over_setbit_different _ _ _ _ Hnz).
  - move=> j Hj.
    have [HN|HN] : InBits.lt j i \/ j = i by lia.
    + have Hn1 : InBits.succ i <> j by lia.
      have Hn2 : InBits.succ i <> InBits.succ j by lia.
      rewrite (testbit_over_setbit_different _ _ _ _ Hn1)
              (testbit_over_setbit_different _ _ _ _ Hn2).
      exact: Hedges.
    + subst j.
      rewrite (testbit_over_setbit_different _ _ _ _ Hni)
              testbit_over_setbit_same Hci.
      exact: He.
Qed.

Lemma bw_reach_realize (i : InBits.t) (cv : bool) :
  bw_viol t = 0 ->
  ((bw_lo t).[i] -> cv) -> (cv -> (bw_hi t).[i]) ->
  exists c, is_path_below t c i /\ c.[i] = cv.
Proof using All.
  move=> Hv. elim/InBits.ind: i cv => [|i IH] cv HL HH.
  - have Hcv : cv = false.
    { case: cv HH {HL} => // /(_ isT). by rewrite hi_bit0. }
    exists 0. rewrite Hcv testbit_0. split => //. split; first exact: testbit_0.
    move=> j Hj. lia.
  - have Hvb : ~~ (bw_viol t).[i] by rewrite Hv testbit_0.
    rewrite viol_bit in Hvb.
    have Hne : (bw_lo t).[i] ==> (bw_hi t).[i].
    { apply/implyP => H. exact: bw_reach_nonempty Hv H. }
    rewrite lo_bitS in HL. rewrite hi_bitS in HH.
    have HLb : add_bit (core_g1 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
                 (core_g0 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
                 ((bw_lo t).[i]) ==> cv
      by apply/implyP.
    have HHb : cv ==> add_bit (core_h1 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
                        (core_h0 (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i))
                        ((bw_hi t).[i])
      by apply/implyP.
    have := bw_step_realize_core (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i)
              ((bw_lo t).[i]) ((bw_hi t).[i]) cv.
    move=> /implyP/(_ (xa_nb i)) /implyP/(_ (ya_nb i)) /implyP/(_ (ra_nb i))
           /implyP/(_ Hvb) /implyP/(_ Hne) /implyP/(_ HLb) /implyP/(_ HHb).
    case/orP=> /andP[Hb He].
    + have [c [Hpath Hci]] : exists c, is_path_below t c i /\ c.[i] = false.
      { apply: IH; last by [].
        move=> HL0. by rewrite HL0 in Hb. }
      apply: extend_path Hpath Hci _. by rewrite edge_bit.
    + have [c [Hpath Hci]] : exists c, is_path_below t c i /\ c.[i] = true.
      { apply: IH; first by [].
        move=> _. exact: Hb. }
      apply: extend_path Hpath Hci _. by rewrite edge_bit.
Qed.

Lemma bw_viol_unsat (c : Z) :
  (forall j, bw_edge t j c.[j] c.[InBits.succ j]) -> c.[InBits.zero] = false ->
  bw_viol t = 0.
Proof using All.
  move=> Hedges Hc0.
  apply: Z_testbit_ext => i. rewrite testbit_0.
  have [B0 B1] := bw_path_bounds c Hc0 Hedges i.
  have Hei := Hedges i. rewrite edge_bit in Hei.
  have IHb0 : (bw_lo t).[i] ==> c.[i] by apply/implyP.
  have IHb1 : c.[i] ==> (bw_hi t).[i] by apply/implyP.
  have Hne : (bw_lo t).[i] ==> (bw_hi t).[i].
  { apply/implyP => H. exact: (elimT implyP IHb1 (elimT implyP IHb0 H)). }
  have := bw_step_noviol_core (xa0 i) (xa1 i) (ya0 i) (ya1 i) (ra0 i) (ra1 i)
            ((bw_lo t).[i]) ((bw_hi t).[i]) (c.[i]) (c.[InBits.succ i]).
  move=> /implyP/(_ (xa_nb i)) /implyP/(_ (ya_nb i)) /implyP/(_ (ra_nb i))
         /implyP/(_ Hne) /implyP/(_ Hei) /implyP/(_ IHb0) /implyP/(_ IHb1) Hvb.
  rewrite viol_bit. exact: (negbTE Hvb).
Qed.

(** * Correctness of the downward scan

    [CR cv p] means that a path starting with carry [cv] at position [p] can
    continue through all higher bits. [CR_step] characterizes this property
    in terms of the next transition. [CR_tail] gives its value above the
    bound where the masks are constant. The scan starts with these tail
    values and stores the answer for [i + 1] in bit [i] of [nc0] and [nc1]. *)

Let CR (cv : bool) (p : InBits.t) : Prop :=
  exists c, is_path_above t c p /\ c.[p] = cv.

Let CR_step (p : InBits.t) (cv : bool) :
  CR cv p <-> exists dv, bw_edge t p cv dv /\ CR dv (InBits.succ p).
Proof.
  split.
  - move=> [c [Hp Hc]]. exists (c.[InBits.succ p]). split.
    + rewrite -Hc. apply: Hp. lia.
    + exists c. split=> //. move=> j Hj. apply: Hp. lia.
  - move=> [dv [He [c [Hp Hc]]]].
    exists (setbit_to c p cv).
    split; last by rewrite testbit_over_setbit_same.
    move=> j Hj.
    have Hn1 : p <> InBits.succ j by lia.
    rewrite (testbit_over_setbit_different _ _ _ _ Hn1).
    have [HN|HN] : p = j \/ InBits.lt p j by lia.
    + subst j. rewrite testbit_over_setbit_same Hc. exact: He.
    + have Hn2 : p <> j by lia.
      rewrite (testbit_over_setbit_different _ _ _ _ Hn2).
      apply: Hp. lia.
Qed.

(** Boolean comparisons used in the scan proof. *)
Let lebT (a b : InBits.t) : InBits.le a b -> InBits.leb a b = true.
Proof. move=> H. exact/InBits.leP. Qed.
Let lebF (a b : InBits.t) : InBits.lt b a -> InBits.leb a b = false.
Proof. move=> H. by case: (InBits.leP a b) => // ?; lia. Qed.

(** Bits set by the initial carry masks. *)
Let shift_m1_bit (k j : InBits.t) :
  (ZInBits.shiftl (-1) k).[j] = InBits.leb k j.
Proof.
  rewrite ZInBits.shiftlE ZInBits.testbitE Z.shiftl_spec;
    first exact: InBits.to_Z_nonneg.
  case: (InBits.leP k j) => H.
  - apply: Z.bits_m1. lia.
  - apply: Z.testbit_neg_r. lia.
Qed.

(** From [bw_bound t] onwards, each transition bit equals the sign bit of
    its word. *)
Let tbit_tail (j : InBits.t) :
  InBits.le (bw_bound t) j ->
  [/\ t.(t00).[j] = (t.(t00) <? 0), t.(t01).[j] = (t.(t01) <? 0),
      t.(t10).[j] = (t.(t10) <? 0) & t.(t11).[j] = (t.(t11) <? 0)].
Proof.
  move=> Hj.
  split; apply: mask_start_bits; move: Hj; rewrite /bw_bound; lia.
Qed.

Let edge_tail (j : InBits.t) (cb db : bool) :
  InBits.le (bw_bound t) j ->
  bw_edge t j cb db
  = (if cb then (if db then t.(t11) <? 0 else t.(t10) <? 0)
     else (if db then t.(t01) <? 0 else t.(t00) <? 0)).
Proof.
  move=> Hj. case: (tbit_tail j Hj) => H00 H01 H10 H11.
  rewrite /bw_edge. by case: cb; case: db; rewrite ?H00 ?H01 ?H10 ?H11.
Qed.

(** The transition relation in the constant tail also satisfies
    [core_noswap]. *)
Let tail_noswap :
  ~~ ((t.(t01) <? 0) && (t.(t10) <? 0)
      && ~~ (t.(t00) <? 0) && ~~ (t.(t11) <? 0)).
Proof.
  have Hb : InBits.le (bw_bound t) (bw_bound t) by lia.
  case: (tbit_tail (bw_bound t) Hb) => H00 H01 H10 H11.
  rewrite -H00 -H01 -H10 -H11 t00_bit t01_bit t10_bit t11_bit.
  have := core_noswap (xa0 (bw_bound t)) (xa1 (bw_bound t)) (ya0 (bw_bound t))
            (ya1 (bw_bound t)) (ra0 (bw_bound t)) (ra1 (bw_bound t)).
  by move=> /implyP/(_ (xa_nb _)) /implyP/(_ (ya_nb _)) /implyP/(_ (ra_nb _)).
Qed.

Let CR_tail (p : InBits.t) (cv : bool) :
  InBits.le (bw_bound t) p ->
  (CR cv p <-> (if cv then bw_ct1 t else bw_ct0 t)).
Proof.
  move=> Hp.
  have Hle : forall j, InBits.le p j -> InBits.le (bw_bound t) j.
  { move=> j. lia. }
  have Hb1 : InBits.le (bw_bound t) (InBits.succ p) by lia.
  split.
  - move=> [c [Hpath Hc]].
    have He0 : bw_edge t p c.[p] c.[InBits.succ p]
      by apply: Hpath; lia.
    have He1 : bw_edge t (InBits.succ p)
                 c.[InBits.succ p] c.[InBits.succ (InBits.succ p)]
      by apply: Hpath; lia.
    rewrite (edge_tail _ _ _ Hp) Hc in He0.
    rewrite (edge_tail _ _ _ Hb1) in He1.
    case: cv Hc He0 => Hc He0 /=.
    + case D1: (c.[InBits.succ p]) He0 He1 => He0 He1;
        first by rewrite /bw_ct1 He0.
      case D2: (c.[InBits.succ (InBits.succ p)]) He1 => He1;
        last by rewrite /bw_ct1 He0 He1 /= orbT.
      rewrite /bw_ct1.
      case S11: (t.(t11) <? 0) => //=.
      case S00: (t.(t00) <? 0); first by rewrite He0.
      by move: tail_noswap; rewrite He0 He1 S00 S11.
    + case D1: (c.[InBits.succ p]) He0 He1 => He0 He1;
        last by rewrite /bw_ct0 He0.
      case D2: (c.[InBits.succ (InBits.succ p)]) He1 => He1;
        first by rewrite /bw_ct0 He0 He1 /= orbT.
      rewrite /bw_ct0.
      case S00: (t.(t00) <? 0) => //=.
      case S11: (t.(t11) <? 0); first by rewrite He0.
      by move: tail_noswap; rewrite He0 He1 S00 S11.
  - case: cv => /=.
    + rewrite /bw_ct1. case/orP.
      * (* Carry 1 stays at 1 from [p] onwards. *)
        move=> S11. exists (ZInBits.shiftl (-1) p). split.
        -- move=> j Hj. rewrite !shift_m1_bit.
          rewrite (lebT p j); first by lia.
          rewrite (lebT p (InBits.succ j)); first by lia.
          by rewrite (edge_tail _ _ _ (Hle _ Hj)).
        -- rewrite shift_m1_bit. apply: lebT. lia.
      * (* Carry 1 becomes 0 after [p]. Only bit [p] is set. *)
        move=> /andP[S10 S00]. exists (setbit_to 0 p true). split.
        -- move=> j Hj.
          have Hn1 : p <> InBits.succ j by lia.
          rewrite (testbit_over_setbit_different _ _ _ _ Hn1) testbit_0.
          have [HN|HN] : p = j \/ InBits.lt p j by lia.
          ++ subst j. rewrite testbit_over_setbit_same.
            by rewrite (edge_tail _ _ _ Hp).
          ++ have Hn2 : p <> j by lia.
            rewrite (testbit_over_setbit_different _ _ _ _ Hn2) testbit_0.
            by rewrite (edge_tail _ _ _ (Hle _ Hj)).
        -- by rewrite testbit_over_setbit_same.
    + rewrite /bw_ct0. case/orP.
      * (* Carry 0 stays at 0. Use the zero word. *)
        move=> S00. exists 0. split.
        -- move=> j Hj. rewrite !testbit_0.
          by rewrite (edge_tail _ _ _ (Hle _ Hj)).
        -- exact: testbit_0.
      * (* Carry 0 becomes 1 after [p]. Set all bits from [p + 1] upwards. *)
        move=> /andP[S01 S11]. exists (ZInBits.shiftl (-1) (InBits.succ p)).
        split.
        -- move=> j Hj. rewrite !shift_m1_bit.
          have [HN|HN] : p = j \/ InBits.lt p j by lia.
          ++ subst j.
            rewrite (lebF (InBits.succ p) p); first by lia.
            rewrite (lebT (InBits.succ p) (InBits.succ p)); first by lia.
            by rewrite (edge_tail _ _ _ Hp).
          ++ rewrite (lebT (InBits.succ p) j); first by lia.
            rewrite (lebT (InBits.succ p) (InBits.succ j)); first by lia.
            by rewrite (edge_tail _ _ _ (Hle _ Hj)).
        -- rewrite shift_m1_bit. apply: lebF. lia.
Qed.

Let tail_bit (ct : bool) (j : InBits.t) :
  (bw_tail ct (bw_bound t)).[j] = ct && InBits.leb (bw_bound t) j.
Proof.
  rewrite /bw_tail. case: ct; last by rewrite testbit_0.
  by rewrite shift_m1_bit.
Qed.

(** At position [n], the two flags describe which carries can continue from
    [n]. Accumulator bits at and above [n] already have their final values.
    Lower bits are still zero. *)
Let costate_inv (n : InBits.t) (st : Z * Z * bool * bool) : Prop :=
  let '(a0, a1, c0, c1) := st in
  [/\ (c0 <-> CR false n), (c1 <-> CR true n),
      forall j, InBits.le n j ->
        (a0.[j] <-> CR false (InBits.succ j))
        /\ (a1.[j] <-> CR true (InBits.succ j))
    & forall j, InBits.lt j n -> a0.[j] = false /\ a1.[j] = false].

Let costep_inv (n : InBits.t) (st : Z * Z * bool * bool) :
  costate_inv (InBits.succ n) st -> costate_inv n (bw_costep t n st).
Proof.
  case: st => [[[a0 a1] c0] c1] [Hc0 Hc1 Hhi Hlo].
  have Hn : InBits.lt n (InBits.succ n) by lia.
  split.
  - split.
    + move=> /orP[/andP[Ht Hc]|/andP[Ht Hc]]; apply/(CR_step n false).
      * exists false. split; [exact: Ht | exact: (proj1 Hc0 Hc)].
      * exists true. split; [exact: Ht | exact: (proj1 Hc1 Hc)].
    + move=> /(CR_step n false) [dv [He Hcr]].
      case: dv He Hcr => He Hcr; apply/orP.
      * right. apply/andP. split; [exact: He | exact: (proj2 Hc1 Hcr)].
      * left. apply/andP. split; [exact: He | exact: (proj2 Hc0 Hcr)].
  - split.
    + move=> /orP[/andP[Ht Hc]|/andP[Ht Hc]]; apply/(CR_step n true).
      * exists false. split; [exact: Ht | exact: (proj1 Hc0 Hc)].
      * exists true. split; [exact: Ht | exact: (proj1 Hc1 Hc)].
    + move=> /(CR_step n true) [dv [He Hcr]].
      case: dv He Hcr => He Hcr; apply/orP.
      * right. apply/andP. split; [exact: He | exact: (proj2 Hc1 Hcr)].
      * left. apply/andP. split; [exact: He | exact: (proj2 Hc0 Hcr)].
  - move=> j Hj.
    have [HN|HN] : n = j \/ InBits.lt n j by lia.
    + subst j.
      case: (Hlo n Hn) => Ha0 Ha1.
      split.
      * case: ifP => E0.
        -- have -> : Z.lor a0 (ZInBits.shiftl 1 n) = setbit_to a0 n true by [].
           rewrite testbit_over_setbit_same.
           split; [move=> _; exact: (proj1 Hc0 E0) | by []].
        -- rewrite Ha0. split; first by [].
           move=> HCR. by move: (proj2 Hc0 HCR); rewrite E0.
      * case: ifP => E1.
        -- have -> : Z.lor a1 (ZInBits.shiftl 1 n) = setbit_to a1 n true by [].
           rewrite testbit_over_setbit_same.
           split; [move=> _; exact: (proj1 Hc1 E1) | by []].
        -- rewrite Ha1. split; first by [].
           move=> HCR. by move: (proj2 Hc1 HCR); rewrite E1.
    + have Hne : n <> j by lia.
      have Hj' : InBits.le (InBits.succ n) j by lia.
      have Ea0 : (if c0 then Z.lor a0 (ZInBits.shiftl 1 n) else a0).[j] = a0.[j].
      { case: ifP => // _.
        have -> : Z.lor a0 (ZInBits.shiftl 1 n) = setbit_to a0 n true by [].
        exact: (testbit_over_setbit_different _ _ _ _ Hne). }
      have Ea1 : (if c1 then Z.lor a1 (ZInBits.shiftl 1 n) else a1).[j] = a1.[j].
      { case: ifP => // _.
        have -> : Z.lor a1 (ZInBits.shiftl 1 n) = setbit_to a1 n true by [].
        exact: (testbit_over_setbit_different _ _ _ _ Hne). }
      rewrite Ea0 Ea1. exact: (Hhi j Hj').
  - move=> j Hj.
    have Hj' : InBits.lt j (InBits.succ n) by lia.
    have Hne : n <> j by lia.
    case: (Hlo j Hj') => Ha0 Ha1.
    split.
    + case: ifP => // _.
      have -> : Z.lor a0 (ZInBits.shiftl 1 n) = setbit_to a0 n true by [].
      by rewrite (testbit_over_setbit_different _ _ _ _ Hne).
    + case: ifP => // _.
      have -> : Z.lor a1 (ZInBits.shiftl 1 n) = setbit_to a1 n true by [].
      by rewrite (testbit_over_setbit_different _ _ _ _ Hne).
Qed.

Let coreach_loop (n : InBits.t) (st : Z * Z * bool * bool) :
  costate_inv n st ->
  let '(a0, a1, _, _) := InBits.for_down n (bw_costep t) st in
  forall j, (a0.[j] <-> CR false (InBits.succ j))
            /\ (a1.[j] <-> CR true (InBits.succ j)).
Proof.
  elim/InBits.ind: n st => [|n IH] st Hinv.
  - rewrite InBits.for_down_zero.
    case: st Hinv => [[[a0 a1] c0] c1] [_ _ Hhi _] j.
    apply: Hhi. lia.
  - rewrite InBits.for_down_succ. apply: IH. exact: costep_inv.
Qed.

Let coreach_init :
  costate_inv (bw_bound t)
    (bw_tail (bw_ct0 t) (bw_bound t), bw_tail (bw_ct1 t) (bw_bound t),
     bw_ct0 t, bw_ct1 t).
Proof.
  have Hb : InBits.le (bw_bound t) (bw_bound t) by lia.
  split.
  - exact: iff_sym (CR_tail (bw_bound t) false Hb).
  - exact: iff_sym (CR_tail (bw_bound t) true Hb).
  - move=> j Hj.
    have Hbj : InBits.le (bw_bound t) (InBits.succ j) by lia.
    rewrite !tail_bit.
    have -> : InBits.leb (bw_bound t) j = true by apply: lebT; lia.
    rewrite !andbT. split.
    + exact: iff_sym (CR_tail (InBits.succ j) false Hbj).
    + exact: iff_sym (CR_tail (InBits.succ j) true Hbj).
  - move=> j Hj. rewrite !tail_bit.
    have -> : InBits.leb (bw_bound t) j = false by apply: lebF; lia.
    by rewrite !andbF.
Qed.

Lemma bw_coreach_spec (i : InBits.t) (cv : bool) :
  (if cv then (bw_coreach_of t).(nc1) else (bw_coreach_of t).(nc0)).[i]
  <-> exists c, is_path_above t c (InBits.succ i) /\ c.[InBits.succ i] = cv.
Proof using All.
  have := coreach_loop (bw_bound t) _ coreach_init.
  rewrite /bw_coreach_of.
  case: (InBits.for_down (bw_bound t) (bw_costep t)
           (bw_tail (bw_ct0 t) (bw_bound t), bw_tail (bw_ct1 t) (bw_bound t),
            bw_ct0 t, bw_ct1 t)) => [[[a0 a1] c0] c1] /=.
  move=> /(_ i) [H0 H1]. by case: cv => /=.
Qed.

(** * When a transition occurs in a solution

    Fix the two operand bits and the carry-in at position [i]. They
    determine the sum bit and the carry-out. To construct a solution using
    these bits, join a reachable prefix to a suffix that accepts the
    carry-out ([stitch]). Then use [path_solution_pinned] to choose operands
    with the specified bits at [i]. *)

Let stitch (c1 c2 : Z) (i : InBits.t) (cv dv : bool) :
  is_path_below t c1 i -> c1.[i] = cv ->
  is_path_above t c2 (InBits.succ i) -> c2.[InBits.succ i] = dv ->
  bw_edge t i cv dv ->
  exists c, is_path t c /\ c.[i] = cv /\ c.[InBits.succ i] = dv.
Proof.
  move=> [Hz He1] Hv1 Hp2 Hv2 He.
  pose c := Z.lor (Z.land c1 (Z.lnot (ZInBits.shiftl (-1) (InBits.succ i))))
                  (Z.land c2 (ZInBits.shiftl (-1) (InBits.succ i))).
  have cbit : forall j, c.[j] = (if InBits.leb (InBits.succ i) j
                                 then c2.[j] else c1.[j]).
  { move=> j. rewrite /c !(testbit_lor, testbit_land, testbit_lnot)
                      shift_m1_bit.
    by case: (InBits.leb (InBits.succ i) j); case: (c1.[j]); case: (c2.[j]). }
  have LF : forall j : InBits.t, InBits.le j i ->
            InBits.leb (InBits.succ i) j = false.
  { move=> j Hj. apply: lebF. lia. }
  have LT : forall j : InBits.t, InBits.lt i j ->
            InBits.leb (InBits.succ i) j = true.
  { move=> j Hj. apply: lebT. lia. }
  exists c. split; last first.
  { split.
    - rewrite cbit LF //. lia.
    - by rewrite cbit LT //. }
  split.
  - rewrite cbit LF //. lia.
  - move=> j. rewrite !cbit.
    have [HN|[HN|HN]] : InBits.lt j i \/ j = i \/ InBits.lt i j by lia.
    + rewrite LF; first lia. rewrite LF; first lia.
      apply: He1. lia.
    + subst j.
      rewrite LF; first lia. rewrite LT; first lia.
      by rewrite Hv1 Hv2.
    + rewrite LT; first lia. rewrite LT; first lia.
      apply: Hp2. lia.
Qed.

Let gammab_bit (kb : must0_must1) (i : InBits.t) (b : bool) :
  qv_gammab (kb_testbit kb i) b
  = (if b then kb.(must0).[i] else ~~ kb.(must1).[i]).
Proof.
  rewrite /kb_testbit /qv_of_bits.
  by case: (kb.(must0).[i]); case: (kb.(must1).[i]); case: b.
Qed.

Lemma slot_bit (i : InBits.t) (cv xb yb : bool) :
  bw_viol t = 0 ->
  ((if cv then bw_hi t else Z.lnot (bw_lo t)).[i]
   && qv_gammab (kb_testbit kb2 i) xb
   && qv_gammab (kb_testbit kb1 i) yb
   && qv_gammab (kb_testbit kb0 i) (xorb (xorb xb yb) cv)
   && (if add_bit xb yb cv then (bw_coreach_of t).(nc1)
       else (bw_coreach_of t).(nc0)).[i]
   <-> exists x y,
         x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
         (x + y) ∈ γ[knownbits] kb0 /\
         x.[i] = xb /\ y.[i] = yb /\ (carry_seq x y).[i] = cv).
Proof using All.
  move=> Hv. split.
  - move=> /andP[/andP[/andP[/andP[Hin HgX] HgY] HgR] Hnc].
    have [c1 [Hp1 Hc1]] : exists c, is_path_below t c i /\ c.[i] = cv.
    { apply: bw_reach_realize => //.
      - case: cv Hin {HgX HgY HgR Hnc} => Hin; first by [].
        rewrite testbit_lnot in Hin. by move=> HL; rewrite HL in Hin.
      - case: cv Hin {HgX HgY HgR Hnc} => Hin; [by move=> _ | by []]. }
    have [c2 [Hp2 Hc2]] : exists c, is_path_above t c (InBits.succ i)
                                    /\ c.[InBits.succ i] = add_bit xb yb cv.
    { exact: (proj1 (bw_coreach_spec i (add_bit xb yb cv)) Hnc). }
    have He : bw_edge t i cv (add_bit xb yb cv).
    { apply/bw_edgeP. exists xb, yb.
      split; first exact/qv_gammaP. split; first exact/qv_gammaP.
      by split; first exact/qv_gammaP. }
    have [c [Hpath [Hci Hcsi]]] := stitch c1 c2 i cv (add_bit xb yb cv)
                                     Hp1 Hc1 Hp2 Hc2 He.
    have [x [y [Hxg [Hyg [Hrg [Hcs [Hxi Hyi]]]]]]] :
      exists x y,
        x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
        (x + y) ∈ γ[knownbits] kb0 /\ carry_seq x y = c /\
        x.[i] = xb /\ y.[i] = yb.
    { apply: (path_solution_pinned kb2 kb1 kb0 c i xb yb Hpath).
      - exact/qv_gammaP.
      - exact/qv_gammaP.
      - rewrite Hci. exact/qv_gammaP.
      - by rewrite Hci Hcsi. }
    exists x, y. do 5 (split => //). by rewrite Hcs Hci.
  - move=> [x [y [Hxg [Hyg [Hrg [Hxi [Hyi Hcv]]]]]]].
    have Hedges : forall j, bw_edge t j
        ((carry_seq x y).[j]) ((carry_seq x y).[InBits.succ j])
      by move=> j; exact: solution_edges.
    have Hc0 : (carry_seq x y).[InBits.zero] = false
      by exact: testbit_carry_seq_0.
    have [B0 B1] := bw_path_bounds (carry_seq x y) Hc0 Hedges i.
    apply/andP; split; [apply/andP; split;
      [apply/andP; split; [apply/andP; split|]|]|].
    + case: cv Hcv => Hcv.
      * apply: B1. by rewrite Hcv.
      * rewrite testbit_lnot. apply/negP => HL.
        move: (B0 HL). by rewrite Hcv.
    + have HX := proj1 (kb_gammaE kb2 x) Hxg i. rewrite Hxi in HX.
      exact/qv_gammaP.
    + have HY := proj1 (kb_gammaE kb1 y) Hyg i. rewrite Hyi in HY.
      exact/qv_gammaP.
    + have HR := proj1 (kb_gammaE kb0 (x + y)) Hrg i.
      rewrite testbit_add_xor_carry Hxi Hyi Hcv in HR.
      exact/qv_gammaP.
    + apply: (proj2 (bw_coreach_spec i (add_bit xb yb cv))).
      exists (carry_seq x y). split.
      { move=> j _. exact: Hedges. }
      by rewrite testbit_carry_seq_succ Hxi Hyi Hcv /add_bit.
Qed.

(** [slotb] tests one combination of carry-in and operand bits. For each
    fixed operand or sum bit, the corresponding output mask is the union of
    the four possible combinations. *)

Let slotb (i : InBits.t) (cv xb yb : bool) : bool :=
  (if cv then bw_hi t else Z.lnot (bw_lo t)).[i]
  && qv_gammab (kb_testbit kb2 i) xb
  && qv_gammab (kb_testbit kb1 i) yb
  && qv_gammab (kb_testbit kb0 i) (xorb (xorb xb yb) cv)
  && (if add_bit xb yb cv then (bw_coreach_of t).(nc1)
      else (bw_coreach_of t).(nc0)).[i].

(** Prove the six bit formulas by enumerating the mask and carry bits at
    [i]. *)
Local Ltac slot_cases i :=
  rewrite /addend_can0 /addend_can1 /sum_can0 /sum_can1 /slotb !gammab_bit
    !(testbit_lor, testbit_land, testbit_lnot) /=;
  by case: ((bw_hi t).[i]); case: ((bw_lo t).[i]);
     case: (kb2.(must0).[i]); case: (kb2.(must1).[i]);
     case: (kb1.(must0).[i]); case: (kb1.(must1).[i]);
     case: (kb0.(must0).[i]); case: (kb0.(must1).[i]);
     case: (((bw_coreach_of t).(nc0)).[i]); case: (((bw_coreach_of t).(nc1)).[i]).

Let canx0_bit (i : InBits.t) :
  (Z.land (Z.lnot kb2.(must1)) (addend_can0 (bw_lo t) (bw_hi t) (bw_coreach_of t) (Z.lnot kb1.(must1)) kb1.(must0) (Z.lnot kb0.(must1)) kb0.(must0))).[i]
  = slotb i false false false
    || slotb i false false true
    || slotb i true false false
    || slotb i true false true.
Proof. slot_cases i. Qed.

Let canx1_bit (i : InBits.t) :
  (Z.land kb2.(must0) (addend_can1 (bw_lo t) (bw_hi t) (bw_coreach_of t) (Z.lnot kb1.(must1)) kb1.(must0) (Z.lnot kb0.(must1)) kb0.(must0))).[i]
  = slotb i false true false
    || slotb i false true true
    || slotb i true true false
    || slotb i true true true.
Proof. slot_cases i. Qed.

Let cany0_bit (i : InBits.t) :
  (Z.land (Z.lnot kb1.(must1)) (addend_can0 (bw_lo t) (bw_hi t) (bw_coreach_of t) (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb0.(must1)) kb0.(must0))).[i]
  = slotb i false false false
    || slotb i false true false
    || slotb i true false false
    || slotb i true true false.
Proof. slot_cases i. Qed.

Let cany1_bit (i : InBits.t) :
  (Z.land kb1.(must0) (addend_can1 (bw_lo t) (bw_hi t) (bw_coreach_of t) (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb0.(must1)) kb0.(must0))).[i]
  = slotb i false false true
    || slotb i false true true
    || slotb i true false true
    || slotb i true true true.
Proof. slot_cases i. Qed.

Let canr0_bit (i : InBits.t) :
  (Z.land (Z.lnot kb0.(must1)) (sum_can0 (bw_lo t) (bw_hi t) (bw_coreach_of t) (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb1.(must1)) kb1.(must0))).[i]
  = slotb i false false false
    || slotb i false true true
    || slotb i true false true
    || slotb i true true false.
Proof. slot_cases i. Qed.

Let canr1_bit (i : InBits.t) :
  (Z.land kb0.(must0) (sum_can1 (bw_lo t) (bw_hi t) (bw_coreach_of t) (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb1.(must1)) kb1.(must0))).[i]
  = slotb i false false true
    || slotb i false true false
    || slotb i true false false
    || slotb i true true true.
Proof. slot_cases i. Qed.

(** The two directions of [slot_bit], expressed using [slotb]. *)
Let slotbP (i : InBits.t) (cv xb yb : bool) :
  bw_viol t = 0 -> slotb i cv xb yb ->
  exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
              (x + y) ∈ γ[knownbits] kb0 /\
              x.[i] = xb /\ y.[i] = yb /\ (carry_seq x y).[i] = cv.
Proof.
  move=> Hv H. rewrite /slotb in H. exact: (proj1 (slot_bit i cv xb yb Hv) H).
Qed.
Let slotbI (i : InBits.t) (cv xb yb : bool) :
  bw_viol t = 0 ->
  (exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
               (x + y) ∈ γ[knownbits] kb0 /\
               x.[i] = xb /\ y.[i] = yb /\ (carry_seq x y).[i] = cv) ->
  slotb i cv xb yb.
Proof.
  move=> Hv HE. rewrite /slotb. exact: (proj2 (slot_bit i cv xb yb Hv) HE).
Qed.

(** Each mask bit is set exactly when a solution has the specified value at
    that position. *)

Lemma canx_spec (i : InBits.t) (v : bool) :
  bw_viol t = 0 ->
  ((if v
    then Z.land kb2.(must0)
           (addend_can1 (bw_lo t) (bw_hi t) (bw_coreach_of t)
              (Z.lnot kb1.(must1)) kb1.(must0) (Z.lnot kb0.(must1)) kb0.(must0))
    else Z.land (Z.lnot kb2.(must1))
           (addend_can0 (bw_lo t) (bw_hi t) (bw_coreach_of t)
              (Z.lnot kb1.(must1)) kb1.(must0) (Z.lnot kb0.(must1)) kb0.(must0))).[i]
   <-> exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                   (x + y) ∈ γ[knownbits] kb0 /\ x.[i] = v).
Proof using All.
  move=> Hv. case: v.
  - rewrite canx1_bit. split.
    + case/orP => [/orP[/orP[H|H]|H]|H]; 
        move: (slotbP i _ _ _ Hv H)
          => [x [y [Hx [Hy [Hr [Hxi _]]]]]];
        by exists x, y.
    + move=> [x [y [Hx [Hy [Hr Hxi]]]]].
      have Hs : slotb i ((carry_seq x y).[i]) true (y.[i]).
      { apply: slotbI => //.
        exists x, y.
        split; first exact: Hx. split; first exact: Hy.
        split; first exact: Hr. split; first exact: Hxi. by split. }
      move: Hs. case: ((carry_seq x y).[i]); case: (y.[i]) => Hs;
        by rewrite Hs ?orbT ?orTb.
  - rewrite canx0_bit. split.
    + case/orP => [/orP[/orP[H|H]|H]|H]; 
        move: (slotbP i _ _ _ Hv H)
          => [x [y [Hx [Hy [Hr [Hxi _]]]]]];
        by exists x, y.
    + move=> [x [y [Hx [Hy [Hr Hxi]]]]].
      have Hs : slotb i ((carry_seq x y).[i]) false (y.[i]).
      { apply: slotbI => //.
        exists x, y.
        split; first exact: Hx. split; first exact: Hy.
        split; first exact: Hr. split; first exact: Hxi. by split. }
      move: Hs. case: ((carry_seq x y).[i]); case: (y.[i]) => Hs;
        by rewrite Hs ?orbT ?orTb.
Qed.

Lemma cany_spec (i : InBits.t) (v : bool) :
  bw_viol t = 0 ->
  ((if v
    then Z.land kb1.(must0)
           (addend_can1 (bw_lo t) (bw_hi t) (bw_coreach_of t)
              (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb0.(must1)) kb0.(must0))
    else Z.land (Z.lnot kb1.(must1))
           (addend_can0 (bw_lo t) (bw_hi t) (bw_coreach_of t)
              (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb0.(must1)) kb0.(must0))).[i]
   <-> exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                   (x + y) ∈ γ[knownbits] kb0 /\ y.[i] = v).
Proof using All.
  move=> Hv. case: v.
  - rewrite cany1_bit. split.
    + case/orP => [/orP[/orP[H|H]|H]|H]; 
        move: (slotbP i _ _ _ Hv H)
          => [x [y [Hx [Hy [Hr [_ [Hyi _]]]]]]];
        by exists x, y.
    + move=> [x [y [Hx [Hy [Hr Hyi]]]]].
      have Hs : slotb i ((carry_seq x y).[i]) (x.[i]) true.
      { apply: slotbI => //.
        exists x, y.
        split; first exact: Hx. split; first exact: Hy.
        split; first exact: Hr. split; first by [].
        by split; first exact: Hyi. }
      move: Hs. case: ((carry_seq x y).[i]); case: (x.[i]) => Hs;
        by rewrite Hs ?orbT ?orTb.
  - rewrite cany0_bit. split.
    + case/orP => [/orP[/orP[H|H]|H]|H]; 
        move: (slotbP i _ _ _ Hv H)
          => [x [y [Hx [Hy [Hr [_ [Hyi _]]]]]]];
        by exists x, y.
    + move=> [x [y [Hx [Hy [Hr Hyi]]]]].
      have Hs : slotb i ((carry_seq x y).[i]) (x.[i]) false.
      { apply: slotbI => //.
        exists x, y.
        split; first exact: Hx. split; first exact: Hy.
        split; first exact: Hr. split; first by [].
        by split; first exact: Hyi. }
      move: Hs. case: ((carry_seq x y).[i]); case: (x.[i]) => Hs;
        by rewrite Hs ?orbT ?orTb.
Qed.

Lemma canr_spec (i : InBits.t) (v : bool) :
  bw_viol t = 0 ->
  ((if v
    then Z.land kb0.(must0)
           (sum_can1 (bw_lo t) (bw_hi t) (bw_coreach_of t)
              (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb1.(must1)) kb1.(must0))
    else Z.land (Z.lnot kb0.(must1))
           (sum_can0 (bw_lo t) (bw_hi t) (bw_coreach_of t)
              (Z.lnot kb2.(must1)) kb2.(must0) (Z.lnot kb1.(must1)) kb1.(must0))).[i]
   <-> exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                   (x + y) ∈ γ[knownbits] kb0 /\ (x + y).[i] = v).
Proof using All.
  move=> Hv. case: v.
  - rewrite canr1_bit. split.
    + case/orP => [/orP[/orP[H|H]|H]|H]; 
        move: (slotbP i _ _ _ Hv H)
          => [x [y [Hx [Hy [Hr [Hxi [Hyi Hcv]]]]]]];
        exists x, y; do 3 (split => //);
        by rewrite testbit_add_xor_carry Hxi Hyi Hcv.
    + move=> [x [y [Hx [Hy [Hr Hri]]]]].
      have Hs : slotb i ((carry_seq x y).[i]) (x.[i]) (y.[i]).
      { apply: slotbI => //.
        exists x, y.
        split; first exact: Hx. split; first exact: Hy.
        split; first exact: Hr. by do 2 (split; first by []). }
      rewrite testbit_add_xor_carry in Hri.
      move: Hs Hri.
      case: ((carry_seq x y).[i]); case: (x.[i]); case: (y.[i]) => Hs Hri //=;
        by rewrite Hs ?orbT ?orTb.
  - rewrite canr0_bit. split.
    + case/orP => [/orP[/orP[H|H]|H]|H]; 
        move: (slotbP i _ _ _ Hv H)
          => [x [y [Hx [Hy [Hr [Hxi [Hyi Hcv]]]]]]];
        exists x, y; do 3 (split => //);
        by rewrite testbit_add_xor_carry Hxi Hyi Hcv.
    + move=> [x [y [Hx [Hy [Hr Hri]]]]].
      have Hs : slotb i ((carry_seq x y).[i]) (x.[i]) (y.[i]).
      { apply: slotbI => //.
        exists x, y.
        split; first exact: Hx. split; first exact: Hy.
        split; first exact: Hr. by do 2 (split; first by []). }
      rewrite testbit_add_xor_carry in Hri.
      move: Hs Hri.
      case: ((carry_seq x y).[i]); case: (x.[i]); case: (y.[i]) => Hs Hri //=;
        by rewrite Hs ?orbT ?orTb.
Qed.

(** * Precision at each bit

    For each of [x], [y] and [x + y], the output mask permits exactly the
    bit values that occur in a solution. In either branch that returns
    [kb_bottom], the solution set is empty. *)
Lemma kb_backward_add3_testbit_exact (i : InBits.t) :
  let '(kbx, kby, kbr) := kb_backward_add3 kb2 kb1 kb0 in
  [/\ ExactlyRepresents (A := qv) (kb_testbit kbx i)
        {[ b | exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                           (x + y) ∈ γ[knownbits] kb0 /\ x.[i] = b ]},
      ExactlyRepresents (A := qv) (kb_testbit kby i)
        {[ b | exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                           (x + y) ∈ γ[knownbits] kb0 /\ y.[i] = b ]}
    & ExactlyRepresents (A := qv) (kb_testbit kbr i)
        {[ b | exists x y, x ∈ γ[knownbits] kb2 /\ y ∈ γ[knownbits] kb1 /\
                           (x + y) ∈ γ[knownbits] kb0 /\ (x + y).[i] = b ]} ].
Proof using All.
  have Hbot : forall S : ℘ bool, (forall b : bool, b ∈ S -> False) ->
      ExactlyRepresents (A := qv) (kb_testbit kb_bottom i) S.
  { move=> S HS.
    have -> : kb_testbit kb_bottom i = QBottom
      by rewrite /kb_testbit /kb_bottom /= testbit_0 testbit_m1.
    split.
    - by move=> b [].
    - move=> b Hb. by case: (HS b Hb). }
  rewrite /kb_backward_add3. cbv zeta.
  case: ifP => Hviol.
  - (* A carry violation rules out every solution. *)
    have Hvne : bw_viol t <> 0.
    { apply/Z.eqb_neq. exact: (negbTE Hviol). }
    have Hnosol : forall x y, x ∈ γ[knownbits] kb2 -> y ∈ γ[knownbits] kb1 ->
                  (x + y) ∈ γ[knownbits] kb0 -> False.
    { move=> x y Hx Hy Hr. apply: Hvne.
      apply: (bw_viol_unsat (carry_seq x y)).
      - move=> j. exact: solution_edges.
      - exact: testbit_carry_seq_0. }
    split; apply: Hbot => b; unfold_set => -[x [y [Hx [Hy [Hr _]]]]];
      exact: Hnosol Hx Hy Hr.
  - have Hv : bw_viol t = 0.
    { apply/Z.eqb_eq. by move: Hviol => /negbFE. }
    case: ifP => Hguard; cbv beta iota zeta.
    + (* Apply the bit-value characterization for each of the three masks. *)
      split.
      * rewrite kb_testbit_can. apply: to_quadrivalent_exact.
        -- split.
           ++ move=> Hb. apply: (proj2 (canx_spec i true Hv)). by move: Hb; unfold_set.
           ++ move=> Hb. have := proj1 (canx_spec i true Hv) Hb. by unfold_set.
        -- split.
           ++ move=> Hb. apply: (proj2 (canx_spec i false Hv)). by move: Hb; unfold_set.
           ++ move=> Hb. have := proj1 (canx_spec i false Hv) Hb. by unfold_set.
      * rewrite kb_testbit_can. apply: to_quadrivalent_exact.
        -- split.
           ++ move=> Hb. apply: (proj2 (cany_spec i true Hv)). by move: Hb; unfold_set.
           ++ move=> Hb. have := proj1 (cany_spec i true Hv) Hb. by unfold_set.
        -- split.
           ++ move=> Hb. apply: (proj2 (cany_spec i false Hv)). by move: Hb; unfold_set.
           ++ move=> Hb. have := proj1 (cany_spec i false Hv) Hb. by unfold_set.
      * rewrite kb_testbit_can. apply: to_quadrivalent_exact.
        -- split.
           ++ move=> Hb. apply: (proj2 (canr_spec i true Hv)). by move: Hb; unfold_set.
           ++ move=> Hb. have := proj1 (canr_spec i true Hv) Hb. by unfold_set.
        -- split.
           ++ move=> Hb. apply: (proj2 (canr_spec i false Hv)). by move: Hb; unfold_set.
           ++ move=> Hb. have := proj1 (canr_spec i false Hv) Hb. by unfold_set.
    + (* Some position allows neither 0 nor 1. *)
      have Hnosol : forall x y, x ∈ γ[knownbits] kb2 -> y ∈ γ[knownbits] kb1 ->
                    (x + y) ∈ γ[knownbits] kb0 -> False.
      { move=> x y Hx Hy Hr.
        case/nandP: (negbT Hguard) => [HB | /nandP[HB | HB]].
        - move: HB. rewrite /kb_non_bottomb /= => HB.
          have Hne : Z.ldiff (Z.lnot _) _ <> 0 := fun E => elimN idP HB (introT (Z.eqb_spec _ _) E).
          move: (trailing_zeros_nonzero_bit _ Hne).
          set i0 := ZInBits.trailing_zeros_nonzero _ Hne.
          rewrite testbit_ldiff testbit_lnot => /andP[H0 H1].
          case Ex: (x.[i0]).
          + have Hcan := proj2 (canx_spec i0 true Hv)
              (ex_intro _ x (ex_intro _ y (conj Hx (conj Hy (conj Hr Ex))))).
            by rewrite Hcan in H1.
          + have Hcan := proj2 (canx_spec i0 false Hv)
              (ex_intro _ x (ex_intro _ y (conj Hx (conj Hy (conj Hr Ex))))).
            by rewrite Hcan in H0.
        - move: HB. rewrite /kb_non_bottomb /= => HB.
          have Hne : Z.ldiff (Z.lnot _) _ <> 0 := fun E => elimN idP HB (introT (Z.eqb_spec _ _) E).
          move: (trailing_zeros_nonzero_bit _ Hne).
          set i0 := ZInBits.trailing_zeros_nonzero _ Hne.
          rewrite testbit_ldiff testbit_lnot => /andP[H0 H1].
          case Ey: (y.[i0]).
          + have Hcan := proj2 (cany_spec i0 true Hv)
              (ex_intro _ x (ex_intro _ y (conj Hx (conj Hy (conj Hr Ey))))).
            by rewrite Hcan in H1.
          + have Hcan := proj2 (cany_spec i0 false Hv)
              (ex_intro _ x (ex_intro _ y (conj Hx (conj Hy (conj Hr Ey))))).
            by rewrite Hcan in H0.
        - move: HB. rewrite /kb_non_bottomb /= => HB.
          have Hne : Z.ldiff (Z.lnot _) _ <> 0 := fun E => elimN idP HB (introT (Z.eqb_spec _ _) E).
          move: (trailing_zeros_nonzero_bit _ Hne).
          set i0 := ZInBits.trailing_zeros_nonzero _ Hne.
          rewrite testbit_ldiff testbit_lnot => /andP[H0 H1].
          case Er: ((x + y).[i0]).
          + have Hcan := proj2 (canr_spec i0 true Hv)
              (ex_intro _ x (ex_intro _ y (conj Hx (conj Hy (conj Hr Er))))).
            by rewrite Hcan in H1.
          + have Hcan := proj2 (canr_spec i0 false Hv)
              (ex_intro _ x (ex_intro _ y (conj Hx (conj Hy (conj Hr Er))))).
            by rewrite Hcan in H0. }
      split; apply: Hbot => b; unfold_set => -[x [y [Hx [Hy [Hr _]]]]];
        exact: Hnosol Hx Hy Hr.
Qed.

End ReachChains.

(** * Best abstractions of the three projections

    Apply [kb_is_alpha_of_perbit] to the per-bit theorem for each component.
    The solution-set equations then give the specifications for addition and
    subtraction. *)

Lemma kb_backward_add3_alpha (kb2 kb1 kb0 : must0_must1)
    (Hnb2 : kb_non_bottom kb2) (Hnb1 : kb_non_bottom kb1)
    (Hnb0 : kb_non_bottom kb0) :
  let '(kbx, kby, kbr) := kb_backward_add3 kb2 kb1 kb0 in
  [/\ IsAlpha (A := knownbits) kbx (bw_solutions kb2 kb1 kb0 (fun x _ => x)),
      IsAlpha (A := knownbits) kby (bw_solutions kb2 kb1 kb0 (fun _ y => y))
    & IsAlpha (A := knownbits) kbr (bw_solutions kb2 kb1 kb0 Z.add) ].
Proof.
  have Hper := kb_backward_add3_testbit_exact kb2 kb1 kb0 Hnb2 Hnb1 Hnb0.
  case E: (kb_backward_add3 kb2 kb1 kb0) => [[kbx kby] kbr].
  split; apply: kb_is_alpha_of_perbit => i;
    have := Hper i; rewrite E => -[Ex Ey Er].
  - exact: (exactly_represents_set_equiv _ _ _
              (bw_solutions_forward kb2 kb1 kb0 (fun x _ => x) i) Ex).
  - exact: (exactly_represents_set_equiv _ _ _
              (bw_solutions_forward kb2 kb1 kb0 (fun _ y => y) i) Ey).
  - exact: (exactly_represents_set_equiv _ _ _
              (bw_solutions_forward kb2 kb1 kb0 Z.add i) Er).
Qed.

Theorem kb_backward_add_left_best (a2 a1 a0 : nb_must0_must1) :
  BestAbstraction (A := knownbits)
    (kb_backward_add_left (`a2) (`a1) (`a0))
    (collecting_binary_backward_left Z.add
       (γ[knownbits] (`a2)) (γ[knownbits] (`a1)) (γ[knownbits] (`a0))).
Proof.
  case: a2 a1 a0 => [kb2 Hnb2] [kb1 Hnb1] [kb0 Hnb0] /=.
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_set_equiv _ (bw_solutions kb2 kb1 kb0 (fun x _ => x)));
    first by symmetry; exact: backward_add_left_solutions.
  rewrite /kb_backward_add_left.
  have := kb_backward_add3_alpha kb2 kb1 kb0 Hnb2 Hnb1 Hnb0.
  by case: (kb_backward_add3 kb2 kb1 kb0) => [[kbx kby] kbr] [HX HY HR].
Qed.

Theorem kb_backward_add_right_best (a2 a1 a0 : nb_must0_must1) :
  BestAbstraction (A := knownbits)
    (kb_backward_add_right (`a2) (`a1) (`a0))
    (collecting_binary_backward_right Z.add
       (γ[knownbits] (`a2)) (γ[knownbits] (`a1)) (γ[knownbits] (`a0))).
Proof.
  case: a2 a1 a0 => [kb2 Hnb2] [kb1 Hnb1] [kb0 Hnb0] /=.
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_set_equiv _ (bw_solutions kb2 kb1 kb0 (fun _ y => y)));
    first by symmetry; exact: backward_add_right_solutions.
  rewrite /kb_backward_add_right.
  have := kb_backward_add3_alpha kb2 kb1 kb0 Hnb2 Hnb1 Hnb0.
  by case: (kb_backward_add3 kb2 kb1 kb0) => [[kbx kby] kbr] [HX HY HR].
Qed.

(** The third component gives the best abstraction of sums satisfying the
    result mask. *)
Theorem kb_add_narrow_best (a2 a1 a0 : nb_must0_must1) :
  BestAbstraction (A := knownbits)
    (kb_add_narrow (`a2) (`a1) (`a0))
    {[ r | exists x y, x ∈ γ[knownbits] (`a2) /\ y ∈ γ[knownbits] (`a1) /\
                       r ∈ γ[knownbits] (`a0) /\ x + y = r ]}.
Proof.
  case: a2 a1 a0 => [kb2 Hnb2] [kb1 Hnb1] [kb0 Hnb0] /=.
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_set_equiv _ (bw_solutions kb2 kb1 kb0 Z.add));
    first by symmetry; exact: add_narrow_solutions.
  rewrite /kb_add_narrow.
  have := kb_backward_add3_alpha kb2 kb1 kb0 Hnb2 Hnb1 Hnb0.
  by case: (kb_backward_add3 kb2 kb1 kb0) => [[kbx kby] kbr] [HX HY HR].
Qed.

(** * Subtraction

    Rewriting [x - y = r] as [y + r = x] identifies each subtraction
    projection with one of the addition projections proved above. *)

Theorem kb_backward_sub_left_best (a2 a1 a0 : nb_must0_must1) :
  BestAbstraction (A := knownbits)
    (kb_backward_sub_left (`a2) (`a1) (`a0))
    (collecting_binary_backward_left Z.sub
       (γ[knownbits] (`a2)) (γ[knownbits] (`a1)) (γ[knownbits] (`a0))).
Proof.
  case: a2 a1 a0 => [kb2 Hnb2] [kb1 Hnb1] [kb0 Hnb0] /=.
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_set_equiv _ (bw_solutions kb1 kb0 kb2 Z.add));
    first by symmetry; exact: backward_sub_left_solutions.
  rewrite /kb_backward_sub_left.
  have := kb_backward_add3_alpha kb1 kb0 kb2 Hnb1 Hnb0 Hnb2.
  by case: (kb_backward_add3 kb1 kb0 kb2) => [[kbx kby] kbr] [HX HY HR].
Qed.

Theorem kb_backward_sub_right_best (a2 a1 a0 : nb_must0_must1) :
  BestAbstraction (A := knownbits)
    (kb_backward_sub_right (`a2) (`a1) (`a0))
    (collecting_binary_backward_right Z.sub
       (γ[knownbits] (`a2)) (γ[knownbits] (`a1)) (γ[knownbits] (`a0))).
Proof.
  case: a2 a1 a0 => [kb2 Hnb2] [kb1 Hnb1] [kb0 Hnb0] /=.
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_set_equiv _ (bw_solutions kb1 kb0 kb2 (fun x _ => x)));
    first by symmetry; exact: backward_sub_right_solutions.
  rewrite /kb_backward_sub_right.
  have := kb_backward_add3_alpha kb1 kb0 kb2 Hnb1 Hnb0 Hnb2.
  by case: (kb_backward_add3 kb1 kb0 kb2) => [[kbx kby] kbr] [HX HY HR].
Qed.

Theorem kb_sub_narrow_best (a2 a1 a0 : nb_must0_must1) :
  BestAbstraction (A := knownbits)
    (kb_sub_narrow (`a2) (`a1) (`a0))
    {[ r | exists x y, x ∈ γ[knownbits] (`a2) /\ y ∈ γ[knownbits] (`a1) /\
                       r ∈ γ[knownbits] (`a0) /\ x - y = r ]}.
Proof.
  case: a2 a1 a0 => [kb2 Hnb2] [kb1 Hnb1] [kb0 Hnb0] /=.
  apply: is_alpha_is_best_abstraction.
  apply: (is_alpha_set_equiv _ (bw_solutions kb1 kb0 kb2 (fun _ y => y)));
    first by symmetry; exact: sub_narrow_solutions.
  rewrite /kb_sub_narrow.
  have := kb_backward_add3_alpha kb1 kb0 kb2 Hnb1 Hnb0 Hnb2.
  by case: (kb_backward_add3 kb1 kb0 kb2) => [[kbx kby] kbr] [HX HY HR].
Qed.

(** * Example where subtraction followed by meet loses precision

    Suppose [x] is between 4 and 7, [y] is between 0 and 3, and [x + y = 4].
    The backward transfer gives [x = 4]. Subtracting the mask for [y] from 4
    first gives the known-bits abstraction of the values 1 through 4. All
    three low bits are unknown, so meeting this mask with the original mask
    for [x] leaves it unchanged. *)

Definition kb_1uu : must0_must1 := {| must0 := 7; must1 := 4 |}.
Definition kb_0uu : must0_must1 := {| must0 := 3; must1 := 0 |}.

Lemma kb_backward_add_left_beats_sub_meet :
  kb_backward_add_left kb_1uu kb_0uu (KnownBits.singleton 4)
    = KnownBits.singleton 4
  /\ kb_meet kb_1uu (kb_sub (KnownBits.singleton 4) kb_0uu) = kb_1uu.
Proof. by split; vm_compute. Qed.
