(* ZCongruence.v - Computational core of the congruence abstraction
   (r, m) ↦ { z | m | z - r }. This is the executable core, destined to be
   extracted 1:1 to OCaml. Its proofs are in [ZCongruenceTheory.v].

   STATUS: join, meet (CRT), is_included, gammab, equiv. *)

From Stdlib Require Import ZArith Lia Znumtheory.
From FastExtraction Require Import ZPrimitives.
Require Import base AbstractionCombination.
Open Scope Z_scope.

(** Carrier: the pair (r, m) denotes the class { z | m | z - r }. The modulus is
    structurally non-negative — divisibility ignores the sign, so a negative [m]
    is redundant, and the invariant is what lets the transfer functions work
    without [Z.abs]. On the contrary, normalizing r to be between 0 and m
    requires some work that does not seem to pay. *)
Definition zcongruence := { c : (Z * Z)%type | 0 <= snd c }.

(** Short name, for qualified use from other modules. *)
Definition t := zcongruence.

(** [mk_cong r m Hm] is the class of [r] modulo [m]. *)
Definition mk_cong (r m : Z) (Hm : 0 <= m) : zcongruence :=
  exist _ (r, m) Hm.

(** [singleton k] is the congruence class concretizing to exactly [{k}]
    (modulus 0). *)
Definition singleton (k : Z) : zcongruence := mk_cong k 0 (Z.le_refl 0).

(** Top: γ(0,1) = ℤ. Named so that the [0 <= 1] witness is one shared
    constant — an inline [ltac:(lia)] elaborates to a [ZTautoChecker]
    term, which is unreadable in a goal and shared by no two call sites. *)
Definition top_cong : zcongruence := mk_cong 0 1 Z.le_0_1.

(** [is_singleton c = Some r] exactly when [c] concretizes to the single
    value [r] (modulus 0) — the companion of [singleton]. *)
Definition is_singleton (c : zcongruence) : option Z :=
  let (r, m) := `c in if Z.eqb m 0 then Some r else None.

(** The join of two congruence classes γ(r1,m1) and γ(r2,m2) is the
    smallest congruence class containing both: (r1, gcd(gcd(m1,m2), r1-r2)).
    The modulus is the gcd of both moduli and the difference of remainders,
    and the remainder is r1 (arbitrary choice; r2 works equally). *)
Definition cong_join (a1 a2 : zcongruence) : zcongruence :=
  let (r1, m1) := `a1 in
  let (r2, m2) := `a2 in
  mk_cong r1 (Z.gcd (Z.gcd m1 m2) (r1 - r2)) (Z.gcd_nonneg _ _).

(** [gammab a z] decides membership in γ(a), i.e. [m | z - r]. The [m = 0]
    branch is the singleton class [{r}], where divisibility degenerates to
    equality. Named after [ZInterval.itv_gammab], whose reflection instance
    it mirrors. *)
Definition gammab (a : zcongruence) (z : Z) : bool :=
  let (r, m) := `a in
  match Z.eq_dec m 0 with
  | left _ => z =? r
  | right Hm => divisible (z - r) m Hm
  end.

(** * Meet.

    The intersection of two congruence classes is a class or empty. The
    congruence carrier has no bottom element, so the empty case is reported by
    [WithBottom.Bot] — the same wrapper [cong_div] and [cong_quot] return for
    the divisor sets they cannot abstract. *)

(** [cong_meet]'s obligations. *)
Lemma cong_gcd_non_zero (m2 m1 : Z) : m2 <> 0 -> Z.gcd m2 m1 <> 0.
Proof. intros H2 Hg. apply Z.gcd_eq_0 in Hg. destruct Hg. contradiction. Qed.

Lemma cong_cofactor_pos (m2 m1 : Z) (Hm1 : 0 <= m1) (Hz1 : m1 <> 0)
  (Hg : Z.gcd m2 m1 <> 0) : 0 < fdiv_non_zero m1 (Z.gcd m2 m1) Hg.
Proof.
  unfold fdiv_non_zero. apply Z.div_str_pos. split.
  - generalize (Z.gcd_nonneg m2 m1). lia.
  - apply Z.divide_pos_le; [lia | apply Z.gcd_divide_r].
Qed.

Lemma cong_meet_modulus_pos (m2 m1 : Z) (Hm2 : 0 <= m2) (Hz2 : m2 <> 0)
  (Hm1 : 0 <= m1) (Hz1 : m1 <> 0) (Hg : Z.gcd m2 m1 <> 0) :
  0 < m2 * fdiv_non_zero m1 (Z.gcd m2 m1) Hg.
Proof.
  apply Z.mul_pos_pos; [lia | exact (cong_cofactor_pos m2 m1 Hm1 Hz1 Hg)].
Qed.

Definition cong_meet (a2 a1 : zcongruence) : WithBottom.with_bottom zcongruence :=
  let '(exist _ (r2, m2) Hm2) := a2 in
  let '(exist _ (r1, m1) Hm1) := a1 in
  match Z.eq_dec m2 0, Z.eq_dec m1 0 with
  (* A zero modulus is a singleton, and the meet is then a membership test. *)
  | left _, left _ => if Z.eqb r2 r1 then WithBottom.NotBot a2 else WithBottom.Bot
  | left _, right Hz1 => if gammab a1 r2 then WithBottom.NotBot a2 else WithBottom.Bot
  | right Hz2, left _ => if gammab a2 r1 then WithBottom.NotBot a1 else WithBottom.Bot
  | right Hz2, right Hz1 =>
      let g := Z.gcd m2 m1 in
      let dr := r1 - r2 in
      let Hg := cong_gcd_non_zero m2 m1 Hz2 in
      (* CRT: the classes meet iff [g] divides [r1 - r2]. *)
      if divisible dr g Hg
      then
        (* [g = m1] is [m1 | m2] and [g = m2] is [m2 | m1]: one operand is
           below the other, so it already *is* the intersection. Between them
           these cover equal moduli, a meet against top and any refinement
           chain — the common cases — and testing [g] rather than a cofactor
           answers them before any division. *)
        if Z.eqb g m1 then WithBottom.NotBot a2
        else if Z.eqb g m2 then WithBottom.NotBot a1
        else
          let n := fdiv_non_zero m1 g Hg in
          let d := fdiv_non_zero dr g Hg in
          let HM := cong_meet_modulus_pos m2 m1 Hm2 Hz2 Hm1 Hz1 Hg in
          (* [m2·n] is [lcm(m2,m1)], free given [n]. [crt_solution] is
             [r2 + m2·u·d] reduced modulo it, for [u] a Bézout coefficient of
             [m2]: one extended Euclid, where a modular inverse would need a
             second. The reduction both pins the value against zarith's
             unspecified pair ([crt_solution_unique]) and leaves the residue
             in [[0, lcm)]. *)
          WithBottom.NotBot (mk_cong (crt_solution m2 m1 r2 d (m2 * n) HM) (m2 * n)
                                     (Z.lt_le_incl _ _ HM))
      else WithBottom.Bot
  end.

(** [is_included a b] decides [ZCongruenceTheory.order a b], i.e. γ(a) ⊆ γ(b)
    ([cong_exact_order]): (mb | ma) ∧ (mb | ra - rb). *)
Definition is_included (a b : zcongruence) : bool :=
  let (ra, ma) := `a in
  let (rb, mb) := `b in
  match Z.eq_dec mb 0 with
  | left _ => (ma =? 0) && (ra =? rb)
  | right Hmb => divisible ma mb Hmb && divisible (ra - rb) mb Hmb
  end.

(** Equivalence (mutual inclusion). Thanks to the requirement that moduli are
    non-negative, mutual divisibility of m1 and m2 reduce to equality (we don't
    need to consider the [m1 = -m2] case). *)
Definition equiv (a b : zcongruence) : bool :=
  let (r1, m1) := `a in
  let (r2, m2) := `b in
  match Z.eq_dec m1 0 with
  | left _ => (m2 =? 0) && (r1 =? r2)
  | right Hm1 => (m1 =? m2) && divisible (r1 - r2) m1 Hm1
  end.
