(* ZCongruence.v - Computational core of the congruence abstraction
   (r, m) ↦ { z | m | z - r }. This is the executable core, destined to be
   extracted 1:1 to OCaml. Its proofs are in [ZCongruenceTheory.v].

   STATUS: join, is_included, gammab, equiv. *)

From Stdlib Require Import ZArith.
Require Import Primitives base.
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

(** [is_included a b] decides [ZCongruenceTheory.order a b], i.e. γ(a) ⊆ γ(b)
    ([cong_exact_order]): (mb | ma) ∧ (mb | ra - rb). *)
Definition is_included (a b : zcongruence) : bool :=
  let (ra, ma) := `a in
  let (rb, mb) := `b in
  match Z.eq_dec mb 0 with
  | left _ => (ma =? 0) && (ra =? rb)
  | right Hmb => divisible ma mb Hmb && divisible (ra - rb) mb Hmb
  end.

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
