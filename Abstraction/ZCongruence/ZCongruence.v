(* ZCongruence.v - Computational core of the congruence abstraction
   (r, m) ↦ { z | m | z - r }. This is the executable core, destined to be
   extracted 1:1 to OCaml. Its proofs are in [ZCongruenceTheory.v].

   STATUS: join, is_included, equiv. *)

From Stdlib Require Import ZArith.
Require Import Primitives.
Open Scope Z_scope.

(** Carrier: the pair (r, m) denotes the class { z | m | z - r }. *)
Definition zcongruence := (Z * Z)%type.

(** Short name, for qualified use from other modules. *)
Definition t := zcongruence.

(** [singleton k] is the congruence class concretizing to exactly [{k}]
    (modulus 0). *)
Definition singleton (k : Z) : zcongruence := (k, 0).

(** [is_singleton c = Some r] exactly when [c] concretizes to the single
    value [r] (modulus 0) — the companion of [singleton]. *)
Definition is_singleton (c : zcongruence) : option Z :=
  let (r, m) := c in if Z.eqb m 0 then Some r else None.

(** The join of two congruence classes γ(r1,m1) and γ(r2,m2) is the
    smallest congruence class containing both: (r1, gcd(gcd(m1,m2), r1-r2)).
    The modulus is the gcd of both moduli and the difference of remainders,
    and the remainder is r1 (arbitrary choice; r2 works equally). *)
Definition cong_join (a1 a2 : zcongruence) : zcongruence :=
  let (r1, m1) := a1 in
  let (r2, m2) := a2 in
  (r1, Z.gcd (Z.gcd m1 m2) (r1 - r2)).

(** [is_included a b] decides [ZCongruenceTheory.order a b], i.e. γ(a) ⊆ γ(b)
    ([cong_exact_order]): (mb | ma) ∧ (mb | ra - rb). *)
Definition is_included (a b : zcongruence) : bool :=
  let (ra, ma) := a in
  let (rb, mb) := b in
  match Z.eq_dec mb 0 with
  | left _ => (ma =? 0) && (ra =? rb)
  | right Hmb => divisible ma mb Hmb && divisible (ra - rb) mb Hmb
  end.

(** Equivalence (mutual inclusion) *)
Definition equiv (a b : zcongruence) : bool :=
  let (r1, m1) := a in
  let (r2, m2) := b in
  match Z.eq_dec m1 0 with
  | left Hm1 => (m2 =? 0) && (r1 =? r2)
  | right Hm1 => ((m1 =? m2) || (m1 =? - m2)) && divisible (r1 - r2) m1 Hm1
  end.
