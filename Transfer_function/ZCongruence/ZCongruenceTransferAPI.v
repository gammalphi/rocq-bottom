(** * ZCongruenceTransferAPI.v - Export layer for the ZCongruence single-value
   abstraction.

   Costs are counts of _zarith operations_ — a [Z.add], a [Z.gcd] and a
   [Z.divisible] each count as one. Precision is one of _exact_ (the
   abstraction of the image, with no loss at all), α-_complete_ (the answer is
   α of the image of the concretizations, so composing transfer functions
   loses nothing), _best_ (the least congruence class containing the image),
   or best under a stated condition.

   Argument order: [op a b] = [a] <op> [b], matching the collecting semantics
   [collecting_binary_forward f (γ a) (γ b) = { f ca cb }]. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import ssreflect ssrbool.
Require Import Abstraction AbstractLattice AbstractionCombination
  ZCongruence ZCongruenceTheory Quadrivalent.
Require QuadrivalentTheory.
Require Import Transfer_function.ZCongruence.ZCongruenceOps.
(* The nb-typed comparisons need their non-bottom proofs, which come from the
   exactness results in the theory files. *)
Require Import Transfer_function.ZCongruence.LeTheory.
Require Import Transfer_function.ZCongruence.EqbTheory.

Open Scope Z_scope.

(** * Non-bottom results of the comparisons.

    Both are of the same shape: the operands concretize to non-empty sets, so
    the collecting result is a non-empty set of booleans, and an exact
    abstraction of a non-empty set is not [QBottom]. *)

Lemma cong_le_non_bottom (a b : zcongruence) : ZCongruenceOps.cong_le a b <> QBottom.
Proof.
  move: a b => [[r1 m1] Hm1] [[r2 m2] Hm2].
  move: (gamma_non_empty (mk_cong r1 m1 Hm1)) => [ca Hca].
  move: (gamma_non_empty (mk_cong r2 m2 Hm2)) => [cb Hcb].
  apply/QuadrivalentTheory.non_bottom_non_empty. exists (Z.leb ca cb).
  apply: (proj2 (cong_le_exact r1 m1 r2 m2 Hm1 Hm2)). by exists ca, cb.
Qed.

Lemma cong_eqb_non_bottom (a b : zcongruence) : ZCongruenceOps.cong_eqb a b <> QBottom.
Proof.
  move: a b => [[r1 m1] Hm1] [[r2 m2] Hm2].
  move: (gamma_non_empty (mk_cong r1 m1 Hm1)) => [ca Hca].
  move: (gamma_non_empty (mk_cong r2 m2 Hm2)) => [cb Hcb].
  apply/QuadrivalentTheory.non_bottom_non_empty. exists (Z.eqb ca cb).
  apply: (proj2 (cong_eqb_exact r1 m1 r2 m2 Hm1 Hm2)). by exists ca, cb.
Qed.

(** * Forward (abstract) transfer functions. *)

Module Forward.

  (** The class [{k}], i.e. modulus 0. O(1), exact. *)
  Definition const (k : Z) : zcongruence := ZCongruence.singleton k.

  (** O(1) — an addition and a [Z.gcd]. Exact ([cong_add_exact]) and
      α-complete ([cong_add_alpha_complete]). *)
  Definition add (a b : zcongruence) : zcongruence := ZCongruenceOps.cong_add a b.

  (** O(1), exact ([cong_opp_exact]) and α-complete
      ([cong_opp_alpha_complete]). *)
  Definition opp (a : zcongruence) : zcongruence := ZCongruenceOps.cong_opp a.

  (** O(1), exact ([cong_sub_exact]) and α-complete (unproved). *)
  Definition sub (a b : zcongruence) : zcongruence := ZCongruenceOps.cong_sub a b.

  (** O(1) — three products and three [Z.gcd]. α-complete
      ([cong_mul_alpha_complete]), hence best ([cong_mul_best]), but *not*
      exact ([cong_mul_not_gamma_exact]). *)
  Definition mul (a b : zcongruence) : zcongruence := ZCongruenceOps.cong_mul a b.

  (** [k * a]. O(1), best: [mul] is α-complete and a singleton is an exact
      abstraction. *)
  Definition times (k : Z) (a : zcongruence) : zcongruence := mul (const k) a.

  (** [Z.div], floor division. O(1) — at most one [Z.divisible] and two
      [Z.fdiv]. Best ([cong_div_best]), and exact when the divisor is a
      constant dividing the dividend's modulus, or the dividend is {0}
      ([cong_div_exact_*]).

      Partial: a divisor of exactly {0} yields [Bot]. *)
  Definition div (a b : zcongruence) : WithBottom.with_bottom zcongruence :=
    ZCongruenceOps.cong_div a b.

  (** [Z.quot], truncated toward zero (C99 division). O(1) in the constant
      cases; the remaining one (a constant dividend against a non-constant
      divisor) reduces to a gcd over two arithmetic progressions of divisors,
      which [quot_gcd_compute] answers in O(1) as well — the progressions
      contribute 0, a single quotient, or 1. Best ([cong_quot_best]).

      Partial, as [div]. *)
  Definition quot (a b : zcongruence) : WithBottom.with_bottom zcongruence :=
    ZCongruenceOps.cong_quot a b.

  (** O(1) — a [Z.gcd] and a [Z.divisible]. Exact ([cong_eqb_exact]), hence
      best ([cong_eqb_best]). *)
  Definition eqb (a b : zcongruence) : nb_quadrivalent :=
    exist _ (ZCongruenceOps.cong_eqb a b) (cong_eqb_non_bottom a b).

  (** O(1). Exact ([cong_le_exact]), hence best ([cong_le_best]): the answer
      is decided by the comparison when both operands are constants, and both
      booleans are realised otherwise, since a class of nonzero modulus is
      unbounded in both directions. *)
  Definition leb (a b : zcongruence) : nb_quadrivalent :=
    exist _ (ZCongruenceOps.cong_le a b) (cong_le_non_bottom a b).

End Forward.
