(** Fuel.v - A bound on an iteration, for code that extracts to a machine integer: a
    constant, only ever decremented, so it fits a native [int] and cannot
    overflow. Peano-shaped, so a [Fixpoint] recurses on it structurally and a
    proof goes by induction, as on [nat]; its own type, so it extracts on its
    own ([ExtrOcamlInt.v]). Converting out is always safe; converting
    in is checked against [max_int] ([of_N]), or not yet ([of_N_unchecked]).
    [More] has no realization, so code that builds fuel at run time does not
    compile. *)
From Stdlib Require Import ZArith NArith Lia ssreflect.
From FastExtraction Require Literals.

Open Scope Z_scope.

Inductive t := Stop | More (f : t).

(** Conservative: [2^32] is far inside a 63-bit [int]. *)
Definition max_int : N := 2 ^ 32.

(** [n] units, built in binary. Unchecked, so not extracted: for proofs,
    where a fuel derived from the operands has no bound, and as the body of
    [of_N]. *)
Definition of_N_unchecked (n : N) : t := N.iter n More Stop.

(** A fuel constant. The bound is in [bool] so that it is proved by
    computation: on a literal, [eq_refl]. *)
Definition of_N (n : N) (H : (n <=? max_int)%N = true) : t := of_N_unchecked n.

(** How much is left; a coercion, for the proofs that a fuel suffices. *)
Fixpoint to_nat (f : t) : nat :=
  match f with Stop => O | More f => S (to_nat f) end.

(** [lia] reads a fuel as its count: [Stop] is [0], [More] is [+ 1],
    [to_nat] the identity, [of_N_unchecked n] is [n]. A literal it reads
    through [Literals.v]'s hook; a named constant is unfolded first. *)
#[global] Instance Inj_fuel : ZifyClasses.InjTyp t Z :=
  ZifyClasses.mkinj _ _ (fun f => Z.of_nat (to_nat f)) (fun z => 0 <= z)
    (fun f => Nat2Z.is_nonneg _).
Add Zify InjTyp Inj_fuel.

#[global] Instance Op_Stop : ZifyClasses.CstOp Stop := { TCst := 0; TCstInj := eq_refl }.
Add Zify CstOp Op_Stop.

#[global] Instance Op_More : ZifyClasses.UnOp More :=
  { TUOp := fun z => z + 1; TUOpInj := fun f => Nat2Z.inj_succ (to_nat f) }.
Add Zify UnOp Op_More.

#[global] Instance Op_to_nat : ZifyClasses.UnOp to_nat :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_to_nat.

#[local] Lemma of_N_unchecked_Z (n : N) : Z.of_nat (to_nat (of_N_unchecked n)) = Z.of_N n.
Proof.
  rewrite -N_nat_Z. congr Z.of_nat.
  elim/N.peano_ind: n => [//|n IH].
  by rewrite /of_N_unchecked in IH *; rewrite N.iter_succ N2Nat.inj_succ /= IH.
Qed.

#[global] Instance Op_of_N_unchecked : ZifyClasses.UnOp of_N_unchecked :=
  { TUOp := fun z => z; TUOpInj := of_N_unchecked_Z }.
Add Zify UnOp Op_of_N_unchecked.

(** Literals, as [64%fuel] ([Literals.v]). *)
Module Lit.
Definition t := t.
Definition of_N := of_N_unchecked.
End Lit.
Include Literals.Make Lit.

(** Active where [Notations] is imported. *)
Module Notations.
Declare Scope fuel_scope.
Delimit Scope fuel_scope with fuel.
Number Notation t Literals.of_uint Literals.to_uint
  (via Literals.lit mapping [zero => Literals.L0, one => Literals.L1, two => Literals.L2, three => Literals.L3, four => Literals.L4, five => Literals.L5, six => Literals.L6, seven => Literals.L7, eight => Literals.L8, nine => Literals.L9, cat2 => Literals.C2, cat3 => Literals.C3, cat4 => Literals.C4, cat5 => Literals.C5, hcat3 => Literals.H3, hcat4 => Literals.H4, hcat5 => Literals.H5, hcat6 => Literals.H6, hcat7 => Literals.H7, hcat8 => Literals.H8])
  : fuel_scope.
End Notations.

(** For performance only. A constant is thousands of [More]s, and a
    unification that unfolds one (a [by], a [rewrite] that misses) builds them
    all: minutes per proof. [Opaque] binds tactics, not the kernel, so
    [vm_compute] and [Qed] still see through it. *)
#[global] Opaque of_N_unchecked.

(** Active where [Fuel] is imported. *)
Coercion to_nat : t >-> nat.
