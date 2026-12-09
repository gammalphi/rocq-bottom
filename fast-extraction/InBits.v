(** InBits.v - A quantity in bits, as Codex's [In_bits.t]: a bitvector's size
    ([~size]), a bit index, a shift count, a loop counter. Its own type, an
    [N] in a record, so that it is never confused with another count; it
    extracts to [int]. The constructor is proof-only, as [Fuel]'s
    [of_N_unchecked] is, and so is [of_Z_unchecked]: a number of bits is
    a named constant, an addition, or read off a [Z] ([ZInBits]).

    The math is total and unbounded; an [int] is finite, a resource limit
    rather than a partiality of the operation. So the check is in the
    extraction, not in the math: a count read off a [Z] in memory fits an
    [int], exactly, and [add] raises where the sum would not. *)
From Stdlib Require Import ZArith NArith Lia ssreflect ssrbool.
From FastExtraction Require Literals.

Open Scope Z_scope.

Module OnNat.

(** * Loops on [nat]

    A structural recursion on [nat] extracts to a match function applied to
    two branch closures, which allocate at every step. These iterations are
    realized as native loops instead ([ExtrOcamlInt.v]); proofs
    see the plain recursion. *)

(** [f 0] first, [f (n-1)] last. *)
Fixpoint for_up {A} (n : nat) (f : nat -> A -> A) (a : A) : A :=
  match n with O => a | S n' => f n' (for_up n' f a) end.

(** [f (n-1)] first, [f 0] last. *)
Fixpoint for_down {A} (n : nat) (f : nat -> A -> A) (a : A) : A :=
  match n with O => a | S n' => for_down n' f (f n' a) end.

(** [f i (n - 1 - i)] for [i] from [0] up to [n - 1]: an index counted up
    and its mirror counted down, with no subtraction in the extracted loop
    body beyond the one [i < n] makes exact. *)
Definition for_up_down {A} (n : nat) (f : nat -> nat -> A -> A) (a : A) : A :=
  for_up n (fun i => f i (n - 1 - i)%nat) a.

(** The first [Some] of [f (n-1)], …, [f 0], else [dflt]. *)
Fixpoint find_down {B} (n : nat) (f : nat -> option B) (dflt : B) : B :=
  match n with
  | O => dflt
  | S n' => match f n' with Some b => b | None => find_down n' f dflt end
  end.

(** [f (n-1)], ..., [f 0] in turn, stopping before the first step at which
    [stop] holds of the accumulator. *)
Fixpoint for_down_until {A} (n : nat) (stop : A -> bool) (f : nat -> A -> A)
  (a : A) : A :=
  match n with
  | O => a
  | S n' => if stop a then a else for_down_until n' stop f (f n' a)
  end.

Lemma for_up_S {A} (n : nat) (f : nat -> A -> A) (a : A) :
  for_up (S n) f a = f n (for_up n f a).
Proof. reflexivity. Qed.

Lemma for_down_S {A} (n : nat) (f : nat -> A -> A) (a : A) :
  for_down (S n) f a = for_down n f (f n a).
Proof. reflexivity. Qed.

Lemma find_down_S {B} (n : nat) (f : nat -> option B) (dflt : B) :
  find_down (S n) f dflt
  = match f n with Some b => b | None => find_down n f dflt end.
Proof. reflexivity. Qed.

End OnNat.


Record t := of_N { to_N : N }.

(** Proof-only readings in [nat]: [nat] does not extract. *)
Definition to_nat (a : t) : nat := N.to_nat (to_N a).
Definition of_nat (n : nat) : t := of_N (N.of_nat n).

Definition add (a b : t) : t := of_N (to_N a + to_N b).

(** [add] checked statically: the sum is bounded by a number of bits [c].
    [c] is an argument, not an existential: it is computed at run time, so
    it is an [int], and so is any sum below it ([of_N] does not compile).
    Realized without a test, which in a tight loop also spares the stack
    frame the test's [failwith] costs. *)
Definition add_checked (a b c : t) (H : (to_N a + to_N b <= to_N c)%N) : t :=
  add a b.

(** Subtraction where it does not truncate: the result is a number of bits again. *)
Definition sub (a b : t) (H : (to_N b <= to_N a)%N) : t :=
  of_N (to_N a - to_N b).

Definition max (a b : t) : t := of_N (N.max (to_N a) (to_N b)).
Definition min (a b : t) : t := of_N (N.min (to_N a) (to_N b)).

(** A number of bits as an integer. *)
Definition to_Z (a : t) : Z := Z.of_N (to_N a).

Definition eqb (a b : t) : bool := N.eqb (to_N a) (to_N b).
Definition leb (a b : t) : bool := N.leb (to_N a) (to_N b).
Definition ltb (a b : t) : bool := N.ltb (to_N a) (to_N b).

(** The orders, for statements; [lia] reads them. *)
Definition le (a b : t) : Prop := (to_N a <= to_N b)%N.
Definition lt (a b : t) : Prop := (to_N a < to_N b)%N.

(** A number of bits from an integer. *)
Definition of_Z_unchecked (z : Z) (H : 0 <= z) : t := of_N (Z.to_N z).

(** Literals, as [13%inbits] ([Literals.v]). *)
Module Lit.
Definition t := t.
Definition of_N := of_N.
End Lit.
Include Literals.Make Lit.

(** Active where [Notations] is imported. *)
Module Notations.
Declare Scope inbits_scope.
Delimit Scope inbits_scope with inbits.
Number Notation t Literals.of_uint Literals.to_uint
  (via Literals.lit mapping [zero => Literals.L0, one => Literals.L1, two => Literals.L2, three => Literals.L3, four => Literals.L4, five => Literals.L5, six => Literals.L6, seven => Literals.L7, eight => Literals.L8, nine => Literals.L9, cat2 => Literals.C2, cat3 => Literals.C3, cat4 => Literals.C4, cat5 => Literals.C5, hcat3 => Literals.H3, hcat4 => Literals.H4, hcat5 => Literals.H5, hcat6 => Literals.H6, hcat7 => Literals.H7, hcat8 => Literals.H8])
  : inbits_scope.
End Notations.

Definition succ (a : t) : t := of_N (N.succ (to_N a)).

(** [z ()] at [0], [s p] at [p + 1]: a case on a number of bits, which a
    [match] on [to_N] would compute in [N]. *)
Definition pred_case {A} (n : t) (z : unit -> A) (s : t -> A) : A :=
  match to_N n with N0 => z tt | Npos p => s (of_N (Pos.pred_N p)) end.

(** Kept folded by [simpl]: numbers of bits appear in types, where an
    unfolded sum is noise. Proofs go through [lia], by the [Zify] instances
    below, and the [_E] lemmas. *)
Arguments add : simpl never.
Arguments add_checked : simpl never.
Arguments of_Z_unchecked : simpl never.
Arguments sub : simpl never.
Arguments max : simpl never.
Arguments succ : simpl never.
Arguments min : simpl never.
Arguments to_Z : simpl never.
Arguments eqb : simpl never.
Arguments leb : simpl never.
Arguments ltb : simpl never.
Arguments to_nat : simpl never.
Arguments of_nat : simpl never.
Arguments pred_case : simpl never.

(** The comparisons are read by [case:] on these, not by [lia]: a [Zify]
    instance would need [ZifyBool], which, once loaded, makes every [lia]
    downstream case-split on boolean hypotheses: a full build went from 15 s
    to over 200 s. They reflect the orders, which [lia] reads. *)
Lemma eqP (a b : t) : reflect (a = b) (eqb a b).
Proof.
  apply: Bool.iff_reflect. rewrite N.eqb_eq.
  by split=> [->|]; [|case: a; case: b => ? ? /= ->].
Qed.

Lemma leP (a b : t) : reflect (le a b) (leb a b).
Proof. apply: Bool.iff_reflect. by rewrite N.leb_le. Qed.

Lemma ltP (a b : t) : reflect (lt a b) (ltb a b).
Proof. apply: Bool.iff_reflect. by rewrite N.ltb_lt. Qed.

Lemma eqb_refl (a : t) : eqb a a = true.
Proof. case: (eqP a a) => // H; lia. Qed.

Definition eq_dec (a b : t) : {a = b} + {a <> b} :=
  match eqP a b with ReflectT _ h => left h | ReflectF _ h => right h end.

Lemma of_nat_to_nat (a : t) : of_nat (to_nat a) = a.
Proof. by case: a => n; rewrite /of_nat /to_nat /= N2Nat.id. Qed.

Lemma to_nat_of_nat (n : nat) : to_nat (of_nat n) = n.
Proof. exact: Nat2N.id. Qed.

Lemma to_N_inj (a b : t) : to_N a = to_N b -> a = b.
Proof. by case: a; case: b => ? ? /= ->. Qed.

Lemma to_nat_inj (a b : t) : to_nat a = to_nat b -> a = b.
Proof. by move=> /N2Nat.inj; apply: to_N_inj. Qed.

Lemma add_checkedE (a b c : t) H : add_checked a b c H = add a b.
Proof. reflexivity. Qed.

Lemma subE (a b : t) H : to_nat (sub a b H) = (to_nat a - to_nat b)%nat.
Proof. exact: N2Nat.inj_sub. Qed.

Lemma of_Z_uncheckedE (z : Z) H : to_Z (of_Z_unchecked z H) = z.
Proof. exact: Z2N.id. Qed.

Lemma to_Z_of_nat (n : nat) : to_Z (of_nat n) = Z.of_nat n.
Proof. exact: nat_N_Z. Qed.

Lemma to_ZE (a : t) : to_Z a = Z.of_nat (to_nat a).
Proof. by rewrite /to_Z /to_nat N_nat_Z. Qed.

Lemma to_Z_nonneg (a : t) : 0 <= to_Z a.
Proof. exact: N2Z.is_nonneg. Qed.

Lemma to_Z_zero : to_Z zero = 0.
Proof. reflexivity. Qed.

Lemma to_Z_succ (a : t) : to_Z (succ a) = to_Z a + 1.
Proof. exact: N2Z.inj_succ. Qed.

Lemma add_two (a : t) : add a two = succ (succ a).
Proof. apply: to_N_inj => /=. lia. Qed.

Lemma pred_case_zero {A} (z : unit -> A) (s : t -> A) : pred_case zero z s = z tt.
Proof. reflexivity. Qed.

Lemma pred_case_succ {A} (k : t) (z : unit -> A) (s : t -> A) :
  pred_case (succ k) z s = s k.
Proof. by case: k => [[|p]] //=; rewrite /pred_case /= Pos.pred_N_succ. Qed.

(** Induction on a number of bits, as on a [nat]: [elim/InBits.ind]. *)
Lemma ind (P : t -> Prop) :
  P zero -> (forall k, P k -> P (succ k)) -> forall k, P k.
Proof. move=> H0 HS [n]. by elim/N.peano_ind: n => // n /HS. Qed.

(** [lia] reads a number of bits as its [N]: [to_N] and [of_N] are the
    identity, [add] is [+]. *)
#[global] Instance Inj_inbits : ZifyClasses.InjTyp t Z :=
  ZifyClasses.mkinj _ _ (fun w => Z.of_N (to_N w)) (fun z => 0 <= z)
    (fun w => N2Z.is_nonneg _).
Add Zify InjTyp Inj_inbits.

#[global] Instance Op_to_N : ZifyClasses.UnOp to_N :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_to_N.

#[global] Instance Op_of_N : ZifyClasses.UnOp of_N :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_of_N.

#[global] Instance Op_to_nat : ZifyClasses.UnOp to_nat :=
  { TUOp := fun z => z; TUOpInj := fun a => N_nat_Z (to_N a) }.
Add Zify UnOp Op_to_nat.

#[global] Instance Op_of_nat : ZifyClasses.UnOp of_nat :=
  { TUOp := fun z => z; TUOpInj := nat_N_Z }.
Add Zify UnOp Op_of_nat.

#[global] Instance Op_add : ZifyClasses.BinOp add :=
  { TBOp := Z.add; TBOpInj := fun a b => N2Z.inj_add (to_N a) (to_N b) }.
Add Zify BinOp Op_add.

#[global] Instance Op_max : ZifyClasses.BinOp max :=
  { TBOp := Z.max; TBOpInj := fun a b => N2Z.inj_max (to_N a) (to_N b) }.
Add Zify BinOp Op_max.

#[global] Instance Op_min : ZifyClasses.BinOp min :=
  { TBOp := Z.min; TBOpInj := fun a b => N2Z.inj_min (to_N a) (to_N b) }.
Add Zify BinOp Op_min.

#[global] Instance Op_to_Z : ZifyClasses.UnOp to_Z :=
  { TUOp := fun z => z; TUOpInj := fun _ => eq_refl }.
Add Zify UnOp Op_to_Z.

#[global] Instance Op_succ : ZifyClasses.UnOp succ :=
  { TUOp := fun z => z + 1; TUOpInj := fun a => N2Z.inj_succ (to_N a) }.
Add Zify UnOp Op_succ.

#[global] Instance Op_eq : ZifyClasses.BinRel (@eq t) :=
  { TR := @eq Z;
    TRInj := fun a b => iff_trans (conj (@f_equal _ _ to_N a b) (to_N_inj a b))
                                  (iff_sym (N2Z.inj_iff _ _)) }.
Add Zify BinRel Op_eq.

#[global] Instance Op_le : ZifyClasses.BinRel le :=
  { TR := Z.le; TRInj := fun a b => N2Z.inj_le (to_N a) (to_N b) }.
Add Zify BinRel Op_le.

#[global] Instance Op_lt : ZifyClasses.BinRel lt :=
  { TR := Z.lt; TRInj := fun a b => N2Z.inj_lt (to_N a) (to_N b) }.
Add Zify BinRel Op_lt.

Lemma lt_exists_succ (n j : t) : lt j n -> exists p, n = succ p.
Proof.
  move=> Hj. have H : 0 <= to_Z n - 1 by have := to_Z_nonneg j; lia.
  exists (of_Z_unchecked _ H). have := of_Z_uncheckedE _ H. lia.
Qed.

Lemma of_nat_S (p : nat) : of_nat (S p) = succ (of_nat p).
Proof. apply: to_N_inj. exact: Nat2N.inj_succ. Qed.

Lemma pred_case_of_nat_S {A} (p : nat) (z : unit -> A) (s : t -> A) :
  pred_case (of_nat (S p)) z s = s (of_nat p).
Proof. by rewrite of_nat_S pred_case_succ. Qed.

(** * Loops over numbers of bits

    The [nat] loops, with an index that is a number of bits. Realized as the
    [nat] loops are. *)

(** [f lo] first, [f (hi-1)] last: a loop over an index range, which
    computes no index. *)
Definition for_range {A} (lo hi : t) (f : t -> A -> A) (a : A) : A :=
  OnNat.for_up (to_nat hi - to_nat lo)%nat (fun i => f (of_nat (to_nat lo + i)%nat)) a.

Definition for_up {A} (n : t) (f : t -> A -> A) (a : A) : A :=
  OnNat.for_up (to_nat n) (fun i => f (of_nat i)) a.

Definition for_down {A} (n : t) (f : t -> A -> A) (a : A) : A :=
  OnNat.for_down (to_nat n) (fun i => f (of_nat i)) a.

Definition for_up_down {A} (n : t) (f : t -> t -> A -> A) (a : A) : A :=
  OnNat.for_up_down (to_nat n) (fun i j => f (of_nat i) (of_nat j)) a.

Definition find_down {B} (n : t) (f : t -> option B) (dflt : B) : B :=
  OnNat.find_down (to_nat n) (fun i => f (of_nat i)) dflt.

Definition for_down_until {A} (n : t) (stop : A -> bool) (f : t -> A -> A)
  (a : A) : A :=
  OnNat.for_down_until (to_nat n) stop (fun i => f (of_nat i)) a.

(** The loops unfold as the [nat] ones do, on [zero] and [succ]. *)
Lemma to_nat_succ (k : t) : to_nat (succ k) = S (to_nat k).
Proof. exact: N2Nat.inj_succ. Qed.

Lemma for_up_zero {A} (f : t -> A -> A) (a : A) : for_up zero f a = a.
Proof. reflexivity. Qed.

Lemma for_up_succ {A} (n : t) (f : t -> A -> A) (a : A) :
  for_up (succ n) f a = f n (for_up n f a).
Proof. by rewrite /for_up to_nat_succ /= of_nat_to_nat. Qed.

Lemma for_down_zero {A} (f : t -> A -> A) (a : A) : for_down zero f a = a.
Proof. reflexivity. Qed.

Lemma for_down_succ {A} (n : t) (f : t -> A -> A) (a : A) :
  for_down (succ n) f a = for_down n f (f n a).
Proof. by rewrite /for_down to_nat_succ /= of_nat_to_nat. Qed.

Lemma find_down_zero {B} (f : t -> option B) (dflt : B) : find_down zero f dflt = dflt.
Proof. reflexivity. Qed.

Lemma find_down_succ {B} (n : t) (f : t -> option B) (dflt : B) :
  find_down (succ n) f dflt
  = match f n with Some b => b | None => find_down n f dflt end.
Proof. by rewrite /find_down to_nat_succ /= of_nat_to_nat. Qed.

Lemma for_down_until_zero {A} (stop : A -> bool) (f : t -> A -> A) (a : A) :
  for_down_until zero stop f a = a.
Proof. reflexivity. Qed.

Lemma for_down_until_succ {A} (n : t) (stop : A -> bool) (f : t -> A -> A) (a : A) :
  for_down_until (succ n) stop f a
  = if stop a then a else for_down_until n stop f (f n a).
Proof. by rewrite /for_down_until to_nat_succ /= of_nat_to_nat. Qed.

Lemma for_range_add {A} (lo d : t) (f : t -> A -> A) (a : A) :
  for_range lo (add lo d) f a = for_up d (fun i => f (add lo i)) a.
Proof.
  rewrite /for_range /for_up.
  have -> : (to_nat (add lo d) - to_nat lo)%nat = to_nat d by lia.
  elim: (to_nat d) => [| n IH] //=.
  rewrite IH. congr (f _ _). lia.
Qed.


Lemma ltb_succ (a b : t) : ltb (succ a) (succ b) = ltb a b.
Proof. by case: (ltP a b); case: (ltP (succ a) (succ b)) => //; lia. Qed.

(** Decide every [InBits] comparison in the goal by [lia]. *)
Ltac decide_lia :=
  repeat match goal with
  | |- context [ltb ?a ?b] =>
      first [rewrite (introT (ltP a b) ltac:(lia)) | rewrite (introF (ltP a b) ltac:(lia))]
  | |- context [leb ?a ?b] =>
      first [rewrite (introT (leP a b) ltac:(lia)) | rewrite (introF (leP a b) ltac:(lia))]
  | |- context [eqb ?a ?b] =>
      first [rewrite (introT (eqP a b) ltac:(lia)) | rewrite (introF (eqP a b) ltac:(lia))]
  end.
