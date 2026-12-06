(** extract.v - The extraction driver: what to extract.

    There is one driver for the whole project. Rocq's [Separate Extraction]
    emits every module in a root's closure into that extraction's own output
    directory, so per-domain drivers would give each library a private copy of
    [ZInterval.ml] and OCaml would treat the copies as unrelated types. The
    cross-module references that make the output a graph — [API] opening
    [ZIntervalOps] — also exist only within a single call.

    This prelude is compiled by dune in its own DuneExtraction namespace, so
    RocqBottom modules are required with an explicit [From RocqBottom] prefix
    (the bare names used inside the theory do not resolve here).

    The output lands in _build and is distributed to the library directories by
    their (copy_files) — see ../../dune. *)

From Stdlib Require Import ssrbool ssreflect NArith ZArith.
From RocqBottom Require Import Abstraction autoreflect AbstractLattice.
Generalizable All Variables.

Require Import Extraction.
Extraction Language OCaml.
From RocqBottomExtr Require Import PrimitiveExtraction.

Extraction Inline ssrbool.is_left.

Module Concrete := Datatypes.

From RocqBottom Require Import Quadrivalent.
From RocqBottom Require Import ZInterval ZIntervalTheory ZIntervalAPI.
From RocqBottom Require Import Transfer_function.Quadrivalent.QuadrivalentOps.
From RocqBottom Require Import Transfer_function.ZInterval.ZIntervalOps.
From RocqBottom Require Import Transfer_function.ZInterval.BitwiseOps.
From RocqBottom Require Import Transfer_function.ZInterval.RemOps.
From RocqBottom Require Import Transfer_function.ZInterval.BackwardInterface.
From RocqBottom Require Import Transfer_function.ZInterval.BackwardMulOps.
From RocqBottom Require Import Transfer_function.ZInterval.BackwardRemOps.
From RocqBottom Require Import Transfer_function.ZInterval.BackwardShiftOps.
From RocqBottom Require Import Transfer_function.ZInterval.ZIntervalBackwardOps.
From RocqBottom Require Import Transfer_function.ZInterval.ZIntervalTransferAPI.
From RocqBottom Require Import ZCongruence ZCongruenceTheory ZCongruenceAPI.
From RocqBottom Require Import Transfer_function.ZCongruence.ZCongruenceOps.
From RocqBottom Require Import Transfer_function.ZCongruence.ZCongruenceTransferAPI.
From RocqBottom Require Import ZIntervalCongruence ZIntervalCongruenceTheory
  ZIntervalCongruenceAPI ZIntervalCongruenceOps.
From RocqBottom Require Import
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceTransferAPI.
From RocqBottom Require Import Split KnownBits ZIntervalKnownBits ZCongruenceKnownBits.
From RocqBottom Require Import Transfer_function.KnownBits.KnownBitsOps.
From RocqBottom Require Import Transfer_function.KnownBits.MulOps.
From RocqBottom Require Import
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps
  Transfer_function.ZIntervalKnownBits.BitwiseForwardProductOps.
From RocqBottom Require Import Transfer_function.ZIntervalCongruence.BitopSplitOps.


(** * Generic inlining

    [proj1_sig] is how sigmatypes reach the underlying type. *)
Extraction Inline proj1_sig.

(** * Quadrivalent

    [equiv] goes through [dec], a [decide equality] sumbool. Inlining it
    and [ssrbool.is_left] turns the pair into a plain boolean test at the
    call site. *)
Extraction Inline Quadrivalent.dec.

(** * QuadrivalentOps

    [Boolean_Forward]/[Boolean_Backward] are aliases for the raw definitions, so
    naming the modules as roots pulls both into the output and the [.mli]
    exposes [abs_andb], [impl_backward_abs_andb] and the rest alongside the
    interface. Inlining the aliased definitions moves each body into the module
    member that names it, leaving the two modules as the whole
    signature. [abs_negb] is the exception, because it is called internally.  *)
Extraction Inline
  QuadrivalentOps.abs_andb
  QuadrivalentOps.abs_orb  QuadrivalentOps.abs_xorb
  QuadrivalentOps.impl_backward_abs_negb QuadrivalentOps.impl_backward_abs_andb
  QuadrivalentOps.impl_backward_abs_orb  QuadrivalentOps.impl_backward_abs_xorb
  QuadrivalentOps.nb_abs_negb.

(** * ZInterval

    Zinterval has two layers: bound-level helpers, and interval-level. Only the interval
    layer is interface, so inlining them leaves [ZInterval.mli] with the
    abstraction's operations and nothing else. *)
Extraction Inline
  ZInterval.glbtop_is_includedb ZInterval.lubtop_is_includedb
  ZInterval.join_lb  ZInterval.join_ub
  ZInterval.meet_lb  ZInterval.meet_ub
  ZInterval.clamp_lower_bound  ZInterval.clamp_upper_bound
  ZInterval.bound_succ ZInterval.bound_pred
  ZInterval.bound_equal
  ZInterval.glb_gammab ZInterval.lub_gammab.



(** The solve-set interface of the backward transfer functions. Inlining
    [impl_backward_itv_solve] and the [solve_*] it is applied to turns each
    [impl_backward_interval_*] from a partial application carrying two closures
    into a direct three-argument function — two fewer indirect calls per
    backward step. It also simplifies the [.mli]. *)
Extraction Inline
  Backward.operand_result
  BackwardInterface.impl_backward_itv_solve
  ZIntervalBackwardOps.solve_add_left  ZIntervalBackwardOps.solve_add_right
  ZIntervalBackwardOps.solve_sub_left  ZIntervalBackwardOps.solve_sub_right
  BackwardInterface.impl_backward_itv_pair
  ZIntervalBackwardOps.solve_iand
  ZIntervalBackwardOps.solve_ior
  ZIntervalBackwardOps.solve_ixor
  ZIntervalBackwardOps.solve_eqb_left  ZIntervalBackwardOps.solve_eqb_right
  ZIntervalBackwardOps.solve_leb_left  ZIntervalBackwardOps.solve_leb_right
  ZIntervalBackwardOps.solve_ltb_left  ZIntervalBackwardOps.solve_ltb_right.

(** * ZCongruence

    [mk_cong] is the carrier's smart constructor: it pairs a residue with a
    modulus and the [0 <= m] invariant, which erases, so it extracts to the
    pair constructor and nothing else. Inlining it keeps that plumbing out
    of the emitted code and out of [ZCongruence.mli]. *)
Extraction Inline ZCongruence.mk_cong.
Extraction Inline ZCongruenceOps.cong_shiftl_gcd.

(** [zic_bitop_split_raw] takes the split, the raw operation and the
    known-bits one as arguments; inlined, each [zic_*_split_raw] is a direct
    two-argument function rather than a partial application carrying three
    closures. *)
Extraction Inline BitopSplitOps.zic_bitop_split_raw BitopSplitOps.zic_bitop_cong.

(** [Primitives.ones_nat] is an ordinary Rocq definition, not a realized
    primitive — it is [Z.pred (pow2_nat k)]. *)
Extraction Inline Primitives.ones_nat.

(** [Primitives.ones_capped] likewise: [Z.pred (shiftl_positive_or_zero 1 m)],
    whose shift *is* realized. *)
Extraction Inline Primitives.ones_capped.

(** [Primitives.low_mask] likewise: [Z.land m (Z.opp m)], both realized. It is
    the only Rocq-level definition in the trailing-mask path, so inlining it
    keeps the extraction from emitting a [Primitives] module of its own. *)
Extraction Inline Primitives.low_mask.

(** [sumbool_of_bool] carries [ZIntervalCongruenceAPI.to_non_empty]'s branch
    equation, which erases; inlining it leaves a plain [if]. *)
Extraction Inline Sumbool.sumbool_of_bool.

(** Better extraction of constants: this avoids huge chains of + 1. *)
Extract Inlined Constant BackwardMulOps.mul_snap_fuel => "8192".
Remark mul_snap_fuel_pinned : BackwardMulOps.mul_snap_fuel = Primitives.Fuel.of_N 8192%N eq_refl.
Proof. reflexivity. Qed.

Extract Inlined Constant RemOps.rem_min_fuel => "65536".
Remark rem_min_fuel_pinned : RemOps.rem_min_fuel = Primitives.Fuel.of_N 65536%N eq_refl.
Proof. reflexivity. Qed.

Extract Inlined Constant RemOps.rem_max_fuel => "65536".
Remark rem_max_fuel_pinned : RemOps.rem_max_fuel = Primitives.Fuel.of_N 65536%N eq_refl.
Proof. reflexivity. Qed.

Extract Inlined Constant ZIntervalCongruenceBackwardOps.land_rounds => "3".
Remark land_rounds_pinned : ZIntervalCongruenceBackwardOps.land_rounds = Primitives.Fuel.of_N 3%N eq_refl.
Proof. reflexivity. Qed.

Extract Inlined Constant ZIntervalCongruenceBackwardOps.shift_count_fuel => "64".
Remark shift_count_fuel_pinned : ZIntervalCongruenceBackwardOps.shift_count_fuel = Primitives.Fuel.of_N 64%N eq_refl.
Proof. reflexivity. Qed.

Extract Inlined Constant ZIntervalCongruenceBackwardOps.shift_count_span => "(Z.of_int 65)".
Remark shift_count_span_pinned : ZIntervalCongruenceBackwardOps.shift_count_span = 65%Z.
Proof. reflexivity. Qed.




(* Two rules govern the root list below.

   One command. [Separate Extraction] translates every module reachable from its
   roots, overwriting what is already there rather than adding to it. To avoid
   this, we extract everything using a single command.

   Qualified names only. Roots are resolved in this file's scope, where several
   modules are imported at once, and a bare name defined by two modules is not
   an ambiguity error: the most recent [Import] wins.  A root written [join]
   would therefore let the [Require] order above pick, silently, between
   [Quadrivalent]'s, [ZInterval]'s and [ZIntervalAPI]'s. *)
Separate Extraction
  (* Quadrivalent: carrier, and lattice operations. *)
  Quadrivalent.quadrivalent
  Quadrivalent.join Quadrivalent.meet Quadrivalent.equiv
  Quadrivalent.is_included Quadrivalent.singleton
  Quadrivalent.to_quadrivalent
  (* QuadrivalentOps: boolean transfer functions. *)  
  QuadrivalentOps.Boolean_Forward QuadrivalentOps.Boolean_Backward

  (* MulOps: multiplication on the integer known-bits domain. *)
  MulOps.kb_mul

  (* ZInterval: carrier and lattice operations. Pulled by ZIntervalAPI. *)

  (* ZIntervalAPI: combines computations and proofs in a single API conforming
     to NONEMPTY_ABSTRACT_LATTICE. Members are listed one by one on purpose:
     rooting the whole module also extracts [gamma_ne]/[gamma_pe] and
     dependencies. *)
  ZIntervalAPI.non_empty ZIntervalAPI.possibly_empty
  ZIntervalAPI.singleton ZIntervalAPI.is_included
  ZIntervalAPI.is_non_empty ZIntervalAPI.to_non_empty
  ZIntervalAPI.equiv ZIntervalAPI.join ZIntervalAPI.meet

  (* ZIntervalOps: interval forward transfer functions. *)
  ZIntervalOps.interval_leb ZIntervalOps.interval_opp
  ZIntervalOps.interval_add ZIntervalOps.interval_sub
  ZIntervalOps.interval_mul ZIntervalOps.interval_eqb
  ZIntervalOps.interval_ltb ZIntervalOps.interval_quot

  (* Transfer-functions with proper interface, on the nb_interval carrier. *)
  ZIntervalTransferAPI.Forward
  ZIntervalTransferAPI.Backward
  ZIntervalBackwardOps.impl_backward_interval_add
  ZIntervalBackwardOps.impl_backward_interval_sub
  BackwardMulOps.impl_backward_interval_mul
  ZIntervalBackwardOps.impl_backward_interval_quot
  BackwardRemOps.impl_backward_interval_rem
  ZIntervalBackwardOps.impl_backward_interval_iand
  ZIntervalBackwardOps.impl_backward_interval_ior
  ZIntervalBackwardOps.impl_backward_interval_ixor
  BackwardShiftOps.impl_backward_interval_shiftl_capped
  BackwardShiftOps.impl_backward_interval_shiftr_capped
  ZIntervalBackwardOps.impl_backward_interval_eqb
  ZIntervalBackwardOps.impl_backward_interval_leb
  ZIntervalBackwardOps.impl_backward_interval_ltb
  (* ZCongruenceAPI: the congruence abstraction as a
     NONEMPTY_ABSTRACT_LATTICE. *)
  ZCongruenceAPI.non_empty ZCongruenceAPI.possibly_empty
  ZCongruenceAPI.singleton ZCongruenceAPI.is_included
  ZCongruenceAPI.is_non_empty ZCongruenceAPI.to_non_empty
  ZCongruenceAPI.equiv ZCongruenceAPI.join ZCongruenceAPI.meet

  (* ZCongruence / ZIntervalCongruence raw ops. *)
  ZCongruenceOps.cong_add ZCongruenceOps.cong_opp ZCongruenceOps.cong_sub
  ZCongruenceOps.cong_mul ZCongruenceOps.cong_div ZCongruenceOps.cong_quot
  ZCongruenceOps.cong_le ZCongruenceOps.cong_eqb
  ZCongruenceTransferAPI.Forward
  ZIntervalCongruenceOps.add_raw ZIntervalCongruenceOps.lor_raw
  ZIntervalCongruenceOps.land_raw ZIntervalCongruenceOps.rem_raw
  ZIntervalCongruenceOps.quot_raw
  ZIntervalCongruenceOps.shiftl_raw ZIntervalCongruenceOps.shiftr_raw
  ZIntervalCongruence.meet ZIntervalCongruence.disjointb
  ZIntervalCongruenceTransferAPI.Forward
  ZIntervalCongruenceTransferAPI.Backward

  (* ZIntervalCongruenceAPI: the reduced product as a
     NONEMPTY_ABSTRACT_LATTICE. Members one by one, as for the two component
     domains. *)
  ZIntervalCongruenceAPI.non_empty ZIntervalCongruenceAPI.possibly_empty
  ZIntervalCongruenceAPI.singleton ZIntervalCongruenceAPI.is_included
  ZIntervalCongruenceAPI.is_non_empty ZIntervalCongruenceAPI.to_non_empty
  ZIntervalCongruenceAPI.equiv ZIntervalCongruenceAPI.join
  ZIntervalCongruenceAPI.meet

  (* ZIntervalKnownBits: the interval x known-bits product, and the forward
     bitwise digit DP over it. No API layer yet: the NONEMPTY_ABSTRACT_LATTICE
     presentation the two products above have needs a [reduce], and there is
     none here. *)
  ZIntervalKnownBits.singleton ZIntervalKnownBits.join ZIntervalKnownBits.top
  BitwiseForwardProductOps.zikb_lor
  BitwiseForwardProductOps.zikb_land
  BitwiseForwardProductOps.zikb_lxor.

