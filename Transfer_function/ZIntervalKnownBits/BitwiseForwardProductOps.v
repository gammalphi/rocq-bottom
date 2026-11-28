(** * BitwiseForwardProductOps.v - Forward [lor] / [land] / [lxor] on the
    interval x known-bits product, as a digit DP.

    The executable core; its optimality is [BitwiseForwardProductTheory.v].
    Extracted 1:1, so nothing here goes through the [abstraction] coercion —
    [ZIntervalKnownBits.top] is the carrier-level [⊤], not [rawzikb]'s. *)

From Stdlib Require Import ZArith.
Require Import AbstractionCombination Split
  ZInterval KnownBits ZIntervalKnownBits
  Transfer_function.KnownBits.KnownBitsOps
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZIntervalKnownBits.UnsignedBitwiseForwardOps.

Open Scope Z_scope.

(** * The transfer function.

    No derivation step between the pair and the window: [digit_ok]'s [may] is
    [must0]'s word and its [mst] is [must1]'s ([digit_ok_gammaE]), so the two
    fields are copied. The congruence route copies [kb_from_cong]'s the same
    way ([BitopDpOps.fwin_of_zic]); what it spends instead is the exactness
    hypothesis ([BitopDpTheory.operand_mask_exact]).

    **Total, widening to [⊤] where the DP has nothing to say.** [Z.lor] and
    friends are total, so the abstract operation is; there is no [option]. A
    [Top] bound declines — truncating [Top] under a mask needs a cofinality
    argument that is not proved, the same guard [BitopDpOps.zic_bitop_dp]
    carries — and a decline widens to [⊤] rather than reporting failure.
    [⊤] and not something tighter because an [nbzikb] member must be the best
    abstraction of its own γ ([zikb_top_maximally_reduced] is what makes [⊤]
    legal), and there is no [reduce] here to make a merely sound pair legal.
    On four finite bounds the [None] branch is unreachable, which is why
    [zikb_bitop_dp_is_alpha] needs no side condition about it. *)
Definition fwin_of_zikb (l2 h2 : Z) (kb2 : must0_must1)
                        (l1 h1 : Z) (kb1 : must0_must1) : FWin :=
  {| fw_lo2 := l2; fw_hi2 := h2; fw_may2 := kb2.(must0); fw_mst2 := kb2.(must1);
     fw_lo1 := l1; fw_hi1 := h1; fw_may1 := kb1.(must0); fw_mst1 := kb1.(must1) |}.

(** [BitwiseOps.bitw_exp]'s choice, one bit for the sign and one for the
    quadrant encoding — [BitopDpOps.zic_dp_width]'s formula, restated rather
    than imported so that nothing here depends on the congruence product. *)
Definition zikb_dp_width (i2 i1 : interval) : nat := (bitw_exp i2 i1 + 2)%nat.

(** One cell of the quadrant grid: the DP over one piece of each operand.

    The early scan and not the plain one, unconditionally — there is no guard
    and no dispatch, because a piece is sign-uniform and its low bound is a
    member, which is exactly what the early start owes
    ([bitop_forward_fin_earlyE]). That is the whole point of splitting
    on the mask fields rather than at [-1] / [0]: the manufactured bounds need
    not be members, and a guard on the window used to keep them off this
    branch.

    [None] cannot happen on a piece of a reduced pair — the piece's low bound
    is in its γ — and the [⊤] fallback is there only for totality. *)
Definition zikb_cell (opZ : Z -> Z -> Z) (op : bool -> bool -> bool) (W : nat)
    (kb2 kb1 : must0_must1) (p2 p1 : Z * Z) : interval :=
  match bitop_forward_fin_early opZ op W
          (fwin_of_zikb (fst p2) (snd p2) kb2 (fst p1) (snd p1) kb1) with
  | Some (lo, hi) => (WithTop.NotTop lo, WithTop.NotTop hi)
  | None => ZInterval.itv_top
  end.

(* [Split.split_join], nested twice, is the join over the (at most four)
   sign-uniform quadrants of the operand pair. *)
Definition zikb_bitop_dp (opZ : Z -> Z -> Z) (op : bool -> bool -> bool)
    (kbop : must0_must1 -> must0_must1 -> must0_must1)
    (a2 a1 : ZIntervalKnownBits.t) : ZIntervalKnownBits.t :=
  let (i2, kb2) := a2 in
  let (i1, kb1) := a1 in
  match fst i2, snd i2, fst i1, snd i1 with
  | WithTop.NotTop l2, WithTop.NotTop h2, WithTop.NotTop l1, WithTop.NotTop h1 =>
      (let cell p2 := zikb_cell opZ op (zikb_dp_width i2 i1) kb2 kb1 p2 in
       let quadrants p2 :=
         split_join ZInterval.join (cell p2) (cell p2)
           ZInterval.bottom (zikb_split l1 h1 kb1) in
       split_join ZInterval.join quadrants quadrants
         ZInterval.bottom (zikb_split l2 h2 kb2),
       kbop kb2 kb1)
  | _, _, _, _ => ZIntervalKnownBits.top
  end.

Definition zikb_lor  := zikb_bitop_dp Z.lor  orb  kb_lor.
Definition zikb_land := zikb_bitop_dp Z.land andb kb_land.
Definition zikb_lxor := zikb_bitop_dp Z.lxor xorb kb_lxor.
