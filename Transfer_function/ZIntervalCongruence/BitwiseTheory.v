(* BitwiseTheory.v - [Z.lor] / [Z.land] transfer functions for the
   ZIntervalCongruence single-value abstraction.

   Unlike add/rem/quot in this directory, these are *not* component-wise. A
   congruence has no bitwise transfer function worth writing — an odd modulus
   constrains no individual bit, so the congruence component of a component-wise
   answer would be [⊤] and the result would collapse to [interval_lor] on the
   interval hulls. What a congruence does carry is its 2-power part: [2^k | m]
   says the low [k] bits are fixed. [lor_raw] uses exactly that, jointly across
   the two components.

   The identity it runs on (see [ZIntervalCongruenceOps.v]) is

       x | y  =  2^k * ((x / 2^k) | (y / 2^k))  +  ((x mod 2^k) | (y mod 2^k))

   whose second summand is constant once [2^k] divides both moduli. Both halves
   of the split are independent under [Z.lor] for *all signs*
   ([lor_div_pow2] / [lor_mod_pow2]), so no sign analysis is needed here.

   STATUS: lor, land: sound ([lor_raw_sound], [land_raw_sound]).

     On any *reduced* input, [lor_raw]'s interval component is the best interval
     abstraction of the collecting set over the operands relaxed to their common
     2-power congruence ([lor_raw_itv_best_gen]). Two consequences:

     - when both moduli are that power of two, the relaxation is the identity
       and this is genuine bestness on the product's γ ([lor_raw_itv_best]) —
       the analogue of [QuotTheory.quot_itv_envelope_alpha], though not
       provable the same way (see the comment on Section Aligned);
     - it never loses against the standard reduced product, or indeed against
       *any* sound interval answer for the unrestricted operands
       ([lor_raw_itv_refines], [lor_raw_itv_refines_interval_lor]). Reducedness
       is load-bearing there, not decoration — see the comment.

     Measured (against the standard reduced product — reduce the operands, then
     [interval_lor] on the interval components): this reaches the best interval
     on 90.9% of pairs
     versus 82.1%, is strictly tighter on 10.0%, and is never looser. It also
     returns a real congruence [(c, 2^k)] where component-wise can only return
     [⊤], there being no bitwise transfer function on ZCongruence.

     Outside the aligned case bestness is measurably false, not merely
     unproved: unequal 2-adic valuations discard the better-informed operand's
     extra known low bits, and a surviving odd part leaves the shifted half a
     congruence class rather than an interval.

     COST / PRECISION (todo §14). A [ZInterval × KnownBits] product subsumes
     this on *precision*: [kb_lor] is exact on the masks and the reduction pulls
     the interval onto them, which is the split's entire content — measured, the
     split is never strictly tighter (0 of 60000 pairs) and loses on 16%.

     But it wins on cost, and by enough to matter: it captures ~63% of the gain
     known bits deliver (46.5% -> 69.7% -> 83.5% best, over the plain reduced
     product) for one [Z.gcd], a shift and a scale — all local to these two
     transfer functions, with no change to the domain representation, no
     known-bits rule to maintain in [add]/[mul]/[quot]/[rem], and no new
     reduction. The Warren scan even gets *shorter*: [max_lor]'s fuel is
     [Z.log2 (Z.lor b d) + 1] and the shifted bounds are [k] bits smaller.

     REVISED 2026-09-03. The "retire only if known bits are wanted for other
     reasons" above no longer holds, because it assumed known bits cost a
     domain component. They need not: deriving a
     known-bits *view* inside this transfer function — the interval's common
     high prefix plus the congruence's low 2-power bits, no search — and running
     a 16-state digit DP over it reaches the exact extremes on 90.2% of pairs
     against this split's 82.7%, with no change to the domain, no rule in
     [add]/[mul]/[quot]/[rem] and no new reduction. A real known-bits component
     would add 1.9 points on top of that, and no more.

     Two consequences recorded so they are not re-derived. Extending this split
     to *unequal* 2-adic valuations (partition the less-aligned operand into its
     2^Δ classes, join) is provable and reaches best on the whole 2-power
     fragment — and is **not worth building**: it never beats the DP (0 of 3000
     pairs) and nothing else reuses the mechanism. And in a triple product do
     not port this mechanism either — the congruence should enter through its
     *odd* part alone (§12), the 2-power part being redundant with the mask;
     what the odd part is good for there is choosing where to *split* an
     operand, which is a different use than supplying bits. *)

From Stdlib Require Import ZArith Lia.
Require Import ssreflect ssrbool.
Require Import
  base Abstraction AbstractLattice
  AbstractionCombination BoundAbstraction
  ZInterval ZIntervalTheory
  ZCongruence ZCongruenceTheory
  ZIntervalCongruence ZIntervalCongruenceTheory
  Transfer_function.ZInterval.ZIntervalOps
  Transfer_function.ZInterval.BitwiseOps
  Transfer_function.ZInterval.BitwiseTheory
  Transfer_function.ZIntervalCongruence.ZIntervalCongruenceOps.

Require Import Primitives.
Require Import ZTheory.
Open Scope Z_scope.

(** * The common 2-power of the two moduli.

    Only [2^(lor_shift m2 m1)] dividing both moduli is used below, so
    [v2_fuel] running out of fuel would cost precision and never soundness. *)

Section Two_adic.

  (** [cbn [v2_fuel]] rather than [simpl]: plain [simpl] also unfolds
      [Z.even m] into a match on [m], after which [case: (Z.even m)] no longer
      finds anything to abstract and both branches keep the [if]. *)
  Lemma v2_fuel_nonneg (n : nat) : forall m : Z, 0 <= Z.of_nat (v2_fuel n m).
  Proof. move=> m. exact: Nat2Z.is_nonneg. Qed.

  Lemma v2_fuel_divides (n : nat) : forall m, 0 <= m -> (pow2_nat (v2_fuel n m) | m).
  Proof.
    elim: n => [|k IH] m Hm; cbn [v2_fuel];
      first by rewrite /pow2_nat Z.pow_0_r; exact: Z.divide_1_l.
    case E: (Z.even m); last by rewrite /pow2_nat Z.pow_0_r; exact: Z.divide_1_l.
    have Hmod : m mod 2 = 0.
    { have [q Hq] : Z.Even m by apply/Z.even_spec.
      have -> : m = q * 2 by lia.
      by rewrite Z.mod_mul. }
    have Hhalf : 2 * Z.div2 m = m.
    { have := Z.div_mod m 2 ltac:(lia). rewrite Z.div2_div. lia. }
    have Hnn : 0 <= Z.div2 m by lia.
    have [z Hz] := IH (Z.div2 m) Hnn.
    have HP : pow2_nat (S (v2_fuel k (Z.div2 m))) = 2 * pow2_nat (v2_fuel k (Z.div2 m))
      by rewrite pow2_nat_S.
    exists z. rewrite HP.
    have -> : z * (2 * pow2_nat (v2_fuel k (Z.div2 m)))
              = 2 * (z * pow2_nat (v2_fuel k (Z.div2 m))) by ring.
    rewrite -Hz. lia.
  Qed.

  (** The spec form. [lor_shift] dispatches on [0 < Z.gcd m2 m1] so that it
      can name [log2_nat_positive] rather than guard; this is the plain
      [Z.log2] form the lemmas below reason in. *)
  Lemma lor_shift_E (m2 m1 : Z) :
    lor_shift m2 m1
    = v2_fuel (Z.to_nat (Z.log2 (Z.gcd m2 m1) + 1)) (Z.gcd m2 m1).
  Proof.
    rewrite /lor_shift. case: (Z_lt_le_dec 0 (Z.gcd m2 m1)) => H.
    - rewrite /log2_nat_positive Z2Nat.inj_add;
        [exact: Z.log2_nonneg | done | by rewrite Nat.add_1_r].
    - by rewrite (Z.log2_nonpos _ H).
  Qed.

  Lemma lor_shift_pos (m2 m1 : Z) : 0 < pow2_nat (lor_shift m2 m1).
  Proof. exact: pow2_nat_pos. Qed.

  Lemma lor_shift_divides_l (m2 m1 : Z) : (pow2_nat (lor_shift m2 m1) | m2).
  Proof.
    rewrite lor_shift_E.
    apply: (Z.divide_trans _ (Z.gcd m2 m1) _);
      [apply: v2_fuel_divides; exact: Z.gcd_nonneg | exact: Z.gcd_divide_l].
  Qed.

  Lemma lor_shift_divides_r (m2 m1 : Z) : (pow2_nat (lor_shift m2 m1) | m1).
  Proof.
    rewrite lor_shift_E.
    apply: (Z.divide_trans _ (Z.gcd m2 m1) _);
      [apply: v2_fuel_divides; exact: Z.gcd_nonneg | exact: Z.gcd_divide_r].
  Qed.

End Two_adic.

(** * The three ingredients: a fixed low part, and the two affine maps. *)

Section Split_tools.

  (** What a congruence actually gives: every element has the same residue
      modulo any divisor of the modulus. This is the only use made of the
      congruence component, and the reason the odd part contributes nothing. *)
  Lemma cong_mod_const (r m : Z) (Hm : 0 <= m) (t x : Z) : 0 < t -> (t | m) ->
    x ∈ γ[cong_ad] (mk_cong r m Hm) -> x mod t = r mod t.
  Proof.
    move=> Ht Hdm Hx.
    have Hd : (t | x - r) by apply: (Z.divide_trans _ m) => //; move: Hx; unfold_set.
    move: Hd => [z Hz].
    have -> : x = r + z * t by lia.
    rewrite Z.mod_add; lia.
  Qed.

  (** The split identity, for any [op] whose two halves are independent across a
      power-of-two cut. [Z.lor], [Z.land] and [Z.lxor] all are, for every sign,
      since their [div] / [mod] halves go through [Z.land_ones]. Stated over the
      two halves rather than over [op] itself because that is what the operands'
      congruences supply: the low half is a constant once [2^k] divides both
      moduli. *)
  Lemma op_split_shift (op : Z -> Z -> Z)
    (Hdiv : forall n x y, 0 <= n -> (op x y) / 2^n = op (x / 2^n) (y / 2^n))
    (Hmod : forall n x y, 0 <= n -> (op x y) mod 2^n = op (x mod 2^n) (y mod 2^n))
    (k x y : Z) : 0 <= k ->
    op x y = 2^k * op (x / 2^k) (y / 2^k) + op (x mod 2^k) (y mod 2^k).
  Proof.
    move=> Hk.
    have Hp : 0 < 2^k by apply: Z.pow_pos_nonneg; lia.
    have := Z.div_mod (op x y) (2^k) ltac:(lia).
    rewrite (Hdiv k x y Hk) (Hmod k x y Hk). lia.
  Qed.

  Lemma lor_split_shift (k x y : Z) : 0 <= k ->
    Z.lor x y
    = 2^k * Z.lor (x / 2^k) (y / 2^k) + Z.lor (x mod 2^k) (y mod 2^k).
  Proof. exact: (op_split_shift Z.lor lor_div_pow2 lor_mod_pow2). Qed.

  Lemma lxor_split_shift (k x y : Z) : 0 <= k ->
    Z.lxor x y
    = 2^k * Z.lxor (x / 2^k) (y / 2^k) + Z.lxor (x mod 2^k) (y mod 2^k).
  Proof. exact: (op_split_shift Z.lxor lxor_div_pow2 lxor_mod_pow2). Qed.

  Lemma itv_shiftr_sound (k : nat) (i : interval) (x : Z) :
    x ∈ γ[itv] i -> x / pow2_nat k ∈ γ[itv] (itv_shiftr k i).
  Proof.
    move=> Hx. rewrite /itv_shiftr /bound_shiftr.
    case: i Hx => [[|l] [|h]] Hx /=.
    - by unfold_set.
    - have Hh := gamma_itv_high WithTop.Top h x Hx.
      have Hp : 0 < pow2_nat k := pow2_nat_pos k.
      rewrite !shiftr_nat_div.
      have := Z.div_le_mono _ _ _ Hp Hh. unfold_set; simpl; lia.
    - have Hl := gamma_itv_low l WithTop.Top x Hx.
      have Hp : 0 < pow2_nat k := pow2_nat_pos k.
      rewrite !shiftr_nat_div.
      have := Z.div_le_mono _ _ _ Hp Hl. unfold_set; simpl; lia.
    - have Hl := gamma_itv_low l (WithTop.NotTop h) x Hx.
      have Hh := gamma_itv_high (WithTop.NotTop l) h x Hx.
      have Hp : 0 < pow2_nat k := pow2_nat_pos k.
      rewrite !shiftr_nat_div.
      have := Z.div_le_mono _ _ _ Hp Hl.
      have := Z.div_le_mono _ _ _ Hp Hh. unfold_set; simpl; lia.
  Qed.

  Lemma itv_scale_sound (t c : Z) (i : interval) (z : Z) :
    0 < t -> z ∈ γ[itv] i -> t * z + c ∈ γ[itv] (itv_scale t c i).
  Proof.
    move=> Ht Hz. rewrite /itv_scale.
    case: i Hz => [[|l] [|h]] Hz /=.
    - by unfold_set.
    - have Hh := gamma_itv_high WithTop.Top h z Hz. unfold_set; simpl; nia.
    - have Hl := gamma_itv_low l WithTop.Top z Hz. unfold_set; simpl; nia.
    - have Hl := gamma_itv_low l (WithTop.NotTop h) z Hz.
      have Hh := gamma_itv_high (WithTop.NotTop l) h z Hz.
      unfold_set; simpl; nia.
  Qed.

End Split_tools.

(** * Soundness, once for every operation that splits at a power of two.

    [bitop_raw] is the theory-side generic of [lor_raw] and [lxor_raw]. The
    extracted file keeps one flat definition per operation — a functional
    argument there would put a closure call in the transfer function — and
    [lor_rawE] / [lxor_rawE] say the two agree by conversion. *)

Section Bitop_generic.

  Definition bitop_raw (op : Z -> Z -> Z)
      (iop : interval -> interval -> interval)
      (a2 a1 : ZIntervalCongruence.t) : ZIntervalCongruence.t :=
    let (i2, c2) := a2 in
    let (i1, c1) := a1 in
    let (r2, m2) := `c2 in
    let (r1, m1) := `c1 in
    let t := pow2_nat (lor_shift m2 m1) in
    let c := op (mod_positive r2 t (pow2_nat_pos (lor_shift m2 m1)))
                (mod_positive r1 t (pow2_nat_pos (lor_shift m2 m1))) in
    (itv_scale t c (iop (itv_shiftr (lor_shift m2 m1) i2)
                        (itv_shiftr (lor_shift m2 m1) i1)),
     mk_cong c t (pow2_nat_nonneg (lor_shift m2 m1))).

  Lemma lor_rawE : lor_raw = bitop_raw Z.lor interval_lor.
  Proof using. by []. Qed.

  Lemma lxor_rawE : lxor_raw = bitop_raw Z.lxor interval_lxor.
  Proof using. by []. Qed.

End Bitop_generic.

Section Bitop_sound.

  Variables (op : Z -> Z -> Z) (iop : interval -> interval -> interval).
  Hypothesis Hdiv : forall n x y, 0 <= n -> (op x y) / 2^n = op (x / 2^n) (y / 2^n).
  Hypothesis Hmod : forall n x y, 0 <= n -> (op x y) mod 2^n = op (x mod 2^n) (y mod 2^n).
  Hypothesis Hiop : binary_overapproximation itv itv itv iop
                      (collecting_binary_forward op).

  Lemma bitop_raw_sound :
    binary_overapproximation rawzic rawzic rawzic (bitop_raw op iop)
      (collecting_binary_forward op).
  Proof using Hdiv Hiop Hmod iop op.
    move=> [i2 [[r2 m2] Hm2ge]] [i1 [[r1 m1] Hm1ge]] c0 [d2 [d1 [Hd2 [Hd1 Hc0]]]].
    have [Hd2i Hd2c] := Hd2. have [Hd1i Hd1c] := Hd1.
    have Hk : 0 <= Z.of_nat (lor_shift m2 m1) := Nat2Z.is_nonneg _.
    have Ht := lor_shift_pos m2 m1.
    set t := pow2_nat (lor_shift m2 m1) in Ht *.
    rewrite /mod_positive.
    set c := op (r2 mod t) (r1 mod t).
    have Hm2 : d2 mod t = r2 mod t
      by apply: (cong_mod_const r2 m2 Hm2ge) => //; exact: lor_shift_divides_l.
    have Hm1 : d1 mod t = r1 mod t
      by apply: (cong_mod_const r1 m1 Hm1ge) => //; exact: lor_shift_divides_r.
    have Hsplit : op d2 d1 = t * op (d2 / t) (d1 / t) + c
      by rewrite /c -Hm2 -Hm1; exact: (op_split_shift op Hdiv Hmod (Z.of_nat (lor_shift m2 m1)) d2 d1 Hk).
    have Hval : c0 = t * op (d2 / t) (d1 / t) + c by rewrite -Hc0.
    (* the shifted high halves land in the shifted intervals *)
    have Hhigh : op (d2 / t) (d1 / t)
                 ∈ γ[itv] (iop (itv_shiftr (lor_shift m2 m1) i2)
                                        (itv_shiftr (lor_shift m2 m1) i1)).
    { apply: (Hiop (itv_shiftr (lor_shift m2 m1) i2)
                                 (itv_shiftr (lor_shift m2 m1) i1)).
      exists (d2 / t), (d1 / t).
      split; first exact: itv_shiftr_sound.
      split; first exact: itv_shiftr_sound.
      done. }
    have Hitv : c0 ∈ γ[itv]
        (itv_scale t c (iop (itv_shiftr (lor_shift m2 m1) i2)
                                     (itv_shiftr (lor_shift m2 m1) i1)))
      by rewrite Hval; apply: itv_scale_sound.
    (* the low part is exactly [c], so the result is [c] modulo [t] *)
    have Hlow : c0 - c = op (d2 / t) (d1 / t) * t by rewrite Hval; ring.
    have Hcong : c0 ∈ γ[cong_ad] (mk_cong c t (pow2_nat_nonneg (lor_shift m2 m1)))
      by exists (op (d2 / t) (d1 / t)).
    by split.
  Qed.

End Bitop_sound.

Lemma lor_raw_sound :
  binary_overapproximation rawzic rawzic rawzic lor_raw
    (collecting_binary_forward Z.lor).
Proof.
  rewrite lor_rawE.
  exact: (bitop_raw_sound Z.lor interval_lor lor_div_pow2 lor_mod_pow2
            interval_lor_sound).
Qed.

Lemma lxor_raw_sound :
  binary_overapproximation rawzic rawzic rawzic lxor_raw
    (collecting_binary_forward Z.lxor).
Proof.
  rewrite lxor_rawE.
  exact: (bitop_raw_sound Z.lxor interval_lxor lxor_div_pow2 lxor_mod_pow2
            interval_lxor_sound).
Qed.

(** * [Z.land] by De Morgan, on the product.

    Same reduction as [interval_land]: [Z.lnot] is an exact and unconditional
    transfer function on *both* components, so conjugating [lor_raw] by it is
    sound with no extra hypotheses — and needs no separate treatment of the
    congruence, since complementing leaves the modulus alone. *)

Section Land_sound.

  Lemma cong_lnot_sound (cc : zcongruence) (x : Z) :
    x ∈ γ[cong_ad] cc -> Z.lnot x ∈ γ[cong_ad] (cong_lnot cc).
  Proof.
    case: cc => [[r m] Hm] Hx. move: Hx; unfold_set => -[z Hz].
    exists (- z). rewrite !Zlnot_alt. lia.
  Qed.

  Lemma zic_lnot_sound (a : rawzic) (x : Z) :
    x ∈ γ[rawzic] a -> Z.lnot x ∈ γ[rawzic] (zic_lnot a).
  Proof.
    case: a => [i cc] [Hi Hc]. split.
    - apply/gamma_lnot_iff. by rewrite Zlnot_involutive.
    - exact: cong_lnot_sound.
  Qed.

  Lemma land_as_lnot_lor (x y : Z) :
    Z.land x y = Z.lnot (Z.lor (Z.lnot x) (Z.lnot y)).
  Proof. by rewrite -lnot_land Zlnot_involutive. Qed.

  Lemma land_raw_sound :
    binary_overapproximation rawzic rawzic rawzic land_raw
      (collecting_binary_forward Z.land).
  Proof.
    move=> a2 a1 c0 [d2 [d1 [Hd2 [Hd1 Hc0]]]].
    have Hmem : Z.lor (Z.lnot d2) (Z.lnot d1)
                ∈ γ[rawzic] (lor_raw (zic_lnot a2) (zic_lnot a1)).
    { apply: (lor_raw_sound (zic_lnot a2) (zic_lnot a1)).
      exists (Z.lnot d2), (Z.lnot d1).
      split; first exact: zic_lnot_sound.
      split; first exact: zic_lnot_sound.
      done. }
    have Hfin := zic_lnot_sound _ _ Hmem.
    rewrite /land_raw -Hc0 land_as_lnot_lor. exact: Hfin.
  Qed.

End Land_sound.

(** * The affine change of variables, at the α level.

    [z |-> t*z + d] with [t > 0] is a strictly increasing bijection of [Z] onto
    its image, so it carries a best abstraction to a best abstraction. This is
    the step that turns "[interval_lor] is best on the shifted halves" into
    "[lor_raw]'s interval component is best on the original operands", and it is
    the only thing the aligned case needs beyond what is already proved. *)

Section Affine.

  Definition scale_set (t d : Z) (S : ℘ Z) : ℘ Z :=
    {[ z | exists w, w ∈ S /\ z = t * w + d ]}.

  Lemma scale_set_mem (t d : Z) (S : ℘ Z) (w : Z) :
    w ∈ S -> t * w + d ∈ scale_set t d S.
  Proof. move=> Hw. unfold_set. by exists w. Qed.

  Lemma lubtop_scale (t d : Z) (b : lubtop) (S : ℘ Z) :
    0 < t -> IsAlpha (A:=lubtop) b S ->
    IsAlpha (A:=lubtop) (bound_scale t d b) (scale_set t d S).
  Proof.
    move=> Ht. case: b => [|h] /=.
    - rewrite -!lubtop_strong_α_iff /= => Hnn M Hn.
      apply: (Hnn (Z.max 0 (M - d))) => -[w [Hw Hlt]].
      apply: Hn. exists (t * w + d). split; first exact: scale_set_mem. nia.
    - move=> Hb.
      have [Hub Hlub] := IsAlpha_lubtop_NotTop_is_lub Z.le h S Hb.
      rewrite -lubtop_strong_α_iff /=. constructor.
      + move=> z; unfold_set => -[w [Hw ->]]. have := Hub w Hw. nia.
      + move=> g Hg.
        have Hs : forall w, w ∈ S -> w <= (g - d) / t.
        { move=> w Hw. apply: Z.div_le_lower_bound => //.
          have := Hg (t * w + d) (scale_set_mem t d S w Hw). lia. }
        have Hh := Hlub _ Hs.
        have := Z.mul_div_le (g - d) t Ht. nia.
  Qed.

  Lemma glbtop_scale (t d : Z) (b : glbtop) (S : ℘ Z) :
    0 < t -> IsAlpha (A:=glbtop) b S ->
    IsAlpha (A:=glbtop) (bound_scale t d b) (scale_set t d S).
  Proof.
    move=> Ht. case: b => [|l] /=.
    - move=> Hb. apply: glbtop_top_of_unbounded_nn => M Hn.
      apply: (is_alpha_glbtop_top_nn S (Z.min 0 (M - d)) Hb) => -[w [Hw Hlt]].
      apply: Hn. exists (t * w + d). split; first exact: scale_set_mem. nia.
    - move=> Hb.
      have [Hlb Hgr] := IsAlpha_glbtop_NotTop_is_glb Z.le l S Hb.
      apply (weak_α_relation_spec (WeakAlphaRelation:=is_alpha_glbtop)).
      constructor.
      + move=> z; unfold_set => -[w [Hw ->]]. have := Hlb w Hw. nia.
      + move=> g Hg.
        (* the ceiling of (g-d)/t is a lower bound of S, hence at most l *)
        have Hs : forall w, w ∈ S -> - ((d - g) / t) <= w.
        { move=> w Hw.
          have Hle : t * (- w) <= d - g
            by have := Hg (t * w + d) (scale_set_mem t d S w Hw); lia.
          have := Z.div_le_lower_bound (d - g) t (- w) Ht Hle. lia. }
        have Hl := Hgr _ Hs.
        have := Z.mul_div_le (d - g) t Ht. nia.
  Qed.

  Lemma itv_scale_alpha (t d : Z) (i : interval) (S : ℘ Z) :
    0 < t -> IsAlpha (A:=itv) i S ->
    IsAlpha (A:=itv) (itv_scale t d i) (scale_set t d S).
  Proof.
    move=> Ht /is_alpha_itv_split [Hlo Hhi].
    apply/is_alpha_itv_split. split; simpl;
      [exact: glbtop_scale | exact: lubtop_scale].
  Qed.

End Affine.

(** * The aligned case: [lor_raw]'s interval component is best.

    This is the analogue of [QuotTheory.quot_itv_envelope_alpha], but it cannot
    be proved the same way and the difference is worth stating. That proof works
    because [interval_quot]'s quadrant lemmas are *α-complete*: they quantify
    over arbitrary operand sets, so feeding them the product's γ — smaller than
    the interval hull abstracting it — still yields the best abstraction. No such
    lemma exists for [Z.lor], and none can
    ([interval_lor_no_alpha_complete_transfer]). So the congruence cannot tighten
    the answer by being fed to a stronger lemma; it tightens it by changing what
    [interval_lor] is *applied to*, and that change of variables is an
    isomorphism onto the operand exactly when the modulus is the whole [2^k].
    Hence the hypothesis, and hence (measured, §8 of the todo) 100% bestness
    here against 90.9% in general. *)

Section Aligned.

  Lemma v2_fuel_pow2 (n : nat) : forall k, 0 <= k -> k < Z.of_nat n ->
    Z.of_nat (v2_fuel n (2^k)) = k.
  Proof.
    elim: n => [|n IH] k Hk Hlt; first by move: Hlt => /=; lia.
    cbn [v2_fuel].
    case: (Z.eq_dec k 0) => [->|Hne]; first by rewrite Z.pow_0_r.
    have Hk2 : 2 * 2^(k-1) = 2^k.
    { have := pow2_succ (k-1) ltac:(lia).
      have -> : k - 1 + 1 = k by lia. lia. }
    have Hev : Z.even (2^k) = true by apply/Z.even_spec; exists (2^(k-1)); lia.
    have Hhalf : Z.div2 (2^k) = 2^(k-1).
    { have -> : 2^k = 2^(k-1) * 2 by lia.
      by rewrite Z.div2_div Z.div_mul. }
    have HIH : Z.of_nat (v2_fuel n (2^(k-1))) = k - 1.
    { apply: IH; first lia. move: Hlt. rewrite Nat2Z.inj_succ. lia. }
    rewrite Hev Hhalf. rewrite Nat2Z.inj_succ. lia.
  Qed.

  Lemma lor_shift_pow2 (k : Z) : 0 <= k -> lor_shift (2^k) (2^k) = Z.to_nat k.
  Proof.
    move=> Hk. rewrite lor_shift_E.
    have Hnn : 0 <= 2^k by apply: Z.pow_nonneg; lia.
    have Hg : Z.gcd (2^k) (2^k) = 2^k by rewrite Z.gcd_diag Z.abs_eq.
    rewrite Hg Z.log2_pow2 //.
    have Hv : Z.of_nat (v2_fuel (Z.to_nat (k + 1)) (2^k)) = k.
    { apply: (v2_fuel_pow2 (Z.to_nat (k + 1)) k Hk). rewrite Z2Nat.id; lia. }
    exact: (Nat2Z.inj _ _ (eq_trans Hv (eq_sym (Z2Nat.id k Hk)))).
  Qed.

  Lemma div_mod_affine (M u rr : Z) : 0 < M -> 0 <= rr < M ->
    (M * u + rr) / M = u /\ (M * u + rr) mod M = rr.
  Proof.
    move=> HM Hrr. have HMne : M <> 0 by lia. split.
    - have -> : M * u + rr = u * M + rr by ring.
      rewrite Z.div_add_l // Z.div_small //. lia.
    - have -> : M * u + rr = rr + u * M by ring.
      rewrite Z.mod_add // Z.mod_small //.
  Qed.

  (** With both bounds sitting on the congruence class — which is exactly what
      [reduce] delivers — the operand *is* the affine image of the shifted
      interval. Both inclusions matter: [⊆] is soundness, [⊇] is what makes the
      abstraction of the shifted problem tight rather than merely sound. *)
  Lemma gamma_aligned (i : interval) (r : Z) (k : nat) :
    bound_reduced r (pow2_nat k) (fst i) -> bound_reduced r (pow2_nat k) (snd i) ->
    γ[rawzic] (i, mk_cong r (pow2_nat k) (pow2_nat_nonneg k))
      ⊆⊇ scale_set (pow2_nat k) (r mod pow2_nat k) (γ[itv] (itv_shiftr k i)).
  Proof.
    move=> Hlo Hhi.
    set M := pow2_nat k.
    have HM : 0 < M by rewrite /M; exact: pow2_nat_pos.
    have HMge : 0 <= M by rewrite /M; exact: pow2_nat_nonneg.
    have Hrb : 0 <= r mod M < M by apply: Z.mod_pos_bound; lia.
    have Hmodof : forall v : Z, (M | v - r) -> v mod M = r mod M.
    { move=> v Hv. apply: (cong_mod_const r M HMge) => //. exact: Z.divide_refl. }
    split=> z.
    - move=> [Hzi Hzc].
      have Hmod : z mod M = r mod M by apply: Hmodof; move: Hzc; unfold_set.
      unfold_set. exists (z / M). split; first exact: itv_shiftr_sound.
      have := Z.div_mod z M ltac:(lia). lia.
    - unfold_set => -[w [Hw Hz]].
      have Hr := Z.div_mod r M ltac:(lia).
      split; last by exists (w - r / M); lia.
      move: Hlo Hhi Hw. rewrite /bound_reduced /itv_shiftr /bound_shiftr.
      case: i => [[|l] [|h]] /= Hlo Hhi Hw.
      + by unfold_set.
      + have Hhm := Hmodof h Hhi. have := Z.div_mod h M ltac:(lia).
        move: Hw; rewrite !shiftr_nat_div -/M; unfold_set; simpl => -[_ Hwh].
        unfold_set; simpl; nia.
      + have Hlm := Hmodof l Hlo. have := Z.div_mod l M ltac:(lia).
        move: Hw; rewrite !shiftr_nat_div -/M; unfold_set; simpl => -[Hwl _].
        unfold_set; simpl; nia.
      + have Hlm := Hmodof l Hlo. have Hhm := Hmodof h Hhi.
        have := Z.div_mod l M ltac:(lia). have := Z.div_mod h M ltac:(lia).
        move: Hw; rewrite !shiftr_nat_div -/M; unfold_set; simpl => -[Hwl Hwh].
        unfold_set; simpl; nia.
  Qed.

  Lemma collecting_aligned_gen (op : Z -> Z -> Z)
    (Hdiv : forall n x y, 0 <= n -> (op x y) / 2^n = op (x / 2^n) (y / 2^n))
    (Hmod : forall n x y, 0 <= n -> (op x y) mod 2^n = op (x mod 2^n) (y mod 2^n))
    (i2 i1 : interval) (r2 r1 : Z) (k : nat) :
    bound_reduced r2 (pow2_nat k) (fst i2) -> bound_reduced r2 (pow2_nat k) (snd i2) ->
    bound_reduced r1 (pow2_nat k) (fst i1) -> bound_reduced r1 (pow2_nat k) (snd i1) ->
    collecting_binary_forward op
      (γ[rawzic] (i2, mk_cong r2 (pow2_nat k) (pow2_nat_nonneg k)))
      (γ[rawzic] (i1, mk_cong r1 (pow2_nat k) (pow2_nat_nonneg k)))
    ⊆⊇ scale_set (pow2_nat k) (op (r2 mod pow2_nat k) (r1 mod pow2_nat k))
         (collecting_binary_forward op
            (γ[itv] (itv_shiftr k i2)) (γ[itv] (itv_shiftr k i1))).
  Proof.
    move=> H2l H2h H1l H1h.
    set M := pow2_nat k.
    have HM : 0 < M by rewrite /M; exact: pow2_nat_pos.
    have Hb2 : 0 <= r2 mod M < M by apply: Z.mod_pos_bound; lia.
    have Hb1 : 0 <= r1 mod M < M by apply: Z.mod_pos_bound; lia.
    have [A2 B2] := gamma_aligned i2 r2 k H2l H2h.
    have [A1 B1] := gamma_aligned i1 r1 k H1l H1h.
    split=> z.
    - unfold_set => -[x [y [Hx [Hy Hz]]]].
      move: (A2 x Hx); unfold_set => -[u [Hu Hxu]].
      move: (A1 y Hy); unfold_set => -[v [Hv Hyv]].
      have [Hxd Hxm] := div_mod_affine M u (r2 mod M) HM Hb2.
      have [Hyd Hym] := div_mod_affine M v (r1 mod M) HM Hb1.
      rewrite -Hxu in Hxd Hxm. rewrite -Hyv in Hyd Hym.
      exists (op u v). split; first by exists u, v.
      rewrite -Hz (op_split_shift op Hdiv Hmod (Z.of_nat k) x y (Nat2Z.is_nonneg k))
              Hxd Hxm Hyd Hym. reflexivity.
    - unfold_set => -[w [[u [v [Hu [Hv Hw]]]] Hz]].
      exists (M * u + r2 mod M), (M * v + r1 mod M).
      split; first by apply: B2; unfold_set; exists u.
      split; first by apply: B1; unfold_set; exists v.
      have [Hxd Hxm] := div_mod_affine M u (r2 mod M) HM Hb2.
      have [Hyd Hym] := div_mod_affine M v (r1 mod M) HM Hb1.
      rewrite /M /pow2_nat in Hxd Hxm Hyd Hym *.
      rewrite (op_split_shift op Hdiv Hmod (Z.of_nat k) _ _ (Nat2Z.is_nonneg k)).
      rewrite Hxd Hxm Hyd Hym Hw -Hz. lia.
  Qed.

  Lemma collecting_aligned (i2 i1 : interval) (r2 r1 : Z) (k : nat) :
    bound_reduced r2 (pow2_nat k) (fst i2) -> bound_reduced r2 (pow2_nat k) (snd i2) ->
    bound_reduced r1 (pow2_nat k) (fst i1) -> bound_reduced r1 (pow2_nat k) (snd i1) ->
    collecting_binary_forward Z.lor
      (γ[rawzic] (i2, mk_cong r2 (pow2_nat k) (pow2_nat_nonneg k)))
      (γ[rawzic] (i1, mk_cong r1 (pow2_nat k) (pow2_nat_nonneg k)))
    ⊆⊇ scale_set (pow2_nat k) (Z.lor (r2 mod pow2_nat k) (r1 mod pow2_nat k))
         (collecting_binary_forward Z.lor
            (γ[itv] (itv_shiftr k i2)) (γ[itv] (itv_shiftr k i1))).
  Proof. exact: (collecting_aligned_gen Z.lor lor_div_pow2 lor_mod_pow2). Qed.

  Lemma nb_itv_shiftr (k : nat) (i : interval) :
    non_bottom i -> non_bottom (itv_shiftr k i).
  Proof.
    rewrite /itv_shiftr /bound_shiftr. case: i => [[|l] [|h]] //= Hnb.
    rewrite !shiftr_nat_div. exact: (Z.div_le_mono _ _ _ (pow2_nat_pos k)).
  Qed.

  Lemma bound_reduced_divide (r m t : Z) (b : WithTop.with_top Z) :
    (t | m) -> bound_reduced r m b -> bound_reduced r t b.
  Proof. case: b => [|v] //= Hd Hb. exact: (Z.divide_trans _ m). Qed.

  (** The general statement, for *any* reduced pair: [lor_raw]'s interval
      component is the best interval abstraction of the collecting set over the
      operands relaxed to their common 2-power congruence. Discarding the odd
      part of the modulus is the only gap between this and true bestness, and it
      is deliberate — exploiting it needs enumeration (§6/§12 of the todo). *)
  Theorem bitop_raw_itv_best_gen (op : Z -> Z -> Z)
    (iop : interval -> interval -> interval)
    (Hdiv : forall n x y, 0 <= n -> (op x y) / 2^n = op (x / 2^n) (y / 2^n))
    (Hmod : forall n x y, 0 <= n -> (op x y) mod 2^n = op (x mod 2^n) (y mod 2^n))
    (Hialpha : forall j2 j1 : interval, non_bottom j2 -> non_bottom j1 ->
       IsAlpha (A:=itv) (iop j2 j1)
         (collecting_binary_forward op (γ[itv] j2) (γ[itv] j1)))
    (i2 i1 : interval) (r2 r1 m2 m1 : Z)
    (H2ge : 0 <= m2) (H1ge : 0 <= m1) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 m2 (fst i2) -> bound_reduced r2 m2 (snd i2) ->
    bound_reduced r1 m1 (fst i1) -> bound_reduced r1 m1 (snd i1) ->
    BestAbstraction (A:=itv)
      (fst (bitop_raw op iop (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge)))
      (collecting_binary_forward op
         (γ[rawzic] (i2, mk_cong r2 (pow2_nat (lor_shift m2 m1))
                           (pow2_nat_nonneg (lor_shift m2 m1))))
         (γ[rawzic] (i1, mk_cong r1 (pow2_nat (lor_shift m2 m1))
                           (pow2_nat_nonneg (lor_shift m2 m1))))).
  Proof.
    move=> Hnb2 Hnb1 H2l H2h H1l H1h.
    apply/is_alpha_iff_best_abstraction.
    have Hk : 0 <= Z.of_nat (lor_shift m2 m1) := Nat2Z.is_nonneg _.
    have HM := lor_shift_pos m2 m1.
    have D2 := lor_shift_divides_l m2 m1.
    have D1 := lor_shift_divides_r m2 m1.
    have K2l := bound_reduced_divide r2 m2 _ _ D2 H2l.
    have K2h := bound_reduced_divide r2 m2 _ _ D2 H2h.
    have K1l := bound_reduced_divide r1 m1 _ _ D1 H1l.
    have K1h := bound_reduced_divide r1 m1 _ _ D1 H1h.
    set k := Z.of_nat (lor_shift m2 m1) in Hk HM K2l K2h K1l K1h *.
    have Hraw : fst (bitop_raw op iop (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge))
                = itv_scale (2^k) (op (r2 mod 2^k) (r1 mod 2^k))
                    (iop (itv_shiftr (lor_shift m2 m1) i2)
                                  (itv_shiftr (lor_shift m2 m1) i1))
      by rewrite /k /pow2_nat.
    have Hbase := Hialpha _ _ (nb_itv_shiftr (lor_shift m2 m1) i2 Hnb2)
                                        (nb_itv_shiftr (lor_shift m2 m1) i1 Hnb1).
    have Hscaled :=
      itv_scale_alpha (2^k) (op (r2 mod 2^k) (r1 mod 2^k)) _ _ HM Hbase.
    have [Hfwd Hbwd] := collecting_aligned_gen op Hdiv Hmod i2 i1 r2 r1 (lor_shift m2 m1) K2l K2h K1l K1h.
    rewrite Hraw.
    exact: (is_alpha_set_equiv _ _ _ (conj Hbwd Hfwd) Hscaled).
  Qed.

  (** The [Z.lor] instance keeps the original name and statement: it is what
      [lor_raw_itv_best], [lor_raw_itv_refines] and the API comment are stated
      through. *)
  Theorem lor_raw_itv_best_gen (i2 i1 : interval) (r2 r1 m2 m1 : Z)
    (H2ge : 0 <= m2) (H1ge : 0 <= m1) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 m2 (fst i2) -> bound_reduced r2 m2 (snd i2) ->
    bound_reduced r1 m1 (fst i1) -> bound_reduced r1 m1 (snd i1) ->
    BestAbstraction (A:=itv)
      (fst (lor_raw (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge)))
      (collecting_binary_forward Z.lor
         (γ[rawzic] (i2, mk_cong r2 (pow2_nat (lor_shift m2 m1))
                           (pow2_nat_nonneg (lor_shift m2 m1))))
         (γ[rawzic] (i1, mk_cong r1 (pow2_nat (lor_shift m2 m1))
                           (pow2_nat_nonneg (lor_shift m2 m1))))).
  Proof.
    rewrite lor_rawE.
    exact: (bitop_raw_itv_best_gen Z.lor interval_lor lor_div_pow2 lor_mod_pow2
              interval_lor_alpha).
  Qed.

  Theorem lxor_raw_itv_best_gen (i2 i1 : interval) (r2 r1 m2 m1 : Z)
    (H2ge : 0 <= m2) (H1ge : 0 <= m1) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 m2 (fst i2) -> bound_reduced r2 m2 (snd i2) ->
    bound_reduced r1 m1 (fst i1) -> bound_reduced r1 m1 (snd i1) ->
    BestAbstraction (A:=itv)
      (fst (lxor_raw (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge)))
      (collecting_binary_forward Z.lxor
         (γ[rawzic] (i2, mk_cong r2 (pow2_nat (lor_shift m2 m1))
                           (pow2_nat_nonneg (lor_shift m2 m1))))
         (γ[rawzic] (i1, mk_cong r1 (pow2_nat (lor_shift m2 m1))
                           (pow2_nat_nonneg (lor_shift m2 m1))))).
  Proof.
    rewrite lxor_rawE.
    exact: (bitop_raw_itv_best_gen Z.lxor interval_lxor lxor_div_pow2
              lxor_mod_pow2 interval_lxor_alpha).
  Qed.

  (** The aligned case: when the whole modulus is the [2^k], the relaxation is
      the identity. This is the analogue of
      [QuotTheory.quot_itv_envelope_alpha]. *)
  Corollary lor_raw_itv_best (i2 i1 : interval) (r2 r1 : Z) (n : nat) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 (pow2_nat n) (fst i2) -> bound_reduced r2 (pow2_nat n) (snd i2) ->
    bound_reduced r1 (pow2_nat n) (fst i1) -> bound_reduced r1 (pow2_nat n) (snd i1) ->
    BestAbstraction (A:=itv)
      (fst (lor_raw (i2, mk_cong r2 (pow2_nat n) (pow2_nat_nonneg n))
                    (i1, mk_cong r1 (pow2_nat n) (pow2_nat_nonneg n))))
      (collecting_binary_forward Z.lor
         (γ[rawzic] (i2, mk_cong r2 (pow2_nat n) (pow2_nat_nonneg n)))
         (γ[rawzic] (i1, mk_cong r1 (pow2_nat n) (pow2_nat_nonneg n)))).
  Proof.
    move=> Hnb2 Hnb1 H2l H2h H1l H1h.
    have H := lor_raw_itv_best_gen i2 i1 r2 r1 (pow2_nat n) (pow2_nat n)
                (pow2_nat_nonneg n) (pow2_nat_nonneg n) Hnb2 Hnb1 H2l H2h H1l H1h.
    rewrite /pow2_nat in H.
    rewrite (lor_shift_pow2 (Z.of_nat n) (Nat2Z.is_nonneg n)) in H.
    rewrite Nat2Z.id in H.
    exact: H.
  Qed.

  Corollary lxor_raw_itv_best (i2 i1 : interval) (r2 r1 : Z) (n : nat) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 (pow2_nat n) (fst i2) -> bound_reduced r2 (pow2_nat n) (snd i2) ->
    bound_reduced r1 (pow2_nat n) (fst i1) -> bound_reduced r1 (pow2_nat n) (snd i1) ->
    BestAbstraction (A:=itv)
      (fst (lxor_raw (i2, mk_cong r2 (pow2_nat n) (pow2_nat_nonneg n))
                     (i1, mk_cong r1 (pow2_nat n) (pow2_nat_nonneg n))))
      (collecting_binary_forward Z.lxor
         (γ[rawzic] (i2, mk_cong r2 (pow2_nat n) (pow2_nat_nonneg n)))
         (γ[rawzic] (i1, mk_cong r1 (pow2_nat n) (pow2_nat_nonneg n)))).
  Proof.
    move=> Hnb2 Hnb1 H2l H2h H1l H1h.
    have H := lxor_raw_itv_best_gen i2 i1 r2 r1 (pow2_nat n) (pow2_nat n)
                (pow2_nat_nonneg n) (pow2_nat_nonneg n) Hnb2 Hnb1 H2l H2h H1l H1h.
    rewrite /pow2_nat in H.
    rewrite (lor_shift_pow2 (Z.of_nat n) (Nat2Z.is_nonneg n)) in H.
    rewrite Nat2Z.id in H.
    exact: H.
  Qed.

  (** ** No precision loss against the standard reduced product.

      [lor_raw]'s interval component refines what component-wise would return —
      [interval_lor] on the interval components alone — on every reduced input,
      whatever the moduli. Immediate from the theorem above: the relaxed
      collecting set sits inside the plain interval one, [interval_lor]
      over-approximates the latter, and a best abstraction is below every
      over-approximation of its own set.

      Note this is a refinement against *any* sound interval answer for the
      unrestricted operands, not just against [interval_lor] — so a future
      sharper interval rule cannot overtake it either.

      The reducedness hypotheses are not decoration: without them the shift can
      genuinely widen. [([2,5], (3,4))] has [itv_shiftr 4 = [0,1]], which scales
      back to [[3,7]] — wider than [[2,5]] — because the floor division invents
      a high part the operand never had. *)
  Corollary lor_raw_itv_refines (i2 i1 : interval) (r2 r1 m2 m1 : Z)
    (H2ge : 0 <= m2) (H1ge : 0 <= m1) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 m2 (fst i2) -> bound_reduced r2 m2 (snd i2) ->
    bound_reduced r1 m1 (fst i1) -> bound_reduced r1 m1 (snd i1) ->
    forall j : interval,
      (forall z, z ∈ collecting_binary_forward Z.lor (γ[itv] i2) (γ[itv] i1) ->
                 z ∈ γ[itv] j) ->
      fst (lor_raw (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge)) ⊑[itv] j.
  Proof.
    move=> Hnb2 Hnb1 H2l H2h H1l H1h j Hj.
    have Ha := lor_raw_itv_best_gen i2 i1 r2 r1 m2 m1 H2ge H1ge
                 Hnb2 Hnb1 H2l H2h H1l H1h.
    case: Ha => _ Hopt. apply: (Hopt j).
    move=> z; unfold_set => -[x [y [[Hxi _] [[Hyi _] Hz]]]].
    apply: Hj. by exists x, y.
  Qed.

  (** Same for [Z.lxor]: no sound interval answer for the *unrestricted*
      operands can beat what the split returns on reduced ones. *)
  Corollary lxor_raw_itv_refines (i2 i1 : interval) (r2 r1 m2 m1 : Z)
    (H2ge : 0 <= m2) (H1ge : 0 <= m1) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 m2 (fst i2) -> bound_reduced r2 m2 (snd i2) ->
    bound_reduced r1 m1 (fst i1) -> bound_reduced r1 m1 (snd i1) ->
    forall j : interval,
      (forall z, z ∈ collecting_binary_forward Z.lxor (γ[itv] i2) (γ[itv] i1) ->
                 z ∈ γ[itv] j) ->
      fst (lxor_raw (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge)) ⊑[itv] j.
  Proof.
    move=> Hnb2 Hnb1 H2l H2h H1l H1h j Hj.
    have Ha := lxor_raw_itv_best_gen i2 i1 r2 r1 m2 m1 H2ge H1ge
                 Hnb2 Hnb1 H2l H2h H1l H1h.
    case: Ha => _ Hopt. apply: (Hopt j).
    move=> z; unfold_set => -[x [y [[Hxi _] [[Hyi _] Hz]]]].
    apply: Hj. by exists x, y.
  Qed.

  Corollary lor_raw_itv_refines_interval_lor (i2 i1 : interval)
    (r2 r1 m2 m1 : Z) (H2ge : 0 <= m2) (H1ge : 0 <= m1) :
    non_bottom i2 -> non_bottom i1 ->
    bound_reduced r2 m2 (fst i2) -> bound_reduced r2 m2 (snd i2) ->
    bound_reduced r1 m1 (fst i1) -> bound_reduced r1 m1 (snd i1) ->
    fst (lor_raw (i2, mk_cong r2 m2 H2ge) (i1, mk_cong r1 m1 H1ge))
      ⊑[itv] interval_lor i2 i1.
  Proof.
    move=> Hnb2 Hnb1 H2l H2h H1l H1h.
    apply: lor_raw_itv_refines => // z Hz.
    exact: (interval_lor_sound i2 i1).
  Qed.


  (** ** Obligations of [reduce_nb_cong_only].

      It returns the cheap reduction and asks the caller to
      prove the cong → itv direction was going to do nothing; these are
      that proof for [lor] and [land]. [lor_raw] builds its interval with
      [itv_scale t c] at exactly the modulus [t] and residue [c] it stores,
      so both bounds sit on the class by construction — no hypothesis on
      the operands, not even the reducedness the results above assume,
      because the property is created rather than inherited. *)

  Lemma bound_scale_reduced (t c : Z) (b : WithTop.with_top Z) :
    bound_reduced c t (bound_scale t c b).
  Proof. case: b => [|z] //=. by exists z; lia. Qed.

  Theorem lor_raw_itv_reduce_id (a2 a1 : ZIntervalCongruence.t) :
    itv_reduce_from_cong_ne (fst (lor_raw a2 a1)) (snd (lor_raw a2 a1))
    = fst (lor_raw a2 a1).
  Proof.
    case: a2 => [i2 [[r2 m2] H2]]. case: a1 => [i1 [[r1 m1] H1]].
    apply/(itv_reduce_from_cong_ne_id _ _ _ _ (lor_shift_pos m2 m1)).
    by split; exact: bound_scale_reduced.
  Qed.

  Theorem lxor_raw_itv_reduce_id (a2 a1 : ZIntervalCongruence.t) :
    itv_reduce_from_cong_ne (fst (lxor_raw a2 a1)) (snd (lxor_raw a2 a1))
    = fst (lxor_raw a2 a1).
  Proof.
    case: a2 => [i2 [[r2 m2] H2]]. case: a1 => [i1 [[r1 m1] H1]].
    apply/(itv_reduce_from_cong_ne_id _ _ _ _ (lor_shift_pos m2 m1)).
    by split; exact: bound_scale_reduced.
  Qed.

  (** [Z.lnot] shifts residue and bounds by the same involution, so being
      on the class survives it. This is what carries the result to [land],
      whose [lor] is wrapped in [zic_lnot] on both sides. *)
  Lemma bound_reduced_lnot (r m : Z) (b : WithTop.with_top Z) :
    bound_reduced r m b -> bound_reduced (Z.lnot r) m (bound_lnot b).
  Proof. case: b => [|z] //= [k Hk]. exists (- k). rewrite /Z.lnot. lia. Qed.

  Theorem land_raw_itv_reduce_id (a2 a1 : ZIntervalCongruence.t) :
    itv_reduce_from_cong_ne (fst (land_raw a2 a1)) (snd (land_raw a2 a1))
    = fst (land_raw a2 a1).
  Proof.
    case: a2 => [i2 [[r2 m2] H2]]. case: a1 => [i1 [[r1 m1] H1]].
    apply/(itv_reduce_from_cong_ne_id _ _ _ _ (lor_shift_pos m2 m1)).
    by split; exact: (bound_reduced_lnot _ _ _ (bound_scale_reduced _ _ _)).
  Qed.

End Aligned.

(** * Not best in general, recorded.

    Mirrors the [Lor_notions] section of [ZInterval/BitwiseTheory.v]: the
    negative result belongs next to the code, so that the alignment hypothesis
    on [lor_raw_itv_best] is visibly necessary rather than an artefact of the
    proof.

    [γ ([1,4], 1 mod 3) = {1,4}], whose [Z.lor] image is [{1,4,5}] — best
    interval [[1,5]]. But [lor_shift 3 3 = 0], so the split degenerates to
    [interval_lor [1,4] [1,4] = [1,7]], the [7] coming from [3|4] with [3 ∉ γ].
    Recovering the [5] needs the residue carried through the bit scan (the digit
    DP of todo §4), which is deliberately out of scope: see §12 (the odd part is
    genuinely not expressible as known bits) and §14 (everything the 2-power
    part gives is subsumed once known bits exist). *)

Section Odd_not_best.

  Definition odd_operand : ZIntervalCongruence.t :=
    ((WithTop.NotTop 1, WithTop.NotTop 4), mk_cong 1 3 ltac:(lia)).

  Lemma odd_operand_gamma (x : Z) :
    x ∈ γ[rawzic] odd_operand <-> x = 1 \/ x = 4.
  Proof.
    rewrite /odd_operand. split.
    - move=> [Hi Hc].
      have Hl := gamma_itv_low 1 (WithTop.NotTop 4) x Hi.
      have Hh := gamma_itv_high (WithTop.NotTop 1) 4 x Hi.
      move: Hc; unfold_set => -[z Hz]. lia.
    - move=> Hx. split; first by unfold_set; simpl; lia.
      unfold_set. case: Hx => ->; [exists 0 | exists 1]; lia.
  Qed.

  Example lor_raw_not_best_odd :
    ~ IsAlpha (A:=itv) (fst (lor_raw odd_operand odd_operand))
        (collecting_binary_forward Z.lor
           (γ[rawzic] odd_operand) (γ[rawzic] odd_operand)).
  Proof.
    move=> H.
    have Hsub : collecting_binary_forward Z.lor
                  (γ[rawzic] odd_operand) (γ[rawzic] odd_operand)
                ⊆ γ[itv] (WithTop.NotTop 1, WithTop.NotTop 5).
    { move=> z; unfold_set => -[x [y [Hx [Hy Hz]]]].
      move/odd_operand_gamma: Hx => Hx. move/odd_operand_gamma: Hy => Hy.
      rewrite -Hz. case: Hx => ->; case: Hy => ->; unfold_set; simpl; lia. }
    have Hval : fst (lor_raw odd_operand odd_operand)
                = (WithTop.NotTop 1, WithTop.NotTop 7) by vm_compute.
    have Hle := proj1 (H (WithTop.NotTop 1, WithTop.NotTop 5)) Hsub.
    rewrite Hval in Hle. move: Hle => [_ Hhi]. simpl in Hhi. lia.
  Qed.

End Odd_not_best.
