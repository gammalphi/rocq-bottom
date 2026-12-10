open AbstractionCombination
open Quadrivalent
open ZCongruence

module Private =
 struct
  (** val cong_add : zcongruence -> zcongruence -> zcongruence **)

  let cong_add a2 a1 =
    let (r2, m2) = a2 in let (r1, m1) = a1 in ((Z.add r2 r1), (Z.gcd m2 m1))

  (** val cong_opp : zcongruence -> zcongruence **)

  let cong_opp = function
  | (r, m) -> ((Z.neg r), m)

  (** val cong_sub : zcongruence -> zcongruence -> zcongruence **)

  let cong_sub a1 a2 =
    cong_add a1 (cong_opp a2)

  (** val cong_mul : zcongruence -> zcongruence -> zcongruence **)

  let cong_mul a1 a2 =
    let (r1, m1) = a1 in
    let (r2, m2) = a2 in
    ((Z.mul r1 r2), (Z.gcd (Z.gcd (Z.mul r1 m2) (Z.mul r2 m1)) (Z.mul m1 m2)))

  (** val cong_shiftl_at : zcongruence -> Z.t -> Z.t -> zcongruence **)

  let cong_shiftl_at c2 k m1 =
    let (r2, m2) = c2 in
    ((Z.shift_left r2 (Z.to_int k)),
    (Z.shift_left
      (Z.gcd m2
        (Z.mul r2 ((fun k -> Z.pred (Z.shift_left Z.one k)) (Z.to_int m1))))
      (Z.to_int k)))

  (** val cong_shiftl_at_coarse : zcongruence -> Z.t -> zcongruence **)

  let cong_shiftl_at_coarse c2 k =
    let (r2, m2) = c2 in
    ((Z.shift_left r2 (Z.to_int k)),
    (Z.shift_left (Z.gcd m2 r2) (Z.to_int k)))

  (** val cong_shiftl_gcd : zcongruence -> zcongruence **)

  let cong_shiftl_gcd = function
  | (r2, m2) -> (Z.zero, (Z.gcd r2 m2))

  (** val cong_shiftr_at : zcongruence -> Z.t -> zcongruence **)

  let cong_shiftr_at c2 k =
    let (r2, m2) = c2 in
    let mk = Z.shift_right m2 (Z.to_int k) in
    if Z.equal (Z.shift_left mk (Z.to_int k)) m2
    then ((Z.shift_right r2 (Z.to_int k)), mk)
    else top_cong

  (** val modulus_quot : Z.t -> Z.t -> Z.t **)

  let modulus_quot m d =
    Z.abs (Z.div m d)

  (** val cong_div :
      zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

  let cong_div a1 a2 =
    let (r1, m1) = a1 in
    let (r2, m2) = a2 in
    if Z.equal m2 Z.zero
    then if Z.equal r2 Z.zero
         then WithBottom.Bot
         else if Z.divisible m1 r2
              then WithBottom.NotBot ((Z.fdiv r1 r2), (modulus_quot m1 r2))
              else WithBottom.NotBot top_cong
    else if (&&) (Z.equal m1 Z.zero) (Z.equal r1 Z.zero)
         then WithBottom.NotBot (singleton Z.zero)
         else WithBottom.NotBot top_cong

  (** val cong_times_preimage :
      zcongruence -> Z.t -> zcongruence WithBottom.with_bottom **)

  let cong_times_preimage c0 k =
    match cong_meet c0 (Z.zero, (Z.abs k)) with
    | WithBottom.Bot -> WithBottom.Bot
    | WithBottom.NotBot c ->
      let (r, m) = c in WithBottom.NotBot ((Z.fdiv r k), (modulus_quot m k))

  (** val cong_div_preimage_in :
      zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom **)

  let cong_div_preimage_in c2 c0 k =
    let (r2, m2) = c2 in
    let (r0, m0) = c0 in
    let km0 = Z.mul k m0 in
    let g = Z.gcd km0 m2 in
    if Z.equal g Z.zero
    then if (&&) (Z.leq Z.zero (Z.sub r2 (Z.mul k r0)))
              (Z.lt (Z.sub r2 (Z.mul k r0)) k)
         then WithBottom.NotBot c2
         else WithBottom.Bot
    else let rho = Z.erem (Z.sub r2 (Z.mul k r0)) g in
         if Z.lt rho k
         then (match cong_meet c2 ((Z.add (Z.mul k r0) rho), km0) with
               | WithBottom.Bot -> WithBottom.Bot
               | WithBottom.NotBot p1 ->
                 if Z.lt (Z.add rho g) k
                 then (match cong_meet c2
                               ((Z.add (Z.mul k r0) (Z.add rho g)), km0) with
                       | WithBottom.Bot -> WithBottom.NotBot p1
                       | WithBottom.NotBot p2 ->
                         WithBottom.NotBot (cong_join p1 p2))
                 else WithBottom.NotBot p1)
         else WithBottom.Bot

  (** val cong_quot_preimage_nonpos :
      zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom **)

  let cong_quot_preimage_nonpos c2 c0 k =
    match cong_div_preimage_in (cong_opp c2) (cong_opp c0) k with
    | WithBottom.Bot -> WithBottom.Bot
    | WithBottom.NotBot c -> WithBottom.NotBot (cong_opp c)

  (** val cong_times_piece :
      zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom **)

  let cong_times_piece c2 c0 k =
    WithBottom.meet cong_meet (WithBottom.NotBot c2)
      (cong_times_preimage c0 k)

  (** val notbotb : 'a1 WithBottom.with_bottom -> bool **)

  let notbotb = function
  | WithBottom.Bot -> false
  | WithBottom.NotBot _ -> true

  type scan_phase =
  | Unsettled of Z.t
  | Searching of Z.t
  | Found

  (** val scan_step :
      zcongruence -> zcongruence -> Z.t -> Z.t -> zcongruence
      WithBottom.with_bottom -> scan_phase -> scan_phase option **)

  let scan_step c2 c0 p q here = function
  | Unsettled d ->
    let d' = Z.gcd (Z.mul p q) (snd c0) in
    if Z.equal d' d
    then if Z.equal (Z.gcd d (fst c0)) d
         then if notbotb here
              then Some Found
              else let b = Z.gcd (snd c2) (snd c0) in
                   if Z.equal b Z.one
                   then None
                   else Some (Searching (Z.sub b Z.one))
         else None
    else Some (Unsettled d')
  | Searching b ->
    if notbotb here
    then Some Found
    else if Z.equal b Z.one then None else Some (Searching (Z.sub b Z.one))
  | Found -> if notbotb here then None else Some Found

  (** val cong_times_progression_scan :
      int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
      scan_phase -> zcongruence WithBottom.with_bottom -> zcongruence
      WithBottom.with_bottom **)

  let rec cong_times_progression_scan fuel c2 c0 p q k m ph acc =
    let here = cong_times_piece c2 c0 p in
    let acc' = WithBottom.join cong_join acc here in
    if Z.lt k m
    then acc'
    else (match scan_step c2 c0 p q here ph with
          | Some ph' ->
            ((fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
               (fun _ -> WithBottom.NotBot c2)
               (fun f ->
               cong_times_progression_scan f c2 c0 (Z.mul p q) q (Z.sub k m)
                 m ph' acc')
               fuel)
          | None -> acc')

  (** val cong_times_progression_preimage :
      int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
      zcongruence WithBottom.with_bottom **)

  let cong_times_progression_preimage fuel c2 c0 p q k m =
    cong_times_progression_scan fuel c2 c0 p q k m (Unsettled
      (Z.gcd p (snd c0))) WithBottom.Bot

  (** val cong_div_progression_preimage :
      int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
      zcongruence WithBottom.with_bottom **)

  let rec cong_div_progression_preimage fuel c2 c0 p q k m =
    let here = cong_div_preimage_in c2 c0 p in
    if Z.lt k m
    then here
    else ((fun f0 fS n -> if n = 0 then f0 () else fS (n - 1))
            (fun _ -> WithBottom.NotBot c2)
            (fun f ->
            WithBottom.join cong_join here
              (cong_div_progression_preimage f c2 c0 (Z.mul p q) q
                (Z.sub k m) m))
            fuel)

  (** val quot_gcd_progression : Z.t -> Z.t -> Z.t -> Z.t **)

  let quot_gcd_progression ar d step =
    if Z.lt ar d
    then Z.zero
    else if Z.lt ar (Z.add d step) then Z.fdiv ar d else Z.one

  (** val quot_gcd_compute : Z.t -> Z.t -> Z.t -> Z.t **)

  let quot_gcd_compute r1 r2 m2 =
    let ar = Z.abs r1 in
    let rm = Z.erem r2 m2 in
    if Z.equal rm Z.zero
    then quot_gcd_progression ar m2 m2
    else Z.gcd (quot_gcd_progression ar rm m2)
           (quot_gcd_progression ar (Z.sub m2 rm) m2)

  (** val cong_quot :
      zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

  let cong_quot a1 a2 =
    let (r1, m1) = a1 in
    let (r2, m2) = a2 in
    if Z.equal m2 Z.zero
    then if Z.equal r2 Z.zero
         then WithBottom.Bot
         else if (||) (Z.equal m1 Z.zero)
                   ((&&) (Z.divisible m1 r2) (Z.divisible r1 r2))
              then WithBottom.NotBot ((Z.div r1 r2), (modulus_quot m1 r2))
              else WithBottom.NotBot top_cong
    else if Z.equal m1 Z.zero
         then WithBottom.NotBot (Z.zero, (quot_gcd_compute r1 r2 m2))
         else WithBottom.NotBot top_cong

  (** val cong_le : zcongruence -> zcongruence -> quadrivalent **)

  let cong_le a1 a2 =
    let (r1, m1) = a1 in
    let (r2, m2) = a2 in
    if (&&) (Z.equal m1 Z.zero) (Z.equal m2 Z.zero)
    then if Z.leq r1 r2 then QTrue else QFalse
    else QTop

  (** val may_be_true_eqb : Z.t -> Z.t -> Z.t -> Z.t -> bool **)

  let may_be_true_eqb r1 m1 r2 m2 =
    let g = Z.gcd m1 m2 in
    if Z.equal g Z.zero then Z.equal r1 r2 else Z.divisible (Z.sub r2 r1) g

  (** val may_be_false_eqb : Z.t -> Z.t -> Z.t -> Z.t -> bool **)

  let may_be_false_eqb r1 m1 r2 m2 =
    not ((&&) ((&&) (Z.equal m1 Z.zero) (Z.equal m2 Z.zero)) (Z.equal r1 r2))

  (** val cong_eqb : zcongruence -> zcongruence -> quadrivalent **)

  let cong_eqb a1 a2 =
    let (r1, m1) = a1 in
    let (r2, m2) = a2 in
    to_quadrivalent (may_be_true_eqb r1 m1 r2 m2)
      (may_be_false_eqb r1 m1 r2 m2)
 end

(** val cong_add : zcongruence -> zcongruence -> zcongruence **)

let cong_add =
  Private.cong_add

(** val cong_opp : zcongruence -> zcongruence **)

let cong_opp =
  Private.cong_opp

(** val cong_sub : zcongruence -> zcongruence -> zcongruence **)

let cong_sub =
  Private.cong_sub

(** val cong_mul : zcongruence -> zcongruence -> zcongruence **)

let cong_mul =
  Private.cong_mul

(** val cong_shiftl_at : zcongruence -> Z.t -> Z.t -> zcongruence **)

let cong_shiftl_at =
  Private.cong_shiftl_at

(** val cong_shiftl_at_coarse : zcongruence -> Z.t -> zcongruence **)

let cong_shiftl_at_coarse =
  Private.cong_shiftl_at_coarse

(** val cong_shiftr_at : zcongruence -> Z.t -> zcongruence **)

let cong_shiftr_at =
  Private.cong_shiftr_at

(** val cong_div :
    zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

let cong_div =
  Private.cong_div

(** val cong_times_preimage :
    zcongruence -> Z.t -> zcongruence WithBottom.with_bottom **)

let cong_times_preimage =
  Private.cong_times_preimage

(** val cong_div_preimage_in :
    zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom **)

let cong_div_preimage_in =
  Private.cong_div_preimage_in

(** val cong_quot_preimage_nonpos :
    zcongruence -> zcongruence -> Z.t -> zcongruence WithBottom.with_bottom **)

let cong_quot_preimage_nonpos =
  Private.cong_quot_preimage_nonpos

(** val cong_times_progression_preimage :
    int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
    zcongruence WithBottom.with_bottom **)

let cong_times_progression_preimage =
  Private.cong_times_progression_preimage

(** val cong_div_progression_preimage :
    int -> zcongruence -> zcongruence -> Z.t -> Z.t -> Z.t -> Z.t ->
    zcongruence WithBottom.with_bottom **)

let cong_div_progression_preimage =
  Private.cong_div_progression_preimage

(** val cong_quot :
    zcongruence -> zcongruence -> zcongruence WithBottom.with_bottom **)

let cong_quot =
  Private.cong_quot

(** val cong_le : zcongruence -> zcongruence -> quadrivalent **)

let cong_le =
  Private.cong_le

(** val cong_eqb : zcongruence -> zcongruence -> quadrivalent **)

let cong_eqb =
  Private.cong_eqb
