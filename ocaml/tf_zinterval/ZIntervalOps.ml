open AbstractionCombination
open Quadrivalent
open QuadrivalentOps
open ZInterval

module Private =
 struct
  (** val bound_opp : Z.t WithTop.with_top -> Z.t WithTop.with_top **)

  let bound_opp = function
  | WithTop.Top -> WithTop.Top
  | WithTop.NotTop z -> WithTop.NotTop (Z.neg z)

  (** val interval_opp : interval -> interval **)

  let interval_opp = function
  | (l, h) -> ((bound_opp h), (bound_opp l))

  (** val interval_add : interval -> interval -> interval **)

  let interval_add i2 i1 =
    let (l2, h2) = i2 in
    let (l1, h1) = i1 in
    ((WithTop.lift2 Z.add l2 l1), (WithTop.lift2 Z.add h2 h1))

  (** val interval_sub : interval -> interval -> interval **)

  let interval_sub i1 i2 =
    let (l1, h1) = i1 in
    let (l2, h2) = i2 in
    ((WithTop.lift2 Z.sub l1 h2), (WithTop.lift2 Z.sub h1 l2))

  (** val bound_mul :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top **)

  let bound_mul a b =
    match a with
    | WithTop.Top ->
      (match b with
       | WithTop.Top -> WithTop.Top
       | WithTop.NotTop y ->
         if Z.equal y Z.zero then WithTop.NotTop Z.zero else WithTop.Top)
    | WithTop.NotTop x ->
      if Z.equal x Z.zero
      then WithTop.NotTop Z.zero
      else (match b with
            | WithTop.Top -> WithTop.Top
            | WithTop.NotTop y ->
              if Z.equal y Z.zero
              then WithTop.NotTop Z.zero
              else WithTop.NotTop (Z.mul x y))

  (** val interval_mul : interval -> interval -> interval **)

  let interval_mul i2 i1 = match i1 with
  | (l1, h1) ->
    let (l2, h2) = i2 in
    (match classify i1 with
     | Pos ->
       (match classify i2 with
        | Pos -> ((bound_mul l1 l2), (bound_mul h1 h2))
        | Neg -> ((bound_mul h1 l2), (bound_mul l1 h2))
        | Across -> ((bound_mul h1 l2), (bound_mul h1 h2)))
     | Neg ->
       (match classify i2 with
        | Pos -> ((bound_mul l1 h2), (bound_mul h1 l2))
        | Neg -> ((bound_mul h1 h2), (bound_mul l1 l2))
        | Across -> ((bound_mul l1 h2), (bound_mul l1 l2)))
     | Across ->
       (match classify i2 with
        | Pos -> ((bound_mul l1 h2), (bound_mul h1 h2))
        | Neg -> ((bound_mul h1 l2), (bound_mul l1 l2))
        | Across ->
          join ((bound_mul l1 h2), (bound_mul l1 l2)) ((bound_mul h1 l2),
            (bound_mul h1 h2))))

  (** val shiftl_capped_bound :
      Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top **)

  let shiftl_capped_bound x n fallback_left =
    if Z.leq Z.zero n
    then if Z.leq n (Z.of_int 65536)
         then WithTop.NotTop (Z.shift_left x (Z.to_int n))
         else fallback_left
    else WithTop.NotTop
           (let n0 = Z.neg n in
            let k = Z.numbits x in
            if Z.leq n0 (Z.of_int k)
            then Z.shift_right x (Z.to_int n0)
            else Z.shift_right x k)

  (** val bound_shiftl_hi_capped :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top ->
      Z.t WithTop.with_top **)

  let bound_shiftl_hi_capped h2 l1 h1 =
    match h2 with
    | WithTop.Top -> WithTop.Top
    | WithTop.NotTop x ->
      if Z.equal x Z.zero
      then WithTop.NotTop Z.zero
      else if Z.lt Z.zero x
           then (match h1 with
                 | WithTop.Top -> WithTop.Top
                 | WithTop.NotTop n -> shiftl_capped_bound x n WithTop.Top)
           else (match l1 with
                 | WithTop.Top -> WithTop.NotTop (Z.neg Z.one)
                 | WithTop.NotTop n ->
                   shiftl_capped_bound x n (WithTop.NotTop (Z.neg Z.one)))

  (** val bound_shiftl_lo_capped :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top ->
      Z.t WithTop.with_top **)

  let bound_shiftl_lo_capped l2 l1 h1 =
    match l2 with
    | WithTop.Top -> WithTop.Top
    | WithTop.NotTop x ->
      if Z.equal x Z.zero
      then WithTop.NotTop Z.zero
      else if Z.lt Z.zero x
           then (match l1 with
                 | WithTop.Top -> WithTop.NotTop Z.zero
                 | WithTop.NotTop n ->
                   shiftl_capped_bound x n (WithTop.NotTop Z.zero))
           else (match h1 with
                 | WithTop.Top -> WithTop.Top
                 | WithTop.NotTop n -> shiftl_capped_bound x n WithTop.Top)

  (** val interval_shiftl_capped : interval -> interval -> interval **)

  let interval_shiftl_capped i2 i1 =
    let (l2, h2) = i2 in
    let (l1, h1) = i1 in
    ((bound_shiftl_lo_capped l2 l1 h1), (bound_shiftl_hi_capped h2 l1 h1))

  (** val interval_shiftr_capped : interval -> interval -> interval **)

  let interval_shiftr_capped i2 i1 =
    interval_shiftl_capped i2 (interval_opp i1)

  (** val quot_bound :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top **)

  let quot_bound a = function
  | WithTop.Top -> WithTop.NotTop Z.zero
  | WithTop.NotTop b0 ->
    (match a with
     | WithTop.Top -> WithTop.Top
     | WithTop.NotTop a0 -> WithTop.NotTop (Z.div a0 b0))

  (** val interval_quot : interval -> nb_interval -> interval **)

  let interval_quot i2 i1 =
    let (l2, h2) = i2 in
    (match classify_divisor i1 with
     | DivPos p ->
       let (l1, h1) = p in
       let filtered_var = classify i2 in
       (match filtered_var with
        | Pos -> ((quot_bound l2 h1), (quot_bound h2 l1))
        | Neg -> ((quot_bound l2 l1), (quot_bound h2 h1))
        | Across -> ((quot_bound l2 l1), (quot_bound h2 l1)))
     | DivNeg n ->
       let (l1, h1) = n in
       let filtered_var = classify i2 in
       (match filtered_var with
        | Pos -> ((quot_bound h2 h1), (quot_bound l2 l1))
        | Neg -> ((quot_bound h2 l1), (quot_bound l2 h1))
        | Across -> ((quot_bound h2 h1), (quot_bound l2 h1)))
     | DivZero -> bottom
     | DivAcross ->
       let filtered_var = classify i2 in
       (match filtered_var with
        | Pos -> ((bound_opp h2), h2)
        | Neg -> (l2, (bound_opp l2))
        | Across -> join (l2, (bound_opp l2)) ((bound_opp h2), h2)))

  (** val may_be_true_leb :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> bool **)

  let may_be_true_leb l2 h1 =
    match l2 with
    | WithTop.Top -> true
    | WithTop.NotTop l2' ->
      (match h1 with
       | WithTop.Top -> true
       | WithTop.NotTop h1' -> Z.leq l2' h1')

  (** val may_be_false_leb :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> bool **)

  let may_be_false_leb h2 l1 =
    match h2 with
    | WithTop.Top -> true
    | WithTop.NotTop h2' ->
      (match l1 with
       | WithTop.Top -> true
       | WithTop.NotTop l1' -> not (Z.leq h2' l1'))

  (** val interval_leb : interval -> interval -> quadrivalent **)

  let interval_leb i2 i1 =
    let (l2, h2) = i2 in
    let (l1, h1) = i1 in
    to_quadrivalent (may_be_true_leb l2 h1) (may_be_false_leb h2 l1)

  (** val interval_ltb : interval -> interval -> quadrivalent **)

  let interval_ltb i2 i1 =
    abs_negb (interval_leb i1 i2)

  (** val may_be_true_eqb :
      Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top ->
      Z.t WithTop.with_top -> bool **)

  let may_be_true_eqb l1 h1 l2 h2 =
    (&&)
      (match l2 with
       | WithTop.Top -> true
       | WithTop.NotTop l2' ->
         (match h1 with
          | WithTop.Top -> true
          | WithTop.NotTop h1' -> Z.leq l2' h1'))
      (match l1 with
       | WithTop.Top -> true
       | WithTop.NotTop l1' ->
         (match h2 with
          | WithTop.Top -> true
          | WithTop.NotTop h2' -> Z.leq l1' h2'))

  (** val interval_eqb : interval -> interval -> quadrivalent **)

  let interval_eqb i2 i1 =
    let (l2, h2) = i2 in
    let (l1, h1) = i1 in
    (match is_singleton (l1, h1) with
     | Some x1 ->
       (match is_singleton (l2, h2) with
        | Some x2 -> if Z.equal x1 x2 then QTrue else QFalse
        | None -> if may_be_true_eqb l1 h1 l2 h2 then QTop else QFalse)
     | None -> if may_be_true_eqb l1 h1 l2 h2 then QTop else QFalse)
 end

(** val bound_opp : Z.t WithTop.with_top -> Z.t WithTop.with_top **)

let bound_opp =
  Private.bound_opp

(** val interval_opp : interval -> interval **)

let interval_opp =
  Private.interval_opp

(** val interval_add : interval -> interval -> interval **)

let interval_add =
  Private.interval_add

(** val interval_sub : interval -> interval -> interval **)

let interval_sub =
  Private.interval_sub

(** val interval_mul : interval -> interval -> interval **)

let interval_mul =
  Private.interval_mul

(** val interval_shiftl_capped : interval -> interval -> interval **)

let interval_shiftl_capped =
  Private.interval_shiftl_capped

(** val interval_shiftr_capped : interval -> interval -> interval **)

let interval_shiftr_capped =
  Private.interval_shiftr_capped

(** val quot_bound :
    Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top **)

let quot_bound =
  Private.quot_bound

(** val interval_quot : interval -> nb_interval -> interval **)

let interval_quot =
  Private.interval_quot

(** val interval_leb : interval -> interval -> quadrivalent **)

let interval_leb =
  Private.interval_leb

(** val interval_ltb : interval -> interval -> quadrivalent **)

let interval_ltb =
  Private.interval_ltb

(** val interval_eqb : interval -> interval -> quadrivalent **)

let interval_eqb =
  Private.interval_eqb
