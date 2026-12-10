open AbstractionCombination
open ZInterval
open ZIntervalCongruence
open ZIntervalOps

module Private =
 struct
  (** val mod_walk_min_acc : Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let rec mod_walk_min_acc t0 n s b =
    if Z.lt Z.zero s
    then if Z.leq s (Z.sub n s)
         then let j = Z.fdiv (Z.add b (Z.mul (Z.sub t0 Z.one) s)) n in
              if Z.leq j Z.zero
              then b
              else Z.min b
                     (mod_walk_min_acc j s (Z.erem (Z.neg n) s)
                       (Z.erem (Z.sub b n) s))
         else let d = Z.sub n s in
              let last = Z.erem (Z.add b (Z.mul (Z.sub t0 Z.one) s)) n in
              if Z.leq (Z.mul t0 d) b
              then last
              else Z.min last
                     (mod_walk_min_acc
                       (Z.add (Z.fdiv (Z.sub (Z.sub (Z.mul t0 d) Z.one) b) n)
                         Z.one)
                       d (Z.erem n d) (Z.erem b d))
    else b

  (** val mod_walk_min : Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let mod_walk_min =
    mod_walk_min_acc

  (** val mod_walk_max : Z.t -> Z.t -> Z.t -> Z.t -> Z.t **)

  let mod_walk_max t0 n s b =
    Z.sub (Z.sub n Z.one)
      (mod_walk_min t0 n (if Z.lt Z.zero s then Z.sub n s else Z.zero)
        (Z.sub (Z.sub n Z.one) b))

  (** val prog_start : Z.t -> Z.t -> Z.t **)

  let prog_start r m =
    if Z.lt Z.zero m then Z.erem r m else r

  (** val prog_count : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t **)

  let prog_count x0 m h n =
    match h with
    | WithTop.Top -> n
    | WithTop.NotTop h0 ->
      if Z.lt Z.zero m then Z.add (Z.fdiv (Z.sub h0 x0) m) Z.one else Z.one

  (** val hull_nonneg :
      Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t -> interval **)

  let hull_nonneg x0 m2 h2 n =
    let s = Z.erem m2 n in
    let t0 = prog_count x0 m2 h2 n in
    let b = Z.erem x0 n in
    ((WithTop.NotTop (mod_walk_min t0 n s b)), (WithTop.NotTop
    (mod_walk_max t0 n s b)))

  (** val hull_nonpos :
      Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t -> interval **)

  let hull_nonpos y0 m2 l2 n =
    let s = Z.erem m2 n in
    let t0 = prog_count y0 m2 (bound_opp l2) n in
    let b = Z.erem y0 n in
    ((WithTop.NotTop (Z.neg (mod_walk_max t0 n s b))), (WithTop.NotTop
    (Z.neg (mod_walk_min t0 n s b))))

  (** val hull_mixed :
      Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t ->
      interval **)

  let hull_mixed r2 m2 l2 h2 n =
    let s = Z.erem m2 n in
    let x0 = prog_start r2 m2 in
    let y0 = prog_start (Z.neg r2) m2 in
    ((WithTop.NotTop
    (Z.neg
      (mod_walk_max (prog_count y0 m2 (bound_opp l2) n) n s (Z.erem y0 n)))),
    (WithTop.NotTop (mod_walk_max (prog_count x0 m2 h2 n) n s (Z.erem x0 n))))

  (** val hull_below :
      Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t ->
      interval **)

  let hull_below r2 m2 l2 h2 n =
    match h2 with
    | WithTop.Top -> hull_mixed r2 m2 l2 h2 n
    | WithTop.NotTop h ->
      if Z.leq h Z.zero
      then hull_nonpos (Z.neg h) m2 l2 n
      else hull_mixed r2 m2 l2 h2 n

  (** val hull : t -> Z.t -> interval **)

  let hull a2 n =
    let (i, c2) = a2 in
    let (l2, h2) = i in
    let (r2, m2) = c2 in
    (match l2 with
     | WithTop.Top -> hull_below r2 m2 l2 h2 n
     | WithTop.NotTop l ->
       if Z.leq Z.zero l
       then hull_nonneg l m2 h2 n
       else hull_below r2 m2 l2 h2 n)
 end

(** val hull : t -> Z.t -> interval **)

let hull =
  Private.hull
