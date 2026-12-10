open BitAutomatonOps
open BitwiseOps
open ZIntervalKnownBits

type coq_FWin = { fw_lo2 : Z.t; fw_hi2 : Z.t; fw_may2 : Z.t; fw_mst2 : 
                  Z.t; fw_lo1 : Z.t; fw_hi1 : Z.t; fw_may1 : Z.t;
                  fw_mst1 : Z.t }

module Private =
 struct
  type coq_FDigits = { fd_lo2 : bool; fd_hi2 : bool; fd_may2 : bool;
                       fd_mst2 : bool; fd_lo1 : bool; fd_hi1 : bool;
                       fd_may1 : bool; fd_mst1 : bool }

  (** val fd_lo2 : coq_FDigits -> bool **)

  let fd_lo2 f =
    f.fd_lo2

  (** val fd_hi2 : coq_FDigits -> bool **)

  let fd_hi2 f =
    f.fd_hi2

  (** val fd_may2 : coq_FDigits -> bool **)

  let fd_may2 f =
    f.fd_may2

  (** val fd_mst2 : coq_FDigits -> bool **)

  let fd_mst2 f =
    f.fd_mst2

  (** val fd_lo1 : coq_FDigits -> bool **)

  let fd_lo1 f =
    f.fd_lo1

  (** val fd_hi1 : coq_FDigits -> bool **)

  let fd_hi1 f =
    f.fd_hi1

  (** val fd_may1 : coq_FDigits -> bool **)

  let fd_may1 f =
    f.fd_may1

  (** val fd_mst1 : coq_FDigits -> bool **)

  let fd_mst1 f =
    f.fd_mst1

  (** val fwdigits : coq_FWin -> int -> coq_FDigits **)

  let fwdigits w k =
    { fd_lo2 = (Z.testbit w.fw_lo2 k); fd_hi2 = (Z.testbit w.fw_hi2 k);
      fd_may2 = (Z.testbit w.fw_may2 k); fd_mst2 = (Z.testbit w.fw_mst2 k);
      fd_lo1 = (Z.testbit w.fw_lo1 k); fd_hi1 = (Z.testbit w.fw_hi1 k);
      fd_may1 = (Z.testbit w.fw_may1 k); fd_mst1 = (Z.testbit w.fw_mst1 k) }

  type coq_FFlags = { g2_lo : bool; g2_hi : bool; g1_lo : bool; g1_hi : bool }

  (** val g2_lo : coq_FFlags -> bool **)

  let g2_lo f =
    f.g2_lo

  (** val g2_hi : coq_FFlags -> bool **)

  let g2_hi f =
    f.g2_hi

  (** val g1_lo : coq_FFlags -> bool **)

  let g1_lo f =
    f.g1_lo

  (** val g1_hi : coq_FFlags -> bool **)

  let g1_hi f =
    f.g1_hi

  (** val fflags_init : coq_FFlags **)

  let fflags_init =
    { g2_lo = true; g2_hi = true; g1_lo = true; g1_hi = true }

  (** val fflags_eqb : coq_FFlags -> coq_FFlags -> bool **)

  let fflags_eqb s s' =
    (&&)
      ((&&) ((&&) ((=) s.g2_lo s'.g2_lo) ((=) s.g2_hi s'.g2_hi))
        ((=) s.g1_lo s'.g1_lo))
      ((=) s.g1_hi s'.g1_hi)

  type coq_FReach = { fr_lo : Z.t; fr_hi : Z.t }

  (** val fr_lo : coq_FReach -> Z.t **)

  let fr_lo f =
    f.fr_lo

  (** val fr_hi : coq_FReach -> Z.t **)

  let fr_hi f =
    f.fr_hi

  (** val freach_zero : coq_FReach **)

  let freach_zero =
    { fr_lo = Z.zero; fr_hi = Z.zero }

  (** val freach_join : coq_FReach -> coq_FReach -> coq_FReach **)

  let freach_join r0 r =
    { fr_lo = (Z.min r0.fr_lo r.fr_lo); fr_hi = (Z.max r0.fr_hi r.fr_hi) }

  type coq_FTable = (coq_FFlags * coq_FReach) list

  (** val ftable_add :
      coq_FFlags -> coq_FReach -> coq_FTable -> coq_FTable **)

  let rec ftable_add s r = function
  | [] -> (s, r) :: []
  | p :: tl ->
    let (s', r0) = p in
    if fflags_eqb s' s
    then (s', (freach_join r0 r)) :: tl
    else (s', r0) :: (ftable_add s r tl)

  (** val two_step :
      coq_FFlags -> coq_FDigits -> bool -> bool -> coq_FFlags option **)

  let two_step s d b2 b1 =
    if not
         ((&&) (digit_ok d.fd_may2 d.fd_mst2 b2)
           (digit_ok d.fd_may1 d.fd_mst1 b1))
    then None
    else (match one_step s.g2_lo s.g2_hi d.fd_lo2 d.fd_hi2 b2 with
          | Some p ->
            let (e2l, e2h) = p in
            (match one_step s.g1_lo s.g1_hi d.fd_lo1 d.fd_hi1 b1 with
             | Some p0 ->
               let (e1l, e1h) = p0 in
               Some { g2_lo = e2l; g2_hi = e2h; g1_lo = e1l; g1_hi = e1h }
             | None -> None)
          | None -> None)

  (** val push :
      (bool -> bool -> bool) -> coq_FDigits -> Z.t -> coq_FFlags ->
      coq_FReach -> bool -> bool -> coq_FTable -> coq_FTable **)

  let push op d pv s r b2 b1 t =
    match two_step s d b2 b1 with
    | Some s' ->
      let add = if op b2 b1 then pv else Z.zero in
      ftable_add s' { fr_lo = (Z.add r.fr_lo add); fr_hi =
        (Z.add r.fr_hi add) } t
    | None -> t

  (** val step_entry :
      (bool -> bool -> bool) -> coq_FDigits -> Z.t ->
      (coq_FFlags * coq_FReach) -> coq_FTable -> coq_FTable **)

  let step_entry op d pv e t =
    let (s, r) = e in
    push op d pv s r true true
      (push op d pv s r true false
        (push op d pv s r false true (push op d pv s r false false t)))

  (** val step_ftable :
      (bool -> bool -> bool) -> coq_FDigits -> Z.t -> coq_FTable -> coq_FTable **)

  let rec step_ftable op d pv = function
  | [] -> []
  | e :: tl -> step_entry op d pv e (step_ftable op d pv tl)

  (** val fdp_step :
      (bool -> bool -> bool) -> coq_FWin -> int -> coq_FTable -> coq_FTable **)

  let fdp_step op w k t = match t with
  | [] -> []
  | _ :: _ ->
    step_ftable op (fwdigits w k) ((fun k -> Z.shift_left Z.one k) k) t

  (** val fdp_init : coq_FTable **)

  let fdp_init =
    (fflags_init, freach_zero) :: []

  (** val fdp_fold :
      (bool -> bool -> bool) -> int -> coq_FWin -> coq_FTable **)

  let fdp_fold op nbits w =
    (fun n f a -> let r = ref a in for i = n - 1 downto 0 do r := f i !r done; !r)
      nbits (fdp_step op w) fdp_init

  (** val freach_extremes : coq_FTable -> (Z.t * Z.t) option **)

  let rec freach_extremes = function
  | [] -> None
  | p :: tl ->
    let (_, r) = p in
    (match freach_extremes tl with
     | Some p0 ->
       let (lo, hi) = p0 in Some ((Z.min lo r.fr_lo), (Z.max hi r.fr_hi))
     | None -> Some (r.fr_lo, r.fr_hi))

  (** val bitop_forward :
      (bool -> bool -> bool) -> int -> coq_FWin -> (Z.t * Z.t) option **)

  let bitop_forward op nbits w =
    freach_extremes (fdp_fold op nbits w)

  (** val fwin_weff : int -> coq_FWin -> int **)

  let fwin_weff nbits w =
    let m = (fun k -> Z.pred (Z.shift_left Z.one k)) nbits in
    Int.max (span_width (Z.logand w.fw_lo2 m) (Z.logand w.fw_hi2 m))
      (span_width (Z.logand w.fw_lo1 m) (Z.logand w.fw_hi1 m))

  (** val hi_part : int -> Z.t -> Z.t **)

  let hi_part k x =
    (fun a b -> Z.logand a (Z.lognot b)) x
      ((fun k -> Z.pred (Z.shift_left Z.one k)) k)

  (** val bitop_forward_early :
      (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
      (Z.t * Z.t) option **)

  let bitop_forward_early opZ op nbits w =
    let k = fwin_weff nbits w in
    (match bitop_forward op k w with
     | Some p ->
       let (lo, hi) = p in
       let c = hi_part k (opZ w.fw_lo2 w.fw_lo1) in
       Some ((Z.add c lo), (Z.add c hi))
     | None -> None)

  (** val ooff : (bool -> bool -> bool) -> int -> Z.t -> Z.t -> Z.t **)

  let ooff op w a c =
    if op (Z.lt a Z.zero) (Z.lt c Z.zero)
    then (fun k -> Z.shift_left Z.one k) w
    else Z.zero

  (** val fwin_enc : int -> coq_FWin -> coq_FWin **)

  let fwin_enc w w0 =
    { fw_lo2 = (Z.add w0.fw_lo2 (qoff w w0.fw_lo2)); fw_hi2 =
      (Z.add w0.fw_hi2 (qoff w w0.fw_lo2)); fw_may2 = w0.fw_may2; fw_mst2 =
      w0.fw_mst2; fw_lo1 = (Z.add w0.fw_lo1 (qoff w w0.fw_lo1)); fw_hi1 =
      (Z.add w0.fw_hi1 (qoff w w0.fw_lo1)); fw_may1 = w0.fw_may1; fw_mst1 =
      w0.fw_mst1 }

  (** val fwin_seg2 : Z.t -> Z.t -> coq_FWin -> coq_FWin **)

  let fwin_seg2 lo hi w =
    { fw_lo2 = lo; fw_hi2 = hi; fw_may2 = w.fw_may2; fw_mst2 = w.fw_mst2;
      fw_lo1 = w.fw_lo1; fw_hi1 = w.fw_hi1; fw_may1 = w.fw_may1; fw_mst1 =
      w.fw_mst1 }

  (** val fwin_seg1 : Z.t -> Z.t -> coq_FWin -> coq_FWin **)

  let fwin_seg1 lo hi w =
    { fw_lo2 = w.fw_lo2; fw_hi2 = w.fw_hi2; fw_may2 = w.fw_may2; fw_mst2 =
      w.fw_mst2; fw_lo1 = lo; fw_hi1 = hi; fw_may1 = w.fw_may1; fw_mst1 =
      w.fw_mst1 }

  (** val fopt_join :
      (Z.t * Z.t) option -> (Z.t * Z.t) option -> (Z.t * Z.t) option **)

  let fopt_join o2 o1 =
    match o2 with
    | Some p ->
      let (l2, h2) = p in
      (match o1 with
       | Some p0 -> let (l1, h1) = p0 in Some ((Z.min l2 l1), (Z.max h2 h1))
       | None -> o2)
    | None -> o1

  (** val bitop_forward_decode :
      (int -> coq_FWin -> (Z.t * Z.t) option) -> (bool -> bool -> bool) ->
      int -> coq_FWin -> (Z.t * Z.t) option **)

  let bitop_forward_decode core op w w0 =
    match core w (fwin_enc w w0) with
    | Some p ->
      let (lo, hi) = p in
      let o = ooff op w w0.fw_lo2 w0.fw_lo1 in
      Some ((Z.sub lo o), (Z.sub hi o))
    | None -> None

  (** val bitop_forward_q_early :
      (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
      (Z.t * Z.t) option **)

  let bitop_forward_q_early opZ op w w0 =
    bitop_forward_decode (bitop_forward_early opZ op) op w w0

  (** val fsplit_r :
      (int -> coq_FWin -> (Z.t * Z.t) option) -> int -> coq_FWin ->
      (Z.t * Z.t) option **)

  let fsplit_r core w w0 =
    if Z.lt w0.fw_hi1 Z.zero
    then core w w0
    else if Z.leq Z.zero w0.fw_lo1
         then core w w0
         else fopt_join (core w (fwin_seg1 w0.fw_lo1 (Z.neg Z.one) w0))
                (core w (fwin_seg1 Z.zero w0.fw_hi1 w0))

  (** val fsplit_fin :
      (int -> coq_FWin -> (Z.t * Z.t) option) -> int -> coq_FWin ->
      (Z.t * Z.t) option **)

  let fsplit_fin core w w0 =
    if Z.lt w0.fw_hi2 Z.zero
    then fsplit_r core w w0
    else if Z.leq Z.zero w0.fw_lo2
         then fsplit_r core w w0
         else fopt_join
                (fsplit_r core w (fwin_seg2 w0.fw_lo2 (Z.neg Z.one) w0))
                (fsplit_r core w (fwin_seg2 Z.zero w0.fw_hi2 w0))

  (** val bitop_forward_fin_early :
      (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
      (Z.t * Z.t) option **)

  let bitop_forward_fin_early opZ op w w0 =
    fsplit_fin (bitop_forward_q_early opZ op) w w0
 end

(** val bitop_forward_fin_early :
    (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
    (Z.t * Z.t) option **)

let bitop_forward_fin_early =
  Private.bitop_forward_fin_early
