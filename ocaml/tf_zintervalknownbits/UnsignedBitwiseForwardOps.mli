open BitAutomatonOps
open BitwiseOps
open ZIntervalKnownBits

type coq_FWin = { fw_lo2 : Z.t; fw_hi2 : Z.t; fw_may2 : Z.t; fw_mst2 : 
                  Z.t; fw_lo1 : Z.t; fw_hi1 : Z.t; fw_may1 : Z.t;
                  fw_mst1 : Z.t }

module Private :
 sig
  type coq_FDigits = { fd_lo2 : bool; fd_hi2 : bool; fd_may2 : bool;
                       fd_mst2 : bool; fd_lo1 : bool; fd_hi1 : bool;
                       fd_may1 : bool; fd_mst1 : bool }

  val fd_lo2 : coq_FDigits -> bool

  val fd_hi2 : coq_FDigits -> bool

  val fd_may2 : coq_FDigits -> bool

  val fd_mst2 : coq_FDigits -> bool

  val fd_lo1 : coq_FDigits -> bool

  val fd_hi1 : coq_FDigits -> bool

  val fd_may1 : coq_FDigits -> bool

  val fd_mst1 : coq_FDigits -> bool

  val fwdigits : coq_FWin -> int -> coq_FDigits

  type coq_FFlags = { g2_lo : bool; g2_hi : bool; g1_lo : bool; g1_hi : bool }

  val g2_lo : coq_FFlags -> bool

  val g2_hi : coq_FFlags -> bool

  val g1_lo : coq_FFlags -> bool

  val g1_hi : coq_FFlags -> bool

  val fflags_init : coq_FFlags

  val fflags_eqb : coq_FFlags -> coq_FFlags -> bool

  type coq_FReach = { fr_lo : Z.t; fr_hi : Z.t }

  val fr_lo : coq_FReach -> Z.t

  val fr_hi : coq_FReach -> Z.t

  val freach_zero : coq_FReach

  val freach_join : coq_FReach -> coq_FReach -> coq_FReach

  type coq_FTable = (coq_FFlags * coq_FReach) list

  val ftable_add : coq_FFlags -> coq_FReach -> coq_FTable -> coq_FTable

  val two_step :
    coq_FFlags -> coq_FDigits -> bool -> bool -> coq_FFlags option

  val push :
    (bool -> bool -> bool) -> coq_FDigits -> Z.t -> coq_FFlags -> coq_FReach
    -> bool -> bool -> coq_FTable -> coq_FTable

  val step_entry :
    (bool -> bool -> bool) -> coq_FDigits -> Z.t -> (coq_FFlags * coq_FReach)
    -> coq_FTable -> coq_FTable

  val step_ftable :
    (bool -> bool -> bool) -> coq_FDigits -> Z.t -> coq_FTable -> coq_FTable

  val fdp_step :
    (bool -> bool -> bool) -> coq_FWin -> int -> coq_FTable -> coq_FTable

  val fdp_init : coq_FTable

  val fdp_fold : (bool -> bool -> bool) -> int -> coq_FWin -> coq_FTable

  val freach_extremes : coq_FTable -> (Z.t * Z.t) option

  val bitop_forward :
    (bool -> bool -> bool) -> int -> coq_FWin -> (Z.t * Z.t) option

  val fwin_weff : int -> coq_FWin -> int

  val hi_part : int -> Z.t -> Z.t

  val bitop_forward_early :
    (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
    (Z.t * Z.t) option

  val ooff : (bool -> bool -> bool) -> int -> Z.t -> Z.t -> Z.t

  val fwin_enc : int -> coq_FWin -> coq_FWin

  val fwin_seg2 : Z.t -> Z.t -> coq_FWin -> coq_FWin

  val fwin_seg1 : Z.t -> Z.t -> coq_FWin -> coq_FWin

  val fopt_join :
    (Z.t * Z.t) option -> (Z.t * Z.t) option -> (Z.t * Z.t) option

  val bitop_forward_decode :
    (int -> coq_FWin -> (Z.t * Z.t) option) -> (bool -> bool -> bool) -> int
    -> coq_FWin -> (Z.t * Z.t) option

  val bitop_forward_q_early :
    (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
    (Z.t * Z.t) option

  val fsplit_r :
    (int -> coq_FWin -> (Z.t * Z.t) option) -> int -> coq_FWin -> (Z.t * Z.t)
    option

  val fsplit_fin :
    (int -> coq_FWin -> (Z.t * Z.t) option) -> int -> coq_FWin -> (Z.t * Z.t)
    option

  val bitop_forward_fin_early :
    (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
    (Z.t * Z.t) option
 end

val bitop_forward_fin_early :
  (Z.t -> Z.t -> Z.t) -> (bool -> bool -> bool) -> int -> coq_FWin ->
  (Z.t * Z.t) option
