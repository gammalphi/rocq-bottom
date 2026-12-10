open AbstractionCombination
open BitAutomatonOps
open BitwiseOps
open ZInterval

module Private :
 sig
  val dual_op : (bool -> bool -> bool) -> bool -> bool -> bool

  val signed_table :
    (bool -> bool -> bool) -> int -> int -> bool -> bool -> bool

  type coq_BitWin = { w_lo2 : Z.t; w_hi2 : Z.t; w_may2 : Z.t; w_mst2 : 
                      Z.t; w_lo1 : Z.t; w_hi1 : Z.t; w_may1 : Z.t;
                      w_mst1 : Z.t; w_lo0 : Z.t; w_hi0 : Z.t; w_may0 : 
                      Z.t; w_mst0 : Z.t }

  val w_lo2 : coq_BitWin -> Z.t

  val w_hi2 : coq_BitWin -> Z.t

  val w_may2 : coq_BitWin -> Z.t

  val w_mst2 : coq_BitWin -> Z.t

  val w_lo1 : coq_BitWin -> Z.t

  val w_hi1 : coq_BitWin -> Z.t

  val w_may1 : coq_BitWin -> Z.t

  val w_mst1 : coq_BitWin -> Z.t

  val w_lo0 : coq_BitWin -> Z.t

  val w_hi0 : coq_BitWin -> Z.t

  val w_may0 : coq_BitWin -> Z.t

  val w_mst0 : coq_BitWin -> Z.t

  type coq_BitDigits = { d_lo2 : bool; d_hi2 : bool; d_may2 : bool;
                         d_mst2 : bool; d_lo1 : bool; d_hi1 : bool;
                         d_may1 : bool; d_mst1 : bool; d_lo0 : bool;
                         d_hi0 : bool; d_may0 : bool; d_mst0 : bool }

  val d_lo2 : coq_BitDigits -> bool

  val d_hi2 : coq_BitDigits -> bool

  val d_may2 : coq_BitDigits -> bool

  val d_mst2 : coq_BitDigits -> bool

  val d_lo1 : coq_BitDigits -> bool

  val d_hi1 : coq_BitDigits -> bool

  val d_may1 : coq_BitDigits -> bool

  val d_mst1 : coq_BitDigits -> bool

  val d_lo0 : coq_BitDigits -> bool

  val d_hi0 : coq_BitDigits -> bool

  val d_may0 : coq_BitDigits -> bool

  val d_mst0 : coq_BitDigits -> bool

  val wdigits : coq_BitWin -> int -> coq_BitDigits

  type coq_BitFlags = { f2_lo : bool; f2_hi : bool; f1_lo : bool;
                        f1_hi : bool; f0_lo : bool; f0_hi : bool }

  val f2_lo : coq_BitFlags -> bool

  val f2_hi : coq_BitFlags -> bool

  val f1_lo : coq_BitFlags -> bool

  val f1_hi : coq_BitFlags -> bool

  val f0_lo : coq_BitFlags -> bool

  val f0_hi : coq_BitFlags -> bool

  val bitflags_init : coq_BitFlags

  val flags_eqb : coq_BitFlags -> coq_BitFlags -> bool

  val three_step :
    (bool -> bool -> bool) -> coq_BitFlags -> coq_BitDigits -> bool -> bool
    -> coq_BitFlags option

  type coq_Reach = { r2_lo : Z.t; r2_hi : Z.t; r2_or : Z.t; r2_and : 
                     Z.t; r1_lo : Z.t; r1_hi : Z.t; r1_or : Z.t; r1_and : 
                     Z.t }

  val r2_lo : coq_Reach -> Z.t

  val r2_hi : coq_Reach -> Z.t

  val r2_or : coq_Reach -> Z.t

  val r2_and : coq_Reach -> Z.t

  val r1_lo : coq_Reach -> Z.t

  val r1_hi : coq_Reach -> Z.t

  val r1_or : coq_Reach -> Z.t

  val r1_and : coq_Reach -> Z.t

  type coq_Table = (coq_BitFlags * coq_Reach) list

  val reach_join : coq_Reach -> coq_Reach -> coq_Reach

  val table_add : coq_BitFlags -> coq_Reach -> coq_Table -> coq_Table

  val ext_of : Z.t -> bool -> bool -> coq_Reach -> coq_Reach

  val trans_pair :
    (bool -> bool -> bool) -> coq_BitDigits -> coq_BitFlags -> coq_Reach ->
    Z.t -> bool -> bool -> coq_Table -> coq_Table

  val trans_digits :
    (bool -> bool -> bool) -> coq_BitDigits -> coq_BitFlags -> coq_Reach ->
    Z.t -> coq_Table -> coq_Table

  val step_dp :
    (bool -> bool -> bool) -> coq_BitDigits -> Z.t -> coq_Table -> coq_Table

  val table_nil : coq_Table -> bool

  val dp_fold :
    (int -> bool -> bool -> bool) -> int -> coq_BitWin -> coq_Table ->
    coq_Table

  type coq_Result = { res2_lo : Z.t; res2_hi : Z.t; res2_or : Z.t;
                      res2_and : Z.t; res1_lo : Z.t; res1_hi : Z.t;
                      res1_or : Z.t; res1_and : Z.t }

  val res2_lo : coq_Result -> Z.t

  val res2_hi : coq_Result -> Z.t

  val res2_or : coq_Result -> Z.t

  val res2_and : coq_Result -> Z.t

  val res1_lo : coq_Result -> Z.t

  val res1_hi : coq_Result -> Z.t

  val res1_or : coq_Result -> Z.t

  val res1_and : coq_Result -> Z.t

  val result_join : coq_Result -> coq_Result -> coq_Result

  val coq_Result_of : coq_Reach -> coq_Result

  val reach_extremes : coq_Table -> coq_Result option

  val mkwin :
    Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t
    -> Z.t -> coq_BitWin

  val bias : int -> Z.t -> Z.t

  val signed_win : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> coq_BitWin

  val reach_zero : coq_Reach

  val dp_init : coq_Table

  val bitop_backward_full :
    (int -> bool -> bool -> bool) -> int -> coq_BitWin -> coq_Result option

  val bitop_backward_pair :
    (int -> bool -> bool -> bool) -> int -> coq_BitWin ->
    ((Z.t * Z.t) * (Z.t * Z.t)) option

  val itv_absmax : interval -> Z.t

  val bitop_width : interval -> interval -> interval -> int

  val trunc_lo_pow : int -> Z.t WithTop.with_top -> Z.t

  val trunc_hi_pow : int -> Z.t WithTop.with_top -> Z.t

  val bitop_pack :
    (bool -> bool -> bool) -> int -> interval -> interval -> interval ->
    ((Z.t * Z.t) * (Z.t * Z.t)) option

  val bitop_unpack : int -> (Z.t * Z.t) -> interval

  val itv_bitop_backward_pair :
    (bool -> bool -> bool) -> interval -> interval -> interval ->
    interval * interval
 end

val itv_bitop_backward_pair :
  (bool -> bool -> bool) -> interval -> interval -> interval ->
  interval * interval
