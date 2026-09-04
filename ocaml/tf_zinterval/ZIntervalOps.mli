open AbstractionCombination
open Quadrivalent
open QuadrivalentOps
open ZInterval

val bound_opp : Z.t WithTop.with_top -> Z.t WithTop.with_top

val interval_opp : interval -> interval

val add_const_bound : Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top

val itv_add_const : Z.t -> interval -> interval

val itv_abs_min : interval -> Z.t option

val interval_add : interval -> interval -> interval

val interval_sub : interval -> interval -> interval

val bound_mul :
  Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top

val interval_mul : interval -> interval -> interval

val shiftr_at_limit : Z.t -> Z.t

val shiftl_capped_bound :
  Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t
  WithTop.with_top

val bound_shiftl_hi_capped :
  Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t
  WithTop.with_top

val bound_shiftl_lo_capped :
  Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t
  WithTop.with_top

val interval_shiftl_capped : interval -> interval -> interval

val interval_shiftr_capped : interval -> interval -> interval

val quot_bound :
  Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top

val interval_quot : interval -> nb_interval -> interval

val may_be_true_leb : Z.t WithTop.with_top -> Z.t WithTop.with_top -> bool

val may_be_false_leb : Z.t WithTop.with_top -> Z.t WithTop.with_top -> bool

val interval_leb : interval -> interval -> quadrivalent

val interval_ltb : interval -> interval -> quadrivalent

val may_be_true_eqb :
  Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t
  WithTop.with_top -> bool

val interval_eqb : interval -> interval -> quadrivalent
