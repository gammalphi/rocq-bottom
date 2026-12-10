open AbstractionCombination
open ZInterval

module Private :
 sig
  val bound_lnot : Z.t WithTop.with_top -> Z.t WithTop.with_top

  val interval_lnot : interval -> interval

  val lower_at : Z.t -> Z.t -> Z.t

  val shared_feasible : Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> int -> Z.t -> bool

  val lor_step : Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> int -> int option

  val max_lor_aux : int -> Z.t -> Z.t -> Z.t -> Z.t -> int

  val scan_fuel_of : Z.t -> int

  val scan_fuel : Z.t -> Z.t -> int

  val max_lor_free : Z.t -> Z.t -> Z.t

  val max_lor : Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val lower_b_feasible : Z.t -> Z.t -> Z.t -> int -> Z.t -> bool

  val lower_d_feasible : Z.t -> Z.t -> Z.t -> int -> Z.t -> bool

  val land_step : Z.t -> Z.t -> Z.t -> Z.t -> int -> Z.t option

  val max_land_aux : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val max_land_free : Z.t -> Z.t -> Z.t

  val max_land : Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val wcompl : int -> Z.t -> Z.t

  val min_lor : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val lxor_step : Z.t -> Z.t -> int -> (Z.t * Z.t) -> Z.t * Z.t

  val max_lxor_aux : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t * Z.t

  val max_lxor : Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val min_lxor : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val qoff : int -> Z.t -> Z.t

  val max_lor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val min_lor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val xoff : int -> Z.t -> Z.t -> Z.t

  val max_lxor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val min_lxor_q : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val split_quadrant :
    ('a1 -> 'a1 -> 'a1) -> (int -> Z.t -> Z.t -> Z.t -> Z.t -> 'a1) -> int ->
    Z.t -> Z.t -> Z.t -> Z.t -> 'a1

  val split_fin :
    ('a1 -> 'a1 -> 'a1) -> (int -> Z.t -> Z.t -> Z.t -> Z.t -> 'a1) -> int ->
    Z.t -> Z.t -> Z.t -> Z.t -> 'a1

  val min_lor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val max_lor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val min_lor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val max_lor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val min_lxor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val max_lxor_r : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val min_lxor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val max_lxor_fin : int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val bound_absmax : Z.t WithTop.with_top -> Z.t

  val bitw_exp : interval -> interval -> int

  val trunc_lo : int -> Z.t WithTop.with_top -> Z.t

  val trunc_hi : int -> Z.t WithTop.with_top -> Z.t

  val bitw_interval :
    (int -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t) -> (int -> Z.t -> Z.t -> Z.t ->
    Z.t -> Z.t) -> (interval -> interval -> bool) -> (interval -> interval ->
    bool) -> interval -> interval -> interval

  val bound_topb : Z.t WithTop.with_top -> bool

  val itv_nnb : interval -> bool

  val lor_low_top : interval -> interval -> bool

  val lor_high_top : interval -> interval -> bool

  val interval_lor : interval -> interval -> interval

  val interval_land : interval -> interval -> interval

  val itv_negb : interval -> bool

  val lxor_high_top : interval -> interval -> bool

  val lxor_low_top : interval -> interval -> bool

  val interval_lxor : interval -> interval -> interval
 end

val interval_lnot : interval -> interval

val qoff : int -> Z.t -> Z.t

val bound_absmax : Z.t WithTop.with_top -> Z.t

val bitw_exp : interval -> interval -> int

val interval_lor : interval -> interval -> interval

val interval_land : interval -> interval -> interval

val interval_lxor : interval -> interval -> interval
