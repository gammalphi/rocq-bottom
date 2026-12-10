open AbstractionCombination
open ZInterval
open ZIntervalCongruence
open ZIntervalOps

module Private :
 sig
  val mod_walk_min_acc : Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val mod_walk_min : Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val mod_walk_max : Z.t -> Z.t -> Z.t -> Z.t -> Z.t

  val prog_start : Z.t -> Z.t -> Z.t

  val prog_count : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t -> Z.t

  val hull_nonneg : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t -> interval

  val hull_nonpos : Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t -> interval

  val hull_mixed :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t ->
    interval

  val hull_below :
    Z.t -> Z.t -> Z.t WithTop.with_top -> Z.t WithTop.with_top -> Z.t ->
    interval

  val hull : t -> Z.t -> interval
 end

val hull : t -> Z.t -> interval
