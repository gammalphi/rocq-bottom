(** ExtrOcamlNatProofOnly.v - Opt-in: [nat] is proof-only. Directives are
    global to an extraction run, so a client that does extract [nat] leaves
    this out. *)

From Stdlib Require Import Extraction.

(** [nat] is proof-only: every name below is unbound, so a [nat] computed at
    run time fails the OCaml build. A count of bits is an [InBits.t], fuel a
    [Fuel.t]; both are [int]s. *)
Extract Inductive nat => "nat_is_proof_only"
  [ "nat_is_proof_only" "nat_is_proof_only" ] "nat_is_proof_only".
