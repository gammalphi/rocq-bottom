
(** val one_step :
    bool -> bool -> bool -> bool -> bool -> (bool * bool) option **)

let one_step el eh lb hb b =
  if (||) ((&&) ((&&) el (not b)) lb) ((&&) ((&&) eh b) (not hb))
  then None
  else Some (((&&) el ((=) lb b)), ((&&) eh ((=) hb b)))

(** val digit_ok : bool -> bool -> bool -> bool **)

let digit_ok may mst b =
  (&&) ((||) may (not b)) ((||) b (not mst))
