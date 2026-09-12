
(** val one_step :
    bool -> bool -> bool -> bool -> bool -> (bool * bool) option **)

let one_step el eh lb hb = function
| true -> if (&&) eh (not hb) then None else Some (((&&) el lb), eh)
| false -> if (&&) el lb then None else Some (el, ((&&) eh (not hb)))

(** val digit_ok : bool -> bool -> bool -> bool **)

let digit_ok may mst = function
| true -> may
| false -> not mst
