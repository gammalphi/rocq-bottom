(** ExtrOcamlBase.v - Rocq's basic data types, mapped onto OCaml's. *)

From Stdlib Require Import Bool Extraction.

(** * Basic types

    Upstream's [ExtrOcamlBasic], spelled out so the whole inherited mapping
    is in one file and a Stdlib update cannot add to it silently. [sumbool]
    to [bool] is what makes a [decide equality] free, given [ssrbool.is_left]
    inlined in the driver. These nine are the exception to rule 3: [unit],
    [list] and [sumor] are unreached, but a mapping inherited in pieces is
    worse than one inherited whole. *)

Extract Inductive bool => bool [ true false ].
Extract Inductive option => option [ Some None ].
Extract Inductive sumbool => bool [ true false ].
(** The "" is upstream's hack: nicer output than "(,)". *)
Extract Inductive prod => "( * )" [ "" ].
Extract Inductive unit => unit [ "()" ].
Extract Inductive list => list [ "[]" "( :: )" ].
Extract Inductive sumor => option [ Some None ].

(** * Booleans. Without these, [negb]/[andb]/[orb] stay Rocq definitions
    rather than OCaml's native ones. The laziness of [&&]/[||] is
    unobservable here: extracted code is pure and total. *)
Extract Inlined Constant negb => "not".
Extract Inlined Constant andb => "(&&)".
Extract Inlined Constant orb => "(||)".
Extract Inlined Constant xorb => "(<>)".
Extract Inlined Constant Bool.eqb => "(=)".


(** * Pairs and other data types *)
Extract Inlined Constant fst => "fst".
Extract Inlined Constant snd => "snd".
