# FastExtraction

Rocq definitions over `Z` that extract 1:1 to zarith and native OCaml
integers: bit counts as `int` (`InBits`), fuel (`Fuel`), literals
(`13%inbits`, `64%fuel`), and partial `Z` operations with their
precondition in the type (`ZPrimitives`), realized by the zarith primitive.
The `ExtrOcaml*.v` files hold the extraction directives.

Clients vendor it with `git subtree add --squash` under
`vendor/fast-extraction`.

    dune build
