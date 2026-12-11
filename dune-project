(lang dune 3.17)
(using coq 0.8)
(name rocq-fast-extraction)

(generate_opam_files true)
(license LGPL-2.1-only)
(authors "Matthieu Lemerre")
(maintainers "Matthieu Lemerre")
(source (uri "git+https://git.frama-c.com/gammalphi/fast-extraction.git"))

(package
 (name rocq-fast-extraction)
 (synopsis "Rocq definitions over Z that extract 1:1 to zarith and native OCaml")
 (depends rocq-core rocq-stdlib))
