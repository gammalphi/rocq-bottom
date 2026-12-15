# Build with:  docker build -t rocq-bottom .
# Run with:    docker run --rm -it --network none rocq-bottom bash
#
# --network none is deliberate: on some Docker configurations, shell commands
# inside the container hang without it. See README.org.
#
# Inside the container:
#   make            # build the whole theory (dune)
#   make validate   # check the proofs rely on no axioms (no Admitted lemmas)
#   make doc        # generate the HTML documentation into doc/
#
# Pinned by digest rather than the floating `9.2` tag, so that the build does
# not change under us.
FROM rocq/rocq-prover:9.2@sha256:33926fb3757b2b560c3844157bd64173a26b6d338a256be1ae5eec8df2019025
USER rocq
WORKDIR /home/rocq

# The build uses dune's rocq extension, which calls the `rocq` driver directly
# but needs dune 3.21 or later.
RUN opam install -y 'dune>=3.21'

# The build is driven by dune (dune-project + dune) and the theory spans
# subdirectories (Transfer_function/, ocaml/), so copy the whole tree.
# .dockerignore keeps build output, the paper and the old artifact copy out.
COPY --chown=rocq:rocq . /home/rocq/
RUN make all
