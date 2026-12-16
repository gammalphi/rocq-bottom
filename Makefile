# Convenience wrapper around the dune build (see dune-project / dune).
# dune is the real build system; every target just forwards to it.

.PHONY: all clean doc tags validate check-extraction test check-vendor artifact timing

# No CPU cap by default, as a slow machine could hang on it with a baffling
# error message. This is useful during development (e.g. firstorder proofs can
# be slow); set it here or compile with make CPU_LIMIT=30
CPU_LIMIT ?=

all:
	$(if $(CPU_LIMIT),ulimit -t $(CPU_LIMIT); )dune build

debug-build:
	dune build --display=verbose -j 1

# Per-file compile-time report. Builds with --profile timing, which adds
# -time to the rocq flags via the (env (timing (rocq (flags ...)))) stanza in
# dune, so rocq prints per-sentence timings. Runs single-threaded and clean
# (dune clean first) so the per-sentence blocks attribute to files reliably,
# then pipes through the parse_time OCaml executable for a descending table.
timing:
	@set -e; dune clean; \
	dune build --profile timing -j 1 > /tmp/rocq_timing.log 2>&1; \
	dune build timing/parse_time.exe; \
	_build/default/timing/parse_time.exe . < /tmp/rocq_timing.log; \
	rm -f /tmp/rocq_timing.log

# Whole-theory HTML documentation, generated into doc/.
#
# Rocq 9.0 ships only the `rocq` driver: there is no standalone `coqdoc` binary,
# including in the rocq-prover Docker image. dune's @doc alias looks for one, so
# we invoke `rocq doc` ourselves. We run it inside _build/default, where dune has
# placed the sources next to the .glob files that coqdoc needs for cross-references.
doc: all
	@mkdir -p doc
	@cd _build/default && rocq doc -g -toc --utf8 -R . RocqBottom \
	  -d "$(CURDIR)/doc" $$(find . -name '*.v' | sort)
	@echo "Documentation generated in doc/"

clean:
	dune clean

# Emacs TAGS. Kept out of the dune build on purpose: coqtags is not part of the
# Rocq 9 driver and is absent from the Docker image, and a dune rule naming it is
# built by the default alias, which would fail the build there.
tags:
	coqtags $$(find . -name '*.v' -not -path './_build/*' | sort)

# Axiom-independence check: assert the library relies on no axioms. `rocqchk`
# (the kernel proof-checker, formerly coqchk; `rocq check` is broken in 9.0.1)
# with -o reports the axioms the whole closure depends on; we fail unless empty.
# Like `tags`, dune has no equivalent.
#
# ocaml/ is skipped: it is the extraction, whose .vo files dune compiles under
# the logical name DuneExtraction.*, not RocqBottom.*, so rocqchk rejects them.
# vendor/fast-extraction/ is its own theory, FastExtraction.*.
validate: all
	@set -e; \
	build=_build/default; \
	mods=$$(find $$build -name '*.vo' -not -path "$$build/ocaml/*" \
	         -not -path "$$build/vendor/*" \
	         | sed -e "s|^$$build/||" -e 's|\.vo$$||' -e 's|/|.|g' -e 's|^|RocqBottom.|'; \
	       find $$build/vendor/fast-extraction -name '*.vo' \
	         | sed -e "s|^$$build/vendor/fast-extraction/||" -e 's|\.vo$$||' -e 's|^|FastExtraction.|'); \
	echo "Checking axiom-independence of:"; echo "$$mods" | sed 's/^/  /'; \
	report=$$(cd $$build && rocqchk -o -Q vendor/fast-extraction FastExtraction -R . RocqBottom $$mods 2>&1); \
	echo "$$report" | sed -n '/CONTEXT SUMMARY/,$$p'; \
	if echo "$$report" | grep -qx '\* Axioms: <none>'; then \
	  echo "OK: library is axiom-independent."; \
	else \
	  echo "FAIL: the checked closure depends on axioms (see the Axioms list above)."; \
	  echo "      A likely cause is 'Require Import Psatz' pulling in Stdlib.Reals;"; \
	  echo "      switch the offending file to 'Require Import Lia'."; \
	  exit 1; \
	fi

# dune build promotes the extracted OCaml into ocaml/: the committed copy must
# be what the build regenerates, up to layout. The extraction printer wraps
# lines differently from one Rocq/OCaml build to the next, so files are
# compared as sequences of whitespace-separated words.
check-extraction: all
	@bad=$$(git ls-files --others --exclude-standard --deleted -- ocaml/); \
	for f in $$(git diff --name-only -- ocaml/); do \
	  [ -f "$$f" ] || continue; \
	  [ "$$(git show ":$$f" | tr -s ' \t\n' '\n')" = "$$(tr -s ' \t\n' '\n' < "$$f")" ] \
	    || bad="$$bad $$f"; \
	done; \
	if [ -n "$$bad" ]; then \
	  echo "FAIL: extraction does not regenerate the committed ocaml/:"; \
	  git --no-pager diff -- $$bad; git status --short -- $$bad; exit 1; \
	fi; \
	echo "OK: extraction regenerates the committed ocaml/ (up to layout)."

test: validate check-extraction

# Each vendor/<d> is a git subtree: its tree must be the upstream commit
# recorded by its last `git subtree add/pull --squash`. The upstream URL is the
# (source (uri ...)) of its dune-project; the commit is fetched only if absent.
# A newer upstream HEAD is a warning, not an error. Override URLs with
# VENDOR_URLS="<d>=<url> ..." (e.g. a local checkout).
export VENDOR_URLS
check-vendor:
	@set -e; status=0; \
	for dir in vendor/*/; do \
	  dir=$${dir%/}; name=$${dir#vendor/}; \
	  split=$$(git log -1 --format=%B --grep="^git-subtree-dir: $$dir/*\$$" HEAD \
	           | sed -n 's/^git-subtree-split: //p'); \
	  if [ -z "$$split" ]; then echo "$$dir: no git subtree commit"; status=1; continue; fi; \
	  url=$$(echo " $$VENDOR_URLS " | sed -n "s| .*$$name=\([^ ]*\) .*|\1|p"); \
	  [ -n "$$url" ] || url=$$(sed -n 's/.*(source *(uri *"\(git+\)\{0,1\}\([^"]*\)")).*/\2/p' $$dir/dune-project); \
	  git cat-file -e "$$split^{tree}" 2>/dev/null || GIT_TERMINAL_PROMPT=0 git fetch -q "$$url" "$$split" \
	    || { echo "$$dir: cannot fetch $$split from $$url"; status=1; continue; }; \
	  if [ "$$(git rev-parse "$$split^{tree}")" = "$$(git rev-parse "HEAD:$$dir")" ]; then \
	    echo "$$dir: matches upstream $$split"; \
	  else \
	    echo "$$dir: differs from upstream $$split (edit upstream, then git subtree pull)"; status=1; \
	  fi; \
	  head=$$(GIT_TERMINAL_PROMPT=0 git ls-remote "$$url" HEAD 2>/dev/null | cut -f1); \
	  if [ -z "$$head" ]; then echo "  warning: cannot reach $$url"; \
	  elif [ "$$head" != "$$split" ]; then echo "  warning: upstream HEAD is $$head"; fi; \
	done; exit $$status

# Release tarball for archival (Zenodo). Built with `git archive`, so what ships
# is exactly the committed tree minus the export-ignore entries in .gitattributes
# Refuses to run on a dirty tree: the tarball must correspond to a commit, so the
# archived artifact and the paper's line numbers refer to the same snapshot.
ARTIFACT_NAME    := rocq-bottom
ARTIFACT_REF     ?= HEAD
ARTIFACT_VERSION ?= $(shell git describe --tags --always)
ARTIFACT_DIR     := $(ARTIFACT_NAME)-$(ARTIFACT_VERSION)
ARTIFACT_TARBALL := $(ARTIFACT_DIR).tar.gz

artifact:
	@git diff-index --quiet HEAD -- || { \
	  echo "make artifact: the working tree has uncommitted changes."; \
	  echo "               Commit them first: the tarball must match a commit."; \
	  exit 1; }
	@git archive --format=tar.gz --prefix=$(ARTIFACT_DIR)/ \
	   -o $(ARTIFACT_TARBALL) $(ARTIFACT_REF)
	@echo "Wrote $(ARTIFACT_TARBALL) from $$(git rev-parse --short $(ARTIFACT_REF))"
	@echo
	@echo "Contents:"
	@tar tzf $(ARTIFACT_TARBALL) | sed 's|^$(ARTIFACT_DIR)/||' | grep -v '^$$' | sort | sed 's/^/  /'
