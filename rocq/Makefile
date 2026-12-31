.PHONY: all parts-ab parts-cd part-e check-project check-stages audit tests tests-verified test-proofs replay timing clean

# Serialize the stage drivers even with -j4. Each Rocq submake uses the jobserver.
.NOTPARALLEL:

all: parts-ab parts-cd part-e

parts-ab parts-cd part-e: check-stages Makefile.rocq
	+targets="$$(python3 -B build_stages.py $@)" && \
	  if [ -n "$$targets" ]; then $(MAKE) -f Makefile.rocq $$targets; \
	  else printf '%s\n' "$@: no sources yet"; fi

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o $@

check-project:
	python3 -B check_project.py

check-stages: check-project
	python3 -B build_stages.py check-dependencies

audit: all
	python3 -B check_project.py --audit

test-proofs: parts-ab
	+MAKE="$(MAKE)" bash Tests/run.sh --build-proofs

tests: test-proofs
	bash Tests/run.sh --proofs-built

tests-verified: test-proofs
	bash Tests/run.sh --proofs-built verified

replay: Makefile.rocq
	+$(MAKE) -f Makefile.rocq Kernel/Notions.vo Facts/RegistrySound.vo
	mkdir -p Tests/_build/replay
	rocq compile -native-compiler no -w none -Q . CaTTExp -output-directory Tests/_build/replay Tests/Replay.v
	cp Tests/diagnostics.ml Tests/replay.ml Tests/_build/replay
	cd Tests/_build/replay && ocamlfind ocamlopt -O3 -w -a -package unix -linkpkg kernel.mli kernel.ml diagnostics.ml replay.ml -o replay

timing: check-project
	python3 -B check_timing.py

clean: Makefile.rocq
	+$(MAKE) -f Makefile.rocq clean
	rm -f Audit.vo Audit.vos Audit.vok Audit.glob .Audit.aux
