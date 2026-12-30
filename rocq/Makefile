.PHONY: all parts-ab parts-cd part-e check-project check-stages audit tests tests-verified timing clean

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

tests: parts-ab
	bash Tests/run.sh

tests-verified: parts-ab
	bash Tests/run.sh verified

timing: check-project
	python3 -B check_timing.py

clean: Makefile.rocq
	+$(MAKE) -f Makefile.rocq clean
	rm -f Audit.vo Audit.vos Audit.vok Audit.glob .Audit.aux
