.PHONY: all check-project audit tests timing clean

all: check-project Makefile.rocq
	+$(MAKE) -f Makefile.rocq all

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o $@

check-project:
	python3 check_project.py

audit: all
	python3 check_project.py --audit

tests: all
	bash Tests/run.sh

timing: check-project
	+python3 -B check_timing.py "$(MAKE)"

clean: Makefile.rocq
	+$(MAKE) -f Makefile.rocq clean
	rm -f Audit.vo Audit.vos Audit.vok Audit.glob .Audit.aux
