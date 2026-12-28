#!/bin/bash
# usage: b.sh files...
. /tmp/env; cd /tmp/kn
for f in "$@"; do timeout 500 rocq compile -Q . CaTTExp $f.v 2>&1 | grep -v -i -E "warn|abbrev|register|Scheme All|as All|All. It|characters|Forall|ending with|^\[|Finished.* 0\.[0-9]* secs|: list result_|: result_" | cut -c1-${W:-1200} | head -${N:-120}; done
