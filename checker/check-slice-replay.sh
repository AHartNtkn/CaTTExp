#!/bin/sh
# Require actual replay verdicts for the Core slice regressions.
set -eu
cd "$(dirname "$0")"

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

OUT="$out" ONLY=97-over-core.ktt:17,99-two-bases.ktt:28 SIDE_FUEL=400 \
  ./cross-check.sh vignettes/97-over-core.ktt vignettes/99-two-bases.ktt

require_verdict() {
  vignette=$1
  item=$vignette.ktt:$2
  if ! awk -v kind="$3" -v item="$item" '
    $1 == kind && $2 == item { found++ }
    END { exit(found != 1) }
  ' "$out/$vignette.rx"; then
    printf 'Expected one %s export for %s\n' "$3" "$item" >&2
    return 1
  fi

  verdict="$vignette.rx: $4 items accepted by both, $5 refused by both"
  verdict="$verdict, $6 known differences, 0 without an answer, 0 with another verdict ("
  if ! grep -Fq "$verdict" "$out/$vignette.txt"; then
    printf 'Expected a definitive matching replay verdict for %s\n' "$item" >&2
    cat "$out/$vignette.txt" >&2
    return 1
  fi
  printf '%s matched the native verdict\n' "$item"
}

require_verdict 97-over-core 17 K 1 0 0
require_verdict 99-two-bases 28 K 1 0 0

# Replay the refusal separately so each verdict has its own exact count.
(
  . ../rocq/env.sh
  ONLY=99-two-bases.ktt:36 KNOWN=../rocq/Tests/replay-known.txt SIDE_FUEL=400 \
    ../rocq/Tests/_build/replay/replay "$out/99-two-bases.rx"
) > "$out/99-two-bases.txt" || { cat "$out/99-two-bases.txt" >&2; exit 1; }
require_verdict 99-two-bases 36 R 0 1 0
