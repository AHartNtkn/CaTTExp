#!/bin/sh
# Run kcheck on the example of the main README: its ```ktt blocks, in order,
# as one file. Run it after a change to the checker's syntax or to that README.
set -e
cd "$(dirname "$0")"
cargo build --release -q 2>/dev/null || cargo build --release      # the second one shows the error
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
awk '/^```ktt$/{p=1;next} /^```$/{if(p)print"";p=0} p' ../README.md > "$D/readme.ktt"
test -s "$D/readme.ktt"
./target/release/kcheck "$@" "$D/readme.ktt"
