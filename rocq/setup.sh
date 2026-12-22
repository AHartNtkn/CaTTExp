#!/bin/sh
# Install the Rocq version this project pins, on Debian or Ubuntu, as root.
# It takes about seven minutes on four cores and needs the opam repository
# (opam.ocaml.org) and GitHub. Afterwards, in each shell:  . rocq/env.sh
set -e
command -v opam >/dev/null || { apt-get update && apt-get install -y opam ocaml pkg-config libgmp-dev; }
export OPAMYES=1 OPAMROOTISOK=1
[ -d "$HOME/.opam" ] || opam init --bare --disable-sandboxing -n
opam switch list -s | grep -qx rocq || opam switch create rocq ocaml-system
# coq-native enables native_compute; the project builds without it.
opam install --switch=rocq -j"$(nproc)" rocq-core.9.3.1 rocq-stdlib.9.2.0 coq-native ocamlfind
. "$(dirname "$0")/env.sh"
rocq --version
