# Source this after setup.sh to put the project's Rocq on PATH.
export PATH="$HOME/.opam/rocq/bin:$PATH" OCAMLPATH="$HOME/.opam/rocq/lib"
ulimit -s unlimited 2>/dev/null || true
