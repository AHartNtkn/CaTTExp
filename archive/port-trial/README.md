# Port trial: one slice in Rocq and Lean 4

*2026-12-22, for `notes/archive/port-comparison.md` (ledger S80). This is evidence for a comparison, not the start of the port, and nothing depends on it. Rocq was chosen, and the port is `rocq/`.*

The slice is plain CaTT: syntax, pasting contexts, typing over any side condition, scoping, substitution, weakening, the certified checker (sound and complete), the shared-term checker of `Dag/` with its soundness theorem, and the coinductive towers of `Schemes/Tower`. Suspension, uniqueness of types, marks and the kernel's side condition are not in it.

| file | Agda module |
|---|---|
| `Syntax`, `Typing` (Lean: in `Syntax`) | `Syntax`, `Signature`, `Pasting`, `TypingWith`, `Typing` |
| `Subst` | `Subst`, `Weakening` |
| `Check` | `PastingCheck`, `CheckWith`, `Completeness` |
| `Dag`, `Decode` | `Dag/{Table,Trie,NatMap,Unfold,Check,QEq,Run}` |
| `DagSound` | `Dag/{Lemmas,Sound}` and the proof half of `Dag/QEq` |
| `Tower` | `Schemes/Tower` (module `Generic`) |
| `Assoc` | benchmark: the n-ary associator in plain CaTT, checked as a tree |

**Rocq 9.3.1** (`rocq-core`, `rocq-stdlib` 9.2.0, `coq-native`), in `rocq/`:

    ulimit -s unlimited      # the native compiler and the program need a deep stack
    for f in Syntax Typing Subst Check Dag Decode DagSound Tower Assoc; do rocq compile -Q . CaTT $f.v; done
    python3 ../to_rocq.py DATA.agda QTABLE.agda . Name    # NameData.v, Name_vm.v, Name_native.v
    mkdir -p _ext && rocq compile -Q . CaTT Extract.v     # dag.ml, dag.mli

The extracted files write the array type as `'a1 'a Parray.t`, which OCaml rejects (a fault in Rocq 9.3.1's `ExtrOCamlPArray`); `sed -i "s/ 'a Parray\\.t/ Parray.t/g" dag.ml dag.mli` repairs it. Then `ocamlfind ocamlopt -O3 -w -a -thread -package rocq-runtime.kernel -linkpkg dag.mli dag.ml main.ml -o dagcheck`. The program reads the text file made by `to_text.py`.

**Lean 4.37.1**, core library only, in `lean/`: compile each file with `lean -o F.olean -c F.c F.lean` (`LEAN_PATH=.`), the C files with `leanc`. `to_lean.py` writes a certificate as a Lean module.

**Agda**, in `agda/`: `DagH3Run` runs the existing `runCertQ`, compiled by GHC, on the strings of `DagHoriz3Q2Data` saved as text files. `AssocB` and `AssocRun` are the tree benchmark.

Certificates used: `Generated/DagSmall*`, `Generated/DagMid*`, and `DagHoriz3Q2{Data,QTable}.agda` from the branch `data/horiz3-certificate` (82 MB unpacked, stored there compressed with `xz`).
