# Agda, Rocq and Lean compared on one slice

**Archived 2026-12-22.** The comparison is done and Rocq was chosen. The port's scope is in `port-scope.md`.

*Thread "Compare Agda, Rocq and Lean ports" (PORT), 2026-12-22. Ledger row S80. Code: `archive/port-trial/`. Contents of a port: `port-scope.md`.*

## Answer

**A port of the settled part to Rocq is worth doing.** It gives one thing Agda cannot: large certificates checked inside the proof assistant, as theorems, in minutes instead of hours. The port can start now, because none of parts 1 to 5 of `port-scope.md` waits on S79 (closed binders) or S40 (chapter 8). Agda stays the place where open rules are tried.

**Lean is not a good second target.** The proofs port equally well, but its kernel ran out of memory (14 GB) on a certificate that Rocq checks in one second. Large checks would have to trust Lean's compiler.

**Most of the speed is available without a port.** Compiled by GHC, the existing Agda checker does the 73.5-minute certificate in 98 seconds. The result is then a program's verdict, not an Agda theorem. This is set up for the kernel's certificates now (`checker/dag-check-compiled.sh`).

## What was ported

The slice is plain CaTT: syntax, typing, substitution, the certified checker (sound and complete), the shared-term checker of `Dag/` with its soundness proof, and the coinductive towers of `Schemes/Tower`. Every statement in it is proved in both systems, with no unproved assumptions. The marks and the kernel's own side condition are not in it.

## Checking large terms

The first two rows are certificates with sharing. The associator is checked as a tree, by the same algorithm in all three systems. Times are single runs on one 4-core machine with 16 GB, and memory is the peak.

| Test | Agda 2.8.0.2 | Rocq 9.3.1, bytecode | Rocq, native code | Lean 4.37.1 kernel |
|---|---|---|---|---|
| 18,794 entries (`DagMid`) | 178 s, 0.4 GB | 1.0 s | 0.7 s | killed at 14 GB, after 141 s |
| 779,079 entries (Horiz3 query 2) | 73.5 min in the earlier run | 106 s, 1.6 GB | 31 s, 1.7 GB | not tried |
| 128-ary associator, plain CaTT | 49 s | 5.3 s | 2.2 s | 57 s, 6 GB |

- The 73.5 minutes come from `dag-certificates.md` (Agda 2.7.0.1, another machine). On this machine Agda 2.8 passed 14 GB while reading the 82 MB data module and was killed. The same earlier run has `DagMid` at 75 s, so this machine or Agda 2.8 is about 2.4 times slower.
- On the certificates, Rocq also gains from machine integers and arrays, which Agda's evaluator lacks. The associator row has the same algorithm and data on both sides, and Rocq is still 9 to 22 times faster.
- Lean's kernel did check the smallest certificate (631 entries), in 17 s and 2 GB. Rocq needs 0.14 s for it. Agda needs 45 s, but its version also compares the query as a tree.
- Rocq's figures leave out loading the data, which takes 24 s for the large certificate.
- Rocq rejected a certificate with one altered digit and a certificate with an altered query. The Lean program rejected the altered query too.

## Compiled programs

| Test | Agda through GHC | Rocq through OCaml | Lean |
|---|---|---|---|
| 18,794 entries | 1.4 s | 0.3 s | 0.3 s |
| 779,079 entries | 98 s, 0.4 GB | 16 s, 0.9 GB | 17 s, 0.6 GB |
| 128-ary associator, plain CaTT | 0.4 s | not run | 0.5 s |

Rocq's extraction needed a one-line repair: its array type comes out as invalid OCaml in 9.3.1.

**At the kernel's side condition** (`sideG` at `ccV`), the 128-ary associator did not finish in 15 minutes by `refl`. Compiled, the Agda checker accepts it in 1 second. The new script runs 86 certificates, their 41 mark checks and 86 negative controls in 2 seconds, after about 6 minutes of type-checking and compiling. All give the expected verdict.

## Proofs

| | Agda | Rocq | Lean |
|---|---|---|---|
| Lines without comments: core, checker, shared-term checker and its proof | 2,399 | 902 | 1,074 |
| Text without most comments | 129 KB | 56 KB | 60 KB |
| Time to check them from nothing | 31 s | about 13 s | about 23 s |

- The Rocq and Lean versions are under half the text. Tactics replace most of Agda's helper functions for case splits. Agda's figure also includes a few things the trial left out, such as suspension.
- Checking proofs is not where a port saves much time. The gain there is about a factor of two.
- **Same structure everywhere.** The mutual definitions and inductions carried over directly. Two things were restructured in both ports: the checker returns a Boolean with a separate soundness proof, where Agda's returns the derivation, and the tables are looked up through functions so that arrays are never trusted.
- **Coinduction.** Rocq has coinductive records, and the tower laws hold by computation as in Agda. Lean allows coinduction only for propositions, so towers had to be encoded as sequences of finite approximations. The encoding is 40 lines, but one law becomes a proved equation. Only five modules in `src` need this.

## What is trusted

| Route | Trusted besides the statement |
|---|---|
| Agda `refl` | Agda |
| Agda compiled | Agda, its GHC backend, GHC. Gives a verdict, not a theorem |
| Rocq bytecode | Rocq's kernel with its virtual machine, and the standard axioms for machine integers. The operations on integers, arrays and strings are built into the kernel |
| Rocq native | The above, and the OCaml compiler |
| Rocq or Lean program | Extraction or the Lean compiler, and the OCaml or C compiler. Gives a verdict, not a theorem |
| Lean kernel | Lean's kernel and three standard axioms. Several independent kernels exist |
| Lean `native_decide` | Lean's compiler as well. Lean 4.38 requires an explicit opt-in |

Rocq's separate checker `rocqchk` did not finish `DagMid` in 100 s, so large Rocq certificates have no practical independent re-check yet.

## The options

| | Keep Agda, compile the checker | Port the settled part to Rocq | Port to Lean | Rust checker only |
|---|---|---|---|---|
| Large certificate as a theorem | hours, and over 14 GB here | 31 to 106 s, plus 24 s to load | only by trusting the compiler | no |
| Verified program | yes, slower | yes | yes | no, it is compared with Agda on test cases |
| Checks every current feature | the integrated kernel does | not until S79 and S40 settle | same | yes |
| Cost | none | rule changes in ported parts are made twice | same | none |

The Rust checker keeps its job in every option. It is the everyday tool, covers the whole system and writes the certificates. A verified checker re-checks its output.

## What a team should do

1. **Start with parts 1, 3 and 4** of `port-scope.md`: core theory, shared-term checker, program. The trial has plain-CaTT versions of most of this, about 1,000 lines, to use or rewrite.
2. **Part 2 next**, side condition and marks. It needs the fast side-condition algorithm proved for the current rule, which is ledger S77(t).
3. **Part 5**, operation heads, can go alongside. Part 6, soundness in the strict model, comes last.
4. **Do not port** the binding formers or chapter 8 before S79 and S40 settle.

The team needs Rocq 9.3 with the standard library and native compilation, `port-scope.md`, `spec/`, the certificates listed in `archive/port-trial/README.md`, and one reviewer who compares every statement with the specification.

## Not tested

- Isabelle and HOL4 with CakeML could also host this theory, since the syntax is a plain data type. CakeML would remove the compiler from the trusted base. Nothing in the trial points to a need for either, but if the compiled program ever has to be trusted alone, CakeML and Rocq's verified extraction are the things to compare.
- The trial says nothing about how well the binder layer or the strict-model proofs port.
