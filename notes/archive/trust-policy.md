# Where trust comes from: the kernel re-checks (2026-12-16, ledger S62): archived sections

**Archived 2026-12-22.** Sections moved out of the live note [`../trust-policy.md`](../trust-policy.md), with their old numbers. Reason: the replaced policy, the review's objections and the options are history; the outcome and reasons are in `design-decisions.md` §15.

## 1. The policy being replaced

S19 (2) and spec §0.5 said: every layer above the kernel (elaborator, rewrite system, tactic) is proved conservative over the kernel, the proof is formalized once, and the layer's output is then trusted on the strength of that proof and "not sent back through the kernel term by term, which would make checking slow and memory-hungry". S20 listed the components whose correctness still rested on a re-check, as debts to be paid by proofs.

## 2. The review's objections, checked against the repository

**(a) It inverts the de Bruijn criterion.** In Lean, Rocq, Isabelle and HOL the kernel is small and stable and the producer layer is far larger and changes constantly. Requiring a formalized correctness proof before each producer change either stalls producer work or gets abandoned. The project's own record agrees:
- *The largest producer here is the RC generator,* and proving it correct has been in progress since 2026-11-22 (S20 (i): stages 1–3d done, the descent `RcD` typed by proof but its plan oracle and the layered fillers in dimension ≥ 2 still open). Over the same weeks the producer itself changed many times (`rc-generator.md` §7 log: new heuristics, the descent, the top-rank step, memory fixes).
- *Re-checking already carried the large results.* The Horiz3 query (2) answer and the whole Horiz3 cone context are certified by re-checking their output, through the sharing-aware checker (`dag-certificates.md`: 779,079 items in 73.5 min, 1.13M items in 130 min, both by Agda's evaluator under `--safe`).
- *Producers had real bugs.* The Python term kernel `tools/catt.py` needed three fixes on 2026-11-25 before query (2) could be answered (`rc-generator.md` §7), and `rc_events` rejects heuristic sub-queries whose two sides have different strict images. Under the S19 policy, an unverified producer with such a bug would be unsound. Under the de Bruijn policy it can only produce a rejected term.

**(b) It solves the wrong performance problem.** Re-checking is slow when terms are walked as unshared trees. The Horiz3 answer is 2.6·10¹¹ nodes as a tree and 0.74M distinct subterms (`dag-certificates.md`); the RC generator's own memory failures (12 GB, 15 GB) were tree walks and were fixed by identity-keyed memos (`rc-generator.md` §7, 2026-11-23 and 2026-11-24). `BrepInitCohComposite`'s boolean checks exceed 15 GB under `refl` and run in a compiled GHC build of the same certified checker (`binder-representability.md`). In each case the cost came from the representation or from Agda's evaluator, not from checking as such. Sharing fixes it, and the project already has sharing-aware checking with a soundness proof (`Dag.Sound`).

**(c) The tension with Q0.3 is real.** The adopted surface inserts coherences as kernel terms (spec Q0.3, `surface-conservativity.md` §5.5). So the elaborator pays for building those terms anyway, and §0.5 already counts "one side-condition check per inserted head" as the cost of insertion. Re-checking the inserted term costs the same checks again, once, and buys independence from the inserter's correctness. Not re-checking saves at most a constant factor and gives up the safety.

## 3. Options (standard 3)

| | A. Trust by proof (S19 policy) | B. Kernel re-checks; proofs are confidence (adopted) | C. Re-check by default, trust a producer once its proof is done |
|---|---|---|---|
| Trusted base | kernel checker **and** every producer's formal proof, **and** the link between each proof and the code that runs | kernel checker (its formal proof) | kernel checker, plus each producer that has been promoted |
| A producer changes (new heuristic, new tactic) | the proof must be updated before the change is used | the change is used at once; a wrong term is rejected | as B until promoted; as A after |
| A producer has a bug | possibly unsound | a rejection, reported to the user | unsound if the producer was promoted |
| Cost of checking | none for producer output | one kernel check per accepted declaration, on shared input | as B, less for promoted producers |
| What must be formalized before use | everything | the checker | the checker |

**Worked examples.**
1. *The coherence inserter discharges an associator.* Under all three, it emits coh_{Δ, (f;g);h → f;(g;h)}[σ] as a kernel term. Under B the checker then checks Δ ⊢ps, the side condition on Δ and σ's typing; the inserter already ran the same side-condition check to choose the head, so the extra cost is one repeat of that check. Under A nothing is checked again, and the correctness of the inserter's head choice rests on `Surface/Insertion*` being a faithful model of the running code.
2. *The Horiz3 cone.* Under B the 31-entry cone context is checked once on its shared table (1.13M items). That has been done, in Agda's evaluator. Under A it would be trusted only once `RCProc`'s descent is proved total and the running Python generator is replaced by the proved procedure or shown to agree with it, neither of which exists yet.
3. *A user writes a new tactic that searches for fillers.* Under B the tactic needs no proof: its output is checked like any term. Under A the tactic cannot be used until its conservativity is formalized. Under C it can be used, re-checked, until someone promotes it.
4. *Mark inference (Q3.3 option B).* It writes the inferred marks into the elaborated context. Under B the kernel checks the declaration in that context. What the user must see is the elaborated **statement**, marks included (§4.4); the inference procedure itself needs no proof for soundness.

**Why B over C.** C is B with an extra way to enlarge the trusted base. It only pays off for a producer whose output is too expensive to re-check even with sharing, and no such producer is known: the largest output in the project (the Horiz3 cone) re-checks in about two hours in Agda's evaluator, and a native checker on the same table is the runnable-checker thread's job. If one appears, C can be adopted for it then, as a recorded exception.

## 5. Status

- The policy: decided here, on the evidence of §2–3.
- Sharing-aware checking with a soundness proof: **Agda-checked** (`Dag.Sound`, `Dag.QEq`; `dag-certificates.md`), for coherence-only CaTT terms. Extending the table format to the uniform kernel's marks and to the binder kernel's heads (BREP, DESC) is open (S62(a)).
- The kernel checker's correctness for the uniform rules: Agda-checked relative to the layer presentations (S3, S3a open).
- Open: (a) the shared input format for every kernel head and mark, with `Dag.Sound` extended to it; (b) a native (non-Agda-evaluator) implementation of the checker of §4.1 item 2 whose agreement with the Agda checker is tested (owned by the runnable-checker thread); (c) step certificates for the side condition's reachability search (§4.3), with a soundness proof in `Uniform/`.
