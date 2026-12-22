# Where trust comes from: the kernel re-checks (2026-12-16, ledger S62)

*Thread "Revisit trust policy, split_F and the universe cost". Prompted by an external review that Anthony forwarded on 2026-12-16 and judged right (its point 2). Replaces the policy of ledger S19 (2) and of spec §0.5 "Trust comes from proof, not from re-checking". Companion notes: `dag-certificates.md` (sharing-aware checking, G6), `surface-conservativity.md` §5.5 (coherence insertion), `rc-generator.md` (the largest producer in the project).*

## 0. Result

- **Adopted: the de Bruijn criterion.** Every judgment the system accepts is accepted by one small checker, which decides the kernel's rules on the kernel term it is given. Everything that writes kernel terms (the elaborator, the coherence inserter, mark inference, tactics, the relative-coherence generator, cone and cylinder generators) is a **producer**. Producers are untrusted: their output is checked by the kernel checker before anything depends on it.
- **The trusted base is the kernel checker.** Formalization is where its trust comes from: the checker's soundness and completeness for the kernel's rules are proved in Agda (ledger S3, the KERN thread). That is the only place where an Agda proof is part of the trust argument.
- **Formal proofs about producers stay, as a confidence tool.** A proof that a producer always returns well-typed terms (for example `Surface/Insertion*`, `RCProc`) tells us that the producer never fails where it should succeed. It finds bugs and documents the algorithm. It is no longer a precondition for using the producer, and the producer's output is re-checked whether or not such a proof exists.
- **Sharing is part of the kernel's input format, not a definitional equality.** The checker reads terms as hash-consed tables (a DAG: each node is a variable, or a head applied to earlier nodes), and a named definition is a named node. A node denotes its unfolded tree. Judgments are about unfolded terms, and identity of terms is syntactic identity of the unfolded trees, so no conversion rule is added (§4.2). This is what makes re-checking affordable (§3).
- **Certificates where a judgment is existential.** Where the checker would otherwise search (reachability in the side condition, invertibility by evidence), a producer may attach a witness that the checker verifies step by step. The checker's own decision procedure remains, and decides everything a certificate does not cover (§4.3).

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

## 4. The adopted policy in detail

### 4.1 Three parts

1. **The kernel theory**: the rules of spec chapters 1–9. It says what is derivable, and it does not change with any implementation.
2. **The kernel checker**: a program that decides the kernel's judgments on its input. It is the trusted base. It is small, changes rarely, and its soundness and completeness for the rules are proved in Agda (S3; `src/CaTTExp/Uniform/`, `src/CaTTExp/Dag/`). Checker optimisations that change what is computed but not what is accepted live here, inside the trusted base, and each comes with a formalized correctness proof before it is enabled. The fast path `⊢hpol` (spec §4.4) is one: it lets the checker use Γ as its own resolution, so it must be proved to give F(Γ) ≃ Free(Γ) for each base rule before that rule is used.
3. **Producers**: everything that writes kernel terms for the checker. They are untrusted. Their output is checked by 2. They may be formalized, and the project's standing practice (standard 8) is to formalize where that finds problems, but formalization is not required for use.

### 4.2 Sharing without a definitional equality

The checker's input is a table of nodes in one id space, topologically sorted, as in `Dag`'s certificates: a variable, a head applied to earlier node ids, a context, a type, a coherence head. A **definition** `name := t` is a named node, and later declarations refer to it by id. A node **denotes** its unfolded tree (`Dag.Unfold`). Every judgment is about unfolded terms, and two terms are identical exactly when their unfolded trees are, which is CaTT's syntactic identity.
- *No new definitional equality.* There is no rule that turns one term into a different one, and no conversion check. A reference to a node is not a redex: it is another way of writing the same tree, as a pointer is. Standard 5 ("no definitional β/η or other definitional equalities beyond CaTT's style") is satisfied because the equality used is still syntactic identity.
- *Deciding identity on shared input.* For hash-consed input, equal trees have equal ids, so identity is decided by comparing ids. For arbitrary input, the checker compares nodes structurally with a memo of pairs already shown equal (`Dag.QEq`), which is sound for any table and complete for hash-consed ones. Neither unfolds a tree.
- *Checking each node once.* A typing claim "in context c, node n has type A" is checked once from the claims of its subterms (`Dag.Check`), so a node used many times is typed once. The soundness theorem (`Dag.Sound.certified`, `certifiedQ`) says that if every node and claim passes, every claim is a derivation of the unfolded judgment.
- *Opacity (2026-12-16, ledger S76, `opaque-definitions.md`).* A named node is transparent: a client may use its unfolding, so changing a body can break clients. A **opaque definition** is the opaque alternative. It is a head of the signature whose interface (arity context, type, marks) is established once from a checked body, typed by (op) and (opq-mark) without reading the body. It is a kernel rule, so it sits in the trusted base. What justifies it is the conservativity theorem: unfolding eliminates opaque heads (`CaTTExp.Opaque.Conservative`). `kcheck --unfold-opaque` tests that theorem on the implementation, by re-checking every check after unfolding.
- *Precedent.* The CaTT implementation `catt` (Finster–Mimram, continued by Benjamin) already has named definitions, and the de Bruijn-criterion proof assistants share terms in their kernels. What is new here is only that the shared form is the kernel's official input, so that re-checking never expands a tree.

### 4.3 Certificates

Some kernel judgments are decided by search. The side condition is a breadth-first search over (vertex, accumulated support) pairs in F(Δ, μ_Δ^eq) (spec §2.3), and invertibility can be shown by evidence (spec §3.7). Where a judgment is existential, a producer may attach a witness (a path of listed replacements, or an `inv(t; s, s′, l, r; e_l, e_r)` evidence term) and the checker verifies it step by step. Where a judgment has a universal part (the forced lift: every simple witness reaches the same cell; a rejection), the checker decides it with its own procedure. A certificate is an accelerator for the checker, never a substitute for a rule, and an absent or wrong certificate only means that the checker falls back to its own search or rejects.

### 4.4 What the surface still owes

Under the de Bruijn policy the surface cannot make the system derive something false, because nothing is accepted that the checker has not checked. What remains is **fidelity of statements**: the elaborated statement (context, marks, type) must be the statement the user meant. Statements are small next to proofs, so the surface shows the elaborated statement on request and in every error, inferred marks included (Q3.3 option B already requires this). A proof that elaboration of statements is faithful is useful and can be formalized, but it is about meaning, not about soundness.

### 4.5 What changes elsewhere

- **S19 (2)** ("surface output is not re-checked") is reversed. S19's mathematics (which strictifications would be conservative, `surface-conservativity.md`) is unaffected and stays as theorems. It no longer gates any surface feature, since a surface feature that emits kernel terms is checked whatever it does.
- **S20** changes direction. Its components (the RC generator, `GrayCtx.Elab`, the presentations of the uniform checker's layers) are producers, already re-checked, and that is now the intended state rather than a debt. The formal correctness work on them (RCProc stages, the S3a presentations) continues as confidence work. One part of S20 (iii) is inside the trusted base, not a producer: the presentation of each layer of the uniform checker from raw T₁₂ syntax is what the checker computes with, so its correctness is part of the checker's correctness proof (S3a).
- **Spec §0.5, §0.6, §4.4, README** are restated (this PR).
- **The runnable checker** (thread "Build a runnable kernel checker and dogfood proofs") is the checker of §4.1 item 2, with the input format of §4.2.

## 5. Status

- The policy: decided here, on the evidence of §2–3.
- Sharing-aware checking with a soundness proof: **Agda-checked** (`Dag.Sound`, `Dag.QEq`; `dag-certificates.md`), for coherence-only CaTT terms. Extending the table format to the uniform kernel's marks and to the binder kernel's heads (BREP, DESC) is open (S62(a)).
- The kernel checker's correctness for the uniform rules: Agda-checked relative to the layer presentations (S3, S3a open).
- Open: (a) the shared input format for every kernel head and mark, with `Dag.Sound` extended to it; (b) a native (non-Agda-evaluator) implementation of the checker of §4.1 item 2 whose agreement with the Agda checker is tested (owned by the runnable-checker thread); (c) step certificates for the side condition's reachability search (§4.3), with a soundness proof in `Uniform/`.
