# Where trust comes from: the kernel re-checks (2026-12-16, ledger S62)

*Thread "Revisit trust policy, split_F and the universe cost". Prompted by point 2 of an external review that Anthony forwarded on 2026-12-16 with "which I think are right", about the review as a whole. Replaces the policy of ledger S19 (2) and of spec §0.5 "Trust comes from proof, not from re-checking". Companion notes: `dag-certificates.md` (sharing-aware checking, G6), `surface-conservativity.md` §5.5 (coherence insertion), `rc-generator.md` (the largest producer in the project).*

> **Scope (2026-12-22, ledger S87).** This was settled while uniform L was the kernel, where a strict surface is not conservative. It stands for every producer that emits kernel terms. Whether an always-strict surface (Q0.3, option A) is elaborated and re-checked, or trusted by a conservativity theorem, was open. **Settled 2026-12-30 (S87): it is elaborated and re-checked, with sharing.** The comparison:
> - Re-checking catches faults in the elaborator, while Theorem F≡ covers only the rules.
> - Its cost is the one this note already answers with sharing.
> - The strict surface's elaborated term contains the same cells as insertion's, so nothing extra is checked.
> - If F≡ holds (argued and read, with Rocq for the word fragment), skipping the check would be sound for a correct elaborator. So the check guards the implementation.
> - This is the project's choice on evidence. It answers the cost half of the objection of 2026-11-22 only so far as measured: vignettes 214 and 215 (91 items of inserted cells) check in 0.18 s together, and no large file has been measured (`reviews/pr4638-strict-surface-2026-12-30.md` §2).

## 0. Result

- **Adopted: the de Bruijn criterion.** Every judgment the system accepts is accepted by one small checker, which decides the kernel's rules on the kernel term it is given. Everything that writes kernel terms (the elaborator, the coherence inserter, mark inference, tactics, the relative-coherence generator, cone and cylinder generators) is a **producer**. Producers are untrusted: their output is checked by the kernel checker before anything depends on it.
- **The trusted base is the kernel checker.** Formalization is where its trust comes from: the checker's soundness and completeness for the kernel's rules are proved in Agda (ledger S3, the KERN thread). That is the only place where an Agda proof is part of the trust argument.
- **Formal proofs about producers stay, as a confidence tool.** A proof that a producer always returns well-typed terms (for example `Surface/Insertion*`, `RCProc`) tells us that the producer never fails where it should succeed. It finds bugs and documents the algorithm. It is no longer a precondition for using the producer, and the producer's output is re-checked whether or not such a proof exists.
- **Sharing is part of the kernel's input format, not a definitional equality.** The checker reads terms as hash-consed tables (a DAG: each node is a variable, or a head applied to earlier nodes), and a named definition is a named node. A node denotes its unfolded tree. Judgments are about unfolded terms, and identity of terms is syntactic identity of the unfolded trees, so no conversion rule is added (§4.2). This is what makes re-checking affordable (§3).
- **Certificates where a judgment is existential.** Where the checker would otherwise search (reachability in the side condition, invertibility by evidence), a producer may attach a witness that the checker verifies step by step. The checker's own decision procedure remains, and decides everything a certificate does not cover (§4.3).

## 1. The policy being replaced

*Archived 2026-12-22 in [archive/trust-policy.md](archive/trust-policy.md): the replaced policy, the review's objections and the options are history; the outcome and reasons are in `design-decisions.md` §15.*

## 2. The review's objections, checked against the repository

*Archived 2026-12-22 in [archive/trust-policy.md](archive/trust-policy.md): the replaced policy, the review's objections and the options are history; the outcome and reasons are in `design-decisions.md` §15.*

## 3. Options (standard 3)

*Archived 2026-12-22 in [archive/trust-policy.md](archive/trust-policy.md): the replaced policy, the review's objections and the options are history; the outcome and reasons are in `design-decisions.md` §15.*

## 4. The adopted policy in detail

### 4.1 Three parts

1. **The kernel theory**: the rules of spec chapters 1–9. It says what is derivable, and it does not change with any implementation.
2. **The kernel checker**: a program that decides the kernel's judgments on its input. It is the trusted base. It is small, changes rarely, and its soundness and completeness for the rules are proved in Agda (S3; `archive/agda/src/CaTTExp/Uniform/`, `archive/agda/src/CaTTExp/Dag/`). It implements the rules only. The test `⊢hpol` (spec §4.4) and derived rules are not in it (`kernel-shortcuts.md`).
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

*Archived 2026-12-22 in [archive/trust-policy.md](archive/trust-policy.md): the replaced policy, the review's objections and the options are history; the outcome and reasons are in `design-decisions.md` §15.*
