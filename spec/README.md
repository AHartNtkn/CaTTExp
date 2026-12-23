# The system specification

This folder states the system as it currently stands: one file per chapter, read in order. Chapters 6–8 state limits, colimits and free objects in the form a user writes; their universal properties are instances of one rule, the first and the last structure of a signature, stated once in chapter 9, §9.3, so those chapters point forward to it. It records the **current answer** only. Superseded designs, rejected options and the history of how a decision was reached stay in `notes/`, which is the research record; every rule here links to the note that justifies it. **Change history** is not written into the spec: it lives in git and in the ledger (`notes/open-issues.md`), whose rows record what was corrected and why. A spec passage may explain why a rule has its current form, for example by a counterexample to a simpler rule, but it does not narrate earlier versions.

If the spec and a note disagree, that is a bug in one of them. It is recorded in `notes/open-issues.md` (section S) with an owner, and neither document is silently preferred.

## Chapters

[`kernel-summary.md`](kernel-summary.md) states the whole kernel on one page: syntax, judgments and rules, citing the chapters below. It changes in the same PR as the rule it states, and it carries no history or status. The same PR adds the rule's row to the table in `notes/chosen-cells.md`, which says for every cell a rule introduces how it is related to any other cell with the same boundary (`python3 tools/check_chosen_cells.py` lists the rules without a row). It also lists the conditions of the rule's proof, one by one, in `notes/rule-conditions.toml`, each with the words of the rule that state it. `python3 tools/check_rule_conditions.py` must pass before the PR is merged. A PR that removes a rule because it is derived adds what the derivation uses to `notes/derived-rules.toml`, read from the proof, and `python3 tools/check_derived_rules.py` must pass: it fails on a circle, and on a proof that uses a rule no longer on the sheet.

| # | File | Contents | Layer |
|---|---|---|---|
| 0 | [`00-principles.md`](00-principles.md) | No universes; universal properties witnessed by cells; lax by default; the kernel/surface split | both |
| 1 | [`01-core-syntax.md`](01-core-syntax.md) | Pasting shapes, contexts, types, terms, substitution, the coherence rule, the syntax of signatures and their structures, the table of operation symbols | kernel |
| 2 | [`02-lax-core.md`](02-lax-core.md) | The lax core L (two-tier: directed interchange across objects, decided in the free Gray-enriched category 𝔉); uniform L is a studied alternative, `notes/archive/uniform-l-alternative.md` | kernel |
| 3 | [`03-invertibility-markings.md`](03-invertibility-markings.md) | The type t ≡ u of invertible cells, by the coherence rule over contexts that contain them; `inv`, `ps`, `grpd_k`, `trunc n` as data; pseudo = L + invertibility (Theorems 3.5.1, 3.5.2) | kernel |
| 4 | [`04-context-checking.md`](04-context-checking.md) | Pasting contexts for `coh`; arbitrary bases read weakly. §4.4 (the test `⊢hpol`) is above the kernel | kernel (§4.4: not part of the kernel or its checker) |
| 5 | [`05-derived-constructions.md`](05-derived-constructions.md) | Gray tensor of contexts, cylinders, naturality, cones, as algorithms | derived |
| 6 | [`06-limits-representables.md`](06-limits-representables.md) | Limits (last structures of cones), representables, colimits as initial models | kernel extension |
| 7 | [`07-free-objects.md`](07-free-objects.md) | Free objects ⟦Γ⟧ = μ(Δ_Γ) and their derived rules; one sort for objects and shapes | kernel extension |
| 8 | [`08-closed-structure.md`](08-closed-structure.md) | Gray biclosed rules, pseudo gaps and (×-out), marked evaluation A\ᵐC | kernel extension |
| 9 | [`09-ordinary-math.md`](09-ordinary-math.md) | Ordinary mathematics: first and last structures of signatures, h-levels, and what they derive (with descent as two operation symbols) | kernel extension |

## The two layers

- The **kernel** is the set of judgments and rules that a checker must implement and that the semantics interprets. It has no defaults, no implicit arguments, no notation and no elaboration. Everything in a kernel chapter is stated so that it can be decided mechanically.
- The **surface** is what a person writes. Besides notation, defaults and implicit arguments, it may have computation rules the kernel lacks, as long as each computation step elaborates to kernel cells that the checker checks. The adopted surface has no definitional strictness. Associators, unitors and other accepted coherences are inserted automatically as kernel terms (§0.5, Q0.3).
  - **Trust comes from the kernel checker** (the de Bruijn criterion, chapter 0, §0.5). Everything that writes kernel terms (elaborator, coherence inserter, tactics, generators) is an untrusted producer whose output the kernel checker checks. The checker reads shared (hash-consed) terms, so re-checking never expands a tree.
  - The checker is the trusted base. No program checks the whole kernel yet: the table in `kernel-summary.md` §10 says which rules have an implementation and which of those are proved correct. Formal proofs about producers, including conservativity of surface features, are kept as a confidence tool, not as the trust base (`notes/trust-policy.md`).
  - No kernel rule depends on a surface decision. Each chapter ends with a section *Open surface questions*, which lists the choices a surface language must make, with the options and a practical comparison. Each question records its decision under it. All of them are settled; who settled each one, when, and on what evidence is in `notes/surface-decisions.md`.

A kernel rule never depends on a surface choice. A surface choice may change what the user writes and how fast it is checked, never what is derivable.

## Format of a rule

Every rule is given in the same six parts.

1. **Rule.** The inference rule, in the notation of the chapter.
2. **Side condition and decision procedure.** What has to be checked, and how it is decided.
3. **Example.** A small worked instance, accepted or rejected.
4. **Semantics.** What the rule means in the intended models.
5. **Status.** One of the labels below, with ledger IDs (`notes/open-issues.md`) for anything open.
6. **Source.** The notes and code the rule comes from.

## Status labels

| Label | Meaning |
|---|---|
| **Agda-checked** | Stated and proved in `src/` under `--safe` with no postulates. The module is named. |
| **proved** | Proved on paper in a note, or a verified researcher answer, but not machine-checked. |
| **paper only** | Stated in a note, with an argument that is a sketch or with a step still open. The open step has a ledger ID. |
| **stated here** | The notes support the rule but do not state it in this form. The spec's formulation is new, and its agreement with the notes is a ledger item. |
| **open** | Not settled. Ledger ID given. |

## Conventions

Orientation conventions (composition order, Gray tensor, lax and oplax) are fixed in `notes/conventions.md`, and the spec uses them without restating them. In particular `f ; g` is diagrammatic order, and composition across objects is `𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c)` with factors in execution order.
