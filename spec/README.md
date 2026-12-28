# The system specification

This folder states the system as it stands now.

- [`kernel-summary.md`](kernel-summary.md), called the **sheet**, states the whole kernel on one page: syntax, judgments, rules, and what is derived. Each rule is stated there and only there.
- The **chapters** explain the sheet, in order, for a reader who knows CaTT: why each rule is there, how it is decided, what it means, and what follows from it.
- [`notes/spec-status.md`](../notes/spec-status.md) says for each chapter what is proved, what is machine-checked, what is open, and where the arguments are.

A reader who wants to understand the system reads the chapters. A reader who wants to check something reads the sheet.

Rejected designs, history and review reports are in `notes/`, and not here. A chapter may explain a rule by a counterexample to a simpler one, but it does not narrate earlier versions. If the spec and a note disagree, that is a bug in one of them, and it is recorded in `notes/open-issues.md` (section S) with an owner.

## Chapters

| # | File | Contents | Layer |
|---|---|---|---|
| 0 | [`00-principles.md`](00-principles.md) | No rule for universes; universal properties witnessed by cells; lax by default; the kernel/surface split | both |
| 1 | [`01-core-syntax.md`](01-core-syntax.md) | Pasting shapes, contexts, types, terms, substitution, the coherence rule, the syntax of signatures and their structures, the table of operation symbols | kernel |
| 2 | [`02-lax-core.md`](02-lax-core.md) | The lax core L (two-tier: directed interchange across objects, decided in the free Gray-enriched category 𝔉) | kernel |
| 3 | [`03-invertibility-markings.md`](03-invertibility-markings.md) | The type t ≡ u of invertible cells, by the coherence rule over contexts that contain them; `inv`, `ps`, `grpd_k`, `trunc n` as data; pseudo = L + invertibility (Theorems 3.5.1, 3.5.2) | kernel |
| 4 | [`04-context-checking.md`](04-context-checking.md) | Pasting contexts for `coh`; arbitrary bases read weakly. §4.4 (the test `⊢hpol`) is above the kernel | kernel (§4.4: not part of the kernel or its checker) |
| 5 | [`05-derived-constructions.md`](05-derived-constructions.md) | Gray tensor of contexts, cylinders, naturality, cones, as algorithms | derived |
| 6 | [`06-limits-representables.md`](06-limits-representables.md) | Limits (last structures of cones), representables, colimits as initial models | kernel extension |
| 7 | [`07-free-objects.md`](07-free-objects.md) | Free objects ⟦Γ⟧ = μ(Δ_Γ) and their derived rules; one sort for objects and shapes | kernel extension |
| 8 | [`08-closed-structure.md`](08-closed-structure.md) | Gray biclosed rules, pseudo gaps and (×-out), marked evaluation A\ᵐC | kernel extension |
| 9 | [`09-ordinary-math.md`](09-ordinary-math.md) | Ordinary mathematics: first and last structures of signatures, h-levels, and what they derive, fibrations and descent | kernel extension |
| 10 | [`10-surface.md`](10-surface.md) | What the surface language does, and why | surface |

Chapters 6 and 7 treat limits, colimits and free objects before chapter 9 states the rule they are instances of, the rule for the first and the last structure of a signature. They come first because they are the familiar cases.

## The two layers

- The **kernel** is the set of judgments and rules that a checker implements and the semantics interprets. It has no defaults, implicit arguments, notation or elaboration.
- The **surface** is what a person writes. A surface choice may change what is written and how fast it is checked, never what is derivable. No kernel rule depends on one. What produces kernel terms is not trusted; the checker is (chapter 0, §0.5).

## Changing a rule

A change to the kernel changes the sheet, and in the same PR:
1. the chapter that explains the rule, if its reason, decision, example or meaning changes;
2. the rule's row in `notes/chosen-cells.md`, which says for every cell the rule introduces how it is related to other cells with the same boundary (`python3 tools/check_chosen_cells.py` lists the rules without a row);
3. the conditions of the rule's proof in `notes/rule-conditions.toml`, each with the words of the rule that state it (`python3 tools/check_rule_conditions.py` must pass);
4. if a rule is removed because it is derived, what the derivation uses in `notes/derived-rules.toml` (`python3 tools/check_derived_rules.py` must pass; it fails on a circle and on a proof that uses a removed rule);
5. the status in `notes/spec-status.md`.

## Conventions

Orientation conventions (composition order, Gray tensor, lax and oplax) are fixed in `notes/conventions.md`, and the spec uses them without restating them. In particular `f ; g` is diagrammatic order, and composition across objects is `𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c)` with factors in execution order.
