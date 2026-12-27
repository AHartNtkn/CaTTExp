# Reading of the researcher prompt on a directed universe

*Begun 2026-12-23, finished 2026-12-27, ledger S139. By "Verify the repaired inner interchange proof", at the coordinator's request. Read: `conjectures/outbox/directed-universe.md`, as it stands after the coordinator's change (lax or pseudo in the main question) and Anthony's note of 2026-12-23. The scope is the citations, the questions, and whether the prompt stands alone. The mathematics of §2, O1 to O4, Theorem C and T1 to T12 was given to "Check kernel derivations and decidability", and is not judged here.*

*The text already has answers: `conjectures/outbox/directed-universe-answer.md` and the files beside it. This reading does not cover them.*

## 0. Verdict

- **The questions are good.** The main question is general, and either answer would settle it. I found no paper that answers it, and no part that is trivial or that contradicts a fact stated in the prompt.
- **Of the 20 papers, 16 say what the prompt says.** One statement is wrong ([ORW] and [L2], on the versions of (∞,ω)-categories), one leaves out a hypothesis ([AM]), and one paper is cited for the wrong setting ([LOPS]). A fourth point is a missing fact: T5 is a theorem in the model.
- **It stands alone, except for Anthony's note** before Appendix A, which speaks of "our kernel" and "the draft". Its content is now in the main question. A few terms need a gloss.
- None of this changes what is asked. The answers say that they work in the inductive model, which the prompt describes correctly, so the error on [ORW] should not touch them. It matters for a next version.

## 1. Citations

Each paper was opened at the place cited, or at its abstract and main theorems where the prompt cites no place.

| # | Place | What the paper says | Change |
|---|---|---|---|
| 1 | §1.1, [ORW] and [L2]: "There are two versions" | [ORW] §1.3 has a strictly decreasing chain of four: the limit along cores; the coinductively complete ones, where a cell with an endless tower of inverses is invertible; the ω-complete ones; the limit along localisations. So the prompt's "coinductive" version, defined by towers, is the second, and is not the limit along localisations. In §4.1 item 7 the word means the terminal coalgebra of [G], which is that limit. The prompt uses one name for two different things. [L2] does not discuss the matter | Name the versions by their definitions. Drop [L2] there |
| 2 | §4.1 item 4, [AM] | Theorem A is about a *presentable* (∞,2)-category | Add the hypothesis |
| 3 | §1.3, [LOPS] | It is about universes in cubical models, with a modality for global elements. It has no directed contexts | Cite it as the cubical case of the same restriction. [GWB1] and [GWB2] are the directed case |
| 4 | T5, no citation | [L1] §§4.2.3 and 4.2.4 has lax Kan extensions, and presheaves as the cocompletion under lax colimits | Say so. In the model "the right class of colimits" is known, and the question is about 𝕋 |
| 5 | §1.1, [GH1] | "Oriented" means enriched on the left in the lax Gray product, or on the right in the oplax one; the other two are "antioriented" (§1.6) | Add "up to the convention for ⊗" |

Correct as cited: [AGH], [B], [C], [CRS], [FM], [G], [GH1] (with the remark in row 5), [GH2], [GH3], [GWB1], [GWB2], [L1], [MRR], [N], [R], [SW]. Two of them the author had checked by title only:
- [B], Theorem 6.1: homotopy canonicity for homotopy type theory with a cumulative hierarchy of univalent universes. ✓
- [N], Theorem A: straightening for (∞,d)-categories, as an equivalence of (∞,1)-categories. ✓

## 2. The questions

**General and ambitious: yes.** The main question asks for the notion, its rules, their metatheory and the consequences, or a proof of impossibility. The case of groupoids is only a fallback.

**Answered in the literature: no.** I searched for directed universes of (∞,ω)-categories, for universes in CaTT, and for directed type theories with lax transformations. The nearest work is about models, or about (∞,1)-categories:
- E2, first half: the universal fibration of oriented categories is in [GH2] and [GH3], as the prompt says. What is open is the theory.
- [Directed type theory, with a twist](https://arxiv.org/abs/2602.17480) and [Synthetic 1-categories in directed type theory](https://arxiv.org/abs/2410.19520) are about 1-categories, by abstract. The first has universes of types with directed univalence.

**Trivial or contradictory: no.** F2 is close to Theorem C with §4.3, but it asks for a comparison that these do not give.

**Vague: two places,** neither fatal.
- B, "closure should be one principle and not a list". By O4 closure means a different thing for different operations, so the condition may fail for a reason that says nothing against a proposal. Ask for one principle *or a proof that several are needed*.
- T6 leaves the notion of presentable object open. That is deliberate. One line should say which consequence is wanted, for example that P(C) is presentable.

**Missing.**
1. *Universal properties already studied one dimension down.* A.2 asks what determines U. For discrete opfibrations this is the theory of classifiers in 2-toposes: [Weber](https://arxiv.org/abs/math/0606393), [Helfer](https://arxiv.org/abs/2407.19358) (the classifier is an internal topos), [Mesiti](https://arxiv.org/abs/2401.16900). It builds on Street and Walters, *Yoneda structures on 2-categories*.
2. *The universe as an axiom of a synthetic theory.* Cisinski, Cnossen, Nguyen and Walde do this for (∞,1)-categories, in a book in progress that [GWB2] and [SW] cite. [Cisinski and Nguyen](https://arxiv.org/abs/2210.08945) derive straightening from a univalence property of the universal cocartesian fibration, which is a direction F1 could follow.

## 3. Standing alone

- *Anthony's note* ("What gave me pause"). It speaks of "our kernel", "the draft" and "a late section". Someone who has only this file knows none of these. The main question and part A.1 now say the same, so a next version can leave it out.
- *Terms used without a definition:* "directed univalent" (§4.1 items 3 and 5; the meaning comes only with (dua) in §4.3); "separated premetric" (T9); "relatively κ-compact" (§4.1 item 4, standard in [AM]). One clause each is enough for the first two.
- §2 is enough to read the questions. An expert who wants to check a derivation in 𝕋 would need the full rules, and the prompt says that it is brief there.

## 4. Follow-ups

| Item | Owner |
|---|---|
| The changes of §§1 to 3, if the prompt is revised or sent again | "Design a universe of ω-categories" |
| The mathematics of the prompt | "Check kernel derivations and decidability" |
| Reading the answers of 2026-12-23 to 2026-12-27 | "Design a universe of ω-categories" (S139) |
