# Q0.3 now that signatures and cones are contexts

> **Superseded 2026-12-30.** With the first-or-last rule in the spec, the cell that carries an entry along a morphism is the former (nat), so ≈ is a congruence there and signatures are no longer an exception. The re-indexing of §3 is withdrawn, and the elaborator inserts one comparison at each entry instead (`../surface-faithfulness.md` §1, point 8).

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Ledger S66. Checks the (BREP-cone) exception of Q0.3 against chapter 9 §9.3 as merged (PRs 2991, 3009: signatures and cones are plain contexts, and the user writes the cone entries). [argued, unread]*

## 1. Answer

**Not entirely, but the user never writes anything.** Dropping an identity and reassociating inside an entry become ordinary uses of ≈, under one condition on chapter 9. Whisker distribution, and replacing a coherence by an identity, inside an entry *between cells* still give different cone cells. So for them the exception stays in ≈, but the elaborator inserts the re-indexing itself (§3).

**The condition.** Chapter 9 says that the cell of a model morphism at an entry r is "a cell of type ≡ between σ_r and τ_r, moved along the earlier ones by a coherence", and the exact term is open (item 2 of `archive/sheet-section-6-draft.md`). For (A) and (U) to pass, that coherence has to be the **generic** one that moves a cell along cells at its two ends, over (a, a′, b, b′, k_a : a ≡ a′, k_b : b ≡ b′, m : a ≡ b) at a′ ≡ b′ (and its arrow form), applied to the naturality cells of r's ends. If it were one coherence whose type contains r's word, nothing would pass: such a coherence is mixed, and the faithfulness proof compares mixed coherences by their heads literally (`surface-faithfulness.md` §3.1.3, step 4).

## 2. Why

1. *Entries between maps.* Here r : u ≡ v with u, v composites of operations. Chapter 9: "for a composite of operations the naturality is the composite of the cells of h". So the naturality cell of u is a word in h's cells, and u ≈ u′ gives naturality cells that are ≈ by (i). With the generic moving coherence, the cell type at r is ≈ too, by congruence in its arguments. (D₀) cannot occur here: it needs a composite of cells of dimension ≥ 2.
2. *Entries between cells.* Here r : u ≡ v with u, v cells built from earlier cell entries, composites and whiskers by maps. The naturality of u along h is again computed by recursion on u. At a composite it is the composite, so (A) and (U) pass as in item 1. At a whisker f ◃ x it contains the interchanger of h's invertible component at f with x. That is an interchanger with an invertible factor: a mixed coherence, an atom, never ≈ 1 (`surface-faithfulness.md` §0). f ◃ (α ∗ β) gives one and (f ◃ α) ∗ (f ◃ β) two. They are joined by a cell, but they are not ≈, and the proof does not identify two mixed coherences with the same ends (point 7 of §1 there). A step by (ii) is the same: it replaces a coherence by an identity, and the naturality of a coherence is not ≈ 1 by any clause.
3. *Faithfulness for the steps that pass.* Row (c) of `surface-faithfulness.md` §3.2: the re-indexing of the former along a change of the signature by cells of type ≡, with loops acting trivially, from (intro), (β) and (uniq) of §9.3. The old row was blocked only by the typing of the computed cells, which items 1–2 settle for (A) and (U).
4. *Indexes.* An index is now a finite context Θ inside ⟦Θ⟧, and a Θ-diagram is a substitution instance of Θ. Its cells are not computed by recursion on words. So whether the normal form of §1.1 is still needed is a separate check, which this note does not make.

## 3. What the user sees

- A lemma stated for a signature or cone whose entries are written with one bracketing, or with an identity, applies to the same signature written another way. Nothing is shown.
- A signature whose entry between cells has f ◃ (α ∗ β) where the lemma has (f ◃ α) ∗ (f ◃ β): **the elaborator inserts the re-indexing itself.** The user writes nothing. The output shows it on unfolding as re-indexing at that entry. It is not part of ≈.

**Why insertion is always possible** (asked by the coordinator, 2026-12-23).
1. *Both forms are known.* The case arises at a type mismatch: a term over Δ is used where one over Δ′ is expected. In bidirectional elaboration both types are known there, or the comparison is postponed until they are, as for any other conversion. The test that finds it is the same normal-form comparison (NF′) that decides ≈. It is applied to the entries, and it names the entries that differ only by (D₀) or (ii).
2. *The term exists.* For each such entry, the two forms w, w′ are words that are ≈. So there is one coherence κ : w ≡ w′, and it is the cell that step 1 of `surface-faithfulness.md` §3.1.3 gives. `r222-full-kernel.md` §3.6 builds from these cells a substitution e of conjugation type, which acts on models and model morphisms, and an `inv` comparison c : ∀Δ.Φ → ∀Δ′.Φ′, using only BREP's rules (sketch, checked by two readers). Chains of entries are handled by (F1) there.
3. *No choice is hidden.* c is determined up to a contractible choice by the cone-level cell it lifts (§3.6 there, *Coherence*). At the reflexivity cylinder it is joined to the identity (C2′). Two insertions that meet, for example two lemmas re-indexed along different chains, are joined by a cell. The elaborator inserts that cell, as it does for two reasons of one arrow.
4. *Faithfulness is not touched.* The identification stays out of ≈. The inserted terms are kernel terms, like c · c⁻¹ ≡ refl.

So the exception now only changes *what is printed*, not what the user writes. A user who wants the signature written one way throughout sees one re-indexing per place where the two forms meet. This needs an entry of dimension ≥ 3 with a whisker of a composite in its type. The library examples counted in §1.2 of `surface-faithfulness.md` have none.

## 4. Q0.3 text, held back

*Held back 2026-12-23* on the advice of `reviews/surface-faithfulness-rewrite-check-2026-12-23.md` §4. Chapter 9 now fixes mv as the generic coherence, so the condition of §1 is met. But with the first-or-last rule (`archive/sheet-section-6-first-or-last.md`), ν_u is the cell of (nat), a former with u as an argument, so congruence covers every step, (D₀) and (ii) included, and the exception goes for signatures. When that rule enters the spec, the bullet below is replaced by removing the exception, with the row for (nat) in `surface-faithfulness.md` §3.2 and one inserted comparison at each entry between the (nat) cell and the composite of h's cells. Until then the spec keeps its present bullet, with the inserted re-indexing of §3. Two corrections from the review: in item 2 of §2, the naturality of an associator or unitor can be taken between ≈ words, so (ii) is blocked only at coherences whose ends differ by (D₀); and "never ≈ 1" there means only that the proof does not identify them, not that identifying them is known to be unsound.

The text that was prepared for today's chapter 9:

Replace the bullet **Exceptions** of the item "The relation ≈" by:

> - **Exceptions.** (BREP-cone) Two signatures or cones that differ, in the type of an entry between cells, by a step (D₀) or (ii) give different cone formers and different cells of model morphisms. They are identified only as instances Δ₀[a], Δ₀[a′] of one telescope with a ≈ a′, or by a chain of such steps. Every other step is an ordinary use of ≈: (A) and (U) anywhere, and every step in an entry between maps. *Why:* the cell of a model morphism at an entry is the entry moved by one generic coherence along the naturality cells of its ends, and the naturality of a composite is the composite of h's cells. At a whisker f ◃ x it contains the interchanger of h's invertible component at f with x, and f ◃ (α ∗ β) has one where (f ◃ α) ∗ (f ◃ β) has two (`notes/drafts/spec-00-surface-signatures.md`). The elaborator then inserts the re-indexing of `notes/r222-full-kernel.md` §3.6 itself, shown on unfolding. The user writes nothing.

## 5. Open, with owners

| Item | Owner |
|---|---|
| Item 2 of the sheet draft fixed as the generic moving coherence of §1 | **done** (chapter 9 §9.3, "Moving a cell") |
| Whether an index still needs the normal form of §1.1, with Θ-diagrams as substitution instances | SID |
| A reading of §2 | requested from the coordinator |
| Applying §4 to the spec, once item 2 is fixed | SID |
