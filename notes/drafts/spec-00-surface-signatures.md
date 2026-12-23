# Q0.3 now that signatures and cones are contexts

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Ledger S66. Checks the (BREP-cone) exception of Q0.3 against chapter 9 §9.3 as merged (PRs 2991, 3009: signatures and cones are plain contexts, and the user writes the cone entries). [argued, unread]*

## 1. Answer

**Not entirely.** Dropping an identity and reassociating inside an entry become ordinary uses of ≈, under one condition on chapter 9. Whisker distribution, and replacing a coherence by an identity, inside an entry *between cells* still give different cone cells. So for them the exception stays, as it was.

**The condition.** Chapter 9 says that the cell of a model morphism at an entry r is "a cell of type ≡ between σ_r and τ_r, moved along the earlier ones by a coherence", and the exact term is open (item 2 of `sheet-section-6-draft.md`). For (A) and (U) to pass, that coherence has to be the **generic** one that moves a cell along cells at its two ends, over (a, a′, b, b′, k_a : a ≡ a′, k_b : b ≡ b′, m : a ≡ b) at a′ ≡ b′ (and its arrow form), applied to the naturality cells of r's ends. If it were one coherence whose type contains r's word, nothing would pass: such a coherence is mixed, and the faithfulness proof compares mixed coherences by their heads literally (`surface-faithfulness.md` §3.1.3, step 4).

## 2. Why

1. *Entries between maps.* Here r : u ≡ v with u, v composites of operations. Chapter 9: "for a composite of operations the naturality is the composite of the cells of h". So the naturality cell of u is a word in h's cells, and u ≈ u′ gives naturality cells that are ≈ by (i). With the generic moving coherence, the cell type at r is ≈ too, by congruence in its arguments. (D₀) cannot occur here: it needs a composite of cells of dimension ≥ 2.
2. *Entries between cells.* Here r : u ≡ v with u, v cells built from earlier cell entries, composites and whiskers by maps. The naturality of u along h is again computed by recursion on u. At a composite it is the composite, so (A) and (U) pass as in item 1. At a whisker f ◃ x it contains the interchanger of h's invertible component at f with x. That is an interchanger with an invertible factor: a mixed coherence, an atom, never ≈ 1 (`surface-faithfulness.md` §0). f ◃ (α ∗ β) gives one and (f ◃ α) ∗ (f ◃ β) two. They are joined by a cell, but they are not ≈, and the proof does not identify two mixed coherences with the same ends (point 7 of §1 there). A step by (ii) is the same: it replaces a coherence by an identity, and the naturality of a coherence is not ≈ 1 by any clause.
3. *Faithfulness for the steps that pass.* Row (c) of `surface-faithfulness.md` §3.2: the re-indexing of the former along a change of the signature by cells of type ≡, with loops acting trivially, from (intro), (β) and (uniq) of §9.3. The old row was blocked only by the typing of the computed cells, which items 1–2 settle for (A) and (U).
4. *Indexes.* An index is now a finite context Θ inside ⟦Θ⟧, and a Θ-diagram is a substitution instance of Θ. Its cells are not computed by recursion on words. So whether the normal form of §1.1 is still needed is a separate check, which this note does not make.

## 3. What the user sees

- A lemma stated for a signature or cone whose entries are written with one bracketing, or with an identity, applies to the same signature written another way. Nothing is shown.
- A signature whose entry between cells has f ◃ (α ∗ β) where the lemma has (f ◃ α) ∗ (f ◃ β): the elaborator reports the entry, both forms, and that whisker distribution in a signature is not automatic. The user writes the re-indexing, one term (the free-model equivalence along the coherence f ◃ (α ∗ β) ≡ (f ◃ α) ∗ (f ◃ β)). This needs an entry of dimension ≥ 3 with a whisker of a composite in its type. The library examples counted in §1.2 of `surface-faithfulness.md` have none.

## 4. Q0.3 text, once item 2 is fixed as in §1

Replace the bullet **Exceptions** of the item "The relation ≈" by:

> - **Exceptions.** (BREP-cone) Two signatures or cones that differ, in the type of an entry between cells, by a step (D₀) or (ii) give different cone formers and different cells of model morphisms. They are identified only as instances Δ₀[a], Δ₀[a′] of one telescope with a ≈ a′, or by a chain of such steps. Every other step is an ordinary use of ≈: (A) and (U) anywhere, and every step in an entry between maps. *Why:* the cell of a model morphism at an entry is the entry moved by one generic coherence along the naturality cells of its ends, and the naturality of a composite is the composite of h's cells. At a whisker f ◃ x it contains the interchanger of h's invertible component at f with x, and f ◃ (α ∗ β) has one where (f ◃ α) ∗ (f ◃ β) has two (`notes/drafts/spec-00-surface-signatures.md`). The user then gets an error that names the entry, and writes the re-indexing.

## 5. Open, with owners

| Item | Owner |
|---|---|
| Item 2 of the sheet draft fixed as the generic moving coherence of §1 | the thread that owns `sheet-section-6-draft.md` |
| Whether an index still needs the normal form of §1.1, with Θ-diagrams as substitution instances | SID |
| A reading of §2 | requested from the coordinator |
| Applying §4 to the spec, once item 2 is fixed | SID |
