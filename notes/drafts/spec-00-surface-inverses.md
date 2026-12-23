# Draft: the surface's inverses, for the kernel with one coherence rule

*2026-12-23, thread "Settle what the surface may identify", ledger S66, S101, S105. Draft text for `spec/00-principles.md`. It goes in together with `drafts/spec-03-invertible-cells.md` (the coherence rule for invertible cells), not before. The spec is unchanged. Sources: `notes/surface-after-coherence-rule.md` §§1, 2, 7. It replaces the bullet "Inverses: what `f⁻¹` means" of Q0.3, and the line on t⁻ˡ in the list of §0.2. The last section lists what other chapters have to drop.*

---

## Replacement for the Q0.3 bullet "Inverses: what `f⁻¹` means"

- **Inverses: what `f⁻¹` means** (elaborator behaviour; `notes/surface-after-coherence-rule.md` §§1, 7). An invertible cell is a term c : x ≡ y, and its arrow is |c|. A *reason* for an arrow f is an element (c, d) of Inv(f), so a cell c with d : |c| ≡ f. **`f⁻¹` is always |c⁻¹| for a reason c that can be seen in the term.** c⁻¹ is the coherence over (x, y, c) at y ≡ x. Nothing is hidden.
  - *Which reason.* The elaborator computes r(f) by recursion on the derivation of f:
    - at |c|, r gives c;
    - at a composite or whisker, r combines the reasons of the parts, e.g. r(|c| ; |d|) = c · d;
    - at a former F, r gives F's action on r(t), which induction gives as a coherence;
    - at a comparison cell of a former (β_σ, ε_h, E_α, the cells of (LIFT) at ≡), r gives the cell itself, which has type ≡;
    - at an atom, r gives the reason that the derivation supplied: an entry of the context, or the term a lemma gives.

    r commutes with substitution on the nose, since a substitution sends each supplied reason to its image.
  - *Priority.* A reason in the syntax of f comes first. A lemma's reason is used only where the user names the lemma, or where f has no reason in its syntax.
  - *Lemma hypotheses.* A hypothesis e : Inv(t) of a lemma is filled with r(t) when t has a reason in its syntax. The lemma's t⁻¹ is then literally |r(t)⁻¹|, and no cell appears.
  - *Where two reasons meet*, the elaborator inserts the joining cell. This happens, for example, when (h ; k)⁻¹ meets k⁻¹ ; h⁻¹, or when the same arrow is proved invertible by two lemmas and both inverses occur in one goal. The cell is shown on unfolding.
    - If both reasons come from syntax, the cell is **one coherence**, for example |(c · d)⁻¹| ≡ |d⁻¹| ; |c⁻¹|.
    - Otherwise it is built from the two d's by Lemma E of chapter 3.
    - It is unique up to a contractible choice, so no choice is hidden. In a goal with two such inverses they print as f⁻¹[L₁] and f⁻¹[L₂].
  - *Two named reasons for one f in scope.* A plain `f⁻¹` is **rejected as ambiguous**, with a message that names both. The user writes which one.
  - *What is never identified.* Two reasons are never the same term, and neither are their cancellation cells. Either identification would join every loop α : 1_x ≡ 1_x to refl (`notes/inverses-for-different-reasons.md` Propositions 1–2, which hold for this kernel too). Two inverses |c₁⁻¹|, |c₂⁻¹| of one arrow are not identified either. That would be item C2 of that note's reading, which is open and not needed.
  - *Contraction is not used to decide ≈.* The rule of chapter 3 contracts invertible cells to decide whether a type has a coherence. It does not decide which terms are equal. If it did, interchange with an invertible factor would become strict, and the self-braiding of a 2-loop would be ≈ to the identity, which is false in S², where it is η (`notes/surface-after-coherence-rule.md` §2). Inverse laws c · c⁻¹ ≡ refl are coherences, and the elaborator inserts them. They are not ≈.

## Replacement for the line on t⁻ˡ in §0.2

- the type t ≡ u of invertible cells, with its single rule (chapter 3). Its elements are cells. The inverse of an arrow f with a reason c is |c⁻¹|, so t⁻ˡ, t⁻ʳ of ICaTT are coherences.

## What other places drop

| Place | Text to drop or change |
|---|---|
| Q0.3, "No named inverse" (box(f), t⁻ˡ) | goes; it is the recursion r above |
| Q0.3, "What depends on Claim 3" | goes. Claim 3 and Theorem 4 are no longer used by the surface |
| Q0.3, "Where two reasons meet … `marks-to-equiv.md` Theorems 1–3" | the joining cell is a coherence or comes from Lemma E. The citation goes |
| chapter 3 §3.2, "t⁻ˡ, t⁻ʳ … built from e by (ind)" | owned by the kernel draft (`drafts/spec-03-invertible-cells.md`), which defines c⁻¹ as a coherence. Check that it says f⁻¹ := \|c⁻¹\| for e = (c, d) |
| `notes/inverses-for-different-reasons.md` §§3–4, `reviews/inverses-for-different-reasons-reading-2026-12-23.md` | marked as no longer needed by the surface (header of the note). Propositions 1–2 stay in use |
