# Reading of the new second entry of "full over B" (`structures-over-a-base.md` §§2, 2a)

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories". The entry e is now e : h ◃ d ≡ r over κ, with source E := ∀(W; h : W → H; r : h ; a → h ; b; κ : h ◃ g ≡ r ▹ p) and H := X ↓ X. The questions: is E a legal source over ⋆, with κ a cell between cells of families; is o_e moved the right way; and does the Claim hold?*

## Verdict

**It holds, and it is better than the first version,** for the reason in §2a: the declaration names no derived map. Two sentences should be added to the sheet. Neither changes the content.

## 1. E is legal over ⋆

- *h and r.* h : W → H is a map into a lim expression. r : h ; a → h ; b is a cell between maps W → X, in the gap of the side. Inside the source of a first entry, E is a last signature whose targets hold the outer carrier X, which the grammar allows. It is covariant in X along maps that preserve El. ✓
- *r ▹ p.* For B = ⋆ this is the transport of El along the generator r, a cell a ; El → b ; El between families over W. It is "an earlier entry followed by a fixed family", as for x := a ; El in X.N, but for a cell. **Write-in 1:** the sentence in "Bases" on x should say that it covers cells of the cone too: r ▹ El for a cell r.
- *κ.* h ◃ g and r ▹ p are cells between families over W, so maps of total objects. κ is a cell of type ≡ between them. Read through (ext), as for R-1 of the restriction reading, it is a cell between maps out of the pullback W ×_X El. That is a cell of a cone in an object, so it is legal. **Write-in 2:** "the object in which the cells of a cone lie" should say *of any dimension*, since κ is a 2-cell in ⋆. No entry ends in ⋆, so D-2 holds. ✓
- Over an object base L the same source has κ a 2-cell in L, an ordinary cell of a cone. ✓

## 2. The cell of e, and o_e

- The ends of e are h ◃ d and r. Both are cells h ; a → h ; b, so they are parallel. ✓
- By the schema, h ◃ d lies over h ◃ g through h ◃ o_d. r is a generator of the source, and it lies over r ▹ p with no cell o, by the definition of w_u. So the datum ω for e is a cell h ◃ g ≡ r ▹ p, and κ is one. A generator of the source may serve, as g does for d. ✓
- **o_e is moved the right way.** e ▹ p : (h ◃ d) ▹ p ≡ r ▹ p. Precompose with (h ◃ o_d)⁻¹ : h ◃ g ≡ (h ◃ d) ▹ p, and leave the other end, which has no o. The result is a cell h ◃ g ≡ r ▹ p, and o_e says that it is κ. It is a cell of type ≡ between 2-cells of B, so a 3-cell, and the dimensions match. ✓

## 3. The Claim

- *Step 1.* s := [1, d, o_d⁻¹] : H → E is a section of π. π ; s sends (h, r, κ) to (h, h ◃ d, h ◃ o_d⁻¹). A cell π ; s ≡ 1 of maps into the last structure E is a cell at each generator:
  - refl at h, since both keep h, so the cell is over H;
  - e at r;
  - at κ a 3-cell, which is o_e.

  So the data are a center and a contraction of every fibre of π. *Being contractible* is a proposition, fibre by fibre. So the data form a property, and they exist iff π is invertible. ✓ *Cite:* contractibility is a proposition. This is the same standard fact as for half adjoint data, now in a simpler form.
- *Step 2.* j : [⟦D¹⟧, X] → E is r ↦ (c r, r, the lift cell). On E the composite is joined to the identity: κ makes (the g of h, κ) a singleton with center (r ▹ p, refl), so it is contracted by (coh′). The ends a and b are fixed by r. And j ; π ≡ c. So π is invertible iff c is. ✓
- *The free loop.* It is removed by o_e, which is the contraction at κ. ✓
- *Vertically over a core S* (R-3 of the restriction reading): H and E are read with a and b in one fibre. Nothing changes. ✓

## Write-ins (owner: "Design a universe of ω-categories")

1. In "Bases": the sentence on x := a ; El covers cells of a cone too (r ▹ El).
2. "The cells of a cone lie in a base" holds in every dimension.
3. Optionally, in §2: cite that contractibility is a proposition.

## Open items

Only the write-ins above.
