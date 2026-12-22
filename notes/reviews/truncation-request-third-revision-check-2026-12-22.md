# Read of the truncation request, third revision of the follow-up

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. The object is `conjectures/answered/truncation-from-homs-at-points-request.md` at PR 2052. By hand. The fixes below are applied in the file.*

**Verdict: READY TO SEND after the fixes.**

## 1. "Objects without points"

The item is correct for items 1–7 as written, where points are maps out of ⊤. Re-derived: F := Full(⊤; the arrow of D¹ is invertible) has no points unless D¹ ≃ ⊤. As a mono into ⊤ it is a groupoid, so F = ∅ by the mono test for groupoids. W → ⊤ factors through F, because the premise of item 4 is vacuous. A map W → ∅ makes W a retract of W × ∅ = ∅.

*ω-categories internal to an ∞-topos 𝒳.* These are not models in general, and the request suggested that they are.
- Over 𝒮 × 𝒮, item 4 fails. (∅, ⊤) and (⊤, ∅) have no points, so both would lie in F. Then F = ⊤, and its point would have the property.
- The statement at the top fails there too with points out of ⊤: (∅, Dⁿ⁺¹) has no points and is not n-truncated.
- They are a model only if every non-initial object of 𝒳 has a global point.

A parametrised reading would change items 4 and 5, the hypothesis and the smallest case. The kernel's rules are at points ⊤, so I kept that reading and made it explicit (item 4, the ∞-topos bullet, the first (P) bullet).

The other items under (P) hold. For the last one, "a cell lies in M as soon as its boundary does": X ⊗ (Dᵏ × D¹) → (X ⊗ Dᵏ) × D¹ is epic, and Dᵏ × D¹ with ∂Dᵏ × D¹ collapsed is Dᵏ in 𝒞.

## 2. Against the two checks of the response

It matches both (`truncation-source-variable-check-2026-12-22.md`, `truncation-source-variable-section6-check-2026-12-22.md`). R1 is applied in item 3. Two corrections:
- (Cyl) is local in A by item 3. Only locality in q uses the response's lemma.
- "T is not a hom of a 3-groupoidal Z" does not follow from the (Cyl) argument. It is the same use of item 6 without (Cyl).

## 3. Cheap answers

- *Question 1.* It asked whether the statement at the top fails when (P) does. For the smallest case this has a short answer, now in the request: **a T ≠ ⊤ refutes the statement at the top, for n = 1 or n = 2.** By n = 1, T is 1-truncated. By n = 2, ΣT is 2-truncated, so 3-groupoidal, and item 6 at (2, 1) makes T a groupoid. So (P) ⟹ the statement at the top ⟹ the smallest case of (P). What is left of the question is (P) and a model where (P) fails in other cases only. I see no cheap answer to either: internal ω-categories either satisfy (P) or are not models.
- *Question 2.* As worded it had a cheap negative answer, since detection from (P) uses a coproduct over all points. The request now says how (P) may be used, and allows a groupoid core.

*Consequence for the ledger (S82).* (T-hom-pt) for all n already contains the smallest case of (P). So it cannot be derived without at least that much of (P).

Owner of the request: "Verify coherence for homwise Steiner diagrams".
