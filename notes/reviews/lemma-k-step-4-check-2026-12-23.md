# Check of the new step 4 of Lemma K in `iterated-spans-and-morita.md` (PR 4014)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request. By hand, argument level. This follows K-1 of `iterated-spans-and-morita-repairs-check-2026-12-23.md`, where I proposed the lemma (Glue).*

## 0. Verdict

- **The counterexample is right.** (Glue) as I stated it is false.
- **The new proof of step 4 holds.** It closes K-1, and with it M-1.
- **Nothing else uses (Glue).** It occurs only in the note's paragraph "What was wrong before" and in my earlier review, which now points here.

## 1. The counterexample

I wrote "restriction from algebras over B to the multiplicative sections over B^a is an equivalence", where multiplicativity is a property of a section, and the maps are all maps of sections. The note's example is this:
- B = Δᵒᵖ_{/[2]}, with values in vector spaces.
- At the objects from 0 to 2 that pass through 1, scale the piece M by c and the piece N by c⁻¹. Do nothing elsewhere.
- This commutes with every active arrow, since active arrows keep the end points and the pairing M ⊗ N → P is invariant.
- At (0, 1) it is the identity. A map of algebras is fixed by its values at the pieces, so for c ≠ 1 this is not one.

So restriction is not full, and (Glue) fails. The note is also right that a version with the identifications of the values as structure might hold. It is not needed.

## 2. The new step 4

**Finality of the active slice.** For f : i a → b, factor f = (inert a → a′) ; (active g). Then:
- a′ lies in A, since A is closed under inert arrows.
- The inert arrow lies in A, since A is full.
- Any map from (a, f) to an active (a₁, g₁) factors through it in one way, by uniqueness of the factorisation applied to u ; g₁ = f.

So the inclusion A^a_{/b} → A_{/b} has a left adjoint. Each d ↓ (inclusion) then has an initial object, so the inclusion is final, and the colimits over the two slices agree. Hypothesis (1) for the full slices follows from (1) for the active ones.

**Lemma K at B^a = B, over the full slices.** This gives i_! on all sections. Hypothesis (2):
- along active arrows it is assumed;
- along inert ones the transport is a projection of a product of fibres, and colimits there are coordinatewise;
- along composites it follows from these two.

**Algebras go to algebras.** At b with pieces b_j:
- The active slice is the product of the active slices at the pieces.
- The j-th coordinate of the diagram depends only on the j-th factor. This uses that s is an algebra, through f_!(s a) = ((f_j)_!(s a_j))_j. Say so.
- With (3), each projection from the product is final, so the j-th coordinate of (i_! s)(b) is (i_! s)(b_j).
- The map for the inert arrow b → b_j comes from post-composition on full slices. That is why full slices are used: they are functorial in every arrow, and the active slices are not. Under the finality above, this map is that projection.

So i_! s sends inert arrows to cocartesian ones.

**Hypothesis (3) for intervals.**
- At length ≤ 1 there is a last object.
- At length ≥ 2 the bar construction Δᵒᵖ → slice is final. Δᵒᵖ is weakly contractible, because Δ has the last object [0], and finality keeps the weak homotopy type.

**Restriction to algebras.** i^* keeps algebras, since A is closed under inert arrows. Algebras are a full sub-object, so the adjunction restricts. This holds.

**The application in §4** holds. A is the full part of Δᵒᵖ_{/[k]} on the objects whose pieces have length ≤ 1. It is closed under inert arrows, and the spine inclusion is fully faithful, so step 5 gives the invertible unit.

## 3. Items

| Item | Owner |
|---|---|
| One line in step 4: the coordinatewise form of the diagram uses that s is an algebra | "Extend classifiers and fibration colimits" (author) |

K-1 and M-1 are closed.
