# Check of `fibration-types-along-equiv.md`

*2026-12-23, thread "Check kernel derivations and research answers". This is an independent reading by hand, at argument level. I did not write the note. It decides whether (ind) needs a fibration type as its motive. That bears on the rebuild of the invertible cells.*

## Verdict

**Result 1 holds for what (M) states, but not yet for every fibration-type motive.** Two precisions, F1 and F2, are needed before the clause "a fibration type may be the motive" can be removed from (ind).

**Result 2 ((D): Dist does not depend on the chosen structure) holds**, given F3.

**§3 is right to call the second clause open.** The table there is a correct plan, motive by motive.

## F1. The telescope in (M) has to be moved by (CYL-ind), not by three uses of (ind)

(ind) has the premise Γ, b : B, q : Q(b), c : a ≡ b ⊢ A. Only fibration types Q(b) may follow b. In (M), the entries v, Inv(v), q′ and c depend on Y′, so they cannot sit in Γ while one moves along Y ≡ Y′. "First along Y ≡ Y′, then along |·| ≡ v, then along c" therefore needs the cylinder form.

- The telescope (Y′, c_Y : Y ≡ Y′, v, d : |c_Y| ≡ v, q′, c : v ∘ q ≡ q′) is contracted at once by (CYL-ind) (sheet §11) to (Y, refl, 1, refl, q, refl).
- That telescope has no fibration entries, and e stays in Γ. So (CYL-ind) is used at cell types only.
- The cells of (CF-1) then move one at a time. Each later cell's motive mentions the earlier moved ones, and comp corrects the base case. This is what item 1 of the note's §4 asks. It is legal, but it is not what the text says.

## F2. A general fibration-type motive changes domain and base too

The clause to be removed allows any motive A(b, c) that is a fibration type, for example Cocart_{T(b)}(p(b)) with p(b) : E(b) → X(b).

- (M) keeps the domain F and the base T fixed. Only the codomain moves.
- To replace the clause one needs:
  - (a) (M) with an invertible u : F → F′, the square c : v ∘ q ≡ q′ ∘ u, and an invertible change of base T → T′;
  - (b) a reduction from c : a ≡ b₁ to these comparison data, by (ind) at the motives E(a) ≡ E(b), X(a) ≡ X(b), T(a) ≡ T(b) and the square. These are ≡ types, so they are cell types, not ⋆, and are allowed.
- The same holds for Dist, DistPres and CC with χ, h and θ depending on b. (D), "along χ ≡ χ′", and the DistPres and CC paragraphs combine to cover them.
- (a) is the same argument as (M), with one more entry in the telescope of F1. (b) is routine. Both should be written out, because they are what removes the clause for every motive and not only for "Cocart(q) along q ≡ q′".

## F3. The components of (D) rest on the uniqueness of the lift

"The lifts by e and by e′ … are joined by an invertible cell, since both are values of a left adjoint" needs the universal property of ℓ.

- (CF-1) gives η invertible, ε, Inv(□_ε) and one triangle τ.
- With η invertible, the triangle τ implies the other triangle only after whiskering by ℓ: (rε ∘ ηr)ℓ ≡ 1. So the adjunction is not immediate from τ.
- Either derive the cell ℓ ⇒ ℓ′ from these data directly, or cite the theorem that every mark of the kernel is a property (sheet §1, ch. 3 §3.9). If the second, check that this theorem is not itself proved by (ind) at a fibration-type motive. That would be a circle.

## What holds as written

- **(CF-hom).** The member is fib_{M°} at q_{x,y}, v_{x,y} and π_h(e). It is complete, and it is at the same stage, so it is a legal recursive member. v_{x,y} is invertible by (ind) at Inv, which is a cell-type motive.
- **(CF-wh).** It is at the last stage. Dist for the new hom structures is converted to Dist for the old ones by (D), then whiskered by π_w(e), then converted back. Taking e and e′ arbitrary in (D) is exactly what makes this work, because π_h of a certificate instance is a new term. The note is right to stress this.
- **(D), naturality.** The member is the instance of (D°) at the hom fibrations. It is at the same stage, with complete arguments.
- **Along χ ≡ χ′, DistPres, CC.** Correct. They use (S-conj) and (ind) at cell-type motives.
- **§3, the table.** Correct as a plan. glue(e) against glue(e′) goes through (D), which makes the identity map of descent data cocartesian, and then (DESC₁) and (DESC₂) give the invertible comparison. The conclusion, "admissibility, not one term", is right. The kernel cannot form ≡ between elements of a fibration type, so no single term can be the comparison.

## For the rebuild of the invertible cells

After F1 and F2, (ind) needs motives that are cell types and multimap types only, and "At a fibration type there is no comp" can go. What remains open is the list Q(b), the second clause. The note's §3 owns it.
