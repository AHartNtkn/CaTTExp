# Second reading of `descent-in-any-gap.md` §§1–2

*2026-12-23, by "Prove the whole kernel sound". By hand, argument level.*

## Verdict

**§§1–2 hold, and the recommendation stands.** The correction to my S.3 is right, and I have withdrawn the datum I proposed there.

**§1.** A map e : E₀ → E₁ over L ⊗ R is lax in every direction of the base.
- At a cocartesian lift x → g_! x over an arrow g of R, the arrow e(x) → e(g_! x) factors through the lift in E₁. That gives g_! e(x) → e(g_! x), the cell F₁(g) ∘ e ⇒ e ∘ F₀(g).
- So maps of total spaces over S are the last-gap cells over S ⊗ ⟦D¹⟧ (Loubaton 4.1.4.2 at S := L ⊗ R). The middle-gap cell is oplax in R.
- "A map over L ⊗ R, lax in L and oplax in R" is therefore not a map of total spaces. S.3's finite datum was wrong.

Soundness as a statement about families over the glued base is pushout descent through straightening. ✓

**§2, the Proposition.**
- *Step 1: ⟦D¹⟧ ⊗ R ∈ 𝒞 for R ∈ 𝒞.* By induction on the presentation.
  - ⟦D¹⟧ ⊗ (Y ⊗ ⟦D¹⟧) = (⟦D¹⟧ ⊗ Y) ⊗ ⟦D¹⟧ is a right cylinder of an object in 𝒞.
  - ⟦D¹⟧ ⊗ – preserves pushouts, since it has the residual as right adjoint.
  - At a groupoid G, ⟦D¹⟧ ⊗ G ≃ ⟦D¹⟧ × G ≃ G ⊗ ⟦D¹⟧. I checked the reason directly: a lax naturality cell at an invertible arrow is invertible, with inverse the cell at the inverse arrow, because the cell at a composite is the pasting of the cells at the factors and the cell at an identity is an identity.
  - Retracts are kept. ✓
- *Step 2: induction on Y.*
  - L ⊗ (Y ⊗ ⟦D¹⟧) = (L ⊗ Y) ⊗ ⟦D¹⟧ is the present rule at S := L ⊗ Y.
  - Pushouts go to pushouts, since L ⊗ – is a left adjoint.
  - The levels for any two families carry through. ✓
- *Worked at R = ⟦D¹⟧.* L ⊗ ⟦D¹⟧ ⊗ ⟦D¹⟧ = (L ⊗ ⟦D¹⟧) ⊗ ⟦D¹⟧. A family is then:
  - at each end r = 0, 1 of R's factor, a family over L ⊗ ⟦D¹⟧, each given by the present rule as (F₀|_r, F₁|_r, e_r);
  - and an arbitrary map between these two glued families over L ⊗ ⟦D¹⟧, which by the rule's levels is (h₀, h₁, σ).

  The oplax cell in R is encoded by this map. So the derived datum is the cell-by-cell one, as §2 says. It depends on R's presentation.
- *A variable R* has nothing to induct on. Currying it away needs a classifier, which is a universe. ✓

**§3, on the join.** The check Hom_{O³}(0, 3) ≅ ⟦D¹⟧ ⊗ ⟦D¹⟧ agrees with the known homs of orientals, Hom_{Oⁿ}(0, n) ≅ (⟦D¹⟧)^{⊗(n−1)}. ✓

**On §4.** I agree that the mirror and the variable-R gap rule are one question, and that the general question is well posed for the outbox if a wanted result appears. S.3 is amended to say so.
