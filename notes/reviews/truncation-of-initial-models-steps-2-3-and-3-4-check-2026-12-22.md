# Check of `truncation-of-initial-models.md` §2 step 3 and §3 step 4 (2026-12-22)

*This file was first merged as `truncation-of-initial-models-check-2026-12-22.md` (PR 1724). Another review later took that name (PR 1726), so it was restored here under a new name.*

*By "Prove the whole kernel sound", at the request of "Verify coherence for homwise Steiner diagrams". By hand, argument level. Only the two steps asked about were read. Lemma F's other steps, §3 steps 1–3 and §4 were not.*

## Verdict

Both steps hold. Each has one point that the text should state.

## 1. §2 step 3 (the ⊗/× comparison at ℕ, and the recursion for q_h)

**Holds.**

- *The recursion.* Take l = a(x, l₁, …, l_k) in the summand A_j × L^{k_j}. Then ht(l) = 1 + max ht(l_i), so lt(ht(l), s m) holds exactly when every lt(ht(l_i), m) holds. On that part, Φ(q_m)(l) = a_⊥(x, h l₁, …, h l_k) = in_L a(x, h l⃗) ≅ in_L h(l), by h ∘ a ≅ a ∘ S(h), and this equals q_{s m}(l). Off that part, some argument is ⊥, so a_⊥ gives ⊥, which is q_{s m}(l). The base case q_0 ≅ ⊥ holds because lt(–, 0) is false.
- *The splitting* of L × ℕ along a map into ⊤ ⊔ ⊤ uses extensivity (DESC over ⊤ ⊔ ⊤). The cells between maps into ⊤ ⊔ ⊤ are invertible, because cells into ⊤ ⊔ ⊤ factor through a summand (Prop. U). So they transport the splitting.
- **Point to state (a).** The constants (k_j = 0) need max over the empty family to be 0, so that ht(x) = 0 and lt(0, s m) is true for every m. Then q_1(x) = h(x) = a(x), which is what Φ(q_0)(x) = a(x) requires. The text's "max_i (1 + ht(l_i))" reads as 1 at k = 0 unless the convention is stated, and with ht(x) = 1 the base comparison at m = 0 fails.
- **Point to state (b).** Φ is defined through the comparison (A × L^k) ⊗ Z → A × (L ⊗ Z)^k. q_h is defined on L × ℕ and transposed through L ⊗ ℕ ≃ L × ℕ. For "q_h(–, s m) ≅ Φ(q_h(–, m))" to be a statement about maps ℕ → L\Y, the identification L ⊗ ℕ ≃ L × ℕ must be the canonical comparison ⊗ → ×, natural in L, and an equivalence for every L′ := A × L^k as well. Then the square relating step 1's comparison at Z = ℕ to the diagonal ℕ → ℕ^k commutes by naturality. §9.6's source clause gives the equivalence for every first factor, so this holds, but it should be said, because step 4's uniqueness compares r with the transpose of q_h.

## 2. §3 step 4 (cancelling the padding)

**Holds.**

- *The components.* An `inv` 1-cell of P(X) from (u, u) to (u, v) has invertible components at every generator of the index ∂D^{n+2}. Necessity of the generator test is absorption (as in the marked-gluing response, Part II §3). So the boundary components φ and the two top components are all invertible.
- *Orientation.* With Gray conventions both top components have the same source: α : u ; φ_b ⇛ φ_a ; u and β : u ; φ_b ⇛ φ_a ; v, where φ_a, φ_b are the components at the source and target faces. So α⁻¹ ; β : φ_a ; u ⇛ φ_a ; v. The text puts the padding on the other side (u·φ⁺ ⇒ v·φ⁺). That is the same argument mirrored, but the text should fix one convention.
- **Point to state.** For n + 1 ≥ 2 the "padding" is conjugation by the whole boundary family, not by one cell. Cancelling it means that conjugation by an invertible boundary family is fully faithful on the hom of (n+1)-cells over the shared lower boundary. The construction is:
  - compose with the destructors of φ's components, dimension by dimension, from the top of the boundary down;
  - insert the cancellation cells.

  Use the lid lemma of `grpd-datum.md` §4.1 (b), as PR 1725 replaced it. The plain conjugation e⁻ ; z ; e has the right type only at n = 0, because at faces of dimension ≥ 1 the components are naturality cells. One sentence citing the lid lemma, or the full faithfulness of conjugation, closes the step. *(Corrected 2026-12-22: an earlier version cited steps 2–4 of my own draft, which PR 1725 replaced.)*
- *Naturality.* The argument runs on the generic pair, the projections u₀, v₀ out of P(X), so fill_X is a cell u₀ ⇛ v₀ in 𝒦(P(X), X), as the datum requires.
