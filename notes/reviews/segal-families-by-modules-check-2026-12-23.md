# Reading of `segal-families-by-modules.md`

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request, as the independent reader (S125 D). By hand, argument level. The focus is on Lemma Y, §3 step 2 and §4 step 1. The comparison is with my failed route in `objects-from-homs.md` §4.3.*

## 0. Verdict

**Theorems C and D hold**, with the four precisions below, none of which changes a statement. Theorem C is now the main theorem of `objects-from-homs.md` (§4.4 there). The three points C-1 to C-3 on that note's old §4.5 are right, and are written in there.

## 1. Lemma Y

- *The inverse G.* Z_n = {ω ∈ X_{n+2} : ω_{n+1} = x, ω_{n+2} = y} → ∫D^x × X₁(x, y) is a map of cartesian fibrations over Δ. It is an equivalence on fibres by the Segal condition, so it is an equivalence. d_{n+1} : Z → ∫D^y lies over ∫X, since both composites to X_n keep the vertices 0, …, n. ✓
- *ev ∘ G ≡ 1* by d₁ s₀ = 1. ✓
- *G ∘ ev ≡ 1.* Here s τ = s_{n+1} τ lies over τ ∈ X_{n+1}, and F(s τ) = (τ_0, …, τ_n, x, y).
  - Restriction along ℓ, over [0] ⋆ [0] → [n + 1] ⋆ [0], is its last edge, which is F(1_x).
  - Restriction along t, which drops the vertex x, is F(τ), and it is d_{n+1} F(s τ) = a(τ, F(1_x)). ✓
- **Precision 1, naturality in F.** "Natural in F because the cells of M are pseudo" should be argued on the universal family F : M × ∫D^x → ∫D^y. That family preserves cartesian arrows in the second variable for each point and each cell of M. So F(–, t) and F(–, ℓ) are natural isomorphisms between functors on M, F(–, τ) ≅ t*F(–, s τ). With this, ev is an equivalence of ω-categories, not only on cores.
- **Precision 2, why this avoids the failure of `objects-from-homs.md` §4.3.** There the base R₀ saw only invertible arrows. So the naturality of a map of families along a non-invertible cell of X₁(z, x) was extra data, and the comparison was only split. Here the base is ∫X. A vertical cell (β, w) of D^x₁ ≃ X₁ ×_{X₀} X₁(–, x) lies over the cell β of X₁, and a map over ∫X has to send it to a cell over β. So "acts compatibly with precomposition by β" is part of being a map of modules, not extra data. ✓

## 2. §3 step 2

L := Fun(I, B) ×_B {j(*)}, with Fun for ×.
- An arrow from (a, p) to (b, p′) is h : a → b with an invertible cell p′ ∘ h ≅ p.
- A cell between two arrows is a cell κ : h ⇒ h′ with an invertible 3-cell relating it to the two triangles.

So Hom_L is the fibre of post-composition Hom_B(a, b) → Hom_B(a, j*) over p. This holds in every dimension, since Fun for × has pseudo cells. By Theorem 1 of `directed-classifier.md` that fibre is Fun(F_x, F_y) ×_{Fun(F_x, ∫X)} {p} = Fun_{∫X}. ✓

**Precision 3.** It should be said that the identification of Hom_B with Fun is compatible with composition. The equivalence of Theorem 1 is f ↦ f · ρ(1), and transport along a composite is the composite of the transports. So this holds, and steps 4 and 5 use it.

## 3. §4 step 1, and the rest of §4

- **Precision 4a.** "Chains … such that the squares at the arrows into the last vertex are invertible" does not by itself make the arrow into * the structure map p_x. C(−1, n) = N(L_X)_n needs the chain to lie in L_X, whose objects are (x, p_x). So the condition is that the chain is a chain of L_X, with one more point.
- **Precision 4b.** "The points lie at the level [m]" uses a map from the points to Δ₊. The level of a point of ∫D^x is its image in Δ₊. Arrows in S and the maps p lie over ∫X, so over Δ₊, and so preserve levels. With 4a, the level is well defined.
- *Contravariance in m and n:* restriction of chains, and cartesian lifts along θ, which the arrows of the chain preserve. These commute. ✓
- *Ĉ over Δ.* Δ₊ × Δ₊ minus (−1, −1) is Δ/[1], by the join, and Δ/[1] → Δ is a right fibration. So Ĉ is a cartesian fibration over Δ. It is Segal, since C(m, n) ≃ X_m ×_{X₀} C(0, 0) ×_{X₀} N(L_X)_n. ✓
- **Precision 4c, T is Segal.** Sp[k] × Δ[1] ⊂ Δ[k] × Δ[1] is inner anodyne (Joyal: inner anodyne maps are closed under product with monomorphisms). A Segal object is local for inner anodyne maps, read at each test object W, where it is a Segal space. So T_k ≃ T₁ ×_{T₀} … ×_{T₀} T₁. ✓
- *k = 1.* The two triangles give d ≡ f and d ≡ F(1_x). So T₁ ≃ {(f, F) : f ≡ F(1_x)}, and both projections are invertible, one trivially and one by Lemma Y. ✓

## 4. Points C-1 to C-3 on `objects-from-homs.md` §4.5

- **C-1** is right. A composite of f (over θ, 1) and g (over 1, θ) lies over (θ, θ), and so does the other composite. The square between them lies over the identity 2-cell of (θ, θ), so it is in 𝔼, and it is not invertible. My claim that only squares over θ₁ = θ₂ = 1 lie in 𝔼 was wrong.
- **C-2** agrees with my check.
- **C-3** is right. The fibre of 𝔼(Dec^y) over (σ, i) is X₁(σ_n, y).

## 5. Groupoid homs

For groupoid fibres, Theorem C gives the homs of Theorem B by another object. The objects L_X and E[W⁻¹] have the same homs and the same core. Both have X as nerve: Theorem D, and for E[W⁻¹] the decode map of Theorem B. So, given the open fully-faithfulness of the nerve, they agree. Theorem B keeps one thing of its own: R is the realisation, with its universal property.
