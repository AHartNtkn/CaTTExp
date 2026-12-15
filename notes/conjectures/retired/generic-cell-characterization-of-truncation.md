# Detecting invertibility and truncation at a single level, using all lax mapping objects

*A self-contained problem.*

## 1. Setting

- **Cat_ω** is the ∞-category of (∞, ω)-categories, in Campion's inductive model or his coinductively complete model (A. Campion, *The Gray tensor product of (∞, n)-categories*, arXiv:2311.00205, Examples 1.29, 1.34). If an answer depends on the model, say so.
- **⊗** is Campion's Gray tensor on Cat_ω. It is closed on both sides and its unit is the point. For objects Y, C let 𝒦(Y, C) denote the **lax** internal hom, the object with Map(Z, 𝒦(Y, C)) ≃ Map(Y ⊗ Z, C). Its objects are functors Y → C, its 1-cells are lax transformations, and so on. A **cell of level m** of 𝒦(Y, C) is a map Y ⊗ Dᵐ → C, where Dᵐ is the m-globe. Two such cells are **parallel** if they agree on Y ⊗ ∂Dᵐ.
- Cat_k ⊂ Cat_ω is the full subcategory of (∞, k)-categories: all cells above dimension k are invertible. An object C is **n-truncated** (n ≥ −2) if for every Y, every pair of parallel cells of 𝒦(Y, C) of level ≥ n + 1 is joined by an invertible cell. Equivalently, C is local for Y ⊗ (∂Dᵐ ↪ Dᵐ) for all Y and all m ≥ n + 2.
- For j, m ≥ 1 there is a canonical collapse q_{j,m} : Dʲ ⊗ Dᵐ → D^{j+m} sending the top cell to the top cell (on Steiner complexes: the product of the top generators goes to the top generator, and every other product of generators goes to a boundary generator or to 0).

## 2. What is known

1. For an ∞-groupoid target, the analogous statements hold by the classical argument: the homotopy groups of mapping spaces out of spheres contain the higher homotopy groups of the target.
2. In strict 2-categories, a lax transformation that is invertible in the 2-category of lax functors, lax transformations and modifications has invertible components and invertible naturality 2-cells. This follows by pasting: the naturality cell of the composite is the identity, and the components are invertible.
3. The comparison κ_{Dʲ,Dᵐ} : Dʲ ⊗ Dᵐ → Dʲ × Dᵐ, and maps like q_{j,m}, are understood well enough to give the following: B is local for κ_{A,W} for all A, W exactly when B ∈ Cat_1. This uses that τ_k is strong monoidal for ⊗ (Campion Thm 3.14, Cor. 3.15).

## 3. Questions

**Q1 (main).** Let k ≥ 1. Suppose that for every Y ∈ Cat_ω, every cell of level k of 𝒦(Y, C) is invertible. Is C ∈ Cat_{k−1}? Equivalently, is an invertible cell of 𝒦(Y, C) invertible "componentwise": are its components and all its lax-naturality cells, at every generator of Y, invertible in C? Give a proof in Campion's model, or a counterexample.

**Q2 (main).** Let n ≥ −1. Suppose C ∈ Cat_{n+1}, and that for every Y every pair of parallel cells of level n + 1 of 𝒦(Y, C) is joined by an invertible cell of level n + 2. Is C n-truncated, that is, do parallel pairs at every level ≥ n + 1 have invertible fillers? The difficulty: given parallel u, v of level m > n + 1 in 𝒦(Y, C), the cells u ∘ (Y ⊗ q), v ∘ (Y ⊗ q) of level n + 1 in 𝒦(Y ⊗ D^{m−n−1}, C) have a filler by hypothesis, but that filler need not factor through q.

**Q3 (main, the general form).** For which classes 𝒮 of maps of Cat_ω, closed under Y ⊗ – for all Y, is it enough to test locality on a set of generators of 𝒮 of bounded dimension? For example, is locality for {Y ⊗ (∂D^{m} ↪ D^{m}) : all Y} at the single value m = n + 2 equivalent to locality for all m ≥ n + 2? Characterize the classes for which one level suffices.

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1 for k = 2 and Q2 for n = 0.

## 4. What counts as a solution

Proofs with precise citations for facts about Campion's Gray tensor, lax homs and truncation functors, or explicit counterexamples in Cat_ω.

## 5. Literature

Searched 2026-12-15 (web search for invertible lax transformations in the (∞, ω) setting; no direct statement found). Relevant: Campion, arXiv:2311.00205; Loubaton, *Categorical theory of (∞, ω)-categories*, arXiv:2406.05425 (lax transformations, Gray tensor); Ara–Maltsiniotis, arXiv:1607.00668 (strict Gray tensor, lax transformations); Johnson-Freyd–Scheimbauer, *(Op)lax natural transformations, twisted quantum field theories, and the "even higher" Morita categories* (lax transformations in (∞, n)-categories). None of these states Q1 or Q2 in this form, as far as the search found.
