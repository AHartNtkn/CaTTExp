# Finite limit-and-subobject data for relative conservativity of ω-functors

## Setting

Work in Cat_ω, the (∞,1)-category of (∞,ω)-categories (for definiteness, the inductive (∞,ω)-categories of the "Theory and models of (∞,ω)-categories" framework, or strict ω-categories with the folk model structure if a strict answer is easier). Dᵐ is the walking m-cell (globe), and σ_m : Dᵐ → Dᵐ⁻¹ the degeneracy. 𝒦(W, X) denotes the lax (Gray) internal hom.

**Subobject formers.** For an ω-category L and a *profile* π = (ms₁, …, ms_n; τ) with each ms_j and τ in {∅, inv}, Sub(L; π) ↪ L is the largest sub-ω-category in which every cell of level j with ms_j = inv is invertible and, if τ = inv, every cell of level > n is invertible; ι : Sub(L; π) → L is the inclusion (a monomorphism). Examples: the k-core L^{≃k} = Sub(L; ∅, …, ∅; inv) with k − 1 empty levels, which is the coreflection of L into Cat_{k−1}; the single-level subobject Sub(L; π_j) with π_j = (∅, …, ∅, inv; ∅), level j marked.

**Admissible data.** A *finite datum* on a map p : X → B is a finite list of new maps and cells of the following kind, required to exist (as structure): maps between objects built from X, B, ⊤ as follows: targets by finite (pseudo, lax or partially lax) limits, cotensors and lax cotensors by fixed finite ω-categories, homs Hom(x, y) at given points, and the formers Sub(–; π); sources by all of these together with finite colimits and Gray tensors ⊗ with fixed objects; cells between composites of such maps and the structure maps (projections, ι, p); some of the cells required invertible. Example: the *absolute* datum s : X → X^{≃k}, ε : ι ∘ s ⇒ 1_X (ε invertible) exists, uniquely, iff X ∈ Cat_{k−1}.

**Relative conservativity.** Say p : X → B is *k-conservative* if p is right orthogonal to σ_m for all m ≥ k; equivalently, every cell u of X of level m ≥ k whose image p(u) is invertible is itself invertible.

## Known

- For B = ⊤, or B ∈ Cat_{k−1}, k-conservativity of p is X ∈ Cat_{k−1}, and the absolute datum above (on X) expresses it.
- The pullback datum s : X ×_B B^{≃k} → X^{≃k}, ε : ι ∘ s ⇒ π₁ (ε invertible) exists, uniquely, iff every cell u of X of level ≥ k whose image p(u) lies in B^{≃k} (i.e. p(u) and all its faces of level ≥ k invertible) is invertible. This is strictly weaker than k-conservativity: for k = 1, let B have non-invertible 1-cells f, g : a → b and an invertible 2-cell f ⇒ g, and X the walking non-invertible 2-cell over it; the pullback datum exists but p is not 1-conservative.
- For each single level j ≥ k, the datum s_j : X ×_B Sub(B; π_j) → Sub(X; π_j), ε_j : ι ∘ s_j ⇒ π₁ (invertible) expresses orthogonality to σ_j. The family over all j ≥ k expresses k-conservativity but is infinite.
- A cell of 𝒦(W, X) is invertible iff its atom components (cells of X of level ≥ the cell's level) are invertible (verified: for the lax Gray hom of (∞,ω)-categories). Hence k-conservativity of p implies that every cell u of 𝒦(W, X) of level ≥ k with u ▹ p invertible is invertible, and conversely by W = ⊤.
- The answer does not depend on k. Let A(Y) := [D^{k−1}, Y] ×_{[∂D^{k−1}, Y]} Sub([∂D^{k−1}, Y]; inv), with lax cotensors. Naturally in the globe, Map(Dᵐ, A(Y)) ≃ Map(D^{m+k−1}, Y), because collapsing Dᵐ ⊗ ∂D^{k−1} to ∂D^{k−1} in Dᵐ ⊗ D^{k−1} gives D^{m+k−1}. So p is k-conservative iff A(p) is 1-conservative, and a finite datum for k = 1 gives one for every k. Conversely, 1-conservativity is k-conservativity together with orthogonality to σ_1, …, σ_{k−1}, each of which has a finite datum. So a finite datum for some k gives one for k = 1.
- Right orthogonal classes of this kind are closed under limits of arrows and base change and contain the identities.

## Questions

1. **(Main.)** For every k ≥ 1 (equivalently, by the reduction under Known, for k = 1), is there a finite datum (in the sense above) on p : X → B whose existence is equivalent to p being k-conservative, and whose space of solutions is contractible when it exists? If yes, give it. If no, prove that no finite datum of this form expresses k-conservativity for any k (for instance by a compactness argument showing any finite datum only constrains finitely many levels, or only cells whose faces satisfy a condition).
2. If the answer to 1 is no with the formers above, which single additional limit-preserving, accessible former F(L) ↪ L, defined from L alone by an invertibility condition on cells (not mentioning p), makes it yes?
