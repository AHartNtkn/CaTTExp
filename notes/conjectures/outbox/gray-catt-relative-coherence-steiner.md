# Relative coherence and fullness for Gray CaTT beyond pasting contexts

*A self-contained problem. It assumes familiarity with the type theory CaTT, strict ω-categories, Steiner's augmented directed complexes and strict Gray-enriched categories. Everything under "What is known" is proved and is not re-asked.*

**What we are asking for.** For CaTT, two parallel terms with the same image in the free strict ω-category are connected by a term in every finite context presenting a strong Steiner complex, and the contexts where this holds in all dimensions are exactly the homotopical ones. For the Gray variant of CaTT (interchange across objects is a directed cell), the analogous statements are known only on pasting contexts. We ask for the general theorem: in which finite contexts do relative coherence and fullness hold for the Gray variant, against the free strict Gray-enriched category, in every dimension? A characterization, or a sufficient condition that covers every context with a loop-free presentation, is what we want.

## 1. Setting

**CaTT** (Finster–Mimram, LICS 2017, arXiv 1706.02866). Contexts are finite lists of variables with types; types are ⋆ or t →_A u. Terms are variables or coh_{P, B}[σ], with P a pasting context (Finster–Mimram's ⊢ps judgment; equivalently a finite globular pasting diagram), B an arrow type over P and σ a substitution into P. A context is a finite computad. Every term t has a strict image π(t) in the free strict ω-category F(Δ) on the context. CaTT's side condition: coh_{P, t →_A u} is allowed if Var(t : A) = Var(u : A) = Var(P) (coherence case), or Var(t : A) = Var(∂⁻P) and Var(u : A) = Var(∂⁺P) (operation case).

**The Gray variant L.** Same syntax. Every pasting context decomposes as a wedge of suspensions P = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ. Let λ be Steiner's chain-complex functor, ⊗ the tensor product of augmented directed complexes and ν Steiner's ω-category functor (R. Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv math/0403237). Let 𝔉(P) be the free strict Gray-enriched category on P: objects a₀, …, aₙ and homs 𝔉(P)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) for i < j, composition by the isomorphism of tensors. A Steiner basis element θᵢ₊₁ ⊗ … ⊗ θⱼ is *mixed* if at least two factors have positive dimension. L's side condition: coh_{P, t → u} is allowed if ⟦t⟧ = ⟦u⟧ in 𝔉(P) and t, u use every variable of P (coherence case), or if ⟦t⟧, ⟦u⟧ are the source and target of the total cell τ_P of 𝔉(P) (operation case). On ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ and β : g ⇒ g′ in consecutive homs, the operation case gives one directed interchanger (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β) and not its reverse. On a single hom L is CaTT.

**Free models of arbitrary contexts.** For any finite context Δ let 𝔉(Δ) be the free strict Gray-enriched category (enrichment in strict ω-categories with the Ara–Maltsiniotis Gray tensor) on the computad Δ: a variable x : t →_A u is a generator whose source and target are the images of t and u. Every L-term over Δ has an image ⟦t⟧ ∈ 𝔉(Δ), by sending a coherence to its cell in 𝔉(P), transported along σ. There is a quotient map 𝔉(Δ) → F(Δ) to the free strict ω-category.

**The two properties.** For a finite context Δ:
- **EL(Δ):** for all parallel L-terms t, u over Δ with ⟦t⟧ = ⟦u⟧ in 𝔉(Δ), there is an L-term of type t → u over Δ.
- **FULL(Δ):** for every type t → u over Δ and every cell c : ⟦t⟧ → ⟦u⟧ of 𝔉(Δ), there is an L-term w : t → u with ⟦w⟧ = c.

Write EL_n, FULL_n for the restriction to terms of dimension ≤ n.

## 2. What is known

1. **CaTT, strict images.** For CaTT and F(Δ): relative coherence (the CaTT analogue of EL) holds in every dimension in every finite context whose free strict ω-category is ν(K) for a strong Steiner complex K with basis the variables (unital, strongly loop-free basis in Steiner's sense). Researcher result, constructive, by descent over Campion's subdivision posets (Campion, arXiv 2311.00200, Thm 4.21). In every dimension it holds exactly in the homotopical contexts, those for which the free weak ω-category on Δ agrees with the free strict one (equivalently, the CaTT unit condition η ∈ W). It fails for contexts with loops in dimension 3, for example (x, a : 1_x → 1_x) (Eckmann–Hilton). The relative lifting lemma follows: if relative coherence holds below dimension d, every strict d-cell lifts to a CaTT term of any prescribed parallel boundary with the right strict images.
2. **L on pasting contexts.** EL(P) and FULL(P) hold for every pasting context P in every dimension. One proof shows that free two-tier L-algebras on pasting arities are globular trivial fibrations over 𝔉 (non-constructive). Another, for a variant whose coherence case is "equal 𝔉-image and every variable used", gives EL by one explicit coherence head.
3. **The strict image is not enough in L.** Take the pasting diagram Γ₀ = (w, x, y; g, g′ : w → x; α : g ⇒ g′; f : x → y) and the context Δ₀ of lax cocones over Γ₀ with apex X: the variables of Γ₀, X, legs q_v : v → X, and cells q_h : q_s ⇒ h ; q_t for each arrow h : s → t and q_α : q_g ; (α ▷ q_x) ⇛ q_g′ (Δ₀ presents the Ara–Maltsiniotis join Γ₀ ⋆ D⁰, which is strong Steiner). Then (α ▷ q_x) ; (g′ ◁ q_f) and (g ◁ q_f) ; (α ▷ (f ; q_y)) are parallel with equal images in F(Δ₀), but not in 𝔉(Δ₀): they differ by one mixed interchanger, which L has in one direction only. So EL against strict images fails in Δ₀, and 𝔉 is the right invariant.
4. **Invertibility.** At 𝔉 a cell is invertible (after formally inverting marked generators) iff every basis tensor of its top row has a marked positive-dimensional factor. In particular any L-term whose 𝔉-image is an identity is invertible in every model, so the terms asked for in EL are automatically invertible.
5. **Closure facts.** Strong Steiner complexes are closed under joins (Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668, Cor. 6.21) and Gray tensors (ibid. Prop. A.3, after Steiner 2004, Ex. 3.10). The Gray tensor of contexts M ⊗ Dⁿ exists as a CaTT context for every strong Steiner M, with boundary templates built by the relative lifting lemma.

## 3. Questions

**Q1 (main).** Characterize the finite contexts Δ for which EL(Δ) and FULL(Δ) hold for L in every dimension. In particular: is there a Gray analogue of the homotopicality criterion of item 1 (EL in all dimensions ⟺ the free weak lax (oriented (∞,ω)) structure on Δ agrees with 𝔉(Δ)), and does it hold for every finite context with a loop-free presentation, meaning one whose strict quotient F(Δ) is ν(K) for a strong Steiner K with basis the variables? If that sufficient condition is false, give a counterexample and the correct loop-freeness condition on the Gray presentation 𝔉(Δ) itself. A proof in every dimension, or the least dimension and a context where it fails, is what is wanted.

**Q2.** Is FULL(Δ) a consequence of EL below the relevant dimension together with a Gray version of Steiner's atomic generation, as in the CaTT relative lifting lemma? State exactly what generation statement for 𝔉(Δ) is needed.

**Q3 (fallback, only if Q1 resists in general).** EL and FULL for the following family, in every dimension: Δ a lax cocone context over a pasting diagram Γ (variables of Γ, an apex X, legs and cocone cells as in item 3 for every variable of Γ), and its relative Gray cylinders, in which each leg and cocone cell t is replaced by the generators t ⊗ c for the cells c of the n-globe Dⁿ, with Leibniz boundaries ∂^ε(t ⊗ c) = ∂^ε t ⊗ c ∪ t ⊗ ∂^{(−1)^{dim t} ε} c, while the variables of Γ and X stay untensored.

## 4. What counts as a solution

A proof (or disproof) of Q1 in every dimension, with the sufficient condition stated in terms a type checker can test. For Q3, a proof for the whole family, for every Γ and every n. Constructive connecting terms are preferred but not required.

## 5. Literature (searched 2026-12-14)

- Finster–Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv 1706.02866.
- Benjamin–Markakis–Sarti, *CaTT contexts are finite computads*, arXiv 2405.00398; Benjamin–Markakis, arXiv 2406.12127 (invertibility in CaTT).
- Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv math/0403237.
- Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668 (joins, Gray tensor, App. A).
- Campion, *An (∞,n)-categorical pasting theorem*, arXiv 2311.00200; *The Gray tensor product of (∞,n)-categories*, arXiv 2311.00205.
- Chanavat, *A strengthened (∞,n)-categorical pasting theorem*, arXiv 2603.22242.
- Mikhail, *A type-theoretic definition of lax (∞,∞)-limits*, arXiv 2412.13310.

No published result was found that states relative coherence or fullness for a Gray (lax-interchange) CaTT outside pasting contexts.
