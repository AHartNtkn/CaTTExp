# Which strict laws can a Gray-enriched CaTT absorb: the raw-parallel relation and the remaining readings

## 1. Setting

**CaTT** is Finster–Mimram's type theory for weak ω-categories (*A type-theoretical definition of weak ω-categories*, LICS 2017, arXiv:1706.02866).
- Contexts are finite computads, written as lists of typed variables.
- Types are ⋆ or `t →_A u`.
- Terms are variables or `coh_{Δ, A}[σ]`, where Δ is a pasting context (`Δ ⊢ps`), A = `t →_B u` is a type over Δ, and σ : Γ → Δ is a substitution.
- The rule for `coh` has a side condition on (Δ, A) alone. There is no definitional equality: types are compared syntactically.

**The Gray variant CaTT_G.**
- Every pasting context decomposes uniquely as Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ over objects a₀, …, aₙ, with each Θᵢ a pasting context of lower dimension.
- Let 𝔉(Δ) be the free category on Δ enriched in strict ω-categories with the lax Gray tensor. Its homs are 𝔉(Δ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), with ν, λ as in Steiner (*Omega-categories and chain complexes*, Homology Homotopy Appl. 6, 2004) and ⊗ the Steiner / Ara–Maltsiniotis tensor (Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, Mém. SMF 165, 2020). For an arbitrary finite computad Γ, 𝔉(Γ) is the free such enriched category on Γ.
- Every well-typed term t over Γ has an image ⟦t⟧ ∈ 𝔉(Γ): a variable goes to its generator, and `coh_{Δ,A}[σ]` goes to σ_*(c) for the cell c ∈ 𝔉(Δ) named by the side condition below.
- CaTT_G has CaTT's syntax and rules, with the `coh` side condition read in 𝔉(Δ). The head (Δ, t → u) is accepted iff one of:
  - (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, where τ_Δ is the total cell (the tensor of the composites of the Θᵢ); then c = τ_Δ;
  - (coherence, variable form) ⟦t⟧ = ⟦u⟧, and t and u each use every variable of Δ (together with their type); then c is the identity on ⟦t⟧.
- In 𝔉, composition is strictly associative and unital, and **interchange inside one hom is strict**. The interchanger of two cells in *adjacent* homs (composable along a 0-cell) is a non-invertible generator. Example: over Δ = ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ : a₀ → a₁ and β : g ⇒ g′ : a₁ → a₂, the coherence of type (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β) is accepted, its reverse is not, and no term at all has the reverse type.

**Words and binary semistrict surfaces.** *Words* over a pasting context are terms built from variables, identities, vertical composition and whiskering (CaTT_G has no horizontal composite of positive-dimensional cells in adjacent homs). Consider the laws:
- A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z), for every k;
- U: 1 ∗ₖ x = x = x ∗ₖ 1, and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b;
- I_j: interchange along j-cells, in whiskering form: for j-composable cells a, b of dimension > j, (a ∗ⱼ s b) ∘ (t a ∗ⱼ b) = (s a ∗ⱼ b) ∘ (a ∗ⱼ t b), with s, t the source and target one dimension below and ∘ composition along them, together with the analogous laws for cells of unequal dimension. In the *immediate reading* the unequal-dimension law is imposed only at the cut k = min(dim a, dim b) − 1, using the iterated k-faces of the higher cell. In the *all-cuts reading* it is imposed at every smaller common cut too.

Write **I⁺** for the family I_j with j ≥ 1 (interchange inside a hom) and **I₀** for interchange along 0-cells (across objects). For a set S of laws, **≈_S** is the smallest congruence on terms and types, stable under well-typed substitution (Γ ⊢ σ : Δ), containing:
- (i) w ≈ w′ for all words w, w′ over a pasting context that are equal in the free algebra (globular set with composites and identities) satisfying exactly the laws in S;
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted, at every tuple σ that is well typed in the theory in which the application is formed (so also tuples typed only by conversion). Call this the *surface reading* of (ii). The *kernel reading* restricts (ii) to tuples σ with Γ ⊢ σ : Δ in CaTT_G itself.

In (i) the two words need not have literally the same type: for example (f ; g) ◁ β ≈_{A} f ◁ (g ◁ β), although their sources (f ; g) ; h and f ; (g ; h) differ. Write **≈ʳ_S** for the smaller relation in which (i) and (ii) are restricted to *raw-parallel* words, those whose types are syntactically equal. Then ≈ʳ_S ⊆ ≈_S. For raw-parallel words, equality in the free algebra with A and U forces equal bracketing below the top cut, so ≈ʳ_{A,U} only ever reassociates top composites; ≈_{A,U} also reassociates whiskerings and composites at lower cuts.

**Conservativity.** CaTT_G + ≈_S is CaTT_G with the conversion rule "from Γ ⊢ t : A and A ≈_S B infer Γ ⊢ t : B". It is *conservative in Γ* if every CaTT_G-type over Γ inhabited in CaTT_G + ≈_S is inhabited in CaTT_G.

## 2. What is known

All results below are for the variable form of the coherence case. Items 1–8 are proved (unpublished; the earlier round is available at a permanent link: <https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md>).

1. **I₀ is never conservative**: over ΣD¹ ∨ ΣD¹, the directed Gray square converts to its reverse, which CaTT_G leaves empty (dimension 3).
2. **Wide units with any inner interchange fail.** For every j ≥ 1, the wide relation ≈_{U, I_j} (and so every wide S ⊇ {U, I_j}) is not conservative. The failing context is the j-fold suspension of a globe with one scalar a : 1_x → 1_x. The failing type is E(a, a) → 1_{a;a} in dimension j + 4, where E is a binary writing of the Eckmann–Hilton braid. The conversion uses the wide unit law c ▷ 1 ≈ c, whose two sides are not raw-parallel. Separation is by a model of the raw kernel in which cells of dimension j + 2 are lists of colours and cells of dimension j + 3 are colour-preserving bijections.
3. **Wide A,U is conservative** in every finite context and every dimension. The proof is a rank induction with a separate coloured operad for each composition cut and functorial gap subdivisions, rectified by Berger–Moerdijk (*Resolution of coloured operads and rectification of homotopy algebras*, arXiv:math/0512576), returning along spans of raw globular trivial fibrations.
4. **Rank bound.** If the least exchange present is I_j and I₀ is absent, types through dimension j + 3 need only the A,U equations. So every such surface is conservative through dimension j + 3.
5. **Classification of the wide relation**, under the surface reading of (ii) and the immediate reading of exchange: the maximal conservative sets are {A, U}; {A, I_j} for each j ≥ 1; and the inclusion-maximal sets J of positive exchange cuts (without A or U) that contain no triple a < b < c = b + 1. The negative cases without units are {A, I_a, I_c} (0 < a < c) and {I_a, I_b, I_c} (a < b < c = b + 1). They use (ii) at a tuple typed by conversion.
6. **Image equality.** Full 𝔉-image equality is conservative in every finite context through dimension 3, and in every dimension exactly at the contexts where the strictification unit of the free CaTT_G-algebra is a homwise weak equivalence. It fails in dimension 5 at the suspended scalar context.
7. **Over plain CaTT**, every *raw-parallel* ≈ʳ_S with S ⊆ {A, U, I} is conservative in every finite context and degree (rank induction with a span of raw globular trivial fibrations at each rank; unpublished).
8. **No composable generators.** Let Γ be a finite computad in which no object is both the 0-source of one generator and the 0-target of a generator (possibly the same one). Then for every S ⊆ {A, U, I} the raw-parallel ≈ʳ_S is conservative over CaTT_G at Γ in every dimension, in both forms of the coherence case. This covers every suspension ΣΛ, including the context of item 2. So a raw-parallel counterexample must contain two generators composable along an object, or one generator composable with itself (a loop, or a cell on an identity 1-cell).

9. **Where item 7's method would need work over CaTT_G (sketch, not a result).** Item 7's proof is a rank induction. At rank r, rank-r cells form ordinary categories under temporal composition. Lower-cut products F_j become functors, an opaque head becomes an operation on fixed-endpoint arrow spaces, and the free algebras are iterated coproducts of discrete categories. Each rank is rectified and returned along a span of raw globular trivial fibrations; the proof is at <https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-conservativity-r3-2026-11-27.md>. Over CaTT_G the products at cuts j ≥ 1 live inside one hom, as in CaTT. At cut 0 there is no product of two positive-dimensional cells, only whiskering by a 1-cell. The distribution (a ; b) ▷ g = (a ▷ g) ; (b ▷ g) is a unit instance of I₀ and is **not** imposed, so cut-0 whiskering is an opaque unary operation. The steps that need redoing are: (a) the reduction to equal-rank equations by identity padding, with cut-0 whiskers kept as single opaque steps along a common literal source rather than split into leaf paths; (b) the face-compatible realizations of temporal flags in the targets G obtained from a head arity ΣΘ₁ ∨ … ∨ ΣΘₙ by replacing top discs with suspended orientals. Such G are wedges of suspended strong Steiner computads, so every Gray hom is a Gray tensor of strong Steiner complexes, and full prescribed-boundary lifting holds there (homwise strong Steiner contexts). A flag that moves slots in two different homs needs its strict tag in the Gray tensor of the two homs, for instance through the Alexander–Whitney map C(Δⁿ) → C(Δᵖ) ⊗ C(Δ^q). Lifting is **not** available on every context whose free strict ω-category is strong Steiner: a 25-variable context of that kind, with a directed interchanger shared by two adjacent homs, fails term-level lifting first in dimension 7 (<https://github.com/AHartNtkn/CaTTExp/blob/bd3dff42c271730576a545f858e45692a95eec58/notes/conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md>). So the method must lift only on such local targets, never on the ambient context; (c) prescribed-boundary lifting on Gray trees at faces typed by conversion.

## 3. Questions

**Q1 (main).** Classify the conservative sets S, of laws drawn from A, U and the I_j with j ≥ 1, over CaTT_G in every finite context and dimension, for the **raw-parallel** relation ≈ʳ_S. In particular: is ≈ʳ_{A,U,I⁺} conservative? Give a proof, or a counterexample with its least failing dimension. (The counterexample of item 2 needs a wide unit law. The question is whether every raw-parallel failure is ruled out as over plain CaTT (item 7), or whether the Gray structure across objects creates a new one.)

**Q2.** For the wide relation, settle the two cases item 5 leaves:
- (a) under the **kernel reading** of (ii), are the no-unit sets {A, I_a, I_c} and {I_a, I_b, I_c} (c = b + 1) conservative?
- (b) under the **all-cuts reading** of unequal-dimension exchange, which sets of three or more positive cuts, without A or U, are conservative?

Answer Q2 by one argument covering both readings if possible, together with a statement of how the classification depends on the reading in general.

**Q3.** For each conservative raw-parallel S found in Q1, an algorithm that returns a CaTT_G term from a CaTT_G + ≈ʳ_S derivation, with a bound better than proof enumeration if possible.

## 4. What counts as an answer

A proof or counterexample in every finite context and every dimension. Small cases only as supporting evidence. State which coherence form (variable or full support) each result uses.
