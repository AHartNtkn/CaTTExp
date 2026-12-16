# Which strict laws can a Gray-enriched variant of CaTT absorb definitionally?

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
- I_j: interchange along j-cells, in whiskering form: for j-composable cells a, b of dimension > j, (a ∗ⱼ s b) ∘ (t a ∗ⱼ b) = (s a ∗ⱼ b) ∘ (a ∗ⱼ t b), with s, t the source and target one dimension below and ∘ composition along them, together with the analogous laws for cells of unequal dimension.

Write **I⁺** for the family I_j with j ≥ 1 (interchange inside a hom) and **I₀** for interchange along 0-cells (across objects). For a set S of laws, **≈_S** is the smallest congruence on terms and types, stable under well-typed substitution (Γ ⊢ σ : Δ), containing:
- (i) w ≈ w′ for all words w, w′ over a pasting context that are equal in the free algebra (globular set with composites and identities) satisfying exactly the laws in S;
- (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence is accepted.

In (i) the two words need not have literally the same type: for example (f ; g) ◁ β ≈_{A} f ◁ (g ◁ β), although their sources (f ; g) ; h and f ; (g ; h) differ. Write **≈ʳ_S** for the smaller relation in which (i) and (ii) are restricted to *raw-parallel* words, those whose types are syntactically equal. Then ≈ʳ_S ⊆ ≈_S. For raw-parallel words, equality in the free algebra with A and U forces equal bracketing below the top cut, so ≈ʳ_{A,U} only ever reassociates top composites; ≈_{A,U} also reassociates whiskerings and composites at lower cuts.

**Conservativity.** CaTT_G + ≈_S is CaTT_G with the conversion rule "from Γ ⊢ t : A and A ≈_S B infer Γ ⊢ t : B". It is *conservative in Γ* if every CaTT_G-type over Γ inhabited in CaTT_G + ≈_S is inhabited in CaTT_G.

## 2. What is known

1. **I₀ is never conservative.** Over ΣD¹ ∨ ΣD¹, ≈_{I₀} identifies (f ◁ β) ; (α ▷ g′) with (α ▷ g) ; (f′ ◁ β), so the accepted interchanger converts to the reverse type, which CaTT_G leaves empty. Hence every S ∋ I₀ fails in dimension 3.
2. **Full image equality is not conservative.** Let ≡_𝔉 identify terms with equal images in 𝔉(Γ). In the context Σ(x, a : 1ₓ → 1ₓ) (objects s, t, an arrow f : s → t, a 3-cell z : 1_f → 1_f), the suspension of the Eckmann–Hilton braid E(a, a) and the suspension of 1_{a∗a} are parallel 4-terms with equal 𝔉-images that no 5-term joins in either direction. The two are not ≈ʳ_{A,U,I}-equal in CaTT: a weight model separates them. Whether the wide relation ≈_{A,U,I⁺} identifies them is part of Q1.
3. **Pasting contexts.** In a pasting context, any two parallel terms with equal 𝔉-images are joined in both directions by coherences (variable form). Hence every ≈_S whose clause (i) holds in 𝔉 is conservative at every pasting context, in particular ≈_{A,U,I⁺}.
4. **Over CaTT.** Strict units (Catt_su; Finster–Reutter–Rice–Vicary, *A type theory for strictly unital ∞-categories*, LICS 2022, arXiv:2007.08307) and strict units and associativity (Catt_sua; Finster–Rice–Vicary, arXiv:2302.05303) are conservative on pasting contexts. Rice's thesis (arXiv:2502.17068) recovers CaTT terms from strict ones on pasting contexts.
5. **Dimension 3, semantically.** Every tricategory is triequivalent to a Gray-category, whose homs are strict 2-categories and whose interchange across objects is weak (Gordon–Power–Street, *Coherence for tricategories*, Mem. AMS 117(558), 1995; Gurski, *Coherence in Three-Dimensional Category Theory*, CUP 2013). That is the semantic analogue of absorbing A, U and I⁺ while keeping I₀ weak, but with invertible I₀ and in dimension 3 only.
6. **Image equality in low dimensions and in homotopical contexts (proved, unpublished).** Let ≡_𝔉 identify terms with equal 𝔉-images; it contains ≈_S for every S ⊆ {A, U} ∪ I⁺ (with clause (i) in the wide form), because 𝔉 is strictly associative and unital and each hom is a strict ω-category.
   - In every finite context, any two parallel CaTT_G-terms of dimension ≤ 2 with equal 𝔉-images are joined, in both directions, by CaTT_G-terms whose images are identities.
   - For a finite context Γ, the same holds in every dimension iff the strictification unit η_Γ : A_Γ → R𝔉(Γ) (from the free CaTT_G-algebra on Γ to the underlying algebra of 𝔉(Γ)) is a homwise weak equivalence of ω-categories in the sense of Fujii–Hoshino–Maehara (*ω-weak equivalences between weak ω-categories*, arXiv:2303.14907), fixing objects. This holds, for example, when the source and target of every variable of Γ are variables (loops allowed), and when Γ is obtained from a directed graph by adding generators across one directed cut and presents a strong Steiner complex. It fails in Σ(x, a : 1ₓ → 1ₓ) in dimension 4 (item 2).
   - Joining cells below dimension n give conservativity through types of dimension n, by whiskering a term along the joining cells one boundary level at a time; conversely, conservativity of ≡_𝔉 at Γ forces the joining cells. Hence CaTT_G + ≡_𝔉, and so CaTT_G + ≈_S for every S ⊆ {A, U} ∪ I⁺, is conservative in every finite context for types of 3-cells and below, and in every dimension in every context where η_Γ is a homwise weak equivalence.
   - **So a counterexample to Q1 must be a type of dimension ≥ 4 (a type of 4-cells or higher) over a context where η_Γ is not a homwise weak equivalence**, such as a context with a cell whose source and target are the same composite, or with an identity in a boundary. In such contexts ≡_𝔉 can fail (item 2) while the binary relations may still be conservative.
7. **Effective witnesses.** Wherever ≈_S is conservative in every finite context and the S-free word problem is decidable, enumerating finite CaTT_G derivations and checking each gives a terminating procedure that returns a kernel inhabitant of any ≈_S-inhabited type, with a total recursive bound.

## 3. Questions

**Q1 (main).** Is CaTT_G + ≈_{A,U,I⁺} conservative over CaTT_G in every finite context and every dimension? Give a proof, or a counterexample in some finite context. (≈_{A,U,I⁺} is the relation with clause (i) for all words, not only raw-parallel ones; a proof for it covers ≈ʳ_{A,U,I⁺} too.)

**Q2.** Determine the maximal conservative binary surfaces over CaTT_G in every finite context and dimension: for which sets S of laws drawn from A, U, I₀ and the individual I_j (j ≥ 1) is CaTT_G + ≈_S conservative? (By item 1, any S containing I₀ fails; by downward closure in S, it suffices to find the maximal S.) If the answer to Q1 is negative, identify the first failing j and dimension, and say whether every S ⊆ {A, U} ∪ {I_j : j ≥ j₀} is conservative for some j₀.

**Q3.** For each conservative S found, give an algorithm that computes, from a CaTT_G + ≈_S derivation of Γ ⊢ t : B, a CaTT_G term of type B, with a complexity bound better than the generic one of item 7 if possible (for example, a normalization or "rehydration" procedure in the style of Rice's thesis extended to arbitrary finite contexts).

**Fallback (only if Q1 and Q2 are out of reach).** Settle Q1 for S = {A, U}: is CaTT_G + ≈_{A,U} conservative in every finite context and dimension? If only the raw-parallel relation ≈ʳ_{A,U} can be handled, say so. A proof independent of the method of Q1 is welcome even if Q1 is answered.

## 4. What counts as an answer

A proof or counterexample valid in every finite context and every dimension. By item 6 only types of dimension ≥ 4 over contexts where η_Γ is not a homwise weak equivalence remain; an argument may restrict to those. Degree-by-degree results are welcome as supporting evidence but not as the main answer. Either form of the coherence side condition (the variable form above, or the form requiring full support in the Steiner bases) may be used if stated; results for both are most useful.
