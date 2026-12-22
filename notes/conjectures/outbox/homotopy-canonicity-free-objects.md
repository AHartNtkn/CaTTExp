# Homotopy canonicity for free objects in theories of (∞,ω)-categories with universal properties

## The question in brief

Start from the theory of (∞,ω)-categories and their lax transformations, and freely add objects with universal properties: free objects ⟦Θ⟧ on pasting diagrams, limits, colimits, tensors and internal homs, initial algebras, descent, sub-objects. Are the global cells of ⟦Θ⟧ in the resulting initial structure still just the pasting cells of Θ? For which kinds of universal property is this true in general?

## Setting

**CaTT.** CaTT (Finster–Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017) is a dependent type theory with one type ⋆ of objects and types t →_A u of cells between parallel terms. Its only term former is `coh`: a term coh_{Θ,A}[σ] for every pasting context Θ, every type A over Θ satisfying a variable condition, and every substitution σ into Θ. There are no definitional equalities. Its models are the Grothendieck–Maltsiniotis weak ω-categories (Benjamin–Finster–Mimram, arXiv:2106.04475). Write F(Θ) for the free model on a pasting context Θ; its cells are the CaTT terms over Θ. A cell is *invertible* if it is coinductively invertible, and *ω-weak equivalences* of models are those of Fujii–Hoshino–Maehara (arXiv:2406.13240): essentially surjective on objects, and on cells between any two parallel cells, in every dimension.

**The ambient structure.** ∞Cat denotes the (∞,1)-category of coinductively complete (∞,ω)-categories, with the lax Gray tensor product ⊗ (Campion, arXiv:2311.00205). An *oriented category* (Gepner–Heine, arXiv:2510.10504) is a category enriched in (∞Cat, ⊗). ∞Cat itself is one, with homs Fun^lax(A, B). Free_∞(Θ) is the free (∞,ω)-category on Θ.

**Formers.** Consider an oriented category 𝓔, with a unit object ⊤ that is terminal, equipped with some of the following. Each is given by its universal property in 𝓔 at every cell level.
1. *Free objects.* For each pasting context Θ an object ⟦Θ⟧ with a Θ-diagram η_Θ of cells ⊤ → ⟦Θ⟧, such that restriction along η_Θ is an equivalence from 𝓔(⟦Θ⟧, C) to the (∞,ω)-category of Θ-diagrams in C.
2. *Limits and colimits*, lax, partially lax and pseudo, indexed by finite computads.
3. *A biclosed monoidal structure* (⊗, ⊤, \, /) compatible with the enrichment, with ⟦Θ⟧ ⊗ ⟦Θ′⟧ ≃ ⟦Θ ⊗ Θ′⟧, the free object on the Gray product.
4. *Initial algebras.* For each finite signature Δ, a carrier X with operations S(X) → T(X) and cells between composites of operations, an initial Δ-algebra μ_Δ. The sources S are built from X and parameters by ⊗, products and finite colimits. The targets T are built from X and ⊤ by finite limits, cotensors and hom-objects X(x, y).
5. *Descent.* For each finite diagram γ, restriction is an equivalence from cocartesian fibrations over the partially lax colimit of γ to compatible families of cocartesian fibrations over the γ(x), and colimits are stable under base change along cocartesian fibrations.
6. *Sub-objects by invertibility.* For a cell c(x) depending on a point x of A, the full sub-object of A on the points where c(x) is invertible. For A and k, the wide sub-object of A on its cells of dimension ≥ k that are invertible.

**The theory T.** For a chosen list 𝔉 of these formers, T_𝔉 is the type theory extending CaTT whose closed terms present the initial such 𝓔. It has introduction and elimination terms for each former, strict substitution, and *no definitional equalities*: each universal property is witnessed by invertible cells that are terms. The closed derivable cells ⊤ → C form a CaTT model T_𝔉(⊤, C). The diagram η_Θ induces a map of CaTT models

    e_Θ : F(Θ) → T_𝔉(⊤, ⟦Θ⟧),  w ↦ w[η_Θ].

Homotopically, e_Θ is the canonical map Free_∞(Θ) → 𝓔_𝔉(⊤, ⟦Θ⟧), with 𝓔_𝔉 the initial oriented category with the structure 𝔉. An answer in either formulation is welcome.

## Known

- **Models of CaTT present ∞Cat.** The localisation of CaTT models at ω-weak equivalences is equivalent to ∞Cat. The analogous theory with directed interchange across objects presents oriented categories. (Proved, unpublished; you may assume it. So the closed terms of T_𝔉 present a genuine oriented category, and an equivalence there between closed cells comes from a derivable invertible cell.)
- **Soundness.** ∞Cat has all of 1–6, with ⟦Θ⟧ = Free_∞(Θ). We have a proof at sketch level that T_𝔉 can be interpreted there with strict substitution; you may assume it.
- **What soundness gives.** Let t, u be parallel terms over Θ. If T_𝔉 derives a closed cell t[η_Θ] → u[η_Θ], then there is a CaTT term t → u over Θ.
- **What soundness does not give.** It does not show that the derived cell is connected to w[η_Θ] for some term w. Adding to T_𝔉 one constant k : ⊤ → ⟦D¹⟧ with no rules keeps it sound (interpret k as an endpoint of D¹). But k is connected to neither endpoint, since it could equally be interpreted as the other one.
- **The case of formers 1 and 3 alone** is proved, by gluing along the nerve X ↦ (Ψ ↦ 𝓔(⟦Ψ⟧, X)), which is lax monoidal (unpublished sketch).
- **Related work.** ICaTT, an extension of CaTT by coinductive invertibility, is conservative over CaTT (Benjamin–Champin–Markakis, arXiv:2602.16602, Cor. 6.2). It has none of the formers above. For homotopy type theory, homotopy canonicity is proved by gluing over a strict Rezk completion of the syntax (Bocquet, arXiv:2311.05849). We know of no result for theories of (∞,n)- or (∞,ω)-categories with the formers above.

## Questions

1. **(Main.)** Is e_Θ an ω-weak equivalence for every pasting context Θ, when 𝔉 consists of all of 1–6? In other words, is every closed derivable cell w[η_Θ] → w′[η_Θ], in every dimension, connected by a derivable invertible cell to v[η_Θ] for a CaTT term v : w → w′ over Θ, and is every closed derivable object of ⟦Θ⟧ connected in this way to an object of Θ? Prove it, or give a counterexample. More generally, give a condition on a class of universal properties, satisfied by as many of 1–6 as possible, under which e_Θ is an ω-weak equivalence.
2. **(Method.)** The natural approach glues along global sections: let Gl have as objects triples (S, X, s : S → G X), with S ∈ ∞Cat, X ∈ 𝓔_𝔉 and G = 𝓔_𝔉(⊤, –), and interpret ⟦Θ⟧ as (Free_∞(Θ), ⟦Θ⟧, e_Θ). Does Gl have each of 1–6, preserved by the projection to 𝓔_𝔉? The cases we would most like to see in full are initial algebras whose sources involve ⊗, and descent for cocartesian fibrations in Gl.
3. **(Fallback.)** Answer Question 1 for formers 1–3.
