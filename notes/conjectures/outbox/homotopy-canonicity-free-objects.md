# Homotopy canonicity for free objects in a CaTT-style theory of (∞,ω)-categories

## Setting

**CaTT.** Finster–Mimram's Categorical Type Theory (*A type-theoretical definition of weak ω-categories*, LICS 2017; Benjamin–Finster–Mimram, *Globular weak ω-categories as models of a type theory*, arXiv:2106.04475) has one sort ⋆ of objects, and types of cells u →_A v between parallel terms. Its only term former is `coh`: for every pasting context Θ and admissible type A over Θ, a term coh_{Θ,A}[σ] for every substitution σ into Θ. Models are weak ω-categories (Grothendieck–Maltsiniotis), and the syntactic category is the free one. Cells of the free CaTT model on a context Θ are CaTT terms over Θ (Benjamin–Markakis–Sarti, arXiv:2405.00398).

**The extended theory T.** T extends CaTT, keeping strict substitution and **no definitional equalities beyond CaTT's** (no β or η rules: every universal property is witnessed by invertible cells that are terms). It has a sort of objects, maps W → C between objects, and cells between maps, with the oriented (lax Gray) reading. Its formers are of the following kinds, each with introduction terms, elimination terms and invertible comparison cells witnessing the universal property at every level:
1. **Free objects.** For each pasting context Θ, an object ⟦Θ⟧ with generic cells η_Θ, and a lifting rule: maps ⟦Θ⟧ → C correspond to Θ-shaped diagrams in C.
2. **Finite (lax and pseudo) limits and colimits** of diagrams indexed by finite computads, and the Gray tensor with its two internal homs.
3. **Initial algebras** of finite *positive* signatures Δ: sorts X, operations S(X) → T(X) with targets built from X, ⊤, Hom_X(x, y), cotensors and finite limits, and sources from accessible covariant formers. There are rules for existence, a map to every model, and uniqueness up to invertible cells, together with a representability form ∀Δ.Φ (the limit of a target diagram Φ at the initial model, with a β cell for every open body).
4. **Descent.** For a finite diagram γ, cocartesian fibrations over the (partially lax) colimit of γ correspond to compatible families over the pieces (gluing and uniqueness rules). There are also universality of colimits under base change, and descent along all maps over groupoid bases.
5. **Sub-objects by properties.** Full sub-objects on the points where a given cell is invertible, and wide sub-objects on a given invertibility profile.

**Semantics (known).** T has a sound interpretation in X = S(Y), where Y is an algebraically fibrant presentation of the (∞,1)-category ∞Cat of coinductively complete (∞,ω)-categories, with ⟦Θ⟧ := the free (∞,ω)-category Free_∞(Θ) and strict substitution. The realization–nerve adjunction 𝓛 ⊣ S₀ between CaTT models and (∞,ω)-categories has an ω-weak equivalence as unit at every computad-cofibrant CaTT model (Fujii–Hoshino–Maehara ω-weak equivalences).

**Consequence (known).** Suppose a closed cell c : t[η_Θ] → u[η_Θ] is derivable in T, for CaTT terms t, u over Θ. Interpret c in X. Essential surjectivity of the unit on homs then gives a CaTT term w : t → u over Θ.

**What does not follow from soundness.** For an *arbitrary* closed derivable cell e of ⟦Θ⟧ (a closed term of type ⊤ → ⟦Θ⟧, or a higher cell between such), soundness gives a CaTT term w with ⟦e⟧ ≃ ⟦w[η]⟧ *in the model*. That is not a derivable cell. Adding a bare constant k : ⊤ → ⟦D¹⟧ preserves soundness, but k is derivably equivalent to neither endpoint.

## Question

**Q1 (main).** Let T be any extension of CaTT by formers of kinds 1–5, each with the universal property stated by cells, and with no definitional equalities. Prove or refute **homotopy canonicity for free objects**: for every pasting context Θ, every closed derivable cell e of ⟦Θ⟧, in every dimension, is connected by a *derivable* invertible cell to w[η_Θ] for some CaTT term w over Θ. More generally, determine which kinds of former preserve this property. Give the general statement for all dimensions and all Θ.

**Q2.** The natural method is Artin gluing along the global-sections functor N := 𝓕(⊤, –), where 𝓕 is the closed syntactic oriented category of T, viewed as a CaTT model. Two variants:
- (a) Predicates are CaTT models, with strict maps S → N X. Here invertible cells of N X are derivable, but every former must be built in a homotopy theory of CaTT models.
- (b) Predicates are (∞,ω)-categories S with maps S → 𝓛N X. Here every former is built in ∞Cat, but the conclusion needs the unit N → S₀𝓛N to reflect equivalences between closed cells at N⟦Θ⟧.
We believe N⟦Θ⟧ is computad-cofibrant, because T has no definitional equalities: it is the free CaTT model on the closed cells whose head is not a coherence of the single hom (unique head decomposition, no relations). Then the unit is an ω-weak equivalence at N⟦Θ⟧, and (b)'s reflection holds. If you find this false, say why. Which variant goes through, and how is each former of kinds 1–5 interpreted in the glued category? Of particular interest: initial algebras over a glued base, descent in the comma category, and the β cells of the representability form for open bodies.

**Q3 (fallback only, if Q1 is out of reach).** The same statement for T with kinds 1 and 2 only.
