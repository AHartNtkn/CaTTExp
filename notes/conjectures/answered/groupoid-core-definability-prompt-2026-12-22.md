# Is the groupoid core definable from limits, colimits, Gray-closed structure, full sub-objects and initial algebras?

## Background

**Ambient.** Work in Cat_ω, the category of strict ω-categories, with the lax Gray tensor ⊗ (Ara–Maltsiniotis; Steiner), its two internal homs (residuals) characterised by
 Hom(A ⊗ X, B) ≅ Hom(X, A\B),  Hom(X ⊗ A, B) ≅ Hom(X, B/A),
and lax transformations: a lax transformation f ⇒ g : A → B is a map A ⊗ D¹ → B (equivalently A → [D¹, B], where [D¹, –] is right adjoint to – ⊗ D¹) restricting to f and g. Write ⊤ for the terminal ω-category, Dⁿ for the n-globe, and J for the walking invertible 1-cell. A cell is *invertible* in the weak (coinductive) sense: it has an inverse up to invertible higher cells. An ω-category is *k-groupoidal* (grpd_k) if all its cells of dimension ≥ k are invertible. The answer may equally be given for (∞,ω)-categories, with the corresponding notions. Please say which setting you use.

**The formers.** Consider the following type-theory-like language of uniform constructions on objects. Every construction is given by a finite term in object variables. Its universal property is witnessed by explicit maps and invertible higher cells, never by a strict equation, and every construction is stable under substitution of its variables.
1. *Weighted limits:* limits of finite diagrams of objects and maps (with lax, pseudo or strict cone cells, as chosen per cell of the diagram), including commas and the cotensors [K, –] and [Dⁿ, –].
2. *Colimits* of finite diagrams.
3. *Gray-closed structure:* A ⊗ B, A\B, B/A.
4. *Full sub-objects on points:* for an object L and a term c(x) built from a point x : ⊤ → L (a cell, a map or an object term), the full sub-ω-category Full(L; x. c) on the objects x for which c(x) has a fixed property: "c(x) is invertible", "c(x) is k-groupoidal", "c(x) is n-truncated", or a conjunction of these. Its universal property: a map h : W → L factors (uniquely up to invertible cells) through it iff c(h ∘ w) has the property for a generic point w of W.
5. *Initial algebras:* for a finite signature Δ that is strictly positive in its carrier X (operations S(X) → T(X), with S built from X, ⊤, ⊔, × and fixed objects, and T built from X, homs of X, and cotensors [A, X] by objects A not mentioning X), the initial Δ-algebra μΔ with its recursor. Fixed objects may be variables of the surrounding term.
6. *Descent and localisation:* the localisation Loc_W(A) of an object at a set of cells (in particular the groupoid reflection |A| := Loc_A(A)), and descent for colimits indexed by groupoids.

A unary construction Y ↦ C(Y) is **definable** if it is a term in context (Y) built from these formers, together with a definable map ι_Y : C(Y) → Y.

**The groupoid core.** Y^≃ is the maximal sub-∞-groupoid of Y (all objects and all invertible cells). It is the right adjoint of the inclusion of ∞-groupoids into ω-categories. Equivalently, maps A → Y^≃ correspond to maps |A| → Y.

## What is known

- **The core is not functorial on non-invertible cells.** A natural transformation α : f ⇒ g has non-invertible components in general, so the core is not a 2-functor on Cat; it is a functor on the (2,1)-category of categories and natural isomorphisms (nLab, "core in a 2-category").
- **No construction that acts on lax transformations gives the core.** Call (C, ι) *lax-functorial* if it is functorial on maps and has comparison maps κ_B : C([D¹, B]) → [D¹, C(B)] compatible with the two evaluations and with ι. Then a lax transformation σ : f ⇒ g gives a lax transformation C(f) ⇒ C(g) over σ. No lax-functorial (C, ι) has C(⊤) pointed and every C(Y) 1-groupoidal. *Proof:* in the walking 2-cell Y = (f ⇒ g : 0 → 1), the points 0, 1 : ⊤ → Y are related by a transformation σ with component f. Applying C gives a 1-cell of the groupoid C(Y) lying over f, so f would be invertible. The same holds for oplax-functoriality.
- **Which formers are lax-functorial.** Limits, colimits, A ⊗ – and A\– (A fixed), and full sub-objects whose property is preserved by every map (for example "c(x) is invertible") all have such comparisons, and these compose. So the core is not definable from these alone. The other residual –/A and – ⊗ A are oplax-functorial (the Gray tensor is not symmetric). Constructions that use Y with mixed variance are neither: Y\Y, initial algebras with Y as a parameter of mixed variance (parameter covariance of μΔ fails in general), and full sub-objects with a property of a Y-dependent object, such as Full(Y; x. "Y is 1-groupoidal").
- **No countermodel among ordinary models.** In every presentable model in which colimits of groupoidal objects are groupoidal, the groupoidal objects form an accessible full subcategory closed under colimits, hence a coreflective one. So the core exists semantically. Non-definability, if true, is a syntactic fact, an invariant of definable constructions.
- **Literature.** Directed type theories that need the core add it as a primitive or a modality: Gratzer–Weinberger–Buchholtz, *Directed univalence in simplicial homotopy type theory* (arXiv:2407.09146), use ♭; *A judgmental construction of directed type theory* (arXiv:2510.17494) has a primitive core type former A^♭. Relational (span-indexed) parametricity (Reynolds) handles mixed variance, but over 1-dimensional shapes it cannot separate the core, which commutes with all functors. Laretto–Loregian–Veltri (arXiv:2409.10237) show that terms of a first-order directed type theory are dinatural in mixed-variance variables.

## Questions

1. **(Main.)** Is the groupoid core definable from formers 1–6? Either give a definition (a term C(Y) with ι and a proof of the universal property), or prove that none exists. The expected route for the latter is a **directed parametricity theorem** for the whole language: an invariant enjoyed by every definable construction, including those using Y with mixed variance, that the core violates. For instance: every definable (C, ι) admits, for each lax transformation σ between maps into Y, some relational lift (a "2-cell-indexed logical relation" over σ) that forces a 1-cell of C(Y) over σ_p whenever C(⊤) has a point p. State the invariant in the most general form that the proof gives.
2. **(The same for every level.)** Is the right adjoint of the inclusion of k-groupoidal objects (the maximal sub-(∞, k−1)-category) definable, for some or all k ≥ 1?
3. **(Fallback, only if 1 is out of reach.)** Prove non-definability for the language without the formers in item 6, or without initial algebras whose parameters have mixed variance, and say which former is the obstacle to the general proof.

## Why it matters

The core is the basic operation linking directed and undirected structure: the space of objects of a category, and what maps out of groupoids see. A language that has limits, colimits, Gray-closed structure and initial algebras but not the core must either add it as a primitive or prove that it is not needed. A negative answer with a general invariant would also say what kind of primitive is unavoidable: a comprehension on cells, a modality, or something else.

## What would count as a solution

A definition of the core with a proof of its universal property; or a proof that no definable construction is the core, via an invariant stated for every definable construction; or a counterexample to the proposed invariant together with a definition that uses it.
