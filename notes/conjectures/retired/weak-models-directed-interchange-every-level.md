# Weak ω-categories with directed interchange at every level: which strict coherence profile is sound, and is the least admissible one exact?

## Setting

**Strict ω-categories and Gray-enriched categories.** In a strict ω-category, composites along a k-cell and an l-cell (k < l) satisfy interchange strictly. In a Gray-enriched category (enriched over strict ω-categories with the lax Gray tensor; Ara–Maltsiniotis, arXiv:1607.00668), interchange along 0-cells is replaced by a directed, non-invertible cell. For 2-cells α : f ⇒ f′ : x → y and β : g ⇒ g′ : y → z there is a 3-cell (f◁β) ∗₁ (α▷g′) ⇛ (α▷g) ∗₁ (f′◁β), and none in the other direction. Composition along k ≥ 1 stays strict. The ∞-version is Gepner–Heine's oriented categories (arXiv:2510.10504), and Cat_(∞,ω) with Campion's lax Gray tensor (arXiv:2311.00205) is a model.

**Directed interchange at every level, strictly.** We want the interchange law for every pair k < l replaced by a directed cell. Call such a structure a *lax-interchange ω-category*. Fix the following **signature Σ**:
- globular sets with compositions ∗ₖ and identities, strictly associative and unital, with no interchange law (an ω-precategory or n-sesquicategory: Forest–Mimram, arXiv:2211.16099; Araújo, arXiv:2202.09293 and arXiv:2210.07704);
- for every k < l and every pair of (l+1)-cells side by side along a k-cell, an *elementary interchanger*, an (l+2)-cell from one composite order to the other, with a fixed orientation;
- for cells of higher dimension, one *naturality cell* per varying argument, with the orientation given by the Leibniz sign of that argument;
- higher cells between the different routes built from these.

A raw cell between the two composites in every dimension is not allowed: it is known to force lower interchange laws to hold strictly. The comparisons must have lower interchangers composed onto their boundaries.

**Admissible strict theories.** A strict theory E on Σ (Σ together with a set of equations between its cells) is *admissible* if, for every finite globular pasting diagram Γ, its free object F_E(Γ) satisfies:
1. an explicit combinatorial description by generators with explicit boundaries;
2. *support determines cells*: two cells of the same dimension that use the same generators (in the expanded basis of all generator instances) are equal;
3. every elementary interchanger exists in F_E(Γ), and its reverse does not;
4. making every interchanger along a k-cell with k ≥ 1 an identity gives the free Gray-enriched category 𝔉(Γ) (homs are Gray tensors of Steiner complexes; Steiner, HHA 2004), and making every interchanger an identity gives the free strict ω-category ν(Γ);
5. the family Γ ↦ F_E(Γ) is closed under substituting cells for generators.

Requirements 3–5 express the intended semantics. Requirements 1–2 were added so that the theory can serve as a decision procedure.

**Known results (proved).**
- (K1) *Existence and least element on pasting diagrams.* Let B be the *forced base*: the structural operations, faces and units, the outer unary subdivisions in each variable, and the vertex transports. B is contained in every admissible theory. There is an admissible theory V ⊇ B such that F_V(Γ) maps generator-preservingly into F_E(Γ) for every admissible E and every pasting diagram Γ. So a directed cell or an equality exists in F_V(Γ) iff it exists in every admissible theory: V is the least admissible theory *on pasting diagrams*. V is B plus a family of guarded equations, and F_V(Γ) = F_B(Γ).
- (K2) *No least theory in general.* On arbitrary algebras (not free on pasting diagrams) there is no least, or even weakly initial, admissible theory. The admissible theories form a large poset with infinitely many independent laws, for example a divisibility family U_N with U_N → U_M iff M | N. Only two of these laws are visible on pasting diagrams: the left split (the direct crossing of a composite A₁ ∗ A₂ past B equals the paste of the two crossings) and its mirror, the right split.
- (K3) *Decidability.* Equality and reachability in F_V(Γ), and in F_{V+S}(Γ) for any subset S of the visible laws, are decidable, uniformly in Γ and the dimension.
- (K4) *Loops.* F_V(Γ) has non-identity endomorphisms. On ΣD² ∨ ΣD² (two 2-cells in consecutive homs), a degree-4 cell H : w ⇛ w has pairwise distinct powers. Some types between composites have several simple (vertex-non-repeating) directed paths with different values, and some have none.
- (K5) *Soundness known so far.*
  - Every admissible strict algebra interprets every V-cell and V-equality, by construction.
  - Under the projection of requirement 4, every V-cell maps to a cell of 𝔉(Γ). So the coherence data of V is sound in Gray-enriched categories and in oriented (∞,ω)-categories (in particular Cat_(∞,ω) with lax transformations), where all inner interchange is invertible.
  - No soundness result is known for models whose *inner* interchange (k ≥ 1) is directed and whose composition is weak.
- (K6) *Literature.* No published notion of weak ω-category with directed interchange at every level is known to us. The nearest work:
  - strict notions without interchange (precategories and n-sesquicategories, above);
  - directed interchange up to dimension 4: Crans's teisi; Bourke–Lobbia, *Semi-strict 4-categories as enriched categories*, arXiv:2610.31448, with skew-monoidal enrichment over Gray-categories; Bourke–Gurski on the cocategorical obstruction to a tensor product of Gray-categories;
  - weak notions in which interchange is invertible: Dorn's associative n-categories (arXiv:1812.10586); Hadzihasanovic's diagrammatic sets and regular directed complexes (arXiv:2404.07273), with Chanavat's Gray products (arXiv:2505.01387) and "stricter n-categories" (arXiv:2509.26563).

**What a coherence profile is used for.** A coherence checker in the style of Finster–Mimram's CaTT reads, for a pasting diagram Γ and two parallel composites t, u over Γ, an *acceptance profile* off a strict free object F(Γ):
- a *coherence* t ≅ u (an invertible cell) is accepted when ⟦t⟧ = ⟦u⟧ in F(Γ);
- an *operation* t ⇛ u (a directed cell) is accepted when F(Γ) has a cell ⟦t⟧ → ⟦u⟧ that uses every generator of Γ, and all such cells that are simple directed paths have the same value. That common value is the interpretation.

A smaller theory has fewer equalities between parallel cells, accepts fewer heads, and so has more models. The question is whether V, the least theory in the class above, is the least for a semantic reason or only because of requirements 1–2 and the choice of Σ.

## Questions

**Q1 (main).** Give a notion 𝒲 of *weak ω-category with directed interchange at every level*. It should be homotopical: composition is weak, and the interchange comparison along every k < l is a non-invertible cell oriented as above, with weakly coherent higher structure. 𝒲 should have free objects W(Γ) on finite globular pasting diagrams, and it should restrict (by inverting or trivializing the inner interchangers) to oriented (∞,ω)-categories and to (∞,ω)-categories. Then determine the **sound acceptance profile** of 𝒲 on every pasting diagram Γ, in every dimension: the parallel composites t, u for which W(Γ) has a contractible space of invertible cells t ≅ u, and those with a contractible space of directed cells t ⇛ u using every generator. Prove that this profile is exactly the one read off F_V(Γ), with V as in (K1). Or prove that it is not, and then:
- (a) describe the correct profile;
- (b) say whether it is presented by a strict theory on Σ or a variant of Σ;
- (c) say whether it has a least member, and whether that member's free objects have decidable equality and reachability.

You may choose the formalism for 𝒲 (for example, algebras for a suitably contractible globular operad over precategory computads, a diagrammatic-set model with directed interchange molecules, or iterated lax-Gray enrichment in the ∞-setting where it exists). The main question is whether the strict profile of V is the profile of some natural homotopical notion. Q1 asks for this for all Γ and all dimensions at once, or for a proof that no homotopical notion meeting the stated restrictions has an acceptance profile presented by a strict theory.

**Q2 (the decision-device requirements).** Are requirements 1–2 forced by the semantics, or are they extra?
- Requirement 2, support determines cells, is the one that adds equalities. Does every reasonable 𝒲 make two parallel cells of W(Γ) with the same generator support equivalent? Or is there a natural model of directed interchange at every level that separates two cells that V identifies? If there is, the V-coherence between them is unsound there.
- Is the signature Σ forced? In particular: the Leibniz-signed orientation of naturality cells, one naturality cell per varying argument, and the higher cells being exactly the cells between routes.

**Q3 (canonicity of interpretations).** Because of the loops in (K4), the acceptance rule asks that all *simple* directed full-support paths ⟦t⟧ → ⟦u⟧ have the same value, not all paths. In the weak models of Q1, take a head accepted this way. Is the space of directed cells t ⇛ u in W(Γ) that refine the common value contractible? Or do the loops of F_V(Γ) contribute nontrivially, so that the correct canonicity condition is different? A characterization valid for all Γ is wanted.

**Fallback (only if Q1 cannot be settled in general).** In dimensions ≤ 4, compare the profile read off F_V(Γ) with the one in free objects of Bourke–Lobbia's semi-strict 4-categories, or Crans's 4-teisi, on all pasting diagrams of dimension ≤ 3. Do the visible laws of (K2) (left and right split) hold there, and does V's profile agree?
