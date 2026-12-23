# Are coherences over aspherical planar computads pastes of coherences over pasting-like contexts?

## Setting

**Planar ∞-operads.** A planar (non-symmetric) ∞-operad O has colours and, for each list of input colours x₁, …, xₙ (n ≥ 0) and output colour y, a space of operations O(x⃗; y), with composition that is associative and unital up to coherent homotopy. Use any standard model, for example Segal presheaves on planar trees (Gepner–Haugseng–Kock, *∞-operads as analytic monads*). An ∞-operad is **discrete** when every space of operations is homotopy equivalent to a set.

**Planar inv-computads.** A finite planar inv-computad Γ is a finite list of entries, each built from earlier ones:
- *objects* x;
- *nodes* f : (x₁, …, xₙ ▸ y), which are generating operations;
- *cells* c : a ⇒ b of dimension k ≥ 2, where a and b are parallel (k−1)-dimensional terms over the earlier entries.

Terms are built from the entries by planar composition and by the operations of weak ω-groupoids inside each space of operations. Γ presents a planar ∞-operad O⟨Γ⟩: free on the nodes, with one path, or higher path, attached for each cell along its boundary (a pushout along the free map on S^{k−2} → D^{k−1} at the cell's arity). Γ is **aspherical** when O⟨Γ⟩ is discrete.

**The weak syntax.** Let 𝕋 be the following dependent type theory, in the style of Finster–Mimram's CaTT (*A type-theoretical definition of weak ω-categories*, LICS 2017). Contexts are planar inv-computads. Terms are built from:
- variables;
- planar composition f ∘ (1, …, g, …, 1), as a primitive term former;
- the action of composition on cells in any one input;
- CaTT's coherences inside one space of operations;
- inverses of cells;
- **base coherences**: one coherence term coh_{Π,A}[σ] for each pair (Π, A) with the following properties.
  - Π is a planar inv-computad whose cells all lie between *nodes*, so no cell has a composite as a face. The cells over the nodes of each arity must form a globular pasting diagram.
  - A is a cell type a ⇒ b of dimension ≥ 2 over Π.
  - The two lowest maps of A are equal in the free strict planar operad on Π after each pasting diagram of cells is collapsed to one node, and A uses every class and every object of Π.
  - σ is any substitution of Π into the ambient context.

Such Π are aspherical, and the base coherences are sound in every planar ∞-operad. They include associativity, units and interchange of disjoint slots, at every level, and their naturality in invertible cells in any slot.

**Known.**
- For every Γ, O⟨Γ⟩ is discrete with a given π₀ iff the strict free (ω,1)-planar operad F_str⟨Γ⟩ on Γ is acyclic: every two parallel cells are joined.
- If Γ's cells of dimension 2 form an orthogonal rewriting system on planar trees (terminating, no critical pairs) and Γ has no cells of dimension ≥ 3, then O⟨Γ⟩ is discrete, with components the normal forms. The proof collapses a cube complex of independent redexes along the innermost-leftmost redex, a homotopical Squier theorem for planar operads.
- For CaTT (no operadic structure), naturality of every coherence along arbitrary cells is a meta-operation that produces CaTT terms (Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types*, arXiv:2501.11620).
- *An example.* Γ = (x₀, x₁, y₀, y₁, e_x : (x₀ ▸ x₁), e_y : (y₀ ▸ y₁), f₀ : (x₀ ▸ y₀), f₁ : (x₁ ▸ y₁), s : f₁ ∘ e_x ⇒ e_y ∘ f₀), so s lies between composites. The cell type comparing (ρ_{f₁} ◃ e_x) ; s with the composite square of f · 1 followed by e_y ▹ ρ_{f₀}, where ρ is the right unitor, has a term of 𝕋. That term is a paste of three base coherences. One of them is the naturality of ρ in a generic invertible cell p : a ⇒ b between two nodes, substituted at p := s.

## Questions

1. **(Main.)** Let Γ be any finite aspherical planar inv-computad. Let A = (a ⇒ b) be a cell type over Γ, built from Γ's variables and the term formers above, whose two lowest maps lie in one component of O⟨Γ⟩ and which uses every variable of Γ. Does A have a term in 𝕋, that is, a term that uses only base coherences substituted into Γ, together with composition, CaTT's coherences and inverses? Prove it, or give a counterexample with the least dimension.
2. **(The directed version.)** Allow Γ also to have *directed* (non-invertible) cells, only on the nodes of the last tree of a composite whose path to the root runs through last inputs. Read Γ as a planar operad enriched in (∞,ω)-categories under the Gray tensor, acting on itself. Base coherences are extended by the same allowance. Asphericity is replaced by: every hom (∞,1)-category of the presented structure is a poset with contractible intervals. Does the analogue of 1 hold?
3. **(Fallback, if 1 is open.)** Prove 1 for the contexts Π ⊗ J. Here Π is a base context, as in the definition of base coherences, and J is a finite poset built from the point and [1] by gluing along an object, by adding an arrow together with an invertible 2-cell filling a triangle, and by Gray products. Π ⊗ J has one generator (c, j) for each entry c of Π and each generator j of J, of dimension dim c + dim j. Its boundary is given by the Leibniz formula ∂c ⊗ j ∪ c ⊗ ∂j. The generator is invertible iff c or j is, or both have dimension ≥ 1. At J = [1] this is the cylinder: two copies of Π, a unary node e_x : x₀ → x₁ per object, an invertible square per node, and an invertible filler per cell, as in the example.
