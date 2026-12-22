# Extension of invertible cylinders in weak ω-categories (homotopy extension property)

## Setting

**Weak ω-categories.** Work with weak ω-categories presented by the type theory CaTT (Finster–Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017). Equivalently, by Benjamin–Finster–Mimram (*Globular weak ω-categories as models of a type theory*, 2021), work with Grothendieck–Maltsiniotis weak ω-categories, or, by Ara's comparison, with Batanin–Leinster weak ω-categories. An answer in any one of these presentations is welcome. Write X for a weak ω-category, and Γ → X for a model of a CaTT context Γ in X, that is, a choice of cells of X for the variables of Γ.

**Invertible cells.** A cell is invertible in the coinductive sense: it has a two-sided inverse up to invertible cells of the next dimension, coinductively. References:
- Cheng, *An ω-category with all duals is an ω-groupoid* (2007).
- Fujii–Hoshino–Maehara, *Weakly invertible cells in a weak ω-category* (arXiv:2303.14907).
- Benjamin–Markakis, *Invertible cells in ω-categories* (arXiv:2406.12127). This paper shows that invertible cells are closed under every operation of an ω-category.

**Invertible cylinders.** Let Δ be a finite CaTT context. Cyl(Δ) has two copies Δ⁰ and Δ¹ of Δ and, for each variable x of Δ, one more variable x̃:
- For an object x, x̃ : x⁰ → x¹.
- For a variable f : x → y, f̃ : f⁰ ∗ ỹ → x̃ ∗ f¹.
- For a higher variable, x̃ fills the square formed by x⁰, x¹ and the cylinder variables of its boundary, which are whiskered and composed by the standard coherences.

This is the directed cylinder construction of Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types* (arXiv:2501.11620). An *invertible cylinder* in X on Δ is a model Cyl(Δ) → X that sends every x̃ to an invertible cell. Its two ends are the restrictions to Δ⁰ and Δ¹. For a subcontext Δ₀ ⊆ Δ closed under boundaries, Cyl(Δ₀) ⊆ Cyl(Δ) is a subcontext.

For example, take Δ = Dᵏ, the k-disk context with a top variable u and its boundary variables, and take Δ₀ = ∂Dᵏ, the boundary. An invertible cylinder on ∂Dᵏ is a coherent equivalence of k-spheres. It consists of invertible cells joining the two copies of each boundary variable, compatible with the lower ones at every dimension.

## What is known

- **k = 1.** An invertible cylinder on ∂D¹ consists of invertible 1-cells x̃ : x⁰ → x¹ and ỹ : y⁰ → y¹. The transport of u : x⁰ → y⁰ is conjugation, u′ := x̃⁻¹ ∗ u ∗ ỹ : x¹ → y¹ (diagrammatic order), and the cylinder cell ũ : u ∗ ỹ → x̃ ∗ u′ is a composite of unitors, associators and the inverse-law cells of x̃. Benjamin–Champin–Markakis (*A type theory for invertibility in weak ω-categories*, arXiv:2602.16602, §5) formalise the related transport of invertibility structures along invertible 2-cells.
- **Strict ω-categories.** In the folk model structure (Lafont–Métayer–Worytkiewicz, *A folk model structure on omega-cat*, Adv. Math. 2010), every object is fibrant. The paper's reversible cylinders, and the fibrancy of every object, give the strict analogue of the extension below, at least at Δ₀ = ∂Dᵏ, Δ = Dᵏ.
- **Weak ω-categories.**
  - Fujii–Hoshino–Maehara (*ω-weak equivalences between weak ω-categories*, arXiv:2406.13240) avoid cylinders. Their padding construction (Construction 3.2.2, Lemma 3.2.8) moves a cell between two composites of the same pasting shape, by inserting invertible pads at every dimension.
  - Benjamin–Champin–Markakis (arXiv:2602.16602, introduction) name the construction of reversible cylinders over CaTT contexts as the missing ingredient for a (semi-)model structure on weak ω-categories.

## Questions

1. **(Main question: the homotopy extension property for invertible cylinders.)** Let X be any weak ω-category, Δ any finite CaTT context, and Δ₀ ⊆ Δ a subcontext closed under boundaries. Let a : Δ → X be a model, and let C₀ : Cyl(Δ₀) → X be an invertible cylinder whose 0-end is a restricted to Δ₀. Prove that there is an invertible cylinder C : Cyl(Δ) → X that restricts to C₀ on Cyl(Δ₀) and has 0-end a. (Its 1-end is then a model Δ → X extending the 1-end of C₀.) Equivalently, prove that Δ⁰ ∪_{Δ₀⁰} Cyl(Δ₀) → Cyl(Δ), with the cylinder variables marked invertible, has the left lifting property against every weak ω-category. If the extension holds only for some class of pairs (Δ₀ ⊆ Δ), for example Δ a pasting context, or Δ₀ ⊆ Δ a composite of disk-boundary inclusions, state the class and prove it. Alternatively, prove that no such general extension exists.
2. **(Uniqueness.)** In the situation of Question 1, are any two extensions C, C′ joined by an invertible cylinder of cylinders relative to C₀, in the evident sense, at every dimension? A positive answer would make the transported cell well defined up to invertible cells.
3. **(Uniformity.)** Can C in Question 1 be given by a single substitution, built from coherences of CaTT together with the inverse data of the invertible cells, out of a context Δ⁰ ∪ Cyl(Δ₀) extended by inverse data into Cyl(Δ)? Equivalently, can it be given uniformly in X? If so, describe the construction, at least for Δ₀ = ∂Dᵏ, Δ = Dᵏ.
4. **(Fallback.)** If the general case is out of reach, prove Question 1 for Δ = Dᵏ, Δ₀ = ∂Dᵏ, for every k ≥ 1. This is transport of a k-cell along a coherent equivalence of its boundary sphere: the result is a k-cell between the moved faces together with an invertible cylinder from the original.
