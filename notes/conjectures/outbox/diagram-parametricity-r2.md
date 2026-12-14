# Relational parametricity over every finite diagram shape for a Gray-shaped type theory with limits, closed structure and initial models over bases

*A self-contained problem. §1 fixes the type theory and its intended model, §2 the notion of a diagram translation, §3 what is known (including corrections to an earlier formulation), §4 the questions.*

## 1. The theory 𝕋

**Base: the Gray variant L of CaTT.** Contexts, types (`⋆`, `u →_A v`) and terms (variables, `coh_{Δ,B}[σ]` with Δ a globular pasting context) are those of CaTT (Finster–Mimram, LICS 2017, arXiv 1706.02866), with one change: the side condition on `coh` is read in the free strict Gray-enriched category 𝔉(Δ) instead of the free strict ω-category. For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, 𝔉(Δ) has homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) (Steiner's λ, ν and tensor). `coh_{Δ, t → u}` is allowed if either ⟦t⟧ = ⟦u⟧ in 𝔉(Δ) and t, u use every variable of Δ (coherence case), or ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ for the total cell τ_Δ (operation case). Interchange is therefore a directed cell, and its reverse is not derivable. On a single hom this is CaTT's rule. There are no definitional equalities other than substitution; every equation is witnessed by a cell.

**Intended model.** 𝒦 = Cat_(∞,ω), viewed as an oriented category in the sense of Gepner–Heine (*Oriented category theory*, arXiv 2510.10504): objects, functors, lax transformations and their higher cells, composition through Campion's Gray tensor (arXiv 2311.00205). L is sound there: its operation case gives the lax interchanger in the Gray orientation. Some variables carry **marks** (e.g. `inv`), interpreted as invertibility of the cell.

**Extra formers.** Each is a head with an arity context; universal properties are stated by further heads producing cells (fillers) at every level.
1. **Partially lax limits and colimits** of finite diagrams (a finite context Γ with a set M of marked arrows; cone cells over marked arrows invertible, over unmarked arrows lax in a fixed orientation).
2. **Gray tensor and its two internal homs** `A ⊗ B`, `A \ B`, `B / A`, with evaluations and adjunction fillers.
3. **Inverses** of cells marked invertible, with their witnessing cells.
4. **Initial models (INIT), a binder, including sorts over bases.** A positive context Δ has distinguished object variables X₁, …, X_m, each optionally over a fixed base B_i (a structure map X_i → B_i). Targets of operation variables use X_i only under limit-preserving operations (X_i, the terminal object or B_i, hom objects at earlier points, cotensors and lax cotensors by objects not mentioning the X's, finite limits of these); sources use them under accessible covariant operations (finite limits and colimits, tensor or product with fixed objects, cotensors by fixed objects); cell variables are cells between composites of earlier operations; no contravariant occurrence. Formers: `μΔ`, the generic model, `rec_σ` into every model making a strong model morphism (invertible structure cells), and fillers connecting any two strong model morphisms out of the generic model, at every level. Sound because models form a presentable category, the forgetful functor is accessible and creates limits, and limit-preserving targets give left adjoints.

No universes, no type of objects, no interval type.

## 2. Diagram translations

Let K be a finite 1-category. Fun(K, 𝒦) denotes K-diagrams with **strong** transition maps (functors, with invertible cells for composition). A **K-model** of a context Γ is a model of Γ in Fun(K, 𝒦); syntactically it is an ordinary context Γ^K (copies of the variables at each object of K, transition components for each arrow, invertible cells for the strong structure). Call k **maximal** if no non-identity arrow leaves k; evaluation ev_k preserves pointwise structure and both internal homs.

A **K-translation** of `Γ ⊢ t : A` is a term `Γ^K ⊢ t^K` denoting t in Fun(K, 𝒦), with an invertible comparison at each maximal k between the k-component of t^K and t at the k-copy of Γ, and, when all of Γ's data are constant diagrams, an invertible comparison with the constant diagram on t. It is **admissible** if t^K is built by structural recursion on t, each former's translation being a 𝕋-term built from formers of 𝕋 (INIT over bases included), with no new rule.

The span shape Λ = (e⁻ ← r → e⁺) gives relational parametricity: at the apex the internal hom is Reynolds' arrow, the limit of [A_r, B_r] → [A_r, B⁻ × B⁺] ← [A⁻, B⁻] × [A⁺, B⁺]. For a strong model morphism h, the graph span (X ← X → X′, legs id and h) and the translation of a term `Γ, Δ ⊢ t : W → X` give h ∘ t ≃ t′, naturality along h.

## 3. What is known (proved)

- **Coherence terms.** In every finite strong-Steiner context, parallel L-terms with equal image in the free strict ω-category are connected by an L-term, in every dimension (relative coherence). Hence coherences translate along cylinders whose cells are invertible, which covers the strong transition maps of K-models.
- **The base must be L, not CaTT.** Plain CaTT is unsound in 𝒦 with lax 2-cells: the CaTT coherence (βg)·(pα) ⇒ (qα)·(βf) on D² ∨₀ D² denotes a reverse interchanger, which does not exist in the strict 2-category [1] ⊗ [1].
- **The two internal homs have opposite orientations:** for 1-cells f₀ ⇒ f₁ : 1 → [1], the transformation [1] ⊗ f₀ ⇒ [1] ⊗ f₁ exists only oplax and f₀ ⊗ [1] ⇒ f₁ ⊗ [1] only lax.
- **Parameter variance.** μΔ is not covariant in parameters that occur as cotensor exponents in sources: μ(X, [A, X] → X) is 1 for A = 0 and ∅ for A = 1 (in sets). In a cartesian closed (∞,1)-category with initial object 0, μ(X, X^A → X) ≃ 0^A.
- **Spans.** For a parameter span P with end initial models μ± (evaluation at the ends preserves initial models, via right Kan extension), the initial span-model has apex the initial model, **over the base μ⁻ × μ⁺**, of the signature whose targets are the apex components of Δ's targets (Reynolds' arrow for cotensors by parameters). Proof: pull a span-model's apex back along the end recursors; positive targets preserve pullbacks. So the span translation of μΔ is an instance of INIT over a base.
- **Coherent naturality from initiality.** If W depends only on the parameter context Γ (not on any variable of Δ), and the recursors have graph comparisons α_A : r_A ∘ t[μΔ] ≃ t_A, then (A, σ) ↦ t_A extends to a coherent cone from the constant functor at W to the forgetful functor on strong models, equivalently Map(W, Uμ) ≃ Nat(cW, U). Introduction and factorization alone do not give initiality (a two-element pointed set).
- **A changed theory where the all-K statement holds.** If the outer semantics is the underlying (∞,1)-category, limits are ordinary conical limits, the diagram homs are given by the end H_k = lim_{Tw(k/K)} [A_i, B_j], and an indexed INIT binder for Fun(K, 𝒦) is added, every term has a structural K-translation for every finite K, with endpoint and constant comparisons (target Beck–Chevalley conditions checked for a stated grammar). This adds a rule, so it does not answer the question below.
- **Lax cylinders are not uniform.** Along a lax (non-invertible) model morphism, neither orientation of a recursor comparison exists in general when a source contains a tensor with a fixed object (a six-vertex counterexample); the tensor of two non-invertible comparisons is not lax in a fixed orientation.

## 4. Questions

**Q1 (main).** For **every** finite category K, does every term of 𝕋 have an admissible K-translation (strong transitions), with invertible comparisons at maximal objects and with constant diagrams? The crux is μΔ: show that the initial model of a positive signature in Fun(K, 𝒦), over any parameter K-diagram, is obtained from 𝕋's own INIT over bases, for example by induction from maximal objects, the component at k being an initial model over the base formed from the components already built along arrows leaving k, with targets read through the diagram-hom end formula. If K has non-identity endomorphisms, say what replaces the induction, or show that a new rule is necessary there (a finite K and positive Δ whose diagram initial model is not definable from INIT over bases).

**Q2 (spans and spines, the case the graph lemma needs).** For K = Λ and for K a finite spine of spans (zig-zags e₀ ← r₁ → e₁ ← r₂ → … → e_n), give the admissible translation of every former of 𝕋, including both internal homs (with their opposite orientations), partially lax limits with marked arrows, inverses and INIT over bases, and the comparison between the graph of a composite morphism and the composite of graphs. Conclude that the limit form of INIT (introduction `Γ, Δ ⊢ t : W → X`, W over Γ only, giving `Λ_Δ t : W → μΔ` with witnessing cells) is sound and interderivable with INIT in 𝕋.

**Q3 (lax refinement).** For lax cylinders (K the walking arrow with non-invertible squares), give the most general decidable variance discipline under which every term passing it has a lax naturality cell built admissibly, with countermodels for the excluded cases. In particular state the exact lifting hypothesis under which rec along a lax model morphism has a comparison via a comma model, in which orientation.

Fallback, only if Q1 is out of reach: Q2 alone.

## 5. What counts as a solution

Proofs (or counterexamples with the most general corrected statement) for Q1; otherwise Q2, which by itself settles the limit form of INIT.
