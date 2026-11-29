# Invertibility in the free higher categories with directed interchange, after inverting some generators of a pasting diagram (round 2: the fixed theories)

*A self-contained problem. The theories below are defined in full in the repository files `notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md` (Responses 1–34), `-r8-` (Response 1) and `-r10-` (Responses 1–3). §1 fixes the notation and lists what is proved. Round 1 is `notes/conjectures/answered/free-model-invertibility-2026-11-27.md`; its result is stated in §1 as (U′) and is not re-asked.*

**What we are asking for.** Let Γ be a finite pasting diagram and M a set of its generators. Form the free algebra on Γ in which the generators of M are made invertible, and ask which cells of the original free algebra become invertible. Over the class of *all* admissible theories this is undecidable, already on one fixed two-dimensional diagram, because a theory may impose extra laws that only apply when some cell has an inverse (known result (U′)). This round asks the question for the **five specific theories** listed below. For each of them we want a decision procedure, uniform in the diagram, the marked set and the cell, together with an explicit criterion. If there is no decision procedure, we want an undecidable instance on a pasting diagram for that theory.

## 1. Setting

**Composition.** Reflexive globular sets with partial compositions ∗ₖ of n-cells along k-cells (k < n), written in diagrammatic order, strictly associative and unital, with whiskering by lower-dimensional cells strictly functorial (ω-sesquicategories). For n-cells in interchange position along k < l, `L = (a ∗ₗ b) ∗ₖ (c ∗ₗ d)` and `R = (a ∗ₖ c) ∗ₗ (b ∗ₖ d)`. A strict ω-category requires L = R.

**The signature.** The T₁₂ signature of the cited round-5 answers: the sesquicategory operations; for every k < l an elementary interchanger, which for (l+1)-cells F : f ⇒ f′ and G : g ⇒ g′ in interchange position along a k-cell is the (l+2)-cell
```
ι(F, G) : (f ◁ G) ∗ₗ (F ▷ g′)  ⇛  (F ▷ g) ∗ₗ (f′ ◁ G);
```
one naturality cell per varying argument, with Leibniz-signed orientations; higher cells between routes of lower ones; and the auxiliary operations of the completion (binary joins h(A, B), lifts W(A, B) of binary globe tensors, H_L, H_R, K, J, shifted joins).

**Requirements.** A strict theory on this signature is *admissible* if its free objects F(Γ) on finite globular pasting diagrams Γ satisfy:
1. an explicit combinatorial description by generators with explicit boundaries;
2. two cells of the same dimension using the same generators, in an expanded basis, are equal;
3. every elementary interchanger exists and its reverse does not;
4. making every interchanger along a k-cell with k ≥ 1 an identity gives the free Gray-enriched category 𝔉(Γ) (homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) for Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, Steiner's λ, ⊗, ν), and making every interchanger an identity gives the free strict ω-category ν(λΓ);
5. closure under substitution of cells for generators.

Write π₁ : F(Γ) → 𝔉(Γ) for the quotient map of requirement 4.

**Letters.** Every d-cell of F(Γ) is a ∗_{d−1}-path of *contextual letters* (a d-dimensional operation applied to arguments, whiskered by lower cells). π₁ sends each letter to a whiskered generator of 𝔉(Γ) (an **outer** letter) or to an identity (an **inner** letter). Inner letters include the elementary interchangers along k ≥ 1 and their naturality and route cells. Outer letters include the whiskered variables, the cylinders of a moving globe against an edge (naturality cells r, t of the cut-0 crossing), the joins h(A, B) and the lifts W(A, B).

**The five theories.**
- **V**, the least admissible theory on pasting diagrams: the forced base B (the structural theory, the support-free presentation P of the cited answers, the face and unit declarations, the outer unary subdivisions at cut 0) plus the guarded round-5 equations. For every admissible E and every Γ the identity on letters gives a generator-preserving map F_V(Γ) → F_E(Γ) sending cells to cells and equalities to equalities. (r8 Response 1.)
- **V + S** for S ⊆ {left split, R}. The *left split* is the law that ι(F₁ ∗ F₂, G) is the paste of ι(F₁, G) and ι(F₂, G). *R* is the same law for a composite right input. Each is visible on pasting diagrams, the two are independent, and all four V + S are admissible and pairwise distinct. (r8 Response 1; r9 Responses 2–5.)
- **𝔉**, the Gray quotient: every interchanger along k ≥ 1 is an identity.

Each of the five is given by an explicit finite list of equation schemas, uniform in degree (the cited presentation). None of them contains laws with premises about inverses.

**Known results (all proved).**
- **(M5) Positivity.** Every non-identity cell of F_{V+S}(Γ) has positive conserved weight, so F_{V+S}(Γ) has no non-identity invertible cell. (r5 (K50).)
- **(M6) Decidability.** For every S, Γ and degree, the cells of F_{V+S}(Γ) of a given dimension with fixed lower faces and weight form a finite computable set, the generating letters between them are finite and listable, and equality of cells is decidable. (r10 Response 3.)
- **(G1) Gray cells.** For cells x₁, …, xₙ in consecutive homs of hom-dimensions d₁, …, dₙ, the *Gray cell* G(x₁, …, xₙ) is the image under substitution of the top cell of F_{V+S}(ΣD^{d₁} ∨ … ∨ ΣD^{dₙ}) over the top atom of 𝔉, lifted along a planar binary bracketing tree of the factors. For a principal disk tree, G is invertible in every algebra of V + S whenever xᵢ is invertible **iff** no node on the path from leaf i to the root has two children of dimension ≥ 2. The answer is the same in all four settings, and the same when every inner letter is also invertible.
- **(G2) Other letters.** An outer cylinder (one positive factor against an edge) with invertible moving input is invertible. An inner interchanger with an invertible left (right) input is invertible exactly when the left split (R) holds. The join h(A, B) is invertible from A exactly when the inner interchanger ῑ₋ of the factorization r̄₁ = h(A, B) · ῑ₋ is, and never from B alone. The letters K and J do not propagate invertibility from any positive position; W on composite operands does not.
- **(P) The strict level.** In the free strict ω-category ν(λΓ) on a pasting diagram Γ of dimension n, the total cell becomes invertible after inverting M iff every n-dimensional generator is in M.
- **(D3) Dimension ≤ 3 (proved in house, on paper).** For each of the five theories, on every pasting diagram, a cell of dimension ≤ 3 becomes invertible iff its ℕ-valued weight is 0. The weight counts generators outside M in dimensions 1 and 2; in dimension 3 it is Σ over letters of [3-generator ∉ M] + n(F)·n(G) for each crossing ι(F, G), where n counts 2-generators outside M. Necessity: a weight algebra, a lax-Gray-enriched category with hom codiscrete above dimension 2 and the square of 1-cells n, m valued n·m. Sufficiency: (G1). The obstruction to extending this to all dimensions is the inner letters, which have weight 0 in every model that factors through 𝔉. A full answer needs separating models for them, or a proof that none exist.
- **(U) Off pasting diagrams.** For finite marked computads in general (not pasting diagrams), invertibility in the free Gray ω-category with M inverted is not recursively enumerable, already for one fixed computad with a varying input.
- **(U′) Over all admissible theories.** For every set P ⊆ {3, 4, …} there is an admissible theory E_P with V ⊆ E_P ⊆ 𝔉 and the same free algebras as V on pasting diagrams. On Γ = Σ[2] ∨ Σ[4] with one marked 2-generator there is a computable family of single degree-5 letters c_p such that c_p becomes invertible in F_{E_P}(Γ)[M⁻¹] iff p ∈ P. E_P adds conditional laws of the form "if a₁ has a two-sided inverse, then z is an identity" for z a temporal square of two degree-4 loops X, Y on consecutive blocks of the 2 × 4 grid. Taking P non-recursive makes invertibility undecidable for one fixed r.e. admissible theory. Also, for E = V + L(d) (one such law), the two-letter path d : YXXX → XYXX → XXXY becomes an identity while neither of its letters becomes invertible, and every path representing d uses those two letters. So **letterwise invertibility fails for some admissible theories**. The separating algebras label the long 5-cells by maps ℕ → ℕ, with T(n) = n + 1 and S(n) = max(n − 1, 0).

## 2. Definitions

Fix one of the five theories T, a finite pasting diagram Γ, and a set M of positive-dimensional generators of Γ. Optionally fix a set O of objects of Γ.

- **The localization.** F_T(Γ)[M⁻¹] is the algebra presented by F_T(Γ) together with, for each m ∈ M, a new cell m⁻ with the boundary of m reversed and the equations m ∗ m⁻ = 1 and m⁻ ∗ m = 1. Write q : F_T(Γ) → F_T(Γ)[M⁻¹]. Equivalently, q(c) is invertible iff σ(c) is invertible for every algebra 𝒦 of T and every map σ : F_T(Γ) → 𝒦 sending each generator of M to an invertible cell.
- **With objects.** F_T(Γ)[M⁻¹, O] additionally inverts every inner letter whose hom lands in an object of O.
- **Letterwise.** c is *letterwise invertible* if q of each letter of some path representing c is invertible.

## 3. Questions

**Q1 (main).** For each of the five theories T (V, V + left split, V + R, V + both, 𝔉), is the set of triples (Γ, M, c), with Γ a finite pasting diagram, M a set of its generators and c a cell of F_T(Γ) such that q(c) is invertible, decidable? The same with O. We want a proof for all five theories in every dimension, with an explicit criterion. Otherwise we want, for some T, a pasting diagram on which invertibility is undecidable or not r.e. If the answer differs between the theories, please give the dividing line. A single argument that covers every admissible theory given by a finite list of unconditional equation schemas would be best.

**Q2 (main, the expected route).** For each of the five theories, is invertibility letterwise on pasting diagrams? Is invertibility of a single whiskered letter decided by a finite criterion on its tag, its operand positions, M, O and S that extends (G1) and (G2) to every native letter? The counterexample to letterwise invertibility in (U′) uses a conditional law. Does an unconditional theory admit such a path, a cell that becomes invertible although some letter on every path representing it does not? If letterwise invertibility fails for one of the five theories, please give such a cell and say what replaces the letterwise test.

**Q3 (fallback, only if Q1 and Q2 are out of reach).** Q1 and Q2 for Γ of dimension at most 4, where every native letter is forced on its arity.

## 4. What counts as a solution

A complete answer to Q1 for the five theories, positive or negative, in every dimension; or a complete answer to Q2; or an answer to Q3.

## 5. Literature (searched 2026-11-25 and 2026-11-29)

- Ara–Maltsiniotis, arXiv 1607.00668 (lax Gray tensor); Steiner, *Omega-categories and chain complexes*, HHA 2004; Campion, arXiv 2311.00205.
- Benjamin–Markakis, *Invertible cells in ω-categories*, arXiv 2406.12127; Benjamin–Champin–Markakis (inverses in CaTT).
- Fujii–Hoshino–Maehara, *Weakly invertible cells in a weak ω-category*, arXiv 2303.14907 (coinductive characterization, no decision procedure).
- Forest–Mimram, arXiv 2109.05369 and 2310.03503 (Gray categories as 3-sesquicategories with invertible interchangers).

None of these treats localizations of free algebras with directed interchange at inner cuts. A search for decidability of invertibility in localizations of free higher categories on pasting diagrams found nothing further.
