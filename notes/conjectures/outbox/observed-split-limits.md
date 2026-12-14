# Observed split laws: ordinary objects and lax limits over every finite computad

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations.*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split of inner composite-crossing laws; admissibility of V + Split and of every subfamily (§10); its algebras (§9).*
- *[C] <https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md>: Researcher Response 1, Part A (the cylinder counterexample).*
- *[L] <https://github.com/AHartNtkn/CaTTExp/blob/2dfa3f8c1432638bb3ee339880956a8b1f454a2a/notes/conjectures/answered/split-objects-lax-limits-2026-12-14.md>: Researcher Response 1, §3–7 (lax arrow object countermodel, graph classification, higher generators) and §9 (the observation reading ObsSplit).*

## 1. Setting

**Composition.** Reflexive globular sets with partial compositions ∗ₖ of n-cells along k-cells (k < n), in diagrammatic order, strictly associative and unital, with whiskering by lower cells strictly functorial (ω-sesquicategories). For (l+1)-cells F : f ⇒ f′ and G : g ⇒ g′ in interchange position along a k-cell (k < l), the elementary interchanger of the T₁₂ signature [r5] is the (l+2)-cell
```
ι(F, G) : (f ◁ G) ∗ₗ (F ▷ g′)  ⇛  (F ▷ g) ∗ₗ (f′ ◁ G).
```
The signature also has one naturality cell per varying argument (Leibniz-signed), higher cells between routes, and the auxiliary operations of the completion (binary joins h(A, B), lifts W(A, B) of binary globe tensors, H_L, H_R, K, J, shifted joins).

**V** is the least admissible theory on this signature ([r8] Response 1): the forced base (the presentation of [P] §1–2, face and unit declarations, the outer unary subdivisions at cut 0) plus the guarded round-5 equations. For every finite globular pasting diagram Γ, F_V(Γ) is the free V-algebra on Γ, and π₁ : F_V(Γ) → 𝔉(Γ) is the quotient that makes every interchanger along a k-cell with k ≥ 1 an identity (𝔉(Γ) is the free Gray-enriched category on Γ). A **V-algebra** 𝒦 is a model of V: an ω-sesquicategory with the operations of the signature satisfying the equations of V. An algebra map φ : F_V(Γ) → 𝒦 is determined by the images of the generators of Γ.

**Objects of a pasting diagram.** Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ has objects a₀, …, aₙ and homs Γ(aᵢ₋₁, aᵢ) = Θᵢ. An interchanger ι(F, G) along a k-cell with k ≥ 1 is an **inner** crossing; its operands are cells of one hom (aᵢ, aⱼ), and aⱼ is its **landing object**. A *contextual* cell is a cell of F_V(Γ) whiskered by cells of every lower rank, including exterior whiskerings by cells of other homs.

**Split** ([S] §1). For k ≥ 1 and cells in interchange position along a k-cell, the left split Lₖ(F₁, F₂; G) says that ι_k(F₁ ∗ F₂, G) equals the paste of ι_k(F₁, G) and ι_k(F₂, G) with their whiskerings. The right split Rₖ is the mirror law for a composite right input. Split is the set of all of them, in every degree, for every substitution instance (composites of loops included). Both sides of every instance are built from inner crossings, identities, composition and whiskering, so π₁ identifies them with identities.

**Two readings of "Split holds at an object C of a V-algebra 𝒦".**
- **(I), instances.** For every Γ and every φ : F_V(Γ) → 𝒦 with φ(aₙ) = C, φ(u) = φ(v) for every contextual instance u = v of Split landing in aₙ.
- **(II), congruence.** For every Γ and every φ : F_V(Γ) → 𝒦 with φ(aₙ) = C, φ(c) = φ(c′) for every pair of parallel cells c, c′ of a hom (aᵢ, aₙ) of F_V(Γ) that are equal in F_{V+Split}(Γ), where Split is imposed at **every** object of Γ.

(II) implies (I).

**Ordinary objects.** C is *ord* if for every Γ and φ with φ(aₙ) = C, φ sends every contextual letter of a hom (aᵢ, aₙ) whose π₁-image is an identity to an identity, including letters applied to cells not in the image of F_V(Γ) (the saturated reading). An ord object satisfies (I), because both sides of an instance landing in aₙ go to identities.

**Lax limits.** Let D be a diagram in a V-algebra 𝒦 indexed by a finite computad J (generators of any dimension). A lax cone with apex L consists of legs q_v : L → D_v at the vertices and a cone cell λ_α at each generator α of positive dimension k, a (k+1)-cell with the boundary prescribed by the lax-transformation shape. For a cell c of 𝒦(X, L), its **component** at a vertex v is q_v ▷ c, and at a generator α of dimension k it is the cut-0 principal E(c, λ_α) of [P] §1 of bidegree (dim of c's hom degree, k), i.e. the outer cylinder of λ_α against c (for k = 1 the unary cylinder). The cone is **detecting** if parallel cells of every 𝒦(X, L) with equal components at every vertex and every generator are equal. In the evaluation models of [L] §3 and §6 the lax limits are detecting in this sense ([L] §7 shows the vertex and edge components alone do not suffice once J has a 2-generator).

**Observation families.** A *cut-0 observation* of a cell z (the *moving input*) is a cut-0 outer letter of V applied to z with every other operand a global cell of the ambient algebra: the principals E_{p,q}(z, λ) of [P] §1 for every bidegree, and the auxiliary cut-0 letters that occur in their faces (the routes W, f_x, H_L, c_x, b_x, K and the raising bridges of [P] §1–2). Every such letter has, by [P] §2, a declared Gray image that is multilinear in its inputs.
- **ObsSplit(C)** ([L] §9.1): every equation obtained from a contextual Split pair (u, v) by repeatedly applying to both sides a postwhiskering by a global 1-cell or the unary cylinder E_{p,1}(–, λ) against a global 2-cell λ, whose final 0-target is C, holds for every assignment of parameters.
- **ObsSplit⁺(C)**: the same, with every cut-0 observation allowed in place of the unary cylinders.

**What is proved.**
- [L] Q1: the instance reading (I) of Split is not closed under lax limits; the lax arrow object of an (I)-object can fail (I), also with invertible comparison; for finite directed graphs closure holds exactly for discrete graphs.
- [L] §9: ObsSplit ⇒ (I); saturated ord ⇒ ObsSplit (every observed side has identity Gray image; the boundaries agree by induction on the number of cylinders, since the faces of a unary cylinder contain only structural pastes of unary observations with fewer cylinders and terms on common faces); ObsSplit is closed under cones over finite graphs that detect through vertex and edge components.
- ObsSplit⁺ ⇒ (I), by the empty observation. Every observed side of ObsSplit⁺ has identity Gray image when the Split sides do, because each observation letter's Gray image is multilinear and a tensor with an identity is degenerate.
- Known difficulty: for q ≥ 2 the faces of E_{p,q}(z, λ) contain auxiliary letters with z as an operand, and (k−1)-cylinders on the same z, so neither the family of principals alone nor the number of cylinders gives a working induction for the boundary step.

## 2. Questions

**Q1 (main).** In every V-algebra, does saturated ord imply ObsSplit⁺? That is, if C is ord, do the two sides of every ObsSplit⁺ equation landing at C have the same boundary, so that ord sends both to the same identity? Give the induction (for example on the total degree of the fixed operands) with the face recursion of [P] for every observation letter, or a V-algebra with an ord object C and an ObsSplit⁺ equation at C that fails.

**Q2 (main).** Is ObsSplit⁺ closed under detecting lax cones (in the sense of §1) over every finite computad J and every marking of the cone cells as invertible? If the components at higher generators must be taken to be other letters than the cut-0 principals for genuine lax limits in V-algebras, say which, and answer for that choice.

**Q3 (main).** Is ObsSplit⁺ the least family of equations containing Split, closed under postwhiskering and cut-0 observations, and satisfying Q1 and Q2? Is there a weaker reading of "Split holds at C" that implies (I), is implied by ord, and is closed under detecting cones over every finite computad?

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1 and Q2 for indexing computads of dimension ≤ 2 (observations E_{p,1} and E_{p,2} with their faces).

## 3. What counts as a solution

Proofs at the level of [L] §9, with the face recursions of [P] cited case by case, or explicit countermodels with every equation of V checked.

## 4. Literature

Searched 2026-12-14 together with [L]'s round: no treatment of directed interchange with laws imposed at some objects was found beyond [S], [C], [L].
