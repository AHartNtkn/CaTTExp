# Ordinary and split objects under lax limits over every finite computad

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations.*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split of inner composite-crossing laws; admissibility of V + Split and of every subfamily (§10); its algebras (§9).*
- *[C] <https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md>: Researcher Response 1, Part A (the cylinder counterexample).*
- *[O] <https://github.com/AHartNtkn/CaTTExp/blob/e22fc096f836a293ffaaf49a9cae883c2c365479/notes/conjectures/answered/observed-split-limits-2026-12-14.md>: Researcher Response 1 (ord does not imply the family closed under all cut-0 observations; Part D, the class O_∞).*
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

**Two further properties of a cone.** A lax cone with apex L **reflects identities** if a cell of every 𝒦(X, L) is an identity whenever all its components (at every vertex and every generator) are identities, and **reflects invertibility** if a cell is invertible whenever all its components are. A genuine lax limit is one whose universal property is an isomorphism between 𝒦(X, L) and an ω-category of lax cones from X with Gray-shaped transfors, natural in X, under which the components above are the transfor entries.

**Observation readings.** ObsSplit(C) ([L] §9.1): every equation obtained from a contextual Split pair by repeatedly postwhiskering by a global 1-cell or taking the outer unary cylinder E_{p,1}(–, λ) against a global 2-cell, whose final 0-target is C, holds. ObsSplit⁺(C) ([O]): the same, closed also under every cut-0 principal E_{p,q} with global fixed operands and the auxiliary cut-0 letters in their faces.

**What is proved.**
- [L]: the instance reading (I) is not closed under lax limits, even the lax arrow object with invertible comparison; for finite directed graphs closure holds exactly for discrete graphs. ObsSplit ⇒ (I); saturated ord ⇒ ObsSplit; ObsSplit is closed under cones over finite graphs that detect through vertex and edge components.
- [L] §7: for an indexing computad with a 2-generator, vertex and edge components do not detect cells.
- [O]: saturated ord does not imply ObsSplit⁺ (countermodels in degrees 5 and 6, through the auxiliary letters J and K, whose Gray images [P] gives as π K(x, B)₄ = A¹ ⊗ B and π J(x, y)₄ = A¹ ⊗ B¹, built from a face of x). Any face-closed family is cone-closed. A reading P with ord ⇒ P ⇒ (I), closed under all detecting cones, exists iff the least cone-closed class O_∞ containing the ord objects lies in (I).
- A principal E_{p,q}(c, λ) is a tensor atom, so it has identity Gray image when c does. Hence if C_v is ord (iord) at every vertex, every generator component of a cell with identity Gray image is killed (inverted) at its vertex.

Note: if the ord objects are closed under detecting cones (for example under cones that reflect identities), then O_∞ is the class of ord objects, and P = ord satisfies the criterion of [O] trivially. The question below asks for a reading that also contains objects that are not ord.

## 2. Questions

**Q1 (main).** In V-algebras, do genuine lax limits over every finite computad (any marking) reflect identities and invertibility? If not, give the weakest natural hypothesis on a lax limit under which ord (respectively iord, the saturated reading with invertibility in place of identity) is closed under it, and a countermodel without it. In particular: are ord and iord closed under genuine lax limits over every finite computad?

**Q2 (main).** Is there a predicate P on objects of V-algebras with ord ⇒ P ⇒ (I), closed under genuine lax limits over every finite computad and every marking, such that P holds at objects that are not ord? The intended examples are the objects whose homs satisfy all of Split as a congruence and whose cut-0 observations of every Split pair are again equal, for instance every object of an algebra of V + Split ([S] §9: the V-algebras whose interchangers are functorial in each variable). Give the most general such P that can be described (for example, the largest one contained in a natural class), or prove that every such P is contained in ord in some V-algebra.

**Q3 (main).** Is the family of equations generated from Split by postwhiskerings and the cut-0 principals E_{p,q} alone (without the auxiliary letters) implied by saturated ord? It is not refuted by [O], whose countermodels use auxiliaries; the obstacle is that the faces of the higher principals contain auxiliaries.

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1 and Q2 for indexing computads of dimension 2.

## 3. What counts as a solution

Proofs at the level of [L] §9 and [O], with the face recursions of [P] cited case by case, or explicit countermodels with every equation of V checked.

## 4. Literature

Searched 2026-12-14 with the rounds [L] and [O]. Lax limits in strict ω-categories with the Gray tensor: Ara–Maltsiniotis, arXiv 1607.00668. Oriented ∞-categories: Gepner–Heine, arXiv 2510.10504. No treatment of directed interchange with laws imposed at some objects was found beyond [S], [C], [L], [O].
