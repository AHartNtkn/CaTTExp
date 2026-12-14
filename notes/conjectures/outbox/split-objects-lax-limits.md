# Are objects with split inner interchange closed under lax limits, in algebras of the least theory of directed interchange?

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations.*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split of inner composite-crossing laws; admissibility of V + Split and of every subfamily (§10); its algebras (§9).*
- *[C] <https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md>: Researcher Response 1, Part A (the cylinder counterexample) and Part B (transport closures).*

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

**Lax limits.** Let D be a diagram in 𝒦 indexed by a finite computad (vertices v, edges f : v → w, possibly with higher generators). A *lax cone* with apex L has legs q_v : L → D_v and, for each edge, a 2-cell λ_f : D_f q_v ⇒ q_w (and higher cells for higher generators). For a cell c of a hom 𝒦(X, L) its **components** are the vertex components q_v ▷ c and the edge components cyl(λ_f, c), the naturality (cylinder) cell of λ_f against c. Call the cone **detecting** if two parallel cells of 𝒦(X, L) are equal whenever all their components are equal, for every X. A lax limit, whose universal property is an isomorphism between 𝒦(X, L) and the ω-category of lax cones with Gray-shaped transfors, is detecting. A partially lax cone has some λ_f invertible.

**What is proved.**
- *(ord, iord closed under lax limits.)* With the saturated reading, if every D_v is ord then the apex of a detecting cone is ord. The vertex components of an identity-image letter are padded identity-image cells landing in D_v, and its edge components are cylinders of λ_f against identity-image cells, which are identity-image cells landing in D_w. The same argument works for "every such letter is invertible".
- *(II) is closed under detecting cones*, by the same component argument: equality in F_{V+Split} is a congruence, so q ▷ c = q ▷ c′ and cyl(λ, c) = cyl(λ, c′) hold in F_{V+Split} of the diagram extended by q or λ, and both land in an object satisfying (II).
- *(I) restricted to vertex components.* The vertex step of the same argument works under (I), because q ▷ u = q ▷ v is a contextual instance landing in D_v. So the apex of a detecting cone with no edges (a product) satisfies (I) whenever every D_v does.
- *(Cyl-Split) is false* ([C] Part A). Take Δ = Σ(Σ[2] ∨ Σ[1]) with objects 0, 1, extended by a 2-generator λ : g₀ ⇒ g₁ between two 1-generators 1 → 2. Let u = ι(F₁ ∗ F₂, G) and v = (the paste of ι(F₁, G) and ι(F₂, G)), the two sides of a left split at cut 1 landing at object 1. In F_{V+Split({2})} (Split imposed only on instances landing at 2), the cylinders cyl(λ, u) and cyl(λ, v) are parallel and have equal π₁-image, but an all-degree algebra in which every split at 2 holds separates them, by counting proper inner four-heads in the hom into 1 (1 against 2). The failure is in degree 5, the first possible degree. It persists with left laws only, right laws only, both, and after adding every exterior one-cell transport equation. Imposing Split also at object 1 would make the two cylinders equal by congruence.
- *Admissibility of the selected theories* ([S] §10; [C] Part B). For every set O of objects, V + Split(O) (Split imposed on instances landing in O, closed under the theory's contexts) is admissible in every degree, and so is its exterior transport closure, with decidable equality and reachability of free cells.

The counterexample of [C] is a V-algebra in which object 1 does not satisfy (I) and object 2 does. It is not known whether object 1 there, or some object in some other V-algebra, is the apex of a detecting cone over objects satisfying (I).

**Observation (a reduction).** Let T = F_{V+Split({2})}(Γ′) for the diagram Γ′ = Δ ∨ ΣD¹ of the (Cyl-Split) item, with objects 0, 1, 2. In T, object 2 satisfies (I): an algebra map φ : F_V(Γ) → T with φ(aₙ) = 2 sends a contextual Split instance landing in aₙ to a substitution instance of Split landing in 2, which holds in T. Object 1 does not satisfy (I), since u ≠ v in T ([C] Part A separates their cylinders in a quotient of T). The legs g₀, g₁ : 1 → 2 and λ : g₀ ⇒ g₁ form a lax cone with apex 1 over the identity arrow of 2. Its only nontrivial hom into 1 is T(0, 1), because the hom from 1 to 1 has only identity cells and there is no hom from 2 to 1. So the cone is detecting as soon as the following holds:

(Inj) for parallel cells c ≠ c′ of T(0, 1), at least one of g₀ ▷ c ≠ g₀ ▷ c′, g₁ ▷ c ≠ g₁ ▷ c′, cyl(λ, c) ≠ cyl(λ, c′) holds.

(Inj) would give a negative answer to Q1 for detecting cones over the walking arrow. The pair u, v is consistent with it: their whiskerings agree and their cylinders differ. A genuine lax limit would also need every lax cone to come from a cell, which T does not provide.

## 2. Questions

**Q1 (main).** Is the class of objects satisfying (I) closed under detecting lax cones, in every V-algebra, for every finite indexing computad and every partial marking of the cone cells as invertible? If not, give the exact dividing line: a condition on the indexing shape or the marking (for example, every λ_f invertible, or only discrete shapes) under which closure holds, with a counterexample for every shape outside it. A counterexample should be an explicit V-algebra with a genuine lax limit (an isomorphism 𝒦(X, L) ≅ lax cones), not only a detecting cone. The lax arrow object of an object satisfying (I) (the lax limit of an identity arrow, or of an arrow D_f : D_v → D_w between two such objects) is the first test case.

**Q2 (main).** Under reading (II), does ord imply Split-at-C? That is, if C is ord (saturated reading) in a V-algebra 𝒦, does every φ : F_V(Γ) → 𝒦 with φ(aₙ) = C identify every pair of parallel cells of a hom (aᵢ, aₙ) that are equal in F_{V+Split}(Γ)? Such pairs include cells in which a Split step in an earlier hom, landing at an object that is not C, is carried into the hom into C inside an operand of an outer letter, for example W(u, B) and W(v, B). Give a proof, or a V-algebra with an ord object C and such a pair that it separates.

**Q3 (main, if Q1 is negative).** Is there a reading of "Split holds at C", between (I) and (II), that is satisfied by every ord object, is closed under detecting lax cones, and still implies (I)? If so, give the smallest such reading. If not, give an obstruction.

**Q4 (fallback, only if Q1–Q3 are out of reach).** (Inj) of §1. Q1 for the lax arrow object alone. Q1 with every λ_f invertible. Q2 restricted to cells of degree ≤ 6.

## 3. What counts as a solution

A proof or a countermodel for each main question. Countermodels should be explicit V-algebras, with every equation of V checked. If the check is finite, give a script; if not, give an argument that covers all degrees.

## 4. Literature

Searched 2026-12-14 (ω-sesquicategories, Gray-enriched lax limits, lax arrow objects, interchange laws closed under limits). The Gray tensor and lax transformations of strict ω-categories: Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668. Lax limits in oriented ∞-categories: Gepner–Heine, *Oriented category theory*, arXiv 2510.10504; Campion, arXiv 2311.00205. We found no treatment of a theory in which interchange is directed inside homs and laws are imposed only at some objects.
