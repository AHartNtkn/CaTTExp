# Which conditions on objects survive genuine lax limits? Entry-stability, cotensor hulls, and the Split case

*A self-contained problem. §1 fixes notation, and §2 lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, at the permanent links below (each file is a problem statement followed by researcher responses). They are cited in brackets:*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards, base equations (7)–(18)).*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split; admissibility of V + Split (§10); its algebras (§9).*
- *[T3] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md>: Q4 and C.1 (failure of exterior transport for N_L in degree 5 and for the outer join h in degree 4).*
- *[T4] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/free-model-invertibility-r4-2026-12-14.md>: Q3 (V^tr, V with exterior transport on both sides for every head, is admissible).*
- *[L] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/split-objects-lax-limits-2026-12-14.md>: §3–7 (the lax arrow object countermodel; graph classification) and §9 (ObsSplit).*
- *[O] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/observed-split-limits-2026-12-14.md>: Researcher Response 1.*
- *[A] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/split-ord-lax-limits-all-shapes-2026-12-14.md>: Researcher Response 1, Parts A–C (transfor entry lemma; the reading ord ∨ H; principal-only observations).*

## 1. Setting

**V-algebras.** As in [A] §1: ω-sesquicategories with the operations of the T₁₂ signature (elementary interchangers ι, naturality cells, route cells, the auxiliary operations h, W, H_L, H_R, K, J and shifted joins) satisfying the equations of V, the least admissible theory ([r8]). F_V(Γ) is the free V-algebra on a finite globular pasting diagram Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with objects a₀, …, aₙ. π : F_V(Γ) → 𝔉(Γ) is the quotient to the free strict Gray-enriched category. Hom degree: a cell of a hom 𝒦(X, Y) of dimension n has hom degree n (global dimension n + 1).

**Genuine lax limits.** As in [A] §1. For a diagram D in 𝒦 indexed by a finite computad J, with any marking (a set of generators whose cone cells are required invertible), a genuine lax limit L has an isomorphism 𝒦(X, L) ≅ Cone_J(X, D), natural in X, onto the ω-category of lax cones with Gray-shaped transfors, under which the entries of a cell c are its postwhiskerings q_v ▷ c by the legs and its cut-0 principals E(c, λ_α) against the cone cells. A genuine lax cotensor C^W is the genuine lax limit of the constant diagram at C indexed by W.

**Contextual conditions.** A *kill (invert) condition* is a family Z = (Z_Γ), Z_Γ a set of cells of positive hom degree of F_V(Γ) lying in homs (aᵢ, aₙ) into the last object. Its mark holds at an object C of 𝒦 if every algebra map φ : F_V(Γ) → 𝒦 with φ(aₙ) = C sends Z_Γ to identities (strictly invertible cells); operands are saturated as in [A] §1. An *equation condition* is a family 𝒮 = (𝒮_Γ) of parallel pairs with the same landing convention; its mark holds at C if φ equates every pair. A condition is **entry-stable** if it is closed under (i) postwhiskering by a new final 1-generator, Γ ↦ Γ ∨ [1], and (ii) the cut-0 principal E(–, λ) against a new generator λ of any dimension whose target is a new last object.

**Readings of Split** ([A] §1). (I)(C): every contextual Split instance landing in C holds under every φ with φ(aₙ) = C. ord(C): the kill mark of Z^ord, the contextual cells with identity π-image. H(C): every object B with a 1-cell B → C satisfies (I).

**Locality of a predicate.** Call a predicate R on objects *local* if R(C) depends only on the cells with final 0-target C, with all operations of 𝒦 whose output is such a cell (including precomposition by arbitrary cells). More precisely, R is invariant under any bijection between the cells into C in 𝒦 and the cells into C′ in 𝒦′ that commutes with these operations. ord and (I) are local; H is not.

**Cotensor hull.** For a predicate S on objects, S♯(C) holds if S holds at C^W for every finite computad W with any marking, whenever C^W exists.

## 2. What is known

1. **Transfor entry lemma** ([A] Part A). In a genuine lax limit, a cell of positive hom degree whose generating entries are identities (strictly invertible) is an identity (strictly invertible). Genuine limits detect: parallel cells with equal entries are equal.
2. **Entry-stable conditions are limit-closed.** For every entry-stable kill or invert condition, the mark is closed under genuine lax limits over every finite computad with any marking. The same holds for every entry-stable equation condition. (Proof: the entries of φ(c) are images of entry operations applied to c, so they lie in the condition at a vertex; then apply 1.) Instances: cells of hom degree ≥ n + 1 (kill), cells of hom degree ≥ k (invert), Z^ord (kill and invert; [A] A.5).
3. **No entry-stable Split reading below ord** ([A] Part C). There is a saturated ord object C and a contextual Split pair u, v with E₃,₄(u, Z) ▷ p ≠ E₃,₄(v, Z) ▷ p. Hence every entry-stable equation condition containing the Split instances fails at some ord object.
4. (I) is not closed under genuine lax limits, not even the lax arrow object with invertible comparison ([L] §3–7). ObsSplit (postwhiskering and unary cylinders) is implied by ord and closed under graph-indexed limits ([L] §9). ObsSplit⁺ (all cut-0 observations) is not implied by ord ([O]).
5. P = ord ∨ H satisfies ord ⇒ P ⇒ (I), is closed under every genuine lax limit, and holds at non-ord objects (every object of every V + Split algebra). It is the largest reading of the form ord ∪ H′ with H′ ⊆ (I) closed under domains of incoming 1-cells ([A] Part B). It is not local.
6. Exterior transport (p ▷ ℓ(A, …) = ℓ(p ▷ A, …)) fails in V for N_L in degree 5 and for h in degree 4 ([T3]). Above degree 4 the only top-word equations of V are the subdivisions and transports (left, middle, right) of the unary cut-0 heads ([P] §§2, 4); higher principals E_{p,q}, q ≥ 2, have no middle transport. V^tr is admissible ([T4]).
7. Elementary consequences. S♯ ⇒ S (W a point). ord♯ = ord (by 2). (I)♯ is local, ord ⇒ (I)♯ (by 2 and ord ⇒ (I)), and (I)♯ holds at every object of every V + Split algebra with genuine lax limits.
8. Partial argument for (I)♯ under graph-indexed limits. Let L be a genuine lax limit over a finite graph with every vertex in (I)♯, and u, v a Split pair landing in L. The vertex entries are equal by (I) at the vertices. An edge cone cell λ factors as λ̂ ▷ κ through the universal 2-cell κ of D_w^{[1]}. Middle transport of the unary cylinder gives cyl(λ, u) = cyl(κ, λ̂ ▷ u), and λ̂ ▷ u = λ̂ ▷ v by (I) at D_w^{[1]}. So (I) holds at L. What is not shown is (I) at L^W, which (I)♯(L) requires.

## 3. Questions

**Q1 (main: which conditions survive).** Characterize the predicates on objects of V-algebras that are closed under genuine lax limits over every finite computad and every marking, among those defined by a contextual condition (kill, invert or equation). In particular: is a contextual mark closed under all genuine lax limits **if and only if** it equals the mark of an entry-stable condition? If not, describe the additional limit-closed marks, or give one that is not of this form.

**Q2 (main: the cotensor hull).** For every local predicate S on objects of V-algebras, is S♯ closed under genuine lax limits over every finite computad and every marking? If so, is S♯ the largest local predicate contained in S that is closed under genuine lax limits? If not, give the weakest natural hypothesis on S or on 𝒦 under which it holds (for example, middle transport of every cut-0 principal against the universal cones, exterior transport as in V^tr, or commutation of lax cotensors with lax limits, (lim_J D)^W ≅ lim_{J ⊗ W} or lim_{W ⊗ J}), with a countermodel without it.

**Q3 (main: Split).** Is there a local predicate R with ord ⇒ R ⇒ (I), closed under genuine lax limits over every finite computad and every marking, that holds at some non-ord object of some V-algebra with genuine finite lax limits? (I)♯ is the natural candidate (§2.7). Either prove that it qualifies, give another R, or prove that every such R is contained in ord in some V-algebra (which would show that a non-local reading such as P is forced).

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q2 and Q3 for indexing computads of dimension ≤ 2, and the commutation question in Q2 for W the walking arrow.

## 4. What counts as a solution

Proofs at the level of [A] Parts A–B and [L] §9, citing the face recursions and base equations of [P] case by case, or explicit countermodels with every equation of V checked. For Q3, a non-ord example needs an actual V-algebra with the required genuine lax limits, or a proof that one exists.

## 5. Literature

Searched 2026-12-14. Orthogonality and enriched reflective subcategories: Kelly, *Basic Concepts of Enriched Category Theory*, §§3.8, 6.2; Adámek–Rosický, *Locally Presentable and Accessible Categories*, §1.C and Theorem 2.48. Lax limits and the Gray tensor of strict ω-categories: Ara–Maltsiniotis, arXiv 1607.00668 (Appendices A–B). Oriented ∞-categories and lax (co)limits: Gepner–Heine, arXiv 2510.10504; Loubaton, *Categorical theory of (∞, ω)-categories*, arXiv 2406.05425 (Gray tensor, lax (co)limits and their weighted forms). None of these treats directed interchange with laws imposed at some objects, or local predicates that are not orthogonality classes, beyond [S], [L], [O], [A].
