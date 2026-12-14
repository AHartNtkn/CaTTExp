# Invertibility and equality in localizations and quotients of the free higher categories with directed interchange on pasting diagrams

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations (Researcher Responses 1–34); the convention (K15) is stated in its §2 ("What is already known").*
- *[r6] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r6-2026-11-20.md>: §2, items (K47)–(K50) (requirements 1–5 for T₁₂, summarizing [r5]).*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[r9] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md>: Researcher Responses 2–5 (the laws visible on pasting diagrams).*
- *[r10] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md>: Researcher Responses 1–3 (letters, decidability).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (the constructors, the relation table and its guards).*
- *[T] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md>: Researcher Response, §2 "The equations through dimension 4" (the numbered equations (7)–(21) used in [P]).*

**What we are asking for.** Fix one of the four theories V + S below (S ⊆ {left split, R}). For a finite pasting diagram Γ, a set M of its generators, and two sets O_inv, O_triv of its objects, form the algebra F_S(Γ)[M⁻¹, O_inv]/O_triv: the free algebra on Γ with the generators of M made invertible, every inner letter landing in an object of O_inv made invertible, and every inner letter landing in an object of O_triv set equal to an identity. We ask whether **equality of cells** and **invertibility of cells** in this algebra are decidable, uniformly in (Γ, M, O_inv, O_triv) and the cells, in every dimension. A decision procedure with an explicit criterion, or an undecidable (or non-r.e.) instance on a pasting diagram, settles the question. It is known ((L) below) that invertibility is *not* determined letter by letter, so a criterion must read whole cells.

## 1. Setting

**Composition.** Reflexive globular sets with partial compositions ∗ₖ of n-cells along k-cells (k < n), written in diagrammatic order, strictly associative and unital, with whiskering by lower-dimensional cells strictly functorial (ω-sesquicategories). For n-cells in interchange position along k < l, `L = (a ∗ₗ b) ∗ₖ (c ∗ₗ d)` and `R = (a ∗ₖ c) ∗ₗ (b ∗ₖ d)`. A strict ω-category requires L = R.

**The signature.** The T₁₂ signature of [r5]: the sesquicategory operations; for every k < l an elementary interchanger, which for (l+1)-cells F : f ⇒ f′ and G : g ⇒ g′ in interchange position along a k-cell is the (l+2)-cell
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
- **V**, the least admissible theory on pasting diagrams: the forced base B (the structural theory, the support-free presentation of [P] Response 1 §1–2, the face and unit declarations, the outer unary subdivisions at cut 0) plus the guarded round-5 equations. For every admissible E and every Γ the identity on letters gives a generator-preserving map F_V(Γ) → F_E(Γ) sending cells to cells and equalities to equalities. ([r8] Response 1.)
- **V + S** for S ⊆ {left split, R}. The *left split* is the law that ι(F₁ ∗ F₂, G) is the paste of ι(F₁, G) and ι(F₂, G). *R* is the same law for a composite right input. Each is visible on pasting diagrams, the two are independent, and all four V + S are admissible and pairwise distinct. ([r8] Response 1; [r9] Responses 2–5.)
- **𝔉**, the Gray quotient: every interchanger along k ≥ 1 is an identity.

Each of the five is given by an explicit finite list of equation schemas, uniform in degree ([P] Response 1 §1–2). None of them contains laws with premises about inverses.

**Known results (all proved).**
- **(M5) Positivity.** Every non-identity cell of F_{V+S}(Γ) has positive conserved weight, so F_{V+S}(Γ) has no non-identity invertible cell. ([r6] (K50), proved in [r5].)
- **(M6) Decidability.** For every S, Γ and degree, the cells of F_{V+S}(Γ) of a given dimension with fixed lower faces and weight form a finite computable set, the generating letters between them are finite and listable, and equality of cells is decidable. ([r10] Response 3.)
- **(G1) Gray cells.** For cells x₁, …, xₙ in consecutive homs of hom-dimensions d₁, …, dₙ, the *Gray cell* G(x₁, …, xₙ) is the image under substitution of the top cell of F_{V+S}(ΣD^{d₁} ∨ … ∨ ΣD^{dₙ}) over the top atom of 𝔉, lifted along a planar binary bracketing tree of the factors. For a principal disk tree, G is invertible in every algebra of V + S whenever xᵢ is invertible **iff** no node on the path from leaf i to the root has two children of dimension ≥ 2. The answer is the same in all four settings, and the same when every inner letter is also invertible.
- **(G2) Other letters.** An outer cylinder (one positive factor against an edge) with invertible moving input is invertible. An inner interchanger with an invertible left (right) input is invertible exactly when the left split (R) holds. The join h(A, B) is invertible from A exactly when the inner interchanger ῑ₋ of the factorization r̄₁ = h(A, B) · ῑ₋ is, and never from B alone. The letters K and J do not propagate invertibility from any positive position; W on composite operands does not.
- **(P) The strict level.** In the free strict ω-category ν(λΓ) on a pasting diagram Γ of dimension n, the total cell becomes invertible after inverting M iff every n-dimensional generator is in M.
- **(D3) Dimension ≤ 3 (proved in house, on paper).** For each of the five theories, on every pasting diagram, a cell of dimension ≤ 3 becomes invertible iff its ℕ-valued weight is 0. The weight counts generators outside M in dimensions 1 and 2; in dimension 3 it is Σ over letters of [3-generator ∉ M] + n(F)·n(G) for each crossing ι(F, G), where n counts 2-generators outside M. Necessity: a weight algebra, a lax-Gray-enriched category with hom codiscrete above dimension 2 and the square of 1-cells n, m valued n·m. Sufficiency: (G1). The obstruction to extending this to all dimensions is the inner letters, which have weight 0 in every model that factors through 𝔉. A full answer needs separating models for them, or a proof that none exist.
- **(U) Off pasting diagrams.** For finite marked computads in general (not pasting diagrams), invertibility in the free Gray ω-category with M inverted is not recursively enumerable, already for one fixed computad with a varying input.
- **(U′) Over all admissible theories.** For every set P ⊆ {3, 4, …} there is an admissible theory E_P with V ⊆ E_P ⊆ 𝔉 and the same free algebras as V on pasting diagrams. On Γ = Σ[2] ∨ Σ[4] with one marked 2-generator there is a computable family of single degree-5 letters c_p such that c_p becomes invertible in F_{E_P}(Γ)[M⁻¹] iff p ∈ P. E_P adds conditional laws of the form "if a₁ has a two-sided inverse, then z is an identity" for z a temporal square of two degree-4 loops X, Y on consecutive blocks of the 2 × 4 grid. Taking P non-recursive makes invertibility undecidable for one fixed r.e. admissible theory. Also, for E = V + L(d) (one such law), the two-letter path d : YXXX → XYXX → XXXY becomes an identity while neither of its letters becomes invertible, and every path representing d uses those two letters. So **letterwise invertibility fails for some admissible theories**. The separating algebras label the long 5-cells by maps ℕ → ℕ, with T(n) = n + 1 and S(n) = max(n − 1, 0).

- **(G3) The Gray endpoint (proved).** In 𝔉(Γ)[M⁻¹, O] a global 1-cell is invertible iff every 1-generator in it is in M; a global (k+1)-cell c with k > 0 is invertible iff every basis tensor with nonzero coefficient in the top row of c (in the Steiner tableau of its interval hom ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ)) has a positive-dimensional factor that is the desuspension of a generator in M. Sufficiency: Ara–Lucas, arXiv 1909.13564, Prop. 6.4 (x ⊗ y is invertible if x or y is), and Steiner's atom generation. Necessity: the one-object Gray-enriched category with hom ν A, A the free graded associative algebra on the positive basis elements of the λΘ_h, whose positive cone allows any coefficient on words containing a marked letter and nonnegative coefficients otherwise. Composing with π₁ gives a necessary condition in every V + S.
- **(L) Letterwise fails in every V + S (proved).** Take four outer objects, short homs [1], [1] with arrows a, b, and third hom the suspension of [2] (globally 2-generators β₀, β₁, β₂ and 3-generators B₁ : β₀ ⇛ β₁, B₂ : β₁ ⇛ β₂). Put A = χ(a, b), B = B₁B₂, M = {B₂, β₂}. The cut-0 join equation h(A, B) · ῑ(B, A) = r̄(A, β₂) and the restricted split of ῑ(B, A) (its right input is a literal crossing) give ῑ(B, A) = e₁e₂ with e₁ = ι(B₁, A), e₂ = ι(B₂, A) placed. Then c = h(A, B)·e₁ becomes invertible (q(c) = q(r̄)q(e₂)⁻¹; r̄ by stationary-edge propagation, e₂ from the restricted split applied to B₂B₂⁻ and B₂⁻B₂). Every path representing c in F_{V+S}(Γ) contains h(A, B) (the only degree-4 relation with a proper h is the join equation, whose correcting suffix has conserved grading 2 while the available suffix has grading 1). An algebra of V + both splits with 4-endomorphisms labelled by maps ℕ → ℕ (ι ↦ D^{y(U)x(V)}, h ↦ T^{y(V)x(U)}, T(n) = n + 1, D(n) = max(n − 1, 0)) sends h(A, B) to T, which has no inverse. So no test on single letters, and no test reading only a letter's tag, operand positions, M, O and S, decides invertibility in V + S.
- **(SD) Semi-decidability (proved).** For each V + S, invertibility in F_T(Γ)[M⁻¹, O] is r.e. uniformly in (Γ, M, O, c): enumerate an inverse path u and finite derivations of c·u = 1 and u·c = 1 in the localized presentation.
- **(W) Related undecidability (proved, not on pasting diagrams).** For a single letter W(ewZ, B) on composite operands in a fixed finite matching context with group relators, propagation of invertibility from the right operand is equivalent to the word problem of a finitely presented group, hence undecidable. The context is not a pasting diagram.

## 2. Definitions

Fix S, Γ, M, O_inv, O_triv as above.

- **The algebra.** F_S(Γ)[M⁻¹, O_inv]/O_triv is presented by F_{V+S}(Γ) together with: for each m ∈ M, a new cell m⁻ with reversed boundary and m ∗ m⁻ = 1, m⁻ ∗ m = 1; the same for every contextual inner letter whose hom lands in an object of O_inv; and the equation ℓ = 1 for every contextual inner letter ℓ whose hom lands in an object of O_triv. Write q for the map from F_{V+S}(Γ). Equivalently, two cells have equal images iff they have equal images under every map of V + S-algebras out of F_{V+S}(Γ) that inverts M and the O_inv-letters and kills the O_triv-letters.
- **Invertible.** q(c) has a two-sided inverse.
- **Equal.** q(c) = q(c′) for parallel cells c, c′ of F_{V+S}(Γ). (Without M and O_inv this is decided by (M6). With O_triv = all objects and M = O_inv = ∅ the algebra is 𝔉(Γ).)

## 3. Questions

**Q1 (main).** For each S, is the set of tuples (Γ, M, O_inv, O_triv, c, c′) with q(c) = q(c′) decidable, and is the set of (Γ, M, O_inv, O_triv, c) with q(c) invertible decidable, in every dimension? We want either a decision procedure with an explicit criterion for both, valid for all four S in every dimension, or, for some S, a pasting diagram Γ (with M, O_inv, O_triv) on which one of the two problems is undecidable. Best of all is a single argument covering every admissible theory given by a finite list of unconditional equation schemas, or a description of the dividing line between decidable and undecidable such theories.

**Q2 (main, if Q1 is positive).** Give the criterion for invertibility as a finite test on a cell (for example, on a normal form or on a finite family of separating algebras, extending (G3), (D3) and the weight algebras), and say how it depends on S.

**Q3 (main, the target-only quotient).** Let Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ with outer objects a₀, …, aₙ, and take O_triv = {aₙ}, M = O_inv = ∅. For each S, is the comparison map F_S(Γ)/{aₙ} → 𝔉(Γ) bijective on the hom (a₀, aₙ), for every Γ and in every dimension? If not, describe its kernel exactly: which pairs of cells of the hom (a₀, aₙ) have the same Gray image but stay distinct after the inner letters landing in aₙ are set to identities. A natural candidate for a separation is a binary outer letter, such as the lift W(A₁ ∗ ℓ, B) of a binary globe tensor, whose operand carries an inner letter ℓ of an earlier hom (aᵢ, aⱼ), j < n. In V the binary subdivisions that would split such an operand exist only in guarded form. A countermodel, or a proof that every such letter reduces to an operand-pure outer letter modulo inner letters of the hom (a₀, aₙ), answers the question.

**Q4 (main, exterior transport across every head).** In every V + S-algebra, for every contextual inner letter ℓ(A₁, …, A_r) in a hom 𝒦(X, C) and every 1-cell p : X′ → X, is p ▷ ℓ(A₁, …, A_r) = ℓ(p ▷ A₁, …, p ▷ A_r)? Equivalently, does this equation hold in F_S of the pasting diagram [p] ∨ (arity of ℓ)? The base B contains it for the elementary interchanger ι ("1-whiskering preserves ι", and (9) with exterior 1-whiskering) and for the outer unaries (the three transports (8)). We ask for every inner letter of every degree: the naturality cells N_L, N_R, the temporal exchange δ, the route cells, the binary subdivisions (K15), the auxiliary lifts and the shifted joins. Please give a proof for all heads in every degree, or a head and an algebra where it fails. The same question for outer letters is of interest, but secondary.

**Q5 (fallback, only if Q1–Q4 are out of reach).** Q1 restricted to O_triv = ∅, or to M = ∅, or to Γ of dimension at most 4; Q3 and Q4 through degree 5.

## 4. What counts as a solution

A complete answer to any of Q1–Q4 (positive or negative) for the four theories in every dimension; otherwise an answer to Q5.

## 5. Literature (searched 2026-11-25, 2026-11-29 and 2026-12-14)

- Ara–Maltsiniotis, arXiv 1607.00668 (lax Gray tensor); Steiner, *Omega-categories and chain complexes*, HHA 2004; Ara–Lucas, arXiv 1909.13564 (Prop. 6.4); Campion, arXiv 2311.00205.
- Benjamin–Markakis, *Invertible cells in ω-categories*, arXiv 2406.12127; Benjamin–Champin–Markakis (inverses in CaTT).
- Fujii–Hoshino–Maehara, *Weakly invertible cells in a weak ω-category*, arXiv 2303.14907.
- Forest–Mimram, arXiv 2109.05369 and 2310.03503 (Gray categories as 3-sesquicategories with invertible interchangers).

None treats localizations or quotients of free algebras with directed interchange at inner cuts.
