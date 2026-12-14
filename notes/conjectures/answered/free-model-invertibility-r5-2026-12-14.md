# Equality and invertibility in localizations and quotients of free higher categories with directed interchange, with the inner split laws imposed at chosen objects

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations (Researcher Responses 1–34); the convention (K15) is stated in its §2 ("What is already known").*
- *[r6] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r6-2026-11-20.md>: §2, items (K47)–(K50) (requirements 1–5 for T₁₂, summarizing [r5]).*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[r9] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md>: Researcher Responses 2–5 (the laws visible on pasting diagrams).*
- *[r10] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md>: Researcher Responses 1–3 (letters, decidability).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (the constructors, the relation table and its guards).*
- *[T] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md>: Researcher Response, §2 "The equations through dimension 4" (the numbered equations (7)–(21) used in [P]).*

- *[Q] <https://github.com/AHartNtkn/CaTTExp/blob/2416fe8c9d4b2a2aae72481cecad11a8b18e9bdc/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md>: an earlier round of this problem (four theories V + S) and Researcher Response 1 (revision 5), whose results are summarized in §1 as (Q3), (Q4), (G3-sharp), (E).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the full family Split of inner composite-crossing laws, Researcher Response 1 (admissibility of V + Split, the charge invariant, the decision procedure §7–8, the cubical description §9, scope §10).*

**What we are asking for.** Take the least admissible theory **V**. For a finite pasting diagram Γ, a set M of its generators, and three pairwise disjoint sets O_split, O_inv, O_triv of its objects, form the algebra F_{V+Split(O_split)}(Γ)[M⁻¹, O_inv]/O_triv: the free algebra on Γ of V together with the inner split laws whose crossing lands in an object of O_split, with the generators of M made invertible, every inner letter landing in an object of O_inv made invertible, and every inner letter landing in an object of O_triv set equal to an identity. (Imposing the split laws also at objects of O_triv would change nothing, since both sides of such a law are inner letters landing there.) We ask whether **equality of cells** and **invertibility of cells** in this algebra are decidable, uniformly in (Γ, M, O_split, O_inv, O_triv) and the cells, in every dimension, and for an explicit criterion. A decision procedure with an explicit criterion, or an undecidable (or non-r.e.) instance on a pasting diagram, settles the question. It is known ((L) below) that invertibility is not determined letter by letter, and ((G3-sharp) below) that the Gray top-tensor test is exact only through degree 4, so a criterion must read whole cells and must see inner structure.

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

**The theories.**
- **V**, the least admissible theory on pasting diagrams: the forced base B (the structural theory, the support-free presentation of [P] Response 1 §1–2, the face and unit declarations, the outer unary subdivisions at cut 0) plus the guarded round-5 equations. For every admissible E and every Γ the identity on letters gives a generator-preserving map F_V(Γ) → F_E(Γ) sending cells to cells and equalities to equalities. ([r8] Response 1.)
- **V + S** for S ⊆ {left split, R}. The *left split* is the law that ι(F₁ ∗ F₂, G) is the paste of ι(F₁, G) and ι(F₂, G). *R* is the same law for a composite right input. Each is visible on pasting diagrams, the two are independent, and all four V + S are admissible and pairwise distinct. ([r8] Response 1; [r9] Responses 2–5.)
- **𝔉**, the Gray quotient: every interchanger along k ≥ 1 is an identity.
- **Split** ([S] §1). For k ≥ 1 and cells in interchange position along a k-cell, the left split Lₖ(F₁, F₂; G) says ι_k(F₁ ∗ F₂, G) equals the paste of ι_k(F₁, G) and ι_k(F₂, G) with their whiskerings, and the right split Rₖ is the mirror for a composite right input, in every degree and for every substitution instance (composites of loops included). Split is the set of all of them. For a set O of objects of Γ, **V + Split(O)** is V plus the instances of Split whose crossing lands in an object of O (the landing object is the 0-target of the operands), closed under the contexts of the theory.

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

- **(Q3) Target-only quotient (proved, [Q]).** For Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, O_triv = {aₙ}, M = O_inv = ∅, the comparison F_V(Γ)/{aₙ} → 𝔉(Γ) is bijective on the hom (a₀, aₙ) in global degree ≤ 4 and not injective in degree 5: on (ΣD³ ∨ ΣD²) ∨ [1] with p the last arrow, c = (H_L e¹) ▷ p and d = ((h⁰E); D) ▷ p are parallel with equal Gray tableaux and stay distinct (an algebra counting proper earlier H_L heads after the final action gives 1 and 0). The mechanism: an identity guard of an earlier operation is evaluated in its earlier hom, and acting on a guarded equation keeps that premise.
- **(Q4) Exterior transport fails (proved, [Q]).** p ▷ N_L(X, G) ≠ N_L(p ▷ X, p ▷ G) on [1] ∨ Σ(D³ ∨ D²) in degree 5 (parallel, distinct normal words, no degree-5 head-transport equation); for the outer join, p ▷ h(A, B) ≠ h(p ▷ A, B) on [1] ∨ ΣD² ∨ ΣD² in degree 4.
- **(G3-sharp) The Gray test after killing all original inner letters (proved, [Q]).** With O_triv = all objects and M arbitrary, (G3)'s test is exact for invertibility of cells of degree ≤ 4 and fails in degree 5 (W(A, B) with A invertible stays non-invertible, by a signed-strip cost model). With both split laws added it is exact through degree 5 and fails in degree 6 (E₃₂(x, B) on ΣD³ ∨ ΣD², x marked). Equality of original cells after killing all original inner letters is equality of Gray tableaux, in every degree.
- **(S) The split family (proved, [S]).** V + Split is admissible in every dimension, with decidable equality and reachability, by a simultaneous charge grading: an inner square I_d(U, V) has charge μ_{d−1}(U)·μ_{d−1}(V), additive in each argument, so both split laws preserve charge, and auxiliary heads get explicit charges. The charge invariant and the procedure work for every subfamily of Split, in particular for V + Split(O) for every O (keep a split instance iff its crossing lands in O; the procedure's contexts supply the rest). V + Split-algebras are exactly the V-algebras whose interchangers are functorial in each variable at every cut. A proper letter has positive charge, so the charge does **not** survive setting inner letters equal to identities, and decidability of the quotients asked about below is not inherited from (S).
- **(E) Conventions that matter ([Q]).** An inner letter is an original contextual letter whose Gray image is an identity (a semantic selection). The quotient kills or inverts only letters of the original free algebra; it does not impose inner-identity equations on operations applied to adjoined inverse cells. Guarded equations need actual parallelism of their higher faces, not only a low-dimensional identity test.

## 2. Definitions

Fix Γ, M, O_split, O_inv, O_triv as above, and write T = V + Split(O_split).

- **The algebra.** A = F_T(Γ)[M⁻¹, O_inv]/O_triv is presented by F_T(Γ) together with: for each m ∈ M, a new cell m⁻ with reversed boundary and m ∗ m⁻ = 1, m⁻ ∗ m = 1; the same for every original contextual inner letter whose hom lands in an object of O_inv; and the equation ℓ = 1 for every original contextual inner letter ℓ whose hom lands in an object of O_triv. Write q for the map from F_T(Γ).
- **The saturated algebra.** A^sat is the initial T-algebra under F_T(Γ) in which the cells of M are invertible and, in every hom landing in an object of O_inv (respectively O_triv), every contextual letter whose Gray image is an identity is invertible (respectively an identity), including letters applied to cells that are not in the image of F_V(Γ). Write q^sat.
- **Transport closure.** T^tr is T plus, for every operation ℓ of the signature and every 1-cell p, the exterior transport equation p ▷ ℓ(A₁, …, A_r) = ℓ(p ▷ A₁, …, p ▷ A_r) (and its mirror for post-whiskering on the other side).
- **Cylinder transport of a split.** (Cyl-Split) is the statement: for every instance u = v of Split and every 2-cell λ composable after u, v at cut 0 (so the outer cylinder cyl(λ, –) of λ against a moving cell applies), cyl(λ, u) = cyl(λ, v) in F_{V+Split(O)}(Γ′), where Γ′ is the pasting diagram extended by λ and O is the set of objects at which the instances of Split land in λ's target hom. In V the outer cylinder satisfies the unary subdivision laws in its moving argument, but nothing relates its value on the single letter ι(F₁ ∗ F₂, G) to its value on the paste.
- **Invertible / equal.** q(c) has a two-sided inverse; q(c) = q(c′) for parallel cells c, c′ of F_T(Γ). Likewise for q^sat and for T^tr.

## 3. Questions

**Q1 (main).** Are equality and invertibility in F_{V+Split(O_split)}(Γ)[M⁻¹, O_inv]/O_triv decidable, uniformly in (Γ, M, O_split, O_inv, O_triv) and the cells, in every dimension? Give a decision procedure with an explicit criterion for both (for example, a normal form, or a finite family of separating algebras extending (G3), (D3), the weight algebras and the cost models of (G3-sharp)), or a pasting diagram with M, O_inv, O_triv on which one of the problems is undecidable. Best of all is one argument for every admissible theory given by a finite list of unconditional equation schemas, or a description of the dividing line between decidable and undecidable such theories.

**Q2 (main, the saturated quotient).** The same questions for A^sat. Does saturation make the Gray test (G3) exact in every degree (that is, is q^sat(c) invertible iff π₁(c) passes (G3), and q^sat(c) = q^sat(c′) iff the images in the corresponding quotient of 𝔉(Γ) agree, when O_triv is every object)? If not, give the first failure and the criterion.

**Q3 (main, transport closure).** For every O_split, is T^tr admissible (requirements 1–5; in particular, is requirement 3 kept: no reverse interchanger becomes derivable, and is F_{T^tr}(Γ) → 𝔉(Γ) still the quotient of requirement 4)? Does (Cyl-Split) hold in V + Split(O), or in its transport closure, in every degree? If so, answer Q1 and Q2 for T^tr, and say whether the target-only comparison of (Q3) becomes bijective in every degree for T^tr.

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1 with O_split = ∅ or O_split = every object not in O_triv, or with O_triv = ∅, or with M = ∅; (Cyl-Split) for the left laws alone; Q2 through degree 6.

## 4. What counts as a solution

A complete answer to any of Q1–Q3 (positive or negative) in every dimension; otherwise an answer to Q4.

## 5. Literature (searched 2026-11-25, 2026-11-29 and 2026-12-14)

- Ara–Maltsiniotis, arXiv 1607.00668 (lax Gray tensor); Steiner, *Omega-categories and chain complexes*, HHA 2004; Ara–Lucas, arXiv 1909.13564 (Prop. 6.4); Campion, arXiv 2311.00205.
- Benjamin–Markakis, *Invertible cells in ω-categories*, arXiv 2406.12127; Benjamin–Champin–Markakis (inverses in CaTT).
- Fujii–Hoshino–Maehara, *Weakly invertible cells in a weak ω-category*, arXiv 2303.14907.
- Forest–Mimram, arXiv 2109.05369 and 2310.03503 (Gray categories as 3-sesquicategories with invertible interchangers).

None treats localizations or quotients of free algebras with directed interchange at inner cuts.

# Researcher Response 1

## Object-local inner splits: cylinder counterexamples and transport closure

**Response to `free-model-invertibility-r5.md` — 14 December 2026.**

## Results and remaining scope

The new cylinder question has a negative answer. It fails in **global
degree five**, already on a diagram of dimension three, with no marked
generators and no selected inversions or identities. The same example
works with only left split laws, with both split laws, and after adjoining
every exterior one-cell transport equation. A reflected example treats
right split laws alone. This resolves the explicit cylinder alternative
in Q4. The general equality and invertibility decision questions in Q1
and the arbitrary-selector part of Q2 are **not resolved** here.

| Question or assertion | Result established in this response | Proof |
|---|---|---|
| Q3: admissibility of `V+Split(O_split)+Tr` | Yes, for every object selector, in every degree; free equality and directed reachability are also decidable. | Part B, Theorem 1 |
| Q3 and Q4: cylinder transport of Split | False for left-only, right-only, and full Split; first possible failure degree five; still false with `Tr`. | Part A |
| Q2: identity saturation at every object | Exactly the marked Gray localization, in every degree. Original equality is complete-tableau equality, and strict invertibility is exactly (G3). | Part B, Theorem 2; Appendix G |
| Q3: target-only comparison after `Tr` | Not injective in degree six, for every allowed earlier split selector, including all objects outside the final identity-selected object; also false after saturation. | Part B, Theorem 3; Appendix I |
| Claim that adding Split at `O_triv` changes nothing | False for the original-only quotient. An explicit degree-five `W` changes from noninvertible to invertible. It is true for saturated identity selection. | Part C, Section 1 |
| Full Split plus killing all original inner letters, as a comparison theory | The Gray invertibility test first fails in degree six. This auxiliary comparison allows selector overlap, unlike the main input convention. | Part C, Section 2; Appendices K--L |
| Exact equality and strict invertibility for either presentation | Uniformly recursively enumerable, including the saturated presentation. A non-r.e. strict-inverse instance is impossible in this effective setting. | Part D |
| General localization decision questions | No complete algorithm or native fixed-theory undecidability reduction established. | Part F |

The counterexample to a proposed Gray criterion is not presented as an
undecidability proof. The degree-six target comparison concerns all cells
in the quotient hom; its witnesses become parallel after quotienting.
The degree-five cylinder witnesses, in contrast, are already parallel in
the specified selected-split free algebra.

## The new explicit counterexample

Take

\[
\Delta=\Sigma(\Sigma[2]\vee\Sigma[1]),\qquad
\Gamma'=\Delta\vee\Sigma D^1,
\qquad O_{\rm split}=\{2\},
\]

where the global vertices are `0,1,2`. The old hom `0 -> 1` has
three-generators `F_1,F_2` in sequence in its left slot and `G` in its
right slot. The final summand is a two-generator
`lambda:g_0 => g_1` from `1` to `2`.

Let

\[
u=I(F_1F_2,G)
\]

be the direct inner four-square, and let `v` be the placed two-square
paste through these chronological histories:

| Stage | Three-history | Four-step |
|---|---|---|
| Initial | `G F_1 F_2` | — |
| Middle | `F_1 G F_2` | `I(F_1,G)` with its fixed suffix |
| Final | `F_1 F_2 G` | `I(F_2,G)` with its fixed prefix |

Define the five-cells

\[
c=E_{3,1}(u,\lambda),\qquad
d=E_{3,1}(v,\lambda).
\]

The existing exterior transport for the four-square, followed by the
selected left split at vertex `2`, gives

\[
u\triangleright g_j=v\triangleright g_j,\qquad j=0,1.
\]

These are the differing pure insertions in the two cylinder boundaries,
so `c` and `d` are actually parallel. Their complete Gray tableaux agree.

To separate them, count the proper inner-four heads in the old hom:
`w(u)=1`, `w(v)=2`. The full receiving algebra constructed in Part A
assigns

\[
E_{3,1}(z,\lambda)=w(z)
\]

in an additive natural-number monoid of five-endomorphisms. Its new
target homs are strict, so every selected inner split holds in every
degree. The proof checks all output-five equations, including the
nonzero unit specialization of `H_L`, and defines the higher operations
by unique fillers on their actual parallel boundaries. It also satisfies
every exterior head transport. Thus `c` has value `1` and `d` value `2`
in a model of the strongest listed theory.

This separates the two notions used in the question: functoriality of
the elementary inner crossings at a target does not impose the same
equations on a cylinder whose moving argument is an earlier inner
crossing.

## Verification and source conventions

The evidence archive supplies complete proof notes, the input document,
pinned source URLs and hashes, and a standard-library Python verifier.
The verifier reconstructs the minimal example on the long two-dimensional
interval, enumerates its three-histories and every proper contextual
four-square, and checks the exact direct and split paths and their
different costs. It also checks the right-only reflected example and the
finite additive calculations recorded in its certificate. The proof of
the full omega-dimensional receiving algebra is a paper proof against
the stated constructor and guard tables, not a proof-assistant
formalization.

Run after extracting the archive:

```sh
python3 proofs-r7/verify_cylinder_split.py
python3 verify_package.py
```

The second command verifies the artifact digests and reruns the finite
certificate. The source files from the external repository are not copied
into the archive; their permanent URLs, repository blob hashes, and byte
digests are recorded in `source-manifest.json`.

All composition is diagrammatic, all inverses are strict, and every
guard uses actual parallelism in addition to its identity test. Local
selectors apply to the global zero-target of a bare equation instance
before arbitrary contexts are adjoined. Original-only letter selection
and saturated selection remain distinct throughout.

## Pinned primary sources

- **[P]** [All-degree constructor and relation presentation](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Response 1, Sections 1--4.
- **[T]** [Low-dimensional equation table](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md), equations (7)--(21).
- **[r5]** [Guarded completion and directedness](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md), Responses 8--12 and 24--33.
- **[S]** [The complete inner split family](https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md), Response 1, Sections 1--10.
- **[Q]** [Earlier invertibility results and signed-strip constructions](https://github.com/AHartNtkn/CaTTExp/blob/2416fe8c9d4b2a2aae72481cecad11a8b18e9bdc/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md), Response 1.

The proofs of the new deductions follow. Retained proofs that are needed
for the reflection and the countermodels are reproduced in the
appendices, so the complete deliverable does not depend on access to an
earlier chat response.


---

## A. Cylinder transport fails in the first possible degree

### 1. Exact result

Write \(\mathrm{Split}_L(O)\) for the left inner split laws in all
degrees whose global zero-target belongs to \(O\). Let
\(\mathrm{Split}(O)\) include both left and right laws. There is a
three-dimensional finite globular pasting diagram \(\Gamma'\), with three
global objects \(0,1,2\), and an original left split pair
\(u,v\) of global degree four ending at object \(1\), such that

\[
\operatorname{cyl}(\lambda,u)\ne
\operatorname{cyl}(\lambda,v)
\tag{1.1}
\]

in each of the following free algebras:

\[
\begin{array}{c}
F_{V+\mathrm{Split}_L(\{2\})}(\Gamma'),\quad
F_{V+\mathrm{Split}(\{2\})}(\Gamma'),\\[2mm]
F_{(V+\mathrm{Split}_L(\{2\}))^{tr}}(\Gamma'),\quad
F_{(V+\mathrm{Split}(\{2\}))^{tr}}(\Gamma').
\end{array}
\tag{1.2}
\]

The two cells in (1.1) are parallel in each algebra in (1.2), have global
degree five, and have equal complete Gray tableaux. The stationary
argument \(\lambda\) is the last generating global two-cell. No
generator is marked, and no inner letter is inverted or killed.

Thus **(Cyl-Split) is false, including the left-only version explicitly
asked for in Q4**. Exterior transport by global one-cells does not
repair it. Degree five is the first possible output degree for this
question: the first inner split has output degree four, and its
cylinder against a global two-cell raises the degree by one.

The proof uses the exact constructor and guard tables of
[P, Response 1, §§1–2][P], including the global-degree-four exterior
transport in equation (9) of [T, §2][T]. It does not assume any
unproved general decidability result for a localization or quotient.

### 2. The finite diagram and the left split pair

Use

\[
\Delta=\Sigma\bigl(\Sigma[2]\vee\Sigma[1]\bigr),
\qquad
\Gamma'=\Delta\vee\Sigma D^1.
\tag{2.1}
\]

The outer objects of \(\Delta\) are \(0,1\). Its global one-cells
are three parallel generators \(f_0,f_1,f_2:0\to1\). Its displayed
two- and three-generators are

\[
\begin{aligned}
&\alpha_0,\alpha_1,\alpha_2:f_0\Rightarrow f_1,
&&F_1:\alpha_0\Rrightarrow\alpha_1,
&&F_2:\alpha_1\Rrightarrow\alpha_2,\\
&\beta_0,\beta_1:f_1\Rightarrow f_2,
&&G:\beta_0\Rrightarrow\beta_1.
\end{aligned}
\tag{2.2}
\]

The extra summand has global one-generators \(g_0,g_1:1\to2\)
and a global two-generator

\[
                         \lambda:g_0\Rightarrow g_1.
\tag{2.3}
\]

Let \(I(F,G)\) denote the adjacent inner square at cut one, of
global output degree four. Its three-dimensional faces are

\[
(\alpha\triangleleft G)(F\triangleright\beta')
\quad\text{and}\quad
(F\triangleright\beta)(\alpha'\triangleleft G)
\tag{2.4}
\]

when \(F:\alpha\Rightarrow\alpha'\) and
\(G:\beta\Rightarrow\beta'\). Here the juxtaposition in (2.4)
is chronological composition of global three-cells; each displayed
action has cut one.

Set

\[
                           u=I(F_1F_2,G).
\tag{2.5}
\]

For complete placements, define the three histories

\[
\begin{aligned}
H_0={}&(\alpha_0\triangleleft G)
       (F_1\triangleright\beta_1)
       (F_2\triangleright\beta_1),\\
H_1={}&(F_1\triangleright\beta_0)
       (\alpha_1\triangleleft G)
       (F_2\triangleright\beta_1),\\
H_2={}&(F_1\triangleright\beta_0)
       (F_2\triangleright\beta_0)
       (\alpha_2\triangleleft G).
\end{aligned}
\tag{2.6}
\]

The first step \(v_1:H_0\to H_1\) is \(I(F_1,G)\) with
the fixed chronological suffix \(F_2\triangleright\beta_1\).
The second step \(v_2:H_1\to H_2\) is \(I(F_2,G)\) with
the fixed chronological prefix \(F_1\triangleright\beta_0\).
Put

\[
                             v=v_1v_2.
\tag{2.7}
\]

Both \(u\) and \(v\) have four-boundary \(H_0\to H_2\).
They are exactly the two sides of the left split from [S, §1][S].
That split lands at object \(1\), so it is not one of the laws
selected by \(O=\{2\}\).

Use the principal outer unary

\[
              U=E_{3,1},\qquad
              c=U(u,\lambda),\quad d=U(v,\lambda).
\tag{2.8}
\]

The notation \(\operatorname{cyl}(\lambda,z)\) in the question is
\(U(z,\lambda)\) here: the moving input has global degree four,
and the stationary input has global degree two. Since the hom degrees
are \(3,1\) at cut zero, the output has global degree five.

### 3. A count on the earlier hom

Let

\[
                              C=F_V(\Delta).
\tag{3.1}
\]

There is a function \(w:C_4\to\mathbb N\) with

\[
\begin{aligned}
w(1)&=0,\\
w(z*_kz')&=w(z)+w(z') &&\text{for every defined four-composition},\\
w(a\,z\,b)&=w(z) &&\text{for fixed lower actions},\\
w(u)&=1,\qquad w(v)=2.
\end{aligned}
\tag{3.2}
\]

It is simply the number of proper \(I_4\) heads in a collected
four-word. This count is being used only on the particular diagram
\(\Delta\), not on an arbitrary diagram. The following checks are
why it is well defined here.

1. There is only one nontrivial global outer interval, \(0\to1\).
   Thus there is no proper cut-zero operation in \(C\). In particular,
   no proper global three-cell is a literal cut-zero crossing \(\chi\),
   and there are no proper global four-heads \(r,t,h\).
2. There are no four-dimensional input globes. The complete constructor
   list of [P, §1][P] therefore makes every proper four-head an adjacent
   inner square at cut one. Nonadjacent placements are the prescribed
   fixed actions of these squares.
3. The low structural and transport equations preserve the number of
   those heads. A declared unit square disappears on both sides of
   each normalized unit instance. Properness of the three-operands is
   preserved by lower equality, since the three-cells are directed
   paths of the given three-generators.
4. The only low split equations of \(V\) are the restricted equations
   (20),(21), whose opposite argument must be a literal global
   three-crossing \(\chi(a,b)\). No such proper argument exists in
   \(C\). Their remaining unit instances preserve the count.
5. All guarded equations of global degree four have the same unit
   specializations as in the free presentation [P, §2][P]. On this
   diagram there is no proper outer join to which the nontrivial join
   equation could apply. No higher equation identifies four-cells:
   higher equations are equations between actually parallel cells.

These statements exhaust the degree-four presentation and prove (3.2).
An arbitrary fixed lower action does not create a new operation head,
and same-dimensional lower composition is defined by the corresponding
two fixed actions followed by chronological composition. This proves
the two structural identities in (3.2), not merely top additivity.

Every exterior global one-action on a proper head of \(C\) is an
identity action, because \(\Delta\) has just the outer interval
\(0\to1\) and no nonidentity diagonal homs. Hence all exterior
head transports are already true in \(C\), and

\[
                         C=F_{V^{tr}}(\Delta).
\tag{3.3}
\]

### 4. The all-dimensional separating algebra

Construct a three-object algebra \(D\). Keep \(C\) on objects
\(0,1\). Add object \(2\), no backward homs, and a terminal
diagonal hom at \(2\). For each \(i=0,1\), prescribe the hom
\(D(i,2)\) as follows, using global degrees:

- two one-cells \(g_{0,i},g_{1,i}\);
- one proper two-cell
  \(\lambda_i:g_{0,i}\Rightarrow g_{1,i}\);
- only iterated identities in degrees three and four;
- at the four-identity on \(\lambda_i\), five-endomorphisms
  labelled by \(n\in\mathbb N\), with the identity labelled zero;
- only the identity five-cell at iterated identities on
  \(1_{g_{0,i}},1_{g_{1,i}}\);
- a unique six-cell \([n,m]:n\Rightarrow m\) for every parallel
  pair of five-cells;
- the unique cell with each prescribed parallel boundary in every
  higher degree.

Every defined five-composition adds labels. A fixed five-action adds its
label to both endpoints of a six-cell. At the top cut,
\([n,m][m,r]=[n,r]\); at lower cuts add the two pairs of endpoints.
The higher operations are fixed by uniqueness. These formulas make
each new hom a strict omega-category: the nontrivial internal
interchange equations reduce to commutativity and associativity of
addition in \(\mathbb N\).

Every old one-cell \(f:i\to j\) acts on the left by

\[
f\triangleleft g_{a,j}=g_{a,i},\qquad
f\triangleleft\lambda_j=\lambda_i,
\qquad f\triangleleft n=n,
\tag{4.1}
\]

and by the induced maps in higher degrees. Right action by either
\(g_{a,1}\) sends each old cell of global degree at least two to
the corresponding iterated identity. In particular, an old five-cell
has label zero after that action. Composition with old one-cells is
given by (4.1). These are strict fixed actions; same-dimensional outer
products are their prescribed Godement composites.

Retain every operation of \(C\). Give all positive-cut comparison
families in a new hom their strict identity values. For cut-zero heads
whose result ends at object \(2\), use the following complete rules.

1. Evaluate the declared unit branches of [P, §1][P] first.
2. In global degrees at most four, use the unique cell with the
   prescribed faces.
3. For the proper output-five unary on an old four-cell \(z\), set
   \[
   U(z,\lambda_1)=w(z),\qquad
   U(z,1_{g_{a,1}})=0.
   \tag{4.2}
   \]
4. Every other proper output-five head has label zero.
5. In every degree at least six, use the unique cell with the prescribed
   parallel boundary.

Rule 1 is essential. For example, with a unit right three-input
\(1_{\lambda_1}\), the seed declaration is

\[
                  H_L(z,1_{\lambda_1})=U(z,\lambda_1),
\tag{4.3}
\]

so this unit branch has label \(w(z)\), not zero. The declarations for
\(K,H_R,J\) reduce to zero in the same situation. These rules specify
every operation on every assignment to \(D\), rather than just the
values on the displayed generators.

### 5. Verification of every equation

#### 5.1 Structural equations and equations through degree four

Old instances hold in \(C\). The new structural instances hold by the
explicit additive operations and fixed actions. Every new equation of
degree at most four has identical values by uniqueness at its parallel
boundary.

The lower faces required by these declarations exist. For example,
both two-faces of an outer crossing on an old two-cell and
\(\lambda\) equal \(\lambda_0\), since the old two-cell becomes
an identity after either final one-action. Inductively, the new outer
unaries through output degree four have the prescribed identity faces.
An output-five unary in (4.2) is an endomorphism of the four-identity
on \(\lambda_0\), exactly where the labels \(\mathbb N\) were
adjoined.

#### 5.2 The complete output-five check

An actual proper cut-zero operation with output in \(D(0,2)\) can
only use the split \(0\to1\to2\). Its right input belongs to
\(D(1,2)\). That input has no proper three- or four-cell. Consequently
the proper output-five principal with two positive input degrees at
least two, namely \(E_{22}\), reduces to its identity unit branch;
the right unary \(E_{1,3}\) also reduces to an identity. The only
remaining nonzero possibility is (4.2), together with the retained
unit branch (4.3).

The following table checks the complete equation list of [P, §2][P]
at output degree five.

| Equation family | Evaluation in \(D\) |
|---|---|
| Outer-unary moving subdivision | The costs are \(w(z_1z_2)\) and \(w(z_1)+w(z_2)\), equal by (3.2). |
| Outer-unary stationary subdivision | A composable two-path in \(D(1,2)\) traverses \(\lambda_1\) at most once. Its indicator is additive, so both sides have the same multiple of \(w(z)\). |
| The three unary one-transports | Exterior actions preserve the label. Any nonidentity middle one-action between a proper old moving input and \(\lambda_1\) is impossible in this three-object diagram. Unit middle actions give the same term. |
| Shifted join equation | Its arguments lie in a strict new hom; the positive-cut operation and its correction have identity values. |
| Left \(H_L\) factorization | The correcting four-square and its inner five-variation have identity values. The left side is the retained \(H_L\) branch (4.3), of cost \(w(z)\); the right side's placed outer variation \(\mathsf D\) is the same unary \(U(z,\lambda_1)\), also of cost \(w(z)\). |
| The \(K\) factorization | The principal \(W\), the positional five-exchange, and \(K\) all have zero values after the right three-input is specialized to a unit. Fixed four-actions do not change these values. |
| The \(H_R\) identity law | Both values are the declared identity. |
| Mixed-principal pastes | Every proper candidate is \(E_{22}\) on an identity right three-input, so its unit branch is the identity. The specified lift uses the same zero principal values. |
| Auxiliary atom lifts | At this degree only the seed \(J\) needs a separate auxiliary check. Its right variation is a unit, so \(J=K\); the right three-input is also a unit, so both \(K\) and its lifted \(W\) value are zero. Interior raising auxiliaries begin in output degree six. |
| Basic-whiskering law for an outer unary | The generic top moving four-variable is retained once on each side. Its fixed lower actions preserve \(w\) by (3.2). The strict atomic paste therefore has the same unary cost. Any additional top mixed principal has right input of global degree at least three, hence the identity value. |
| Triple-principal associativity | There are only two nontrivial consecutive outer intervals. No assignment with three proper positive inputs exists. The declared unit instances reduce to lower seeds, identities, or the unary transports already checked. |
| Mixed vertex cases | A two-positive-input instance has an identity right input of degree at least three and reduces to the same identity principal. Unary vertex cases are the three unguarded unary transports. |

For the basic-whiskering row, the moving input is a generic four-cell in
the schema. Substituting \(z\) into it retains \(z\) as that argument
of the corresponding unary. The law decomposes its **structural fixed
actions** and their prescribed atomic paste. It does not replace an
operation applied earlier in \(C\) by its Gray image. Thus (3.2) is
exactly the needed identity; no false assertion that \(w\) respects
arbitrary Gray equality has been used.

This also describes all seed unit values: \(W\) is an identity;
\(H_L\) retains (4.2); \(K,H_R,J\) are identities. Any simultaneous
unit specialization gives these same values, since \(w(1)=0\).

#### 5.3 Higher equations

Every new parallel equation of output degree at least six holds because
there is exactly one cell on that boundary. The constructors are typed
by the signed boundary recursion of [P, §1][P], using the lower
equations just checked. Induction therefore defines their values in
every degree. This argument uses actual parallelism: a guarded
equation whose proposed sides are not parallel is not an equation that
the model must satisfy.

No equation with output in the old hom can use a new argument: there is
no backward hom from object \(2\). Every such equation remains an
equation of \(C\).

#### 5.4 All selected split laws

Each hom ending at object \(2\) is strict as an omega-category. Its
elementary inner interchangers have their strict identity values, in
every degree and on arbitrary arguments. The two sides of either
inner split are therefore the same identity, with the same prescribed
fixed actions.

Hence \(D\) satisfies **all** of \(\mathrm{Split}(\{2\})\), and
in particular \(\mathrm{Split}_L(\{2\})\). This includes splits
on the five-labels and on the six-cells, and splits with repeated or
composite operands. It is not limited to instances from the original
free diagram.

This statement concerns the elementary positive-cut operation families.
It does not assert that every contextual letter with zero Gray image is
an identity in \(D\). In particular, (4.2) can be positive when its
old moving input is an inner square. No identity or invertibility
selection is imposed in this example.

#### 5.5 Exterior transport

The model also satisfies every exterior head transport.

- An old proper head has target \(1\); transporting it through
  \(g_a\) gives an identity by the specified right action. On the
  transported-arguments side, all its old positive-degree operands
  have identity images in the strict new hom, giving the same value.
- Exterior actions on positive-cut operations in the new homs preserve
  their strict identity values. They preserve five-labels and both
  endpoints of higher cells.
- A proper new cut-zero head spans \(0\to2\). No nonidentity
  exterior action extends that interval. All its remaining transport
  instances are unit cases already verified above.
- A new head on \(1\to2\) transported by an old one-cell has its
  value preserved by (4.1). Such an action neither changes a
  five-label nor changes which new two-cell is used.

Therefore \(D\) is an algebra of
\((V+\mathrm{Split}(\{2\}))^{tr}\), as well as of each weaker
theory in (1.2).

### 6. Parallelism and separation in the requested free algebras

Send the first summand of \(\Gamma'\) into \(C\) by its
generators and send \(\lambda\) to \(\lambda_1\). The universal
map from any of the free algebras in (1.2) to \(D\) sends

\[
                         c\longmapsto 1,
\qquad                    d\longmapsto 2
\tag{6.1}
\]

by (3.2) and (4.2). Thus the two five-cells are unequal in all four
theories.

For parallelism, the already-present exterior one-transport of the
global four-square, [T, equation (9)][T], gives

\[
u\triangleright g_a
= I(F_1F_2\triangleright g_a,G\triangleright g_a),
\tag{6.2}
\]

with the typed simultaneous actions on the operands and all of their
fixed slot faces. At target \(2\), the selected left split turns
the right side into the transported two-step paste. Fixed-action
functoriality consequently gives

\[
                      u\triangleright g_a
                       =v\triangleright g_a,
\qquad a=0,1.
\tag{6.3}
\]

Equation (6.3) uses only the left split at the final object and an
exterior four-square transport that is already in \(V\). It does
not require the additional all-head \(Tr\) laws.

The two unary five-boundaries are obtained by the recurrence in
[P, §1][P] from:

1. the common three-source and three-target \(H_0,H_2\) of \(u,v\);
2. the same preceding unary four-cells on those layers; and
3. the pure insertions of \(u\) or \(v\) at \(g_0,g_1\).

The first two data agree by construction, and the third pair agrees
by (6.3). Hence \(c,d\) have equal four-sources and equal
four-targets in each free algebra in (1.2). They are actually parallel
there, not merely parallel in the separating model.

Finally \(u\) and \(v\) both have the identity Gray image on their
common lower image. Applying the same unary construction to them and
\(\lambda\) gives equal complete Gray tableaux. This equality is
compatible with their different costs in (6.1), because the model is
only required to impose the selected split laws.

### 7. Right-only laws and executable finite checks

The same obstruction holds for the right-only split family. Replace the
earlier diagram by

\[
                 \Delta_R=\Sigma(\Sigma[1]\vee\Sigma[2]).
\tag{7.1}
\]

There is one left three-generator \(F\), and two consecutive right
three-generators \(G_1,G_2\). Use the direct square
\(I(F,G_1G_2)\) and its two-step right split with histories

\[
                  G_1G_2F\longrightarrow G_1FG_2
                         \longrightarrow FG_1G_2.
\tag{7.2}
\]

Every history in (7.2) retains the same fixed slot actions as (2.6).
The count on \(F_V(\Delta_R)\) again assigns one to the direct
square and two to its split paste: there is no proper cut-zero head,
and hence no proper literal \(\chi\) that could activate a
restricted low split. Append the same final two-globe and use the
identical cone. The target right split and the existing four-square
exterior transport make the two cylinders parallel; their costs are
one and two. All equation checks are unchanged, since the *outer*
cylinder still has the old four-cell as its left moving input and
\(\lambda\) as its right stationary input.

The complete standard-library program `verify_cylinder_split.py`
enumerates the finite earlier layer on the long two-slot interval
\(f_0\Rightarrow f_2\). On that interval of \(\Delta\) it finds 22
global-three histories and five contextual four-squares. The shorter
intervals have additional three-cells, but no proper four-squares;
every proper four-square is among the five enumerated ones. Between
\(H_0\) and \(H_2\) there are exactly two four-paths: the direct
one-square path and the two-square split path. The program checks the
current prefix and suffix at each atomic split, the exact boundaries,
the costs one and two, and the mirrored right-only example. It also
checks addition, unary subdivision, six-cell endpoint composition, and
the retained \(H_L\) unit branch on 512 small integer assignments.

Run it with

```bash
python3 verify_cylinder_split.py --output cylinder-split-certificate.json
```

These are finite checks of the witness and arithmetic. The
all-dimensional model, exhaustive guard table, and implication to the
free algebras are the mathematical proof in §§3–6; the program is not
a kernel formalization of those statements.

### 8. Scope

The example disproves cylinder transport for the full split family and
for either one-sided subfamily, with and without exterior one-transport.
It therefore completely resolves the cylinder subquestion and the
left-only cylinder alternative in Q4 negatively.

If the split law were also imposed at its original target \(1\),
then \(u=v\) there and ordinary congruence would immediately give
\(U(u,\lambda)=U(v,\lambda)\). That is a different selection of
objects from the one in (Cyl-Split). The counterexample addresses
precisely transport from a law selected only at the later target.

This result does not decide the general localization equality or
invertibility problems Q1 and Q2. It also does not say that the final
hom is semantically inner-trivial: its unary cylinders in (6.1)
are explicit semantic-inner letters of positive cost.

[P]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md
[T]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md
[S]: https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md


---

## B. All local transport closures and the target comparison

This note concerns the split selector in the new follow-up
“free-model-invertibility-r5.md.” All inverses are strict inverses.
The proofs use the presentation [P], the simultaneous grading in [S],
and the previous transport and saturation proofs identified below.

The results are:

1. \(T_O^{\rm tr}=V+\operatorname{Split}(O)+\operatorname{Tr}\) is admissible
   in every degree, for every object selector \(O\). Unmarked free equality
   and directed reachability are decidable.
2. All-object identity saturation gives exactly the marked Gray
   localization for both \(T_O\) and \(T_O^{\rm tr}\).
3. The earlier target-only degree-six obstruction survives every split
   selector disjoint from the final target, including the maximal selector.

These statements do not give a decision procedure for arbitrary marked
localizations or arbitrary selected saturated quotients.

### 1. Exact meaning of the object-local theory

Fix the vertices of the diagram as zero-dimensional sorts of the
presentation. Select a bare split instance exactly when its zero-target
belongs to \(O\), then close those instances under every typed context.
An equation selected at an earlier target can therefore be acted on by a
later one-cell, whether or not that later target belongs to \(O\).

Substitution replaces positive-dimensional variables while respecting
their zero-sorts. If the zero-sorts themselves vary between two
presentations, require that the object map send selected vertices to
selected vertices. Without this condition an object-local split axiom
would not be substitution-closed even before transport was added.

Use typed exterior transport: a global one-cell acts on every operand of
a positive-cut head. At a cut-zero binary head, a prefix acts on the first
outer operand and a suffix acts on the last outer operand. A separate
middle-balancing law is not included merely by writing \(\operatorname{Tr}\).

### 2. Admissibility of every transport closure

**Theorem 1.** For every \(O\), \(T_O^{\rm tr}\) satisfies the five
admissibility requirements in every degree. Equality and directed
reachability in its unmarked free algebra on a finite pasting diagram
are uniformly decidable.

The additional point beyond the previous \(V^{\rm tr}\) theorem is to
use the simultaneous charges of [S], rather than the older constant
charges on high elementary squares.

#### 2.1 Charge invariance and the guards

Use \(\mu_d\) from [S, §§2–4]. Its low charges through degree four are the
charges of [P]. Above degree four, the complete proper-head table is:

| Proper head | Charge |
|---|---:|
| Inner adjacent square \(I_d(A,B)\) | \(\mu_{d-1}(A)\mu_{d-1}(B)\) |
| Shifted join \(h\) | \(1+\pi_d(b)\) |
| \(K\) | \(\pi_d(f_x)\) |
| \(H_R\) | \(1+\pi_d(c_y)\) |
| \(J\) | \(1+\pi_d(c_y)+\pi_d(s)+\pi_d(f_x)\) |
| Double-variation auxiliary \(H\) | \(1+\pi_d(\Xi)\) |
| Cut-zero unary on \(z,b_0\) | \(\mu_{d-1}(z)|b_0|\) |
| Cut-zero \(H_L(x,B)\), of output degree five | \(\mu_4(x)|s_2B|\) |
| Every other proper head | \(1\) |

Here \(\pi_d(e)\) is the product of the lower charges of the two
operands of the indicated square, at the exact seed placement in [S].
Unit branches are evaluated first. A degenerate call receives the
actual sum on its surviving word, not the polynomial for a proper call
with some numerical factors replaced by zero.

Every entry is invariant under exterior global-one-cell transport.
Induct on the output degree. Lower invariance preserves each factor in
every \(\pi_d\), the moving charge of a unary, and the moving charge of
\(H_L\). A fixed global one-cell changes no positive edge length. The
constant entries are unchanged. In degree four the new \(h\) transport
retains its active histories, atomic counts, slot moment, stationary
two-face length, and Gray cochain correction, exactly as in the previous
transport proof. The other degree-four transports were already present.

Transport commutes with the declared unit recursion. The transported
unit branch is the same branch on transported lower arguments.
Induction therefore proves charge invariance on every normalized
transport instance, including degenerate calls.

A transport equation is parallel. At its output degree, its immediate
faces are the transported boundary formulas of the head. Lower-degree
transport identifies corresponding terms of those formulas. This
induction includes every step of the signed bridge recurrence. It does
not infer a lower equality from an ill-typed top equation.

Construct provisional free terms with structural laws, unguarded laws,
unit branches, selected splits, and transports. The seed and bridge
conservation calculations of [S] apply to these terms: they use lower
conservation and fixed-action invariance, and transport preserves both.
The split calculations are still
\[
(a_1+a_2)b=a_1b+a_2b,\qquad
a(b_1+b_2)=ab_1+ab_2.
\tag{1}
\]
Thus every proper normalized letter has positive charge, every equation
preserves charge, and every higher head has equal charges on its two
immediate faces. Fixed exterior one-actions reflect properness.

A proper guarded test from [P] has positive charge and cannot be an
identity. When its test is an identity, the unit-specialization argument
of [S, §5] applies. Its conclusions reduce to the prescribed same
identity, earlier seed, or unary word; the newly available transports
also identify the two placements of an exterior one-action. Hence the
provisional free terms already satisfy the guarded equations.
Actual parallelism remains a separate premise.

#### 2.2 Finite layers and the decision procedures

The argument bound of [S, §7.1] uses positivity, conservation on
immediate faces, fixed-action invariance, and the pure insertions in
the boundary declarations. The preceding proof supplies each
hypothesis. The finite record enumeration of [S, §7.2] is unchanged.

Normalize lower fields, evaluate unit branches, and collect top
chronological words. Distinct normalized faces or charges imply
inequality. For common faces and charge, form the finite list of typed
words at the argument bound. Make the finite undirected graph of all
permitted equation replacements under fixed actions and chronological
prefixes and suffixes. Add the exterior-transport pairs to the old list
of base equations and selected splits.

For a split, test the target of its bare instance before adjoining
its context, as required in §1. For a transport, its lower fields lie
in the same finite lists; the one-paths of a finite pasting diagram
are finite. Every added relation is therefore effectively listable.

Graph connectivity is exactly equality. Every graph edge is a valid
relation. Conversely, collect all terms in an arbitrary equality
derivation. Their charge and faces remain fixed. The bound includes
every lower argument and every intermediate word. Lower replacements
have already been normalized, and every top replacement is an
enumerated edge. This proves completeness and termination.
The least word in a fixed order gives a normal form.

Apply the position-indexed expanded-basis construction of [S, §7.4]
to that normal form. Directed reachability uses [S, §8]'s finite
graph of lower values and next-degree letters; it does not require a
bound on an arbitrary witness's top charge. Substitution is evaluation
followed by normalization. These establish requirements 1, 2, and 5.

#### 2.3 No reverse elementary interchanger

For output degree at least six, use the window proof of [S, §6]
directly on the new free terms. A head's interval is determined by its
immediate prefix charge and its active-source charge. Transport
preserves the interval, its proper status, and its chronological
position. It therefore preserves separation at each temporal cut
and the entire early/late color sequence.

A left split replaces
\[
[0,a_1+a_2+b]
\]
by
\[
[0,a_1+b],\qquad[a_1,a_1+a_2+b].
\tag{2}
\]
When all operands are proper, the two child intervals overlap in
positive length \(b\). If both are separated by a temporal cut, they
have the same color, and their union puts the parent on the same
side. The right split is identical with the other unsplit operand's
positive charge. Unit pieces reduce to the old word. These statements
hold in both directions and in every chronological and fixed context.

All other forward heads satisfy the seed and bridge positive-overlap
coverage checks from [S]. Consequently the early-before-late
predicate of a proper adjacent rectangle's target is preserved by
every forward step and every equality replacement; it is absent at
the rectangle's source. No reverse exists. This proof applies to
newly typed higher arguments, without assuming old representatives.

Through output degree four, the only new proper top transport is
transport of \(h\). It changes no degree-three match. The degree-four
splits already hold in the established primary table \(T_{12}\), so
the old degree-four directedness theorem applies.

For output degree five, first consider that completed degree-four
split table with transport. The earlier transport proof checks that
an \(h\) transport preserves all event names, their order, the active
spatial window, the fixed degree-three prefixes and suffixes, and
retained-strand Gray chains used in [r5, Responses 24–33]. Thus its
separation predicates and scores descend through the new
degree-four identifications. Every degree-four value has an old
representative, since no degree-three matching changed; each
five-head has corresponding old lower representatives. A newly
composable five-path preserves the same scores across all its
intermediate identifications, and cannot reverse the rectangle.

The additional degree-five split laws identify already parallel
five-cells. They change no degree-four match and add no five-head or
five-composition. Higher split equations also change no such match.
Positive \(\mu_4\) ensures proper active inputs remain proper under
comparison with the full split table. The same nonexistence argument
therefore applies to every selected subfamily. Requirement 3 holds
in the elementary-interchanger convention of the presentation.

#### 2.4 Gray and strict quotients

Let \(I\) denote the universal internal-identity theory on every typed
assignment. A Gray-enriched algebra satisfies every split: its
internal interchangers are identities. It also satisfies every
exterior transport: composition with a hom-degree-zero cell is a
strict functor. This includes principal, auxiliary, and bridge
interpretations. Therefore, as fixed-object presented theories,
\[
(V+\operatorname{Split}(O)+\operatorname{Tr})+I=V+I.
\tag{3}
\]
The same reasoning after imposing the outer identities gives the
unchanged strict quotient. This establishes requirement 4 and
completes Theorem 1.

### 3. All-object identity saturation is exactly Gray localization

**Theorem 2.** For \(T_O\) and \(T_O^{\rm tr}\), any finite diagram
\(\Gamma\), and any marking \(M\), all-object identity saturation gives
\[
A^{\rm sat}\cong
G_M:=\mathfrak F(\Gamma)[M^{-1}]_{\rm Gray}.
\tag{4}
\]

In the question's disjoint-selector convention, all-object
\(O_{\rm triv}\) forces the other selectors to be empty. The theorem
also holds if this disjointness restriction is relaxed.

The required arbitrary-algebra assertion is proved in the earlier
saturation note: universally internal-trivial \(V\)-algebras are
exactly Gray-enriched algebras. That proof first derives strict homs,
then constructs Gray tensor composition from generic globes, top
composites, and basic whiskerings. Lower-degree identities supply
actual parallelism before a guarded equation is applied. Substitution
then permits arbitrary algebra elements, including inverse-generated
ones. It does not assume that a free quotient statement alone
determines all models. Equation (3) shows that the same assertion
holds for either present theory.

Let \(R\) be this reflection. Start with
\(A_0=F_T(\Gamma)[M^{-1}]\), so \(R(A_0)=G_M\). At the next stage,
invert or kill the selected contextual letters whose canonical
image in \(G_M\) is an identity. Every Gray target of \(A_j\) already
sends those letters to identities. Restriction therefore induces a
natural bijection on maps to every Gray target and
\(R(A_{j+1})=G_M\).

Take the filtered colimit of the natural-number stages. A contextual
letter, its arguments, and its finite typing proof occur at some
finite stage, so every saturation instruction is eventually imposed.
The reflection preserves the colimit and remains \(G_M\).
Naturality of the reflection unit proves initiality among intrinsically
saturated receiving algebras; strict inverse images are unique.
This supplies the noncircular meaning of the semantic selection.

If every object is identity-saturated, every internal-family value is
an identity. The saturated algebra is already Gray-enriched, so its
reflection unit is an isomorphism, proving (4).

For original parallel cells, equality is equality of their complete
original Gray tableaux, by the previously proved faithfulness of
original Gray cells under marked Gray localization. Strict
invertibility is exactly (G3), including its separate global-one-cell
clause. In particular there is no failure in any higher degree under
all-object identity saturation.

For arbitrary selectors, equality and strict invertibility remain
uniformly recursively enumerable. Dovetail finite typing and equality
derivations, strict inverse candidates, and, for saturation, finite
Gray identity proofs selecting each stage's next letters. Selected
splits and transports are effective schemas. This is not a general
decision procedure.

### 4. The target-only degree-six obstruction survives every split selector

**Theorem 3.** Put
\[
\Delta=\Sigma D^3\vee\Sigma D^2,\qquad
\Gamma=\Delta\vee\Sigma D^1,
\tag{5}
\]
with vertices \(0,1,2,3\). Set \(M=O_{\rm inv}=\varnothing\) and
\(O_{\rm triv}=\{3\}\). For every \(O_{\rm split}\subseteq\{0,1,2\}\),
the full target-hom comparison from the original-only quotient of
\(F_{T_O^{\rm tr}}(\Gamma)\) to its Gray quotient is not injective
in degree six. The same is true after target-only saturation.

Thus the failure persists when every object outside \(O_{\rm triv}\)
is selected for splitting. The six-cells are parallel after the
target quotient; original parallelism is not claimed. This theorem
concerns the full target-hom comparison, not the general original
parallel-input equality decision problem.

#### 4.1 The prefix invariant after selected splits

Use
\[
C=F_{V+\operatorname{Split}(O\cap\{0,1,2\})}(\Delta).
\]
Each short hom is a single globe and has no proper comparison head.
Every proper comparison or auxiliary head spans \(0\to2\), where
no nonidentity exterior one-action is available in the prefix.
All remaining transports are unit branches. Hence \(C\) is also
the free \(T_O^{\rm tr}\) prefix.

For a five-cell \(z\), let \(w(z)\) count proper cut-zero \(H_L\)
heads in its collected word after unit normalization. This is
well defined after all selected splits:

1. A degree-four split changes a lower field. Positive charges
   reflect units, so this cannot change whether a retained \(H_L\)
   is proper.
2. A degree-five bare-square split has zero \(H_L\) count on both
   sides.
3. The old degree-five top relations are unary subdivisions and
   transports, neither of which changes this count.
4. Proper guarded rows remain inactive by Theorem 1.
5. Higher split equations are already parallel and add no
   independent degree-five equality.

Newly composable five-paths cause no problem: their count is the sum
of their head counts, and the lower equalities typing those paths
preserve properness. Thus
\[
w(1)=0,\qquad
w(z*_kz')=w(z)+w(z'),\qquad
w(a\,z\,c)=w(z)
\tag{6}
\]
for all defined structural composites and fixed lower actions.

Let \(x\) be the first global four-generator and \(B\) the second
global three-generator. The old left-variation disk supplies
parallel five-cells
\[
u=H_L(x,B)e^1,\qquad
v=(h^0\mathsf E);\mathsf D,
\tag{7}
\]
with equal complete Gray tableaux and
\[
w(u)=1,\qquad w(v)=0.
\tag{8}
\]
Their Gray top chain is \(x\otimes\beta_1\ne0\).

Every old six-cell \(Z\) with identity Gray image satisfies
\[
w(s_5Z)=w(t_5Z).
\tag{9}
\]
For contextual letters, the full check is the previous finite head
table. A positive-cut square or unary places each five-input once
on each face. Shifted \(W\) has zero count on both faces. Shifted
\(H_L,H_R,K,J\) and the next shifted join retain their pure
five-inputs with equal multiplicities. The only proper cut-zero
six-principal on the short globes is \(E_{32}(x,B)\), with nonzero
Gray tensor \(x\otimes B\). There is no proper short five-input or
right short four-input. Remaining outer six-auxiliaries are identities
or unit-retained copies of this same Gray-positive principal.

Selected split equations in the long hom change none of these
short-hom facts. They may supply new lower representatives or new
matches, but the same head formulas retain the same five-input
multiplicities. For an arbitrary old Gray-zero six-cell, its Gray
top chain is a sum of nonnegative basis chains; each chronological
letter therefore has zero top chain. Apply the letter check and
telescope the five-face count difference. This proves (9) for all
newly typed old six-cells too.

#### 4.2 The receiving algebra

Use the complete two-cell cone from the earlier transport-target-six
proof, with the prefix \(C\) just defined. Add vertex \(3\), no
backward homs, and a terminal diagonal hom. Each new hom has two
one-cells, a single proper two-cell \(b_i\), only identities in
global degrees three through five, and six-endomorphisms
\(n\in\mathbb N\) on the five-identity of \(b_i\). The other
six-endomorphisms are identities. There is a unique seven-cell on
each parallel six-boundary and unique higher cells.

Six-composition adds labels. Old one-actions preserve labels.
Right action by either final one-face \(g_j\) sends every old cell
of global degree at least two to its corresponding identity.
All positive-cut operations of a new hom take their strict identity
values. The only nonzero proper outer six-head is the unary
\(U=E_{4,1}\):
\[
U(z,b_i)=w(z),\qquad U(z,1_{g_j})=0.
\tag{10}
\]
Unit branches follow the specified recursion, retaining this value
when they retain \(U\). Other proper outer six-heads have value zero.
Higher heads take the unique cell with their declared faces.

The previous all-dimensional verification uses precisely (6),
the absence of short old five-inputs, and (9), now proved for the
selected-split prefix. At degree six, every equation is additivity,
fixed-action invariance, or a prescribed unit branch. In the
seven-head table, the possible unequal six-face labels are
\(w(s_5Z),w(t_5Z)\), possibly with the same fixed six-input label
added to both. The nonunit fixed-six-input bridge cases have
these same labels; they are not treated as unit cases. Equation
(9) balances them when the canonical Gray top vanishes.

The additional verification required here is that all selected
split laws hold. At an old vertex they hold in \(C\) by definition.
A new hom is a strict omega-category, and every internal
interchanger has its strict identity value on every assignment.
Its split and two-square paste are therefore the same identity.
This includes arbitrary six-endomorphisms and higher inputs.
Context closure preserves these identities. The cone in fact
satisfies Split at the final vertex too, although the disjoint
selection does not require that.

Thus the cone receives the original-only target quotient of the
selected-split transport theory. It also receives the saturated
target quotient. No new old cell or equality is created at a stage,
because no one-cell runs from the final vertex to an old vertex.
The prefix remains \(C\). A positive six-label requires an old
five-input with positive \(w\) and a stationary two-input with
positive last-generator chain. Their canonical Gray tensor is
nonzero. A potentially unequal seven-boundary uses (9) and the
same positive last-generator factor, and again has nonzero Gray
top. All higher selected cases are identities by uniqueness.
Consequently every stage's newly selected identity is respected.

#### 4.3 Separation and actual parallelism

Let \(b\) be the final generating two-cell. Set
\[
c=U(u,b),\qquad d=U(v,b).
\tag{11}
\]
Their complete Gray tableaux agree, but their cone labels are
\(1\) and \(0\). They stay distinct in both target quotients.

For either final one-face \(g_j\), transport pushes the
left-variation equation of (7) into the target hom. Its correcting
test is \(e^1\) acted on by \(g_j\), an original semantic-inner
letter killed at vertex \(3\). The transported sides are actually
parallel, because (7) was parallel and transport is parallel.
The guarded equation gives
\[
u\triangleright g_j=v\triangleright g_j,\qquad j=0,1.
\tag{12}
\]
The unary boundary recurrence for (11) uses the common four-faces
of (7) and these pure insertions at the two final one-faces.
Equation (12) therefore identifies both five-sources and both
five-targets of (11). This proves Theorem 3. No claim that six is
the first failure degree is made.

### 5. Exact scope

Theorem 1 answers the admissibility clause of Q3 for every split
selector. Theorem 2 answers the all-object identity-saturation
clause of Q2 in every degree. Theorem 3 answers the target-only
comparison clause negatively, including the maximal allowed split
selector.

A positive free charge does not by itself survive localization.
A counterexample to the Gray criterion does not by itself imply
undecidability. The general equality and strict-invertibility
questions in Q1 and the arbitrary-selector part of Q2 remain
outside these theorems. The separate cylinder-split proof resolves
the explicit left-cylinder fallback in Q4.

### Sources

- [S]: [The full inner split family](https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md), Researcher Response 1, §§1–10; blob 1d5dc39f28a5f48e173b6fa0060f8b180551bcfd.
- [P]: [The all-degree presentation](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Researcher Response 1, §§1–4.
- [r5]: [Round five](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md), Responses 8–12 and 24–33.
- The previous proof “proofs-r6/transport-closure.md”: typed exterior transport and the low-degree score verification.
- The previous proof “proofs-r6/saturation.md”: arbitrary-algebra Gray reflection, stage construction, initiality, and original-cell algorithms.
- The previous proof “proofs-r6/transport-target-six.md”: the complete cone, equation table, seven-head boundary table, and saturation verification.
- The previous proof “r4-recovered/proofs/gray-localization-equality.md”: faithfulness of original Gray cells under marked Gray localization.


---

## C. Original-only identities and the complete split family

### 1. Split laws at an identity-selected object are not redundant

The new question says that adding `Split` at an object of `O_triv` would
change nothing because the two sides are inner letters. Under its explicit
original-only convention, this statement is false.

Let

\[
\Gamma=\Sigma D^2\vee\Sigma D^2,
\qquad M=\{A\},
\]

where `A` and `B` are the two global degree-three generating cells. Let
`O_triv` be all three global vertices and let `O_inv` be empty. Compare

\[
L_0=F_V(\Gamma)[A^{-1}]/O_{\rm triv}
\]

and the algebra `L_1` obtained using `V + Split` before the same original
inner-letter identity quotient and localization. Then

\[
W(A,B)\text{ is not invertible in }L_0,
\qquad
W(A,B)\text{ is invertible in }L_1.                 \tag{1.1}
\]

The first assertion is the signed-strip construction of [Q]. Explicitly,
the marked left three-cell is assigned `a=1` in the group of integers; the
right three-cell has `b=1` in the additive monoid of natural numbers. A
long degree-five arrow has a nonnegative cost `n`, addition is top
composition, and the value of `W(A,B)` has `n=1`. Every original inner
letter is an identity. No reverse arrow of nonnegative cost can cancel
that value. On the inverse input the correcting square has value

\[
\iota(B,A^{-1})=1\in\mathbb Z,
\qquad
\iota(B,A)=0.
\]

Here `0` is the identity square, whereas the displayed integer `1` is a
nonidentity square. The full model and its arbitrary-assignment guard
check are reproduced in
`r4-recovered/proofs/original-inner-quotient-countermodel.md`.

For the second assertion, it suffices to impose the two degree-four
splits, which belong to `Split`. The original quotient makes both bare
square orders `ι(A,B)` and `ι(B,A)` identities. Splitting the unit-input
squares on `AA⁻` and `A⁻A`, and cancelling the fixed action by the
invertible three-cell `A`, gives

\[
\iota(A^{-1},B)=1,
\qquad
\iota(B,A^{-1})=1.                              \tag{1.2}
\]

These are equations on a new inverse argument. They are not among the
original designated equations. Both orders in (1.2) are needed: one makes
the mixed subdivision guard true and the other supplies the matching
actual boundary.

For completeness, use the placed degree-four arrows of [Q]'s mixed square

\[
W(A,B):ac\longrightarrow hf.
\]

With the notation `F_j(p,z,q)` for fixed degree-`j` left and right action,
put

\[
Z=F_3(b_0A,W(A^{-1},B),Ab_1),
\qquad
v=F_4(h,Z,c).
\]

The typed boundary calculation in [Q] gives

\[
s_4Z=fc^{-1},\qquad t_4Z=h^{-1}a,
\]

so `v:hf→ac`. The two guarded mixed subdivisions at `AA⁻` and `A⁻A`,
using (1.2), give `Wv=1_ac` and `vW=1_hf`. The full actual-boundary
calculation, including the two different ranks of fixed action, is in
`proofs-r5/fixed-theory.md`, §§1–3, and in the pinned response [Q].

Thus adding splits at the original identity-selected vertices changes
strict invertibility. It also changes equality of some inverse-generated
terms: if it were an isomorphism under the original presentation, (1.1)
would be impossible. This does not contradict the fact that equality of
**original** cells in both algebras is Gray tableau equality.

The explanation is exact: an original-only identity quotient kills the
letters with original lower arguments. A universal split law applies also
to `AA⁻` and to new inverse arguments. Its new instances need not have
identity-valued letters in the original-only quotient.

#### Consequences for the stated selector conventions

The stipulated sets are pairwise disjoint. Hence:

\[
O_{\rm triv}=\operatorname{Ob}\Gamma
   \Longrightarrow O_{\rm split}=O_{\rm inv}=\varnothing,
\]

and

\[
O_{\rm split}=\operatorname{Ob}\Gamma\setminus O_{\rm triv}
   \Longrightarrow O_{\rm inv}=\varnothing.
\]

The complementary-selector fallback therefore must not be silently
replaced by the globally split theory: that replacement would add
universal split equations at `O_triv`, exactly the change in (1.1).

For **saturated identity selection**, every inner letter at the selected
target is an identity on every permitted assignment. Both sides of each
split then are identities, so adding split laws at those targets is
redundant in the saturated algebra. This statement uses saturation and
does not repair the original-only assertion.

### 2. The complete split family still permits the degree-six obstruction

This is an extension of the known degree-six countermodel, useful when
one considers the globally split theory as a comparison theory. It is
not a tuple with disjoint global split and global identity selectors.

#### Proposition

Let

\[
\Gamma=\Sigma D^3\vee\Sigma D^2,
\qquad M=\{x\},
\]

where `x` is the left global degree-four generator and `B` the right
global degree-three generator. In

\[
L_{\rm sp}
 =F_{V+\mathrm{Split}}(\Gamma)[x^{-1}]
      /\{\text{all original contextual inner letters}\},
\]

the original degree-six principal `E_32(x,B)` is not strictly invertible,
although its Gray atom passes (G3). Degree six is the first possible
failure for this comparison theory: the criterion is exact for original
queries of degree at most five.

#### Proof

Use the complete degree-six model from [Q], reproduced in
`r4-recovered/proofs/original-inner-rank-six-countermodel.md`. Its left
short hom has a proper three-cell `A` and degree-four endomorphisms
indexed by `k∈ℤ`. The right short hom has degree-three endomorphisms
indexed by `b∈ℕ`. In the long hom, the relevant coordinates are

\[
\begin{array}{c|c}
\text{global degree}&\text{coordinates}\\
3&g=(a,b)\in\mathbb N^2\\
4&(g,k),\ k\in\mathbb Z\\
5&(g,k,z),\ z\in\mathbb Z\\
6&(g,k;z_0,z_1;n),\ n\in\mathbb N.
\end{array}
\]

There is one higher cell for each prescribed parallel boundary. All
structural compositions add the active coordinates and retain the
matching coordinates. This long hom is a strict globular category through
degree six. Unique higher fillers make its extension strict as well:
the two sides of a higher interchange have equal lower faces and are the
unique cell with those faces.

The nonzero inner unary and shifted join are

\[
N_L(X,G)=b(G)\max(-k(X),0),
\qquad
h_1(X,Y)=b(s_3Y)\max(-k(X),0).
\]

The principal value is

\[
E_{32}(k,b)
 =\bigl((1,b),k;
          0,b\max(-k,0);\,b\max(k,0)\bigr),       \tag{2.1}
\]

with the stipulated lower coordinates and the declared unit branches.
The existing model proof checks every `V` equation on arbitrary inputs;
in degree six it uses the Gray projection

\[
(g,k;z_0,z_1;n)\longmapsto
   \bigl(g,k,n-(z_1-z_0)\bigr).
\]

This projection is injective when the actual degree-five faces are fixed,
so it verifies every parallel guarded equation. That proof is unchanged.

It remains to check the additional split equations at every degree. By
[S, §1], it is equivalent to check the adjacent positional square `I_d`
for every global output degree `d≥4`: the nonadjacent laws follow from
these by the fixed actions and reductions prescribed in the constructor
table.

Every such adjacent square in this model is an identity:

| Degree | Adjacent square value |
|---|---|
| 4 | The retained `k` coordinate is zero. |
| 5 | The retained `z` coordinate is zero. |
| 6 | The two `z` faces agree and the active `n` coordinate is zero. |
| 7 and above | Its two pastes agree in the strict long hom, so its unique filler is the identity. |

In each short hom, two proper inputs in the required adjacent spatial
position do not exist; the stipulated unit values give the same result.
Global fixed actions preserve identities. Hence the direct square of a
composite and its subdivided paste are both identities at the same
boundary. This proves both split equations in every degree on every
assignment, including negative `k` and composites of loops. The model is
therefore a `V+Split` algebra.

The nonlinear `N_L` in (2.1) is a unary variation head, not the adjacent
positional square `I_d`. The new equations divide the arguments of `I_d`;
they do not introduce a subdivision equation for every unary variation
head. Its value `N_L(x⁻,B)=1` is consequently compatible with the full
split family.

Assign the original left generator to `k=1` and the right generator to
`b=1`. The nonnegative part of the model is the image of the explicit
Gray algebra used in [Q]. Thus every original contextual inner letter
is an identity in every degree, now also for original terms formed in
`V+Split`. The map exists because the target satisfies the additional
equations just checked.

The marked generator `x` has inverse `k=-1`. The original principal
has `n=1` and equal `z` faces by (2.1). Every composable reverse has
`n≥0`, so neither cancellation can have active coordinate zero. It is
not invertible. Its Gray top tensor has the marked `x` factor, so (G3)
accepts it.

Finally, both degree-four splits are a subfamily of `Split`. The known
degree-at-most-five sufficiency theorem in [Q] therefore maps to this
quotient. Its necessity still follows by the Gray comparison. This proves
the stated minimal degree. ∎


---

## D. Effective presentations and strict inverses

This note applies to the exact definitions in the attached
`free-model-invertibility-r5.md`. An inverse means a strict inverse for
top composition: both cancellation equations are equations of cells. It
does not mean a coinductively specified weak inverse.

### 1. Object-dependent schemas

For a fixed input diagram, keep its finite set of global zero-dimensional
vertices as sorts. A Split instance is admitted exactly when its global
zero-target is in `O_split`. Context closure is then ordinary typed
congruence closure. The instances themselves need not be relocated into
another target hom. A substitution into a fixed-object algebra preserves
the zero-target sort. If substitutions between differently marked
diagrams are considered, the maps must preserve the selected target
conditions. These are the semantics under which the question's local
theory and its free algebra are well defined.

An equation may consequently remain valid after an exterior action
without becoming an instance of the same *head* at the new target.
That distinction is the content of the cylinder question. Congruence
immediately gives `cyl(lambda,u)=cyl(lambda,v)` when `u=v` is already an
equation in its original hom. The nontrivial question selects only the
split in the target hom, not in the earlier hom.

### 2. Equality is recursively enumerable

Fix finite input data `(Gamma,M,O_split,O_inv,O_triv)`. The following
collections have effective enumerations:

1. finite signature terms, with integer dimension and cut indices;
2. finite typing derivations, including proofs of the lower face
   equalities needed for a partial composite;
3. finite applications of structural, unit, base, Split, and, when
   requested, exterior transport equations;
4. finite guarded-equation applications with derivations of their
   identity tests and their actual parallelism premises.

The generic Gray-table condition which indexes a guarded schema is an
effective check on that finite generic arity. It is not an oracle for
equality in the algebra being constructed.

For the original-only presentation, enumerate all original contextual
letter terms with their original typing proofs. Compute their original
Gray tableaux. A letter with identity tableau and selected zero-target
adds either its identity equation or a new inverse symbol and the two
cancellation equations. The data for an original generator in `M` is
finite and handled in the same way. Every relation in this presentation
is therefore recursively enumerable.

Enumerate all finite derivations over these data by dovetailing the
relation enumeration, term enumeration, and derivation enumeration.
Reflexivity, symmetry, transitivity, and typed operation congruence are
effective proof rules. Every equality in the presented algebra has a
finite derivation. Thus this enumeration halts on an input equality
exactly when that equality is true. It does not provide a halting test
for false equalities.

### 3. Strict invertibility is recursively enumerable

For a well-typed degree-`d` cell `c:s -> t`, enumerate degree-`d` terms
`u:t -> s` together with their typing proofs and pairs of derivations

\[
 c*_{d-1}u=1_s,
 \qquad
 u*_{d-1}c=1_t.
\]

A successful pair is a certificate for a strict inverse. Conversely,
if an inverse exists in a presented algebra, it is denoted by a finite
term, and both cancellation equations have finite proofs. The
enumeration eventually finds this certificate.

This is uniform in all finite selectors. The argument applies to
`V+Split(O_split)` and to its exterior transport closure. It also applies
to arbitrary finite marked computads for any effectively presented
strict theory of the stated kind. The pasting-diagram hypothesis is not
needed for this enumerability conclusion.

Consequently the assertion (U), if read as non-recursive-enumerability
of this exact strict-inverse predicate in a finite effective
presentation, is false. The proof above excludes that possibility.
An undecidable recursively enumerable predicate would be compatible
with the definitions; no such native fixed-theory instance is supplied
by this observation.

### 4. Saturation has an effective increasing presentation

Use the Gray reflection to interpret the semantic condition. Let

\[
 A_0=F_T(\Gamma)[M^{-1}],
 \qquad G_M=\mathfrak F(\Gamma)[M^{-1}]_{\mathrm{Gray}}.
\]

Every Split or exterior transport equation holds in a Gray-enriched
category. The canonical map `p_0:A_0 -> G_M` therefore exists. Given
`p_j:A_j -> G_M`, enumerate each contextual letter of `A_j` together
with its finite typing derivation. Dovetail proofs that its image under
`p_j` is an identity in the effective Gray presentation. Whenever such
a proof is found, impose the selected identity or add the selected
strict inverse. The image is an identity in `G_M`, so `p_j` extends to
the next stage.

This enumeration does not need a decision procedure for arbitrary Gray
terms after localization. Positive certificates of identity suffice.
Each single stage and the union of all finite stages are recursively
enumerable presentations.

Let `A_infty` be the filtered colimit of these stages in the category of
algebras. Every contextual term and every typing derivation in this
colimit uses finitely many generators and equations, so is represented
at a finite stage. A finite proof that its canonical Gray image is an
identity is eventually enumerated. Its selected identity or inverse is
therefore imposed at a later stage. This proves saturation of the
colimit. The stagewise universal property proves initiality.

For the intrinsic formulation using the reflection unit of the result,
the same construction applies: adjoining an inverse to a cell with
identity Gray image, or setting that cell to its identity, changes none
of the maps into a Gray-enriched algebra. Every stage has the same Gray
reflection `G_M`. The reflector preserves this colimit. Thus the
canonical map at the limit is its reflection unit, and the semantic
test used in the construction is the intrinsic test in the question.

Apply Sections 2 and 3 to the resulting increasing presentation.
Equality and strict invertibility for the saturated problem are also
uniformly recursively enumerable.

### 5. A second effectivity correction

The construction in (U') which associates a theory `E_P` to an arbitrary
set `P` does not make `E_P` recursively enumerable merely because `P`
is nonrecursive. To obtain the claimed recursively enumerable
undecidable example by enumerating the `P`-indexed laws, choose `P`
recursively enumerable and nonrecursive. This corrects the quantifier
without supplying a fixed-`V` undecidability reduction.

The distinction between strict and weak invertibility also matters for
the literature. Benjamin--Markakis,
[*Invertible cells in omega-categories*](https://arxiv.org/abs/2406.12127),
explicitly studies coinductive invertibility in weak omega-categories.
That predicate is not the finite two-cancellation certificate above.

### 6. Scope

These are semi-decision procedures and semantic clarifications. They
do not establish a decidable complement, a finite normal form after
localization, or an undecidable instance for the fixed native theory.
They rule out a non-r.e. strict-inverse counterexample in the stated
effective setting.


---

## E. Marked one-cells and effective target closure

Let `T=V+Split(O_split)` with the typed object-selection convention of
the question. All inverses below are strict. This note gives sufficient
conditions for reducing a selected query to an already decidable Gray
problem. It does not classify all selectors.

### 1. Fixed action by a strict one-isomorphism

Suppose `p:a -> b` has strict inverse `p^-`. In global degrees at least
two, right fixed action

\[
 R_p:C(x,a)\longrightarrow C(x,b),\qquad z\longmapsto z\mathbin{\triangleright}p
\]

preserves top composition and identities. The structural associativity
and inverse equations give

\[
 R_{p^-}R_p=1,
 \qquad R_pR_{p^-}=1.
\]

It therefore reflects equality, identities, and strict invertibility
in those degrees. These assertions do not say that composition with
`p` preserves identity **one-cells**.

### 2. Split laws propagate along these isomorphisms under transport

In `T^tr`, let `u=v` be an arbitrary Split instance ending at `a`.
The exterior transport equations for its elementary square heads,
together with functoriality of fixed actions on the prescribed paste,
identify

\[
 u\triangleright p=v\triangleright p
\]

with the same Split instance on the transported operands, now ending
at `b`. If Split holds at `b`, this equality holds. Apply `R_{p^-}` to
obtain `u=v` at `a`. All lower arguments were arbitrary, so this proves
the full universal split family at `a`, not just the original instances.
Apply the same proof to `p^-` to reverse the implication.

Let `H_M` be the finite undirected graph whose vertices are the global
zero-cells of `Gamma`, with an edge for each marked global one-generator.
Write `cl_M(S)` for the union of connected components meeting `S`.
In any receiving `T^tr`-algebra in which `M` is invertible, Split
therefore holds at every vertex of `cl_M(O_split)`.

Two consequences are immediate.

1. For marked localizations with no `O_inv` or `O_triv` selection,
   replacing `O_split` by `cl_M(O_split)` gives the same initial
   algebra. Both presentations impose the same universal equations
   after the marked inverses are adjoined.
2. With arbitrary additional selectors, a proposed cylinder-transport
   equality holds whenever the earlier split instance ends in
   `cl_M(O_split)`: the earlier split is already an equality, and
   ordinary operation congruence applies to its cylinder.

The first statement is deliberately restricted to the presentation
without original-letter selections. Enlarging the *original* theory
can produce new original typed arguments, and hence can enlarge the
later original-only selected-letter presentation. Equality of universal
split consequences alone does not identify those two presentations.
For saturated selectors this qualification disappears: the selection is
already imposed on all current arguments, and the initial-algebra
universal property proves the corresponding isomorphism after closing
`O_split` under `H_M`.

### 3. Saturated inversion and identity selectors

If a contextual letter `ell` has identity Gray image, then so does
`ell ▷ p`. A fixed pad yields another contextual letter. If its target
`b` is identity-selected, saturation makes `ell ▷ p` an identity, and
Section 1 makes `ell` an identity. The same argument with cancellation
equations reflects strict invertibility from an inversion-selected
target. Unlike Section 2, this proof does not move a fixed action
through a head, so it applies to both `T` and `T^tr`.

Replacing the saturated selectors by

\[
 O_{\rm inv}\longmapsto\operatorname{cl}_M(O_{\rm inv}),
 \qquad
 O_{\rm triv}\longmapsto\operatorname{cl}_M(O_{\rm triv})
\]

does not change the initial algebra. The closure sets may overlap;
in that auxiliary description the identity condition implies the
inversion condition. The input is still the disjointly marked diagram
specified in the question.

If `O_triv` meets every connected component of `H_M`, every semantic
inner contextual letter is an identity after saturation. The
universally internal-trivial model theorem then gives

\[
 A^{\rm sat}\cong
 \mathfrak F(\Gamma)[M^{-1}]_{\mathrm{Gray}}.
\]

This works with any local split selector and with or without exterior
transport: every added equation already holds in a Gray-enriched
category. The theorem about arbitrary internal-trivial models is
proved in `proofs-r6/saturation.md`, Sections 1--3, and is included as
a dependency in the evidence archive.

This is a finite, explicit sufficient criterion: compute the connected
components of `H_M`, and check their intersections with `O_triv`.
On success, equality of original cells is equality of their complete
original Gray tableaux. Strict invertibility is exactly (G3): every
positive top tensor must have a positive-dimensional marked factor;
for a global one-cell every generating edge must be marked.

### 4. The all-object saturated subcase

The case `O_triv=Ob(Gamma)` meets the condition in Section 3 without
any assumption on `M`. The stipulated pairwise disjointness then
forces `O_split=O_inv=empty`. Thus the exact all-degree answer to the
explicit all-object question in Q2 is

\[
\begin{aligned}
 q^{\rm sat}(c)=q^{\rm sat}(c')
 &\iff \pi_1(c)=\pi_1(c')\text{ as complete tableaux},\\
 q^{\rm sat}(c)\text{ is strictly invertible}
 &\iff \pi_1(c)\text{ satisfies (G3)}.
\end{aligned}
\]

There is no failure degree in this saturated subcase. This does not
identify the original-only quotient with the saturated quotient.

### 5. Original-only selection has a weaker implication

Suppose an original directed one-path `p:a -> b` uses only marked
one-generators. If `ell` is original, then `ell ▷ p` is original.
Thus an identity or inverse selected at `b` reflects to `ell` at `a`
using `p^-`. Original-only selectors may consequently be enlarged to
their predecessors along original directed paths of marked edges.

A path using an adjoined inverse need not be original. This proof does
not supply the undirected closure statement for original-only
selectors. Nor does it permit declaring every inverse-input inner
operation trivial or invertible.

### References

The contextual-letter grammar, structural fixed actions, and typed
head substitutions are from
[P, Response 1, Sections 1--2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1).
The all-object Gray reflection proof and the original-tableau
faithfulness after localization are reproduced in the evidence
dependencies; their use is separate from the new split-transport
argument in Section 2.


---

## F. Exact remaining decision-theoretic scope

### 1. Questions answered

The cylinder alternative in Q4 is answered completely by a counterexample
to the left-only statement. Part A also gives the right-only version,
validates the countermodel in the full all-degree theory, and shows that
exterior one-cell transport does not repair the equation. The first
possible output degree, five, is attained on a finite diagram of
dimension three. This is an explicit negative answer to one of the
fallback alternatives allowed by Section 4 of the problem.

The admissibility clause of Q3 is answered for every local split selector
in every degree. The target-only comparison clause has a counterexample
in degree six, including the maximal permitted split selector and
saturated target identities. The all-object identity-saturation clause
of Q2 has an exact affirmative answer in every degree. No first failure
exists in that saturated all-object case.

### 2. Questions not answered by these results

The following full families still lack either a complete decision
algorithm or a native undecidable instance in this response:

| Family | Missing result |
|---|---|
| Q1, arbitrary disjoint selectors | A halting equality and strict-invertibility criterion, or a fixed-theory reduction on a finite pasting diagram. |
| Q2, arbitrary disjoint selectors | The same result for the saturated presentation. |
| The marked or selected versions with exterior transport | A corresponding complete decision theorem; free unmarked decidability is insufficient. |
| Q4 with `O_split=empty` | The entire marked-and-selected family in unbounded query degree. |
| Q4 with `O_split=Ob(Gamma) minus O_triv` | The entire family; pairwise disjointness forces `O_inv=empty`, but marks and original identities still remain. |
| Q4 with `O_triv=empty` | The entire family with marked generators and selected original inner inverses. |
| Q4 with `M=empty` | The entire family with arbitrary permitted original inner inversions and identities. |
| Q4, saturated queries through degree six | A uniform complete criterion for every selector tuple, not only the all-object identity case. |

The distinction between diagram dimension and query degree matters.
The cylinder witness has diagram dimension three and query degree five.
A bounded-dimensional input diagram does not bound the dimensions of
its operation-generated cells.

### 3. What the known countermodels do and do not establish

The cone counts give unequal cells or noninvertible cells that a simpler
proposed criterion would identify. Such a counterexample refutes that
criterion. It does not prove that no different algorithm exists.

Conversely, the finite charge layers of the free unmarked split theory
do not bound all terms in a localization. If an original cell of positive
charge acquires an inverse, an additive extension gives its inverse the
opposite charge. Arbitrarily long cancelling words then have charge zero.
An additional normal-form or finite-bound argument is needed before a
finite search becomes a decision procedure.

There is a stronger concrete obstruction in the empty-split subfamily.
The independently verified construction in `proofs-r6/fixed-v.md` uses
`M=O_triv=empty`, original inner inversion at a selected target, and two
inner four-loops `X,Y`. Their localized commutator

\[
 C=XYX^{-1}Y^{-1}
\]

is nonidentity, but there is an invertible five-cell `Z:1 -> C`. Thus
proper higher arguments need not have proper lower source rows after
localization. The old argument which reduces guarded equations to their
free unit specializations cannot simply be reused. The evidence archive
includes the complete note, the finite groupoid verifier, and its exact
certificate. This example identifies a failed proof method; it is not an
undecidability reduction.

The earlier finite-extension construction reproduced in the evidence
archive encodes finitely presented monoids by adding a finite list of
unconditional equations in a cyclic matching arity. It proves a negative
result for those **extensions**. The extra equations are essential in
that reduction. It does not prove undecidability for the native fixed
theory `V+Split(O_split)`. Moreover the base `V` retains its semantic
guards, so a finite unconditional extension of `V` is not thereby a
wholly unconditional presentation of the entire theory.

Finally, every exact strict-inverse assertion here has a finite inverse
term and two finite cancellation proofs. Part D proves uniform recursive
enumerability, including after saturation. A non-r.e. counterexample
would concern a different predicate or a noneffective presentation and
cannot settle the present strict effective problem.

### 4. Completion claim

The explicit cylinder fallback is resolved. The broader main decision
questions listed above remain unresolved. No claim that all open
questions in the attachment have been closed is made.


---

## Appendix G. Complete Gray reflection and saturation proof

This note addresses the saturated algebra in Q2 of
`free-model-invertibility-r4.md`. The theory is the specified least theory
\(V\), without either optional split law. All inverses in this note are
strict two-sided inverses for top-dimensional composition.

### Results

Let \(\Gamma\) be any finite pasting diagram and let \(M\) be any set of its
generators. Write

\[
G_M=\mathfrak F(\Gamma)[M^{-1}]_{\mathrm{Gray}}.
\]

Here the localization is taken in the category of Gray-enriched categories,
so it retains the Gray operations on the newly adjoined inverse cells.

1. The semantic phrase “Gray image” in the definition of saturation has a
   precise interpretation through the Gray reflection of a \(V\)-algebra.
   For the initial saturated algebra, that reflection is canonically
   \(G_M\), for every choice of \(O_{\rm inv}\) and \(O_{\rm triv}\).
2. If \(O_{\rm triv}=\operatorname{Ob}\Gamma\), then

   \[
   A^{\rm sat}\cong G_M
   \tag{1}
   \]

   as \(V\)-algebras under \(F_V(\Gamma)\). This holds in every degree and
   for every \(O_{\rm inv}\).
3. Consequently, for original cells, equality is exactly equality of
   their original complete Gray tableaux, and strict invertibility is
   exactly the stated Gray criterion (G3). There is no first failure in
   degree 5, degree 6, or any higher degree under this saturated,
   all-object trivialization convention.
4. Equality and strict invertibility for the general saturated problem
   are recursively enumerable uniformly in the finite input data. The
   argument does not establish decidability for arbitrary object
   selectors. Empty selectors give exactly the marked \(V\)-localization
   asked about in Q1.

The proof of (1) needs a statement about arbitrary algebras. Exactness of
the unmarked free quotient on pasting diagrams, by itself, would not be
enough. Section 1 proves the required statement from the actual guarded
presentation.

### 1. Universally internal-trivial algebras are Gray-enriched

#### 1.1 The quotient theory

Let \(V_{\rm in=1}\) be the quotient theory obtained from \(V\) by setting
every operation in an internal family to its identity value, at every
typed assignment. “Internal” here is the positive-depth interpretation
of the signature in [P], including its naturality, route, and auxiliary
families; it is not restricted to the finitely many letters in an
original free algebra. Its elementary positive-cut squares are among
these families.

The canonical interpretation of a Gray-enriched category as a
\(V\)-algebra sends these operations to identities. Conversely, every
\(V_{\rm in=1}\)-algebra has a unique Gray enrichment whose evaluation of
the entire \(V\)-signature is its given evaluation. The two assignments
also agree on homomorphisms.

We give the arbitrary-algebra argument. The presentation used below is
[P, Response 1, §§1–2]. The disk and colimit argument is the one in
[r5, Response 12, “Associativity and the quotient universal property”],
with its substitution step made explicit.

#### 1.2 Strict homs

Let \(C\) be a \(V_{\rm in=1}\)-algebra. Its elementary interchanger at
every positive global cut is an identity. The two faces of that identity
are therefore equal. Applying the square-in-rectangle placement from
[P, §1] gives strict interchange for all compositions in each hom
\(C(x,y)\). The existing associativity, unit, and fixed-action laws then
make each \(C(x,y)\) a strict \(\omega\)-category.

This implication uses identity of the interchanger, not merely the
existence of an inverse for it.

#### 1.3 Constructing composition on arbitrary strict homs

We construct, in every finite degree and compatibly with truncation, a
strict functor

\[
\mu_{xyz}:C(x,y)\otimes C(y,z)\longrightarrow C(x,z).
\tag{2}
\]

For a pair of globes, send a tensor basis pair to the prescribed cut-zero
principal operation on its two generating faces. If one face has hom
degree zero, use the corresponding fixed action. Every cell assignment
to a globe is allowed, including an assignment to an inverse-generated
cell of \(C\).

The induction is on output degree. At the induction step, compatibility
of the two immediate faces of an assigned tensor atom is an equality in
lower degree on its generic globe-pair arity. Lower exactness of the
quotient theory proves that equality there. It is therefore a derived
identity in \(V_{\rm in=1}\), so substitution proves it for the selected
cells of \(C\). The atomic presentation of the tensor of the two globes
then extends the assignment to a strict functor on that tensor.

This explains the use of lower injectivity in the source proof. One does
not infer actual equality in \(C\) from equality in a Gray image of
\(C\). One substitutes a lower-degree identity already derived on a
generic arity. This supplies the actual parallelism premises required by
the guard table.

To obtain (2) for arbitrary homs, use the following basic diagrams in
each strict hom: a globe, an identity, a top composite of two globes,
and a globe with one basic whiskering. The assignments on their tensors
are compatible for the following explicit reasons.

| Test | Equation available in \(C\) |
|---|---|
| A degree-zero factor | The strict fixed-action laws. |
| A split moving input paired with an edge | The unguarded outer unary subdivision. |
| A split stationary edge | The unguarded stationary unary subdivision. |
| Two positive factors of hom degree at least two | The mixed-paste row of [P]'s guard table; every displayed identity test is an internal elementary square and is an identity in \(C\). |
| A basic whiskering of a moving input | The basic-whiskering row of the guard table; its internal positional-square test is an identity. |
| A unit input | The specified principal, seed, and bridge unit equations. |

In each guarded row, the required parallelism follows from the preceding
lower-degree generic-arity argument. For the mixed row, equal generic
Gray tableaux are the syntactic index condition already used to choose
that equation schema. Thus neither premise is replaced by an unproved
equality test in the arbitrary algebra.

The listed diagrams present a strict hom by a colimit: compatible maps
on them preserve top composition and fixed whiskering, and hence every
Godement composite. The Gray tensor preserves colimits separately in
each variable, as used in [r5]. The compatible assignments consequently
extend uniquely to (2). Compatibility when both variables change follows
by applying the one-variable checks successively.

For a degree-truncated argument, give every parallel boundary above the
current degree a unique filler. This is the completion used in [r5]; it
lets the same colimit argument run in full strict homs while leaving all
degrees under consideration unchanged. Induction produces (2) in every
degree.

#### 1.4 Associativity, units, and the auxiliary operations

Associativity of (2) can be checked on triples of globes by the same
separate-colimit argument. For three positive inputs of total hom degree
greater than three, the corresponding triple equation of [P] has an
internal-square identity premise, which holds in \(C\). Its actual
parallelism is the substituted lower-degree generic-arity identity.
The all-edge case is the unguarded low triple equation. A vertex with
two positive inputs uses the guarded exterior or balancing equation,
whose internal-square test also holds. Unary-vertex cases are the
unguarded unary transports. Two vertices use the associativity of fixed
actions. These are all basis-triple cases. The unit diagrams are the
vertex actions and the declared unit equations.

The auxiliary operations agree with this Gray enrichment. The low join
factorization gives \(h=\bar r_1\) after its internal correction becomes
identity. The variation rows give the prescribed values of
\(H_L,H_R,K\), with parallelism supplied in the same induction.
The raising-auxiliary and \(J,G,H\) row identifies each remaining
auxiliary with its specified contextual Gray lift, because every tested
internal square is an identity. These equations hold on generic disk
arities and hence on arbitrary assignments by substitution. This checks
the whole operation signature, not only the principal disks.

Finally, a map of \(V_{\rm in=1}\)-algebras preserves the principal disk
assignments and the strict structural operations. By the colimit
description of (2), it preserves enriched composition. Conversely, a
Gray functor preserves the specified interpretations of all the
\(V\)-operations. We have proved the claimed equivalence of model
categories.

#### 1.5 The reflection

Write

\[
R:\operatorname{Alg}(V)\longrightarrow\operatorname{GrayCat}
\]

for the resulting reflection, and \(\eta_C:C\to R(C)\) for its unit.
Concretely, form the universal quotient under \(C\) imposing the
universal internal-family identity equations, including new typed
assignments made available by the quotient. Section 1 identifies that
quotient with a Gray-enriched category. Its universal property is

\[
\operatorname{Hom}_{\mathrm{Gray}}(R(C),D)
\cong
\operatorname{Hom}_{V}(C,D)
\tag{3}
\]

for every Gray-enriched \(D\), interpreted as a \(V\)-algebra.

This construction is a presented-algebra quotient. It is not the
set-theoretic quotient that would keep only compositions already typed
before the new face equalities. The distinction is required for the
localization question.

### 2. Defining semantic saturation without circularity

#### 2.1 The intrinsic definition

Fix the map from the original globes of \(\Gamma\) into a receiving
\(V\)-algebra \(C\). Its contextual head values are the values of the
proper signature operations on actual lower-dimensional arguments,
together with the designated original globe values, followed by fixed
lower-dimensional actions. This is the contextual-letter grammar of
[P, §1], evaluated in \(C\). It is independent of the spelling chosen
for each argument. It does not declare an arbitrary cell of \(C\) to be
an input-globe letter by introducing a fresh name for that cell. In
particular, a chronological composite of two heads is not thereby a
single letter.

In a stage presentation an adjoined inverse may also be displayed as a
named generating letter. Including these names does not add a selection
condition. Fixed actions preserve inverses. If a contextual inverse
letter has identity Gray image, the corresponding contextual letter
before inversion has identity Gray image as well. Its imposed identity,
respectively its existing inverse, supplies the required identity,
respectively inverse, of the inverse letter. Repeating this argument
handles an inverse of a previously adjoined inverse. Thus the
presentation-independent head-value definition agrees with the
presentation convention that retains the inverse names.

Call a contextual head value \(\ell\) Gray-zero when

\[
\eta_C(\ell)=1
\quad\text{in }R(C).
\tag{4}
\]

Equation (4) refers to the identity at the image of its source, and
therefore also asserts equality of its reflected source and target.
It does not assert that its actual source and target in \(C\) already
agree.

An algebra under \(F_V(\Gamma)\) is saturated if all marked generators
are invertible, all Gray-zero contextual letters landing at the
specified images of \(O_{\rm inv}\) are invertible, and all Gray-zero
contextual letters landing at the specified images of
\(O_{\rm triv}\) are identities. This quantifies over every typed
assignment in that algebra. In particular, it includes assignments to
adjoined inverses.

This is an intrinsic interpretation of the problem's words “whose Gray
image is an identity.” We next prove that the initial algebra for this
definition exists and that its Gray image can be computed in the fixed
target \(G_M\). Thus one need not choose an unrelated Gray interpretation
of each receiving algebra.

#### 2.2 A stage construction over a fixed Gray algebra

Let

\[
A_0=F_V(\Gamma)[M^{-1}].
\]

By (3) and the universal property of strict inversion,

\[
R(A_0)\cong G_M.
\tag{5}
\]

Indeed, a map from either side of (5) to a Gray algebra is exactly an
assignment of \(\Gamma\) whose marked generating cells have strict
inverses. Denote the comparison \(A_0\to G_M\) by \(p_0\).

Suppose \(A_j\) and \(p_j:A_j\to G_M\) have been constructed, and that
\(p_j\) is its Gray reflection. For every contextual letter \(\ell\)
of \(A_j\) such that \(p_j(\ell)=1\), adjoin its inverse when its target
lies in \(O_{\rm inv}\), and impose its identity equation when its target
lies in \(O_{\rm triv}\). Call the resulting presented algebra
\(A_{j+1}\). All these instructions hold in \(G_M\): an identity has its
unique strict inverse, itself. Thus \(p_j\) extends to \(p_{j+1}\).

For every Gray algebra \(D\), every map \(A_j\to D\) factors uniquely
through \(p_j\). It therefore sends all the selected letters to
identities. Such a map extends uniquely to \(A_{j+1}\): selected inverse
images are forced to be identities, and selected identity relations
already hold. Restriction consequently induces a natural bijection

\[
\operatorname{Hom}_V(A_{j+1},D)
\cong \operatorname{Hom}_V(A_j,D).
\]

Hence \(R(A_{j+1})\cong G_M\), and \(p_{j+1}\) is its reflection.
This proves the inductive assertion.

Take the filtered colimit

\[
A_\infty=\operatorname*{colim}_{j<\omega}A_j.
\tag{6}
\]

The signature and the equations/guards in [P] are finitary. A contextual
letter uses finitely many argument cells and fixed actions. If its
typing depends on equalities first true in the colimit, those finitely
many equalities hold at a sufficiently late finite stage. Consequently
every contextual letter of \(A_\infty\) is the image of a contextual
letter of some \(A_j\). If its image in \(G_M\) is identity, that
representative is selected at stage \(j+1\). Thus \(A_\infty\) satisfies
the required saturation conditions relative to its comparison
\(p_\infty:A_\infty\to G_M\).

The reflection is a left adjoint, so (5) and the inductive assertion give

\[
R(A_\infty)\cong G_M.
\tag{7}
\]

Therefore the condition just checked is exactly the intrinsic condition
(4), not a different definition using an external target.

#### 2.3 Initiality among intrinsically saturated algebras

Let \(B\) be any saturated algebra under \(F_V(\Gamma)\). Inverting the
marked generators gives the unique map \(f_0:A_0\to B\). Suppose that
\(f_j:A_j\to B\) has been constructed. Naturality of the reflection unit
gives

\[
\eta_B f_j=R(f_j)\eta_{A_j}.
\]

A stage-selected letter has identity image under \(\eta_{A_j}=p_j\),
so its image under \(f_j\) is Gray-zero in \(B\). Saturation of \(B\)
therefore gives the selected inverse or identity, respectively. Strict
inverses are unique, so \(f_j\) extends uniquely to \(f_{j+1}\).
Taking the colimit gives the unique map \(A_\infty\to B\).

It follows that

\[
A^{\rm sat}=A_\infty,
\qquad R(A^{\rm sat})\cong G_M
\tag{8}
\]

for every object selection. This also establishes equivalence between
the intrinsic-reflection definition and the stage construction using
the canonical map to a fixed Gray localization. It does not identify
\(R(B)\) with \(G_M\) for an arbitrary receiving algebra \(B\);
only the canonical map \(G_M\to R(B)\) is required.

### 3. All-object trivialization gives exactly Gray localization

Assume now that
\(O_{\rm triv}=\operatorname{Ob}\Gamma\). The constructions above add no
new objects, so these are all objects of \(A^{\rm sat}\).

Every internal-family value has identity Gray image for every typed
assignment. The saturation requirement therefore makes every such value
an identity in \(A^{\rm sat}\). By Section 1,
\(A^{\rm sat}\) is already Gray-enriched. Its reflection unit is an
isomorphism. Equation (8) now gives the canonical isomorphism (1).

Equivalently, the two universal maps can be seen directly. The marked
assignment to the Gray algebra \(A^{\rm sat}\) gives
\(G_M\to A^{\rm sat}\). Conversely, \(G_M\) is a saturated receiving
algebra: in a Gray algebra its reflection is itself, so every Gray-zero
letter already is an identity. Thus initiality gives
\(A^{\rm sat}\to G_M\). The composites are identities by their respective
universal properties.

This argument also handles the semantic selection being broader than
the named internal operation families. Every additional selected letter
whose canonical image in \(G_M\) is identity already has that value in
\(G_M\). It therefore imposes no further quotient of \(G_M\). Nor does
\(O_{\rm inv}\) change the result: all its selected letters already are
identities once every object is in \(O_{\rm triv}\).

The actual-parallelism guard is respected throughout. It becomes
provable in the universal internal quotient by the lower-degree
generic-arity induction of Section 1, including at assignments to
inverse cells. Simply declaring each low identity test successful would
not have justified the conclusion.

### 4. Exact algorithms for original input cells

The following statements quantify over every finite pasting diagram
\(\Gamma\), every marking \(M\), every object subset \(O_{\rm inv}\),
and every degree, with \(O_{\rm triv}=\operatorname{Ob}\Gamma\).

#### 4.1 Equality

For original parallel cells \(c,c'\in F_V(\Gamma)\),

\[
q^{\rm sat}(c)=q^{\rm sat}(c')
\quad\Longleftrightarrow\quad
\pi_1(c)=\pi_1(c')\text{ in }\mathfrak F(\Gamma).
\tag{9}
\]

The forward implication uses the faithfulness on original cells of
\(\mathfrak F(\Gamma)\to G_M\), proved in [Q, “Equality of original Gray
cells survives localization”]. The reverse implication follows from
(1). Thus a decision procedure evaluates both cells in the original
free Gray category and compares their complete Steiner tableaux.
Comparing only the top row is not the asserted equality test.

For clarity, the separation argument for the cited faithfulness uses
the free graded algebra

\[
\mathbb Z[F(B_0)]*T_{\mathbb Z}(\mathbb Z[B_+]),
\]

where all basis symbols retain their original factor indices. Every
positive-degree chain is allowed, and the degree-zero positive cone is
the natural-number span of the free-group basis. This gives a Gray
target in which all generating cells are invertible and distinct
original tableau rows stay distinct. Degree-zero basis factors are
named free-group letters, not the empty word. That last detail prevents
loss of the original vertex rows.

#### 4.2 Invertibility

For a global 1-cell, accept exactly when every generating 1-cell used
by its path is marked.

For a global \((k+1)\)-cell with \(k>0\), evaluate its original Gray
tableau in its interval hom

\[
\nu(\lambda\Theta_{i+1}\otimes\cdots\otimes\lambda\Theta_j).
\]

For every tensor-basis term with nonzero coefficient in its top row,
test whether at least one positive-dimensional factor is the
desuspension of a marked generator. Accept if and only if every such
term passes. The empty top row passes vacuously. This is precisely
(G3), not a new approximation to it.

The procedure terminates because the given original term has a finite
tableau over a finite tensor basis in the degree under consideration.
Its correctness follows from (1) and the established Gray-localization
theorem (G3). Identity and inverse-generated arguments cause no missing
cases: (1) identifies the whole saturated algebra with the Gray
localization, although the inputs to (9) and to the requested decision
problem are original cells.

In particular, the old degree-five counterexample
\(W(A,B)\) on \(\Sigma D^2\vee\Sigma D^2\), with \(A\) marked, is
invertible in this saturated all-object quotient. The same conclusion
holds for the degree-six principal \(E_{32}(x,B)\) with marked \(x\).
Their original-inner-only countermodels are not saturated all-object
models: they assign nonidentity values to internal heads on newly
adjoined inverse arguments.

### 5. What follows for arbitrary selectors

#### The same all-object theorem for exterior transport closure

Sections 1–4 also hold for Vtr. Every Gray-enriched algebra satisfies the
added exterior transports. Conversely, an internal-trivial Vtr-algebra
is an internal-trivial V-algebra, so Section 1 gives its unique Gray
enrichment with the same values of every operation. Thus the reflected
model category is the same Gray category. The stage construction and its
universal-property proof are unchanged. All-object identity saturation for
Vtr is therefore also G_M, with the same original-cell decision tests.

#### General selectors

For arbitrary \(O_{\rm inv},O_{\rm triv}\), (8) gives a canonical map to
\(G_M\). Therefore distinct original Gray tableaux cannot become equal
in \(A^{\rm sat}\), and failure of (G3) proves noninvertibility there.
The converse implications need not follow from the reflection.

There is also a uniform semidecision procedure. The signature of \(V\)
and its guarded derivations are effectively enumerable by [P]. The
Gray theory is effectively presented, so an identity equation for the
image of a finite term in \(G_M\) has an enumerable finite derivation.
At each stage of Section 2, dovetail enumeration of typed contextual
letters and of these identity proofs. When such a proof is found,
enumerate the required inverse generator/equations or identity
equation. Dovetail this process over all finite stages. The result is
an effective recursively enumerable presentation of \(A^{\rm sat}\).

Enumerating its finite derivations semidecides equality. Enumerating a
candidate inverse cell and two finite cancellation derivations
semidecides strict invertibility. No decision of the semantic predicate
is needed for these enumerations: a true Gray identity has a finite
proof, which is eventually found.

This does not decide the negative instances. In particular,

\[
O_{\rm inv}=O_{\rm triv}=\varnothing
\quad\Longrightarrow\quad
A^{\rm sat}=F_V(\Gamma)[M^{-1}].
\tag{10}
\]

Thus an algorithm for Q2 with arbitrary selectors, even through degree
6, must in particular solve that range of the corresponding marked
\(V\)-problem. The all-object theorem does not answer that remaining
case.

### Sources

- [P] [The explicit presentation, Response 1, §§1–2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1).
- [r5] [The arbitrary-algebra substitution and colimit proof](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md#associativity-and-the-quotient-universal-property).
- [r8] [The definition of the least theory \(V\)](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md#the-minimum-on-pasting-diagrams).
- [Q] [Prior localization results, revision 5](https://github.com/AHartNtkn/CaTTExp/blob/2416fe8c9d4b2a2aae72481cecad11a8b18e9bdc/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md). The local proof of original-cell faithfulness is `r4-recovered/proofs/gray-localization-equality.md`.
- (G3) is an established premise of the attached follow-up; its proof and the distinction between original-letter killing and universal internal identities are recorded in [Q].


---

## Appendix H. Faithfulness of original Gray cells after localization

This is a consequence of the Gray-tableau description and the lax monoidal structure on Steiner's right adjoint `nu` used in the repository's proof of (G3). It does not decide equality of arbitrary new localized terms, nor equality of two V-cells with identical Gray images.

### Proposition

Let `Gamma = Sigma Theta_1 vee ... vee Sigma Theta_n` be a finite pasting diagram. The canonical map from its free Gray-enriched category `G(Gamma)` to the localization obtained by making any selected generating cells strictly invertible is injective on each set of parallel original cells. In particular, equality of original cells after that localization is exactly their original Gray equality and is decidable by comparing the original tableaux.

More generally, for any of the four `V+S` theories and any allowed `M`, `O_inv`, and `O_triv`, equality of two original parallel cells after localization and quotient implies equality of their original Gray images.

### Construction of a separating algebra

Put `K_h = lambda Theta_h`. Let `B_0` be the disjoint union of the degree-zero bases of the `K_h`, retaining the slot index in every name. Let `B_+` be the similarly tagged positive-degree basis generators.

Let `F(B_0)` be the free group on `B_0`. Form the coproduct of unital associative graded Z-algebras

    A = Z[F(B_0)] * T_Z(Z[B_+]).

Here the coproduct is a free product of Z-algebras, not an algebra in which the group-ring coefficients commute with the positive-degree symbols. Equivalently, its Z-basis consists of words on `B_0`, formal inverse letters `B_0^-1`, and `B_+`, reduced only by deleting adjacent inverse pairs of degree-zero letters. Give each symbol its original chain degree and give degree-zero inverse symbols degree zero.

For each h define the graded linear map `j_h: K_h -> A` by sending every basis generator to its corresponding one-letter word. In particular, a vertex is sent to a named free-group element, not to the empty word.

Define the differential on a positive-degree symbol b from K_h by

    d(b) = j_h(d_K_h(b)),

put `d(g) = d(g^-1) = 0` on the degree-zero symbols, and extend by the signed Leibniz rule. The free-group relations are preserved by the differential. The maps j_h commute with the differential by induction on degree. Therefore d² vanishes on the generators and hence on A. Use the ordinary group-ring augmentation in degree zero; each named group element has augmentation one. The augmentation identity on degree-one boundaries follows because K_h is augmented.

Set the degree-zero positive submonoid to `N[F(B_0)]`, and set the positive submonoid in every degree r>0 to all of the additive group A_r. These are permitted positive submonoids in an augmented directed complex: the definition does not require pointedness or require the differential to preserve positivity. Multiplication preserves these submonoids. Thus A is a monoid in augmented directed complexes.

The lax monoidal structure of nu gives a Gray monoid `nu A`. Take the one-object Gray-enriched category whose endohom is `nu A`.

### Every original generator has an inverse in this algebra

The 0-cells of `nu A` are exactly single free-group basis elements: a nonnegative degree-zero chain of augmentation one has one coefficient equal to one and all others zero. Their enriched multiplication is the free-group multiplication. Hence all global 1-cells in this target are strictly invertible, including the images of every original 1-generator.

Every positive-dimensional cell of `nu A` also has a strict inverse. Its top chain z can be replaced by -z, its two immediate face rows exchanged, and all lower rows retained. The new top chain is allowed because every chain in positive degree is positive. The tableau boundary identities give the reversed faces, and top-chain addition gives both cancellation equalities. Consequently every image of an original generator in every positive global dimension is invertible.

All inner operations of V have identity value in this Gray target. The assignment therefore satisfies every choice of M, O_inv, and O_triv.

### The assignment separates original cells

For an interval [i,j], the chain map induced by enriched composition is

    f_[i,j]: K_(i+1) tensor ... tensor K_j -> A,

which multiplies the one-letter values in slot order. Distinct basis tensors are sent to distinct basis words. Every input tensor gives a positive word on the alphabet `B_0 union B_+`, containing no formal inverse symbols; none of the free-group cancellation relations applies. The normal form of the free product algebra therefore recovers the full ordered list of its basis factors, including all vertex factors. Hence f_[i,j] is injective in each degree.

Applying nu to an injective chain map is injective on tableaux, since nu acts by applying the map to every row. Thus two parallel original cells with distinct Gray tableaux have distinct images in the target. For global 1-cells the same statement follows directly from distinct positive words in the free group.

The universal property of localization and of the designated identity quotient factors this assignment through every algebra asked about in the problem. Equality there would imply equality in the separating target. This proves the two assertions of the proposition.

### Consequence when every original inner letter is killed

If O_triv is all original objects, then for original cells c,c' of V+S,

    q(c) = q(c')  iff  pi_1(c) = pi_1(c').

Necessity is the proposition. For sufficiency, the map q kills every original contextual inner letter, so it factors through the unmarked quotient `F_(V+S)(Gamma) -> G(Gamma)` by the universal property of that quotient. Therefore it preserves every equality between original Gray images. This argument applies even if the convention on O_triv names only original inner letters and does not kill every new inner operation involving inverse terms.

This is an equality theorem about original inputs. It does not by itself prove that the entire localized V-algebra is a Gray algebra, and it does not supply an invertibility criterion for that convention.

### Dependency

The repository's proof of (G3), in `free-model-invertibility-r2-2026-12-03.md`, Researcher Response 1, establishes the needed fact that a monoid in augmented directed complexes yields a Gray monoid under nu. It cites Steiner's strong monoidality/density construction. The proof here changes the coefficient algebra and positivity cones so that vertex factors are retained and all generating images are invertible.


---

## Appendix I. Complete degree-six target cone and saturation check

### The result

Let

\[
\Delta=\Sigma D^3\vee\Sigma D^2,
\qquad
\Gamma=\Delta\vee\Sigma D^1.
\]

Write the outer vertices as 0,1,2,3, the last generating global 2-cell as
\(b:g_0\Rightarrow g_1\), and the first two positive generators as \(x\) in
global degree four and \(B\) in global degree three. Put
\(M=O_{\rm inv}=\varnothing\) and \(O_{\rm triv}=\{3\}\). There are two
degree-six cells in the target hom of the original-only quotient of
\(F_{V^{tr}}(\Gamma)\) which are distinct and have equal Gray tableaux.
The same separation holds after target-only saturation.

The two six-cells become parallel in the quotient. They are not asserted to
be parallel in the original free algebra. This is a counterexample to
bijectivity of the full target-hom comparison, not an original-parallel
six-cell query instance for Q1.

The proof uses the precise constructor and guard tables of
[P, Response 1, §§1–2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1).
The earlier \(H_L\) boundary-count lemma is reproduced in the local proof
proofs-r5/target-quotient.md, §1; its finite head table is recalled below.

### 1. The earlier pair and its count

Use the parallel global five-cells in the left-variation disk:

\[
u=H_L(x,B)e^1,
\qquad
v=(h^0\mathsf E);\mathsf D.
\tag{1}
\]

Their common original four-boundary is

\[
h^0z_{U_0}e^1\ \Longrightarrow\ z_Sh^1e^1.
\tag{2}
\]

Here \(e^1\) is the correcting inner four-cell, \(\mathsf E\) its inner unary
variation, and \(\mathsf D\) the placed outer unary variation of the relevant
\(r\). These are the exact placements in the left disk's equation (8), given
in [D, §3](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-every-level-r4-2026-11-18.md).
The whole Gray tableaux of \(u,v\) agree; their positive top chain is
\(x\otimes\beta_1\).

Let \(C=F_{V^{tr}}(\Delta)\). Its two short homs are individual globes. Every
proper operation on this diagram spans the entire outer interval \(0\to2\):
on a short hom, nonidentity globe faces do not compose with one another at
a positive cut. A proper head spanning \(0\to2\) has no nonidentity exterior
1-action within \(\Delta\). Every remaining transport is a unit
specialization and follows from the structural and declared unit equations.
Degree induction therefore gives \(F_{V^{tr}}(\Delta)=F_V(\Delta)\).

For an old five-cell \(z\), let \(w(z)\) count proper cut-zero \(H_L\) heads
in its unit-normalized contextual word. Then

\[
\begin{aligned}
w(1)&=0,\qquad w(z*_kz')=w(z)+w(z'),\\
w(a\,z\,c)&=w(z) &&\text{for fixed lower actions},\\
w(u)&=1,\qquad w(v)=0.
\end{aligned}
\tag{3}
\]

P's free top relations above degree four are outer-unary subdivisions and
transports; neither changes this count. Proper guarded rows are inactive
on this old free diagram. This proves well-definedness. Each counted head
has nonzero Gray top chain, so an old semantic-inner five-letter has count
zero. All old degree-five principal heads have count zero.

For every old semantic-inner six-letter \(Z\),

\[
w(s_5Z)=w(t_5Z).
\tag{4}
\]

For completeness, the positive-cut six-heads have the following counts on
their five-faces:

| Family | Count on each face |
|---|---|
| Square on five-inputs | Each five-input once |
| Unary with moving five-input | That input once; preceding inner heads contribute zero |
| Shifted \(W\) on four-inputs | Zero |
| Shifted \(H_L,H_R,K\) | The five-input once |
| Shifted \(J\) | Both five-inputs once |
| Next shifted join | Both five-inputs once |

At cut zero the only proper six-principal on the two old short homs is
\(E_{32}(x,B)\). Its Gray tensor \(x\otimes B\) is nonzero. There is no proper
short five-input or right short four-input. Thus other outer six-heads
are identities or unit-retained copies of this same Gray-positive
principal. There are no six-input globes. This proves (4), also for
semantic-inner unit instances carrying an outer head name.

Equation (4) also holds for an arbitrary old six-cell with identity Gray
image. Its contextual word has a sum of nonnegative Gray top chains. A
zero sum makes every letter's top chain zero. Apply the letter statement
and use additivity of the five-face count, or telescope under top
six-composition. Fixed five-pads add the same count to both faces.

### 2. The cone with a proper two-cell

Keep the old algebra \(C\) on vertices 0,1,2. Add vertex 3, no backward
homs, and a terminal diagonal hom there. For every old vertex \(i\), the
hom \(D(i,3)\) has the following cells:

- two global 1-cells \(g_{0,i},g_{1,i}\);
- a single nonidentity global 2-cell \(b_i:g_{0,i}\Rightarrow g_{1,i}\);
- only iterated identities in global degrees three through five;
- at the iterated five-identity on \(b_i\), six-endomorphisms \(n\in\mathbb N\);
  the iterated identities on \(1_{g_{0,i}},1_{g_{1,i}}\) have only their
  identity six-cells;
- a unique seven-cell \([n,m]:n\Rightarrow m\) for each parallel pair of
  six-cells;
- the unique cell on each parallel boundary above degree seven.

All six-compositions at a defined cut add labels. A fixed six-action adds
its label to both endpoints of a seven-cell. Seven-composition is
\([n,m];[m,r]=[n,r]\) at the top cut and addition of endpoints at lower
cuts. This is a strict omega-category in each new hom: the nontrivial
internal compositions reduce to addition in the commutative monoid
\(\mathbb N\), and seven-cells are unique at their prescribed endpoints.

An old 1-cell acts on the left by preserving \(g_j,b\), and the six-label.
For an old 1-cell \(f:i\to j\), composition with \(g_{a,j}\) is
\(g_{a,i}\). Right action of \(g_j\) on every old cell of global degree
at least two is its corresponding identity; in particular every old
six-cell has label zero after this action. These are strict structural actions. Outer
same-dimensional products are the prescribed Godement composites of the
fixed actions.

Retain every operation on \(C\). In each new hom, use the strict identity
values for every positive-cut comparison family. Through global degree
five the new outer operation values are the unique cells with the
prescribed faces.

The only nonzero proper outer six-operation is the left unary cylinder
on an old five-cell and a new two-cell. Write \(U=E_{4,1}\) at cut zero and
put

\[
U(z,b_j)=w(z),\qquad U(z,1_{g_j})=0.
\tag{5}
\]

Every other proper outer six-head has value zero. **All unit branches are
then evaluated by the declared unit recursion.** In particular a
fixed-unit raising auxiliary in the construction of \(E_{42}\) can
specialize to \(U(z,b)\) and must retain the value \(w(z)\). It is not
assigned zero.

From degree seven onward take the unique cell with the declared faces.
The next two sections verify that these declarations define a \(V^{tr}\)
algebra on all assignments.

### 3. The six-dimensional equations

Old instances hold in \(C\). New structural instances hold by addition and
the fixed actions. Every new parallel equation through degree five holds
by uniqueness. Here is the exhaustive output-degree-six check.

| Equation family | Verification |
|---|---|
| Outer-unary moving subdivision | The two costs are \(w(z_1z_2)\) and \(w(z_1)+w(z_2)\), equal by (3). |
| Outer-unary stationary subdivision | A composable two-path in a new hom uses \(b\) at most once. The number of \(b\) factors is additive, so both sides have cost \(w(z)\) times this number. |
| Outer-unary exterior and middle 1-transports | Old fixed 1-actions preserve \(w\); new fixed 1-actions preserve \(b\) and the cost. |
| Guarded basic-whiskering law for an outer unary | It decomposes a structural action or structural paste on the moving five-input. A lower fixed action preserves \(w\), and a top split adds it. The strict atomic paste carries the same active five-input(s); the remaining top principals have count zero. It does not replace a proper \(H_L\) argument by its Gray representative. |
| Shifted join and shifted \(H_L,H_R,K,J\) factorization laws | Their new-hom arguments have degree at most five and are identities. The declared unit branches have zero six-cost. |
| Mixed-principal equations | The degree-six outer mixed principals are \(E_{32},E_{23}\). Their right arguments have global degree at least three, hence are identities in a new hom. Their principal values are identities. Positive-cut cases use the strict new hom. Thus their top costs are zero. |
| Raising-auxiliary equations | Every final positive-degree argument above degree two is an identity. The fixed-unit recursion reduces both the auxiliary and its prescribed contextual atom lift to the same unary \(U(z,b)\), or to an identity. In the unary case both have cost \(w(z)\). The generic pair's moving input remains the same cell \(z\). |
| The seed \(G,H\) equations | Their unit branches retain \(E_{32}\) or \(E_{23}\), both of cost zero in a new hom. |
| Triple-principal associativity | Three positive hom degrees sum to five. Any old intermediate output-five principal is an outer unary or \(W\), and has \(w=0\). All other top heads in the equation have cost zero. A five-input with positive \(w\) has hom degree four and cannot be a leaf in such a three-positive-input degree-six equation. |
| Vertex/exterior/balancing instances | These reduce to the same unary with a transported moving input or a stationary identity, so (3) and the specified 1-actions give equal costs. |

For the basic-whiskering row, P §2's construction uses a generic moving
cell, its fixed lower action, and a strict atomic paste in that basic
arity. Each appearance of that top moving variable persists as the
argument of the corresponding unary. Extra tensor atoms come from lower
fixed inputs and have no \(H_L\) count. Thus the row uses precisely the two
structural properties in (3), not invariance of \(w\) under arbitrary
Gray equality. That stronger invariance is false by (1).

For a transport of an old head across \(g_j\), the direct value has cost
zero. After transport all right positive-degree arguments are identities
on an identity two-cell; every surviving outer unary has a stationary
identity and again has cost zero. Transports intrinsic to new homs keep
both \(b\) and its label. Proper new outer heads already end at the final
vertex. These cases also verify the additional \(Tr\) equations.

Every equation of degree at least seven is an equation between defined
parallel cells. There is exactly one seven-cell on the specified
six-boundary, and uniqueness continues at higher ranks. Hence every
such equation holds. This includes the actual-parallelism premise in
the guarded rows; equality of low tests alone is not used to infer it.
The signed constructor recursion supplies parallel faces once the
lower equations have been verified. Declared unit branches agree by
the same uniqueness, including branches retaining a nonzero unary.

### 4. Every designated target-inner letter is killed

Assign the first two summands into \(C\) by their generators and send the
last two-cell to \(b_2\). Through degree five all target semantic-inner
letters have identity values.

In degree six, every positive value comes from a unary \(U(z,b)\) or a
unit-retained copy of it with \(w(z)>0\). An old proper \(H_L\) contributes
a positive old Gray tensor. Tensoring that chain with the positive
last-edge chain gives a nonzero chain; fixed contexts preserve it.
Consequently such a six-letter is not semantic inner. Every selected
six-letter has label zero.

In degree seven, an identity is exactly the unique arrow \([n,n]\).
The possible sources of unequal six-face labels are as follows.

| Seven-head | Six-face labels |
|---|---|
| Positive-cut comparison in a new hom | Equal: the hom is strict and the prescribed head is an identity |
| Old head acted on by a final \(g_j\) | Both zero |
| Right outer unary with a moving new six-cell \(n\) | Each route inserts \(n\) once, so labels agree |
| Left outer unary on an old six-cell \(Z\) and \(b\) | \(w(s_5Z)\) and \(w(t_5Z)\) |
| Fixed-unit raising auxiliary retaining that left unary | The same two labels |
| Left-raising bridge with moving old five-cell \(v\), fixed new six-cell \(n\) | Both \(n+w(v)\) |
| Left-raising bridge with moving old six-cell \(Z\), fixed new six-cell \(n\) | \(n+w(s_5Z)\) and \(n+w(t_5Z)\) |
| Right-raising bridge with moving new six-cell \(n\) | Both \(n\) |
| Remaining mixed principals and auxiliaries | Their unit branches are identities or a previously listed branch |

Here the non-unit fixed-six-input cases require the actual bridge
recurrence; they are not unit specializations. At cut zero an output-seven
bridge has hom row index \(a=5\). A proper interior bridge can have moving
rank \(p=3\) or \(p=4\). Hemisphere restriction bounds the stored fixed
rank by five. A final fixed input of lower rank is an identity, so only
fixed hom rank five, that is a new global six-cell \(n\), needs a separate
check.

For \(p=3\), the old rank-five row carries that fixed six-cell once and
has cost \(n\). The preceding rank-four bridge is evaluated on the fixed
rank-four hemisphere, which is an identity on \(b\); its unit value is
\(U(v,b)\), of cost \(w(v)\). The two contexts in P's recurrence place
these two contributions in opposite orders. Their costs are therefore
\(n+w(v)\) and \(w(v)+n\).

For \(p=4\), the old moving input is a five-cell \(z\). Its rank-five
row carries the fixed six-cell once and the unary on \(z\) against the
fixed hom-degree-one face once. The row cost is \(n+w(z)\). The preceding
bottom bridge is the pure insertion of \(Z\) at a final vertex, of cost
zero. Taking the two layers \(z=s_5Z,t_5Z\) gives the displayed row.
Its declared Gray top, by the signed bridge formula, is the tensor of
\(Z\) with the fixed hom-degree-one face.

For right variation with a proper moving new six-cell, \(p=4\). The
construction fixes the left hom rank to two or three, so its old operand
has global degree three or four. Both old moving layers are the same
new five-identity. Their old rank-five rows have cost zero: the
fixed-unit value lies at or below global degree five. The bottom
insertion contributes \(n\) once on each route; the odd sign at
\(a=5\) swaps its order, not its multiplicity. Right variation of a
new five-cell is a unit variation. These cases exhaust the
output-seven raising indices and include arbitrary old cells of
the permitted input ranks. A fixed rank greater than five in the
unrestricted disk notation uses its chosen rank-five hemisphere,
by P's stored-operand restriction, so is the same fixed-six-input
case already checked.

For every potentially unequal row, if the original Gray image of the
head is an identity, the old top chain of \(Z\) must be zero: tensoring
with the last positive edge is injective on the nonnegative old basis
chains. Equation (4) then makes the two labels equal. The same applies
to a unit-retained auxiliary and to the proper left-raising bridge with
fixed six-input, whose Gray top is the corresponding tensor on the
retained right face. The extra fixed label \(n\) cancels from the two
face counts. Thus every designated original
inner seven-letter is an identity.

Above degree seven, parallel seven-cells are equal. Every cell on a
parallel boundary is therefore the identity on the common lower cell,
and the assertion continues inductively.

The original assignment factors through the target-only original
quotient.

#### Saturation

The same assignment extends at every stage of target-only saturation.
No new cell with target among 0,1,2 is created: there are no backward
1-cells from vertex 3, and all added relations are in homs ending
there. The old algebra remains \(C\).

The two-cell skeleton is also unchanged by target-inner relations.
Any new two-term whose model value is \(b\) has a positive contribution
from the last generating two-cell in its canonical Gray chain. Thus a
new six-letter of positive cost still requires an old five-input \(z\)
with \(w(z)>0\) and a stationary two-input with a positive last-edge
contribution. Its canonical Gray chain cannot vanish.

For a new seven-letter with unequal six-face labels, the preceding
table still applies. Its old six-input \(Z\) lies in the unchanged old
algebra. By (4), unequal counts imply a nonzero old Gray top chain.
The retained right two-face has a positive last-edge contribution,
so the canonical Gray top of the seven-letter is nonzero. Every
semantic-inner seven-letter therefore has equal labels, even when
its other arguments are newly formed target cells. Positive-cut
heads already have their strict identity values on all assignments.
Higher heads are identities as before.

These implications persist under structural pasting. Six-costs are
nonnegative and additive, while their canonical Gray top chains are sums
of nonnegative chains. A zero Gray top therefore has cost zero. At degree
seven, a zero Gray top makes each contextual summand semantic inner;
its six-face count difference is zero, and these differences telescope
under top composition and add under lower composition. Thus treating a
previous-stage cell as a named constant does not introduce an unchecked
semantic-inner case.

Consequently imposing each newly selected target-inner identity is
respected by the model. At limit stages the compatible maps agree.
The model receives the saturated target-only quotient as well.

### 5. Separation and parallelism

Take the original six-terms

\[
c=U(u,b),\qquad d=U(v,b).
\tag{6}
\]

Their whole Gray tableaux agree because those of \(u,v\) agree. By
(3) and (5), their model costs are respectively one and zero. Hence
their images are distinct in both the original-only target quotient
and its saturation.

They are parallel after target-only killing. For each last 1-face
\(g_j\), exterior transport carries the \(H_L\) factorization to the
target hom. Its bare test is \(e^1\) acted on by \(g_j\), an original
semantic-inner letter landing at vertex 3. It is an identity there.
The two transported five-sides are actually parallel, by (2) and the
parallel transport equations. Thus

\[
q(u\triangleright g_j)=q(v\triangleright g_j),\qquad j=0,1.
\tag{7}
\]

The unary boundary recursion uses the common four-faces of \(u,v\),
the same preceding unary heads, and the pure insertions of \(u\) or
\(v\) at \(g_0,g_1\). Equation (7) identifies the latter insertions, so
the two five-sources and the two five-targets of (6) agree.

Therefore the comparison on the full target hom is not injective in
degree six, even for the saturated target-only quotient of \(V^{tr}\).
The diagram has dimension four. This proof does not assert that six
is the first failure degree for \(V^{tr}\).


---

## Appendix J. The complete original-only degree-five cost model

### Statement and convention

This note uses exactly the convention that the quotient kills every contextual inner letter of the **original** free algebra `F_T(Gamma)`. It does not impose the equation saying every inner operation, including operations on newly adjoined inverse terms, is an identity.

Let

    Gamma = Sigma D^2 vee Sigma D^2,

with global degree-three generators `A: alpha_0 -> alpha_1` and `B: beta_0 -> beta_1`. The principal outer disk `W(A,B)` has global degree five. Set `M={A}` and `O_triv=Ob(Gamma)`.

For `T=V`, `T=V+left split`, and `T=V+R`, the image of `W(A,B)` in the resulting localization and original-letter quotient is **not** strictly invertible, even though its Gray image satisfies (G3). The marked input A is strictly invertible, and every original contextual inner letter is an identity.

Sections 1–6 give a model with the left split. Section 7 gives the right-split variant. In the first model the missing split prevents the correcting square `iota(B,A^-1)` from being an identity. In the second it is the oppositely ordered boundary square `iota(A^-1,B)` that remains nonidentity.

### 1. Short homs and the long globular algebra

Use three global objects 0,1,2, terminal diagonal homs, and empty backward homs.

The short hom 0->1 is the suspension of the one-object category with endomorphism group `(Z,+)`. Thus it has two global degree-one cells f_0,f_1, one proper degree-two cell alpha:f_0->f_1, and degree-three endomorphisms of alpha indexed by a in Z. Higher short cells are identities.

The short hom 1->2 is the corresponding suspension of the one-object category with endomorphism monoid `(N,+)`: its degree-two cell is beta:g_0->g_1, and its degree-three endomorphisms are indexed by b in N.

The long hom 0->2 has:

- one global degree-one cell and its unique degree-two identity;
- degree-three cells g=(a,b) in Z x N, all with that degree-two source and target;
- at each g, degree-four endomorphisms `(g;z)` with z in Z;
- between `(g;z_0)` and `(g;z_1)`, degree-five arrows `(g;z_0,z_1;n)` with n in N;
- above degree five, exactly one cell between every parallel pair, recursively.

Degree-three composition adds the pairs. Degree-four top composition adds z; lower composition adds the active pairs and the z-coordinates. Degree-five top composition is

    (g;z_0,z_1;n) ; (g;z_1,z_2;m)
       = (g;z_0,z_2;n+m).

At a lower cut the matching coordinates are retained, the active pair or z-coordinates are added, and the n-coordinates add. Thus a fixed degree-four pad adds its z-coordinate to both endpoints of a degree-five arrow and leaves n unchanged. A fixed degree-three pad changes the pair g as prescribed and leaves z and n unchanged. Identities have zero active coordinate. These operations are associative, unital, and satisfy fixed-action functoriality by integer and natural-number addition. The lower Godement operations use the prescribed order; the displayed coordinates happen to commute.

Composition of a short degree-one cell with one on the other span gives the unique long degree-one cell. Short degree-two cells and their identities map to the unique long degree-two cell. A short left three-cell a transports to (a,0); a short right three-cell b transports to (0,b). Short higher identities transport to the corresponding identities. This specifies the fixed actions across the two outer spans.

Write `a^+=max(a,0)` and `a^-=max(-a,0)`.

### 2. Operations through degree four

The outer degree-three square chi has value (0,0). The outer degree-four naturalities r,t have z-coordinate zero.

For an inner degree-four square on transported three-cells U,V put

    sigma(U,V) = b(U) a(V)^-.

For a proper outer join on a left short advance a and a right short advance b put

    h(a,b) = -a^- b.

Use the specified unit branches. The correcting square in the join factorization is `iota(B,A)`, with value `b a^-`, so

    h(A,B) ; iota(B,A) = 0 = r(A,beta).

The operation sigma is additive in its first input. Hence the full left split is satisfied. It need not be additive in its second input, and R is not asserted.

Both restricted split laws of the common base hold: a literal outer crossing has pair (0,0), so a square with such an operand has z-coordinate zero. Every low varying-whisker correction also has a literal crossing as an operand, and is therefore zero. The r,t subdivision and transport equations and the outer triple equation have zero labels. The remaining spatial balancing equations preserve a and b. The join factorization was checked above.

There are no two proper spatially composable degree-three cells in either short hom: they would require the distinct endpoints of alpha, or of beta, to coincide. Thus transported short inner squares have value zero, agreeing with the formula for sigma. This verifies the low equation table on arbitrary assignments.

### 3. Degree-five operations

For the proper outer principal W on short advances a,b, the two degree-four face labels are

    0   and   -a^- b,

respectively. The first is the route t;iota(A,B);r: the middle square has value b(A)a(B)^-=0. The second is h;t. The join-factorization correction used in the guard is the oppositely ordered square iota(B,A), whose value is a^-b. Give W the degree-five label

    kappa(a,b) = a^+ b.

Thus W is the arrow

    ((a,b); 0, -a^-b; a^+b).

If a=0 or b=0, this is the prescribed identity specialization.

Give all proper inner degree-five heads label zero. Their faces have equal z-coordinate:

- a temporal square permutes two integer z-labels;
- the two inner naturalities compare `sigma(U,V)+z` with `z+sigma(U,V)`, since a degree-four variation is an endomorphism of its three-cell;
- a shifted join compares the orders of the same integer labels.

Consequently these zero-labelled arrows are identities. For the outer auxiliary heads use their declared unit values. The short homs have no nonidentity degree-four variations, so H_L and H_R have their identity branches, while a surviving K or J is the specified contextual W. Every cut-zero unary of output degree five is an identity: either its moving short variation is an identity or its other outer span is terminal. All fixed pads retain the n-label.

### 4. Verification of the degree-five guards

The crucial test for an outer W-tile is the correcting square. Its identity guard is

    a^- b = 0.

On a tile satisfying that guard,

    kappa(a,b) = a b.

This remains true when b=0. Thus on every tile of a successful mixed-paste axiom, its nonnegative label equals its signed Gray tensor weight. The guard table requires the test for every principal mixed tile on both sides. Equal universal Gray tableaux therefore give equal sums of these labels.

The signed weight can be justified by an explicit Gray evaluation: send the left short three-cell a to a times a degree-two generator x, send the right short three-cell b to b times a degree-two generator y, send their degree-two faces to identities, and evaluate in the Gray monoid obtained from the free graded algebra on x,y with zero differential and unrestricted positive-degree cones. The coefficient of xy on a W-tile is ab; it adds under every indicated paste and is unchanged by the fixed lower pads. Generic Gray equality preserves that coefficient. On successful guards it is precisely the proposed n-label.

The remaining output-degree-five guards introduce no additional condition:

- the shifted join and its indicated unary both have identity labels;
- the H_L/H_R variation guards use the unit variation branches, so their two sides are identities;
- the K factorization with a unit variation has the same contextual W on both sides;
- a surviving J or auxiliary comparison specializes to its declared contextual W on both sides;
- a proper outer unary whiskering law would require a nonidentity short degree-four variation. With a long moving variation the adjacent outer span is terminal, so its unit branch applies;
- three-factor laws have a terminal outer span and reduce to the prescribed vertex transport, which preserves n.

These statements exhaust the actual degree-five guard table because there are only two proper outer spans and the short homs have dimension two. Above degree five the declared boundary recursion gives parallel faces, and the unique higher fillers satisfy every parallel equation. Unit branches are the unique identity fillers when the two boundaries coincide. This constructs a V-algebra and also a V+left-split algebra.

#### A projection checking arbitrary parallel degree-five equations

There is a stronger verification independent of whether the identity tests pass. Use a Gray-enriched algebra with the same short homs and long hom `nu K`, where K has zero differential, K_0=Z, K_2=Z^2, K_4=Z, and zero other positive degrees. Give K_2 the positive cone Z x N and K_4 the cone Z. Define enriched composition by the augmented positive chain map on the tensor of the two short lambda-complexes sending a left advance tensor a right vertex to the first K_2 basis element, a left vertex tensor a right advance to the second, and the pair of advances to the K_4 basis element. Vertices go to 1 and all other positive-degree pairs go to zero. The short boundaries cancel in pairs under this assignment, so it is a chain map. To obtain composition on the actual short homs, use their canonical maps to nu lambda, the lax monoidal structure of nu, and nu of this chain map; the canonical maps need not be isomorphisms. Only two proper outer spans are composable, and all further associativity conditions have unit partners.

Map the constructed target through degree five to this Gray algebra by keeping g, forgetting z, and sending a five-arrow to the signed top value

    w = n + (z_1-z_0).

The projection preserves every structural composition and fixed action. Every proper inner five-head has n=0 and equal z-faces, so it maps to an identity. On W, it gives `a^+b-a^-b=ab`, the required tensor value. Other proper outer five-heads are identities or the stipulated unit-retained contextual W, so their values are correct as well. Thus it preserves the entire operation signature through five. At fixed actual four-faces the map from n to w is injective. Every parallel equation of degree five with equal universal Gray tableaux therefore holds in the constructed target, on arbitrary assignments. This also verifies the unguarded degree-five equations.

### 5. Every original inner letter is killed

Consider the part with nonnegative left advances a, the same nonnegative right advances b, degree-four label z=0, and degree-five label ab on each principal W. On that part sigma=0, h=r=t=0, and all inner operations have their identity values. It is the image of a Gray-enriched algebra as follows.

Use the short homs `Sigma BN` and `Sigma BN`. Let the long hom be `nu K`, where K has K_0=Z, K_2=Z^2, K_4=Z, zero other positive degrees, zero differential, the identity augmentation, and coordinatewise nonnegative cones. Send the two short degree-three generators to the two degree-two basis elements of K. Enriched composition sends their tensor to the degree-four basis element, so on powers its coefficient is ab. It sends the lower crossing and unary tensor cells to identities. Explicitly, on the tensor chains: vertices go to 1; A tensor vertex and vertex tensor B go to the respective degree-two basis elements; A tensor B goes to the degree-four basis element; all remaining positive-degree basis pairs go to zero. This is an augmented positive chain map, and the lax monoidal structure of nu supplies the enriched composition. The only possible further outer compositions have terminal partners.

Map this Gray algebra into the constructed V-algebra by its displayed coordinates. It preserves operations through degree five by the formulas above. Above that degree its identities map to the unique identity fillers, so it preserves all higher operations as well.

Assign the original diagram Gamma into this nonnegative Gray algebra: send alpha_0 and alpha_1 to alpha, beta_0 and beta_1 to beta, and send A and B to the two advances of value one. Composing with the map to the V-algebra sends **every original contextual inner letter**, in every dimension, to an identity, since it already has identity value in the intermediate Gray algebra.

This argument deals with all original terms, not merely the finitely many named four-dimensional squares.

### 6. The marked generator is invertible but W is not

In the constructed target, A has value +1 in the short group Z, so its strict inverse is -1. Both original inner-letter killing and the marking M={A} are therefore respected. The universal property gives a homomorphism from the requested localized quotient to this target.

The original W(A,B) has value

    ((1,1);0,0;1).

Any candidate inverse has a natural-number label n. Its composite with W would have label 1+n, which cannot equal the identity label zero. Thus W(A,B) is not strictly invertible in the localized quotient.

Its Gray top atom is A tensor B and A is marked. Hence the Gray criterion (G3) accepts this cell. The discrepancy is caused by killing original inner instances rather than imposing the global inner-identity subtheory on the localization.

For the inverse input the crucial guard has value

    sigma(B,A^-1) = 1,

whereas `sigma(B,A)=0`. Thus the cancellation paste for `A A^-1=1` cannot use the guarded mixed subdivision: its inverse-input tile fails the identity premise.

### 7. Dependence on the split

When R is imposed, the same construction is not a model, since a->a^- is not additive. For the principal pair under discussion, R applied to A A^-1 and A^-1 A transports the old identity `iota(B,A)=1` to `iota(B,A^-1)=1`; the added pads can be removed because A is invertible. This establishes only the correcting identity test. The other W face uses `iota(A,B)`, whose identity on A^-1 instead requires the left split. Consequently the R argument alone does not establish the actual-parallelism premise of a cancellation paste. An analogous obstruction with the two marked sides reversed concerns the absent left split.

Here is a model with R. Keep the underlying cells, structural operations, pure actions, and all other assignments, but replace the degree-four formulas by

    sigma(U,V) = a(U)^- b(V),
    h(a,b) = 0.

The first formula is additive in its second input, so it satisfies R. Both common restricted splits still hold because a literal outer crossing has pair (0,0). The remaining low correction and transport equations have the same zero values. The correcting square `iota(B,A)` has value zero, so the join equation is `0+0=0`.

The W boundaries are now

    a^-b  and  0,

since the first route uses `iota(A,B)` and the second uses h. Keep the W label `a^+b`. Every inner degree-five head still has equal z-faces: a four-variation is an endomorphism of its retained three-value, so the value of sigma is unchanged by it. Hence all those heads retain their zero labels and prescribed unit values. The outer degree-five auxiliaries retain their unit-specialized W values.

The projection of §4 still preserves every operation, since the difference of W's z-faces is again `-a^-b` and therefore its signed Gray value is again `a^+b-a^-b=ab`. Injectivity at fixed faces proves every parallel degree-five equation. Unique higher fillers complete the model. The nonnegative Gray subalgebra of §5 is unchanged: for every original value a>=0 the new sigma also vanishes. Thus it kills every original inner letter, inverts A, and sends W(A,B) to the same natural-number label one. This proves the counterexample for V+R as well.

This note proves a counterexample for V and either single-split setting. It does not claim a complete all-cell criterion for the original-inner quotient, or a positive W theorem when both splits hold. A separate rank-six construction in `original-inner-rank-six-countermodel.md` gives an original-inner-quotient obstruction for the setting with both splits as well.

### Dependencies

The low table, the guard quantifier over every tile, and the unit rules are those of the supplied repository. The construction modifies the signed-strip countermodel of `invertibility-in-directed-interchange-r2-2026-11-25.md`, Researcher Response 1: the guard defect is the negative part of the signed left input, and the top label is its positive part. The coefficient identity `a^+b=ab` on a successful guard replaces that source's simpler argument that every labelled tile fails its guard.


---

## Appendix K. Actual-boundary inverse construction with both low splits

### Status and scope

This note proves a new bounded-degree result for the fixed theory
`V + left split + R`. It does not decide Q1 in every degree. It uses the
literal convention in the question: the designated equations kill original
contextual inner letters; no rule automatically kills an inner head applied
to a newly adjoined inverse.

Let Γ be any finite globular pasting diagram, let M be any set of its generating
cells, and put O_triv equal to all original objects. The set O_inv can be
arbitrary, since its original inner letters have already been killed.
Write

    L = F_(V+left split+R)(Γ)[M^-1,O_inv]/O_triv.

For every original cell c of global degree one through five:

1. equality in L is equality of its original Gray tableau;
2. strict invertibility in L is exactly the Gray criterion (G3).

The equality statement holds in every degree and for all four switch settings,
by the already proved separating-algebra argument. The new assertion here is
the degree-five sufficiency of (G3) in the setting with both splits.

In particular, if A and B are original global 3-cells on consecutive outer
intervals, then the original W(A,B) is invertible in L whenever A or B is
invertible in L. This statement differs from invertibility propagation when
the inner letters are only inverted: the equations declaring the original
inner letters to be identities are used below.

The previous degree-five countermodels show that (G3) is insufficient for
each of the other three switch settings, even with all original inner letters
killed. The previous degree-six E32 countermodel shows that this theorem
does not extend to degree six, including in the setting with both splits.

### Sources and notation

All source links in this note use repository commit
`c2cdef046006f3bc3dab12db61bed38d969599b3`.

- [P, Response 1, §§1–2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md)
  specifies the W seed, its unit values, both global-degree-four split laws,
  and the guarded comparison of mixed principal pastes.
- [T, equations (9)–(13), (20)–(21)](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md)
  specifies fixed-action transport and the two unary composition laws.
- The supplied problem's (G1), (G3), and atom-generation assertion provide
  the remaining propagation and necessity statements.
- `r4-recovered/proofs/gray-localization-equality.md` proves the equality
  statement used here, including its validity when only original inner
  letters are killed.

Products are written in diagrammatic order. A fixed action by an invertible
lower cell is an isomorphism on the corresponding category of higher cells:
its inverse is the fixed action by the inverse lower cell. This follows
directly from the structural action associativity and unit equations.

The inner global 4-square is denoted ι. Distinguish the bare squares, with only the slot-vertex actions needed to
place their operands on the two adjacent intervals:

    σ(A,B) = ι(A,B),
    τ(A,B) = ι(B,A).

The W seed uses additionally padded versions:

    b(A,B) = χ(a_0,b_0) acting on σ(A,B) on the left,
    e(A,B) = τ(A,B) acted on by χ(a_1,b_1) on the right.

The hypotheses below concern the bare σ and τ. Each is itself an original
contextual inner letter, so both are killed in L. Their identities imply
the identities for b and e by fixed-action functoriality. The converse is
not used: a χ-flank need not be invertible, so its cancellation would be
invalid. Both operand orders are required throughout.

### 1. Vanishing extends to an inverse argument

#### Lemma 1

In an algebra with both degree-four split laws, suppose A is a strictly
invertible global 3-cell and B is another global 3-cell in interchange
position. Suppose that the two bare squares ι(A,B) and ι(B,A), with
only their slot-vertex actions and no extra χ-flanks, are identities. Then ι(A^-1,B) and ι(B,A^-1), with their dictated placements,
are identities.

#### Proof

Apply the left split to ι(AA^-1,B). Its direct value is the identity because
AA^-1 is an identity input. Its expanded value is a paste of a fixed action
on ι(A,B) and a fixed action on ι(A^-1,B). The former factor is an identity
by hypothesis. Therefore the latter fixed action on ι(A^-1,B) is an
identity. The action to be removed is an action by A, together with the
stationary identities and the specified fixed flanks. The structural action
by A^-1 removes the action by A. This gives ι(A^-1,B)=1 at its actual
boundary. The same argument with A^-1A checks the reverse placement.

Apply the right split to ι(B,AA^-1). The direct value and the factor involving
ι(B,A) are identities. Remove the remaining fixed action by A using A^-1.
This gives ι(B,A^-1)=1. Again A^-1A gives the reverse placement.

The symmetric statement for inversion of B follows by exchanging the roles
of the two arguments and the two split laws. No higher split law is used. ∎

For original A,B in L, the hypotheses about both bare squares hold: each
is an original contextual inner letter, independently of its χ-padded
version in the W seed. Thus
Lemma 1 applies even when A^-1 is a new localized term.

### 2. The typed mixed square and the two permitted subdivisions

Let A:a_0→a_1 and B:b_0→b_1 be global 3-cells. Put
C_ij=χ(a_i,b_j). The six global 3-histories in P's seed are, with every
1-action on the letters understood exactly as in T equation (5),

    BCA = (B a_0) C_01 (A b_1),
    CBA = C_00 (a_0 B) (A b_1),
    CAB = C_00 (A b_0) (a_1 B),
    ACB = (b_0 A) C_10 (a_1 B),
    ABC = (b_0 A) (B a_1) C_11,
    BAC = (B a_0) (b_1 A) C_11.

Here concatenation is global 3-composition. In particular these expressions
retain the actual boundary layers of C; the three-letter abbreviations do
not identify different values of χ.

The b-square has boundary CBA→CAB, and the e-square has boundary ABC→BAC.
When σ=τ=1, their padded versions b,e are identities, so respectively
CBA=CAB and ABC=BAC. The W seed `abc ==> hf`
then has the following two global 4-paths as its faces:

    P = [ε | t(a_0,B) | A b_1]
        · [ε | r(A,b_0) | a_1 B],

    Q = [B a_0 | r(A,b_1) | ε]
        · [b_0 A | t(a_1,B) | ε].                 (1)

The first path is defined using CBA=CAB. The second is defined using
ABC=BAC and the join equation `h e = [B a_0 | r(A,b_1) | ε]`.
Both paths run from BCA to ACB. This is the required actual typing check
for the reduced W square; it is independent of equality of Gray tableaux.

For the following path calculations write

    R_j(A) = r(A,b_j),     T_i(B) = t(a_i,B),

always with the unique flanks from (1) and its displayed composites. Thus
(1) is abbreviated as

    W(A,B): T_0(B) R_0(A)  ==>  R_1(A) T_1(B).    (2)

This notation moves no action across a head. It records the four specific
placed arrows just displayed in (1).

#### Subdivision of A

Take A_1:a_0→a_1 and A_2:a_1→a_2. Suppose both bare square orders with B are
identities for A_1,A_2. The two split laws make the same true for A_1A_2.
After those identity equations and the join equations are used, equation
(10) expands the source and target of W(A_1A_2,B) into the first and last
of these three global 4-paths:

    P_0 = T_0(B) R_0(A_1) R_0(A_2),
    P_1 = R_1(A_1) T_1(B) R_0(A_2),
    P_2 = R_1(A_1) R_1(A_2) T_2(B).               (3)

The first step P_0⇒P_1 is W(A_1,B) acted on on the right by R_0(A_2).
The second P_1⇒P_2 is W(A_2,B) acted on on the left by R_1(A_1).
For example, the three r-pieces in (3) carry exactly equation (10)'s
suffix A_2 b_j or prefix b_j A_1. The equalities CBA=CAB put B after the
appropriate A-piece on the upper route; ABC=BAC puts B before it on the
lower route. Consequently each consecutive pair in (3) has matching actual
3-boundary. No exchange of two proper 4-cells is used in this calculation.

The direct W and this two-step paste have equal universal Gray tableaux by
the tensor composition identity. P's mixed-paste guard is U of the placed
square ι(B,A_i) for each displayed W, including the direct term with
A_1A_2. Those are identities by hypothesis and the right split. The explicit
calculation (3) establishes the separate parallelism test. The guarded law
therefore gives

    W(A_1A_2,B)
      = (W(A_1,B) acted on by R_0(A_2))
        followed by (R_1(A_1) acting on W(A_2,B)).  (4)

#### Subdivision of B

Take B_1:b_0→b_1 and B_2:b_1→b_2. Suppose both bare square orders with A are
identities for B_1,B_2. Now equation (11), including its reverse order on
the varying side, gives these three actual global 4-paths:

    Q_0 = T_0(B_2) T_0(B_1) R_0(A),
    Q_1 = T_0(B_2) R_1(A) T_1(B_1),
    Q_2 = R_2(A) T_1(B_2) T_1(B_1).              (5)

The first step is T_0(B_2) acting on W(A,B_1); the second is W(A,B_2)
acted on by T_1(B_1). The prefixes B_1 a_i and suffixes a_i B_2 of the
T-pieces are exactly the prefixes and suffixes in equation (11).
The same b/e identities verify their attachments. Thus the first and last
paths in (5) are the actual boundaries of W(A,B_1B_2).

The universal Gray tableaux agree. The correcting-square guards for the
three W terms hold by hypothesis and the left split. The calculation (5)
checks actual parallelism. Hence

    W(A,B_1B_2)
      = (T_0(B_2) acting on W(A,B_1))
        followed by (W(A,B_2) acted on by T_1(B_1)). (6)

Equations (4) and (6) have been proved only on the inputs satisfying the
stated identity hypotheses. Neither is being added as an unguarded W law.

### 3. Explicit inverses, including both levels of fixed action

Use the notation from (1) and give its four placed global 4-arrows names:

    a = [ε | T_0(B) | A b_1],
    c = [ε | R_0(A) | a_1 B],
    h = [B a_0 | R_1(A) | ε],
    f = [b_0 A | T_1(B) | ε].

Thus W=W(A,B) has global 4-source P=ac and global 4-target Q=hf.
Two kinds of fixed action occur below and must be distinguished:

- `F_3(p,Z,q)` is fixed global-3 action on a global-4 or global-5 cell Z;
- `F_4(u,Z,v)` is fixed global-4 action on a global-5 cell Z.

Every displayed action has the lower-face match given by (1). An identity
flank is omitted only when its boundary is specified by the other terms.

#### The transported inverses of the outer unaries

If Abar=A^-1, the inverse of the unplaced global 4-unary r(A,b_j) is

    R_j^inv = F_3(b_j A, r(Abar,b_j), A b_j).     (7)

For example its source is

    (b_j A) C_1j (Abar b_j)(A b_j) = (b_j A) C_1j,

and its target is

    (b_j A)(b_j Abar) C_0j (A b_j) = C_0j (A b_j).

Equation (10) on AAbar and Abar A proves both cancellation equations.
The flanks in (7) are essential: the raw r(Abar,b_j) has a different
boundary. Consequently c^-1 is R_0^inv with suffix a_1 B, while h^-1
is R_1^inv with prefix B a_0.

If Bbar=B^-1, the inverse of the unplaced unary t(a_i,B) is

    T_i^inv = F_3(B a_i, t(a_i,Bbar), a_i B).     (8)

Its source and target are respectively

    (B a_i)(Bbar a_i) C_i0 (a_i B) = C_i0 (a_i B),
    (B a_i) C_i1 (a_i Bbar)(a_i B) = (B a_i) C_i1.

Equation (11) on BBbar and Bbar B proves its two cancellations.
Thus a^-1 is T_0^inv with suffix A b_1, and f^-1 is T_1^inv with
prefix b_0 A.

#### Lemma 2

Let A,B be original global 3-cells in L. If A or B is invertible in L,
then W(A,B) is invertible in L.

#### Proof when A is invertible

The original bare σ(A,B) and τ(A,B) are identities. Lemma 1 gives the
same statement for Abar; their W-padded versions b,e are consequently
identities as well. Thus the subdivisions of §2 apply to AAbar and Abar A.

First apply the following global-3 actions to the new mixed cell:

    Z_A = F_3(b_0 A, W(Abar,B), A b_1).          (9)

Its actual global 4-faces are

    source_4(Z_A) = f c^-1,
    target_4(Z_A) = h^-1 a.                     (10)

Here is the check. The source of W(Abar,B) is the paste of t(a_1,B)
followed by r(Abar,b_0), with the flanks in (1). After (9), its first
piece is f because (Abar b_1)(A b_1)=1. Its second piece becomes c^-1
using

    (a_0 B)(A b_1) = (A b_0)(a_1 B),

which is the equation supplied directly by the bare σ(A,B)=1. The target of W(Abar,B)
is the paste of r(Abar,b_1) followed by t(a_0,B). Its first transported
piece is h^-1 using

    (b_0 A)(B a_1) = (B a_0)(b_1 A),

which is supplied directly by the bare τ(A,B)=1. Its second transported piece is a because
(b_0 A)(b_0 Abar)=1. The inverses are exactly (7), with their additional
B-flanks. This proves (10) with actual boundaries.

Now set

    v_A = F_4(h,Z_A,c).                         (11)

Equations (10) and the unary cancellations give

    source_4(v_A) = h f c^-1 c = h f = Q,
    target_4(v_A) = h h^-1 a c = a c = P.

For the cancellation W v_A, take the applicable mixed subdivision for
AAbar from §2. Its direct term W(AAbar,B)=W(1,B) is the identity on
t(a_0,B). First act on this equation in global degree three on the right
by A b_1. Its direct term is now the identity on a. Then act in global
degree four on the right by c. The direct term is the identity on P=ac.
On the expanded side, formula (10) and the cancellations (7) give exactly
W followed by F_4(h,Z_A,c). Hence

    W v_A = 1_P.

For the other cancellation, take the subdivision for Abar A. Its direct
term is the identity on t(a_1,B). First act in global degree three on
the left by b_0 A, giving the identity on f. Then act in global degree
four on the left by h. The expanded side is v_A followed by W, so

    v_A W = 1_Q.

#### Proof when B is invertible

Use Bbar=B^-1. Lemma 1 in its symmetric form gives both identity squares
for Bbar, so the two right-input subdivisions in §2 apply.

Define the global-3 transport

    Z_B = F_3(B a_0, W(A,Bbar), a_1 B).          (12)

Its actual global 4-faces are

    source_4(Z_B) = a^-1 h,
    target_4(Z_B) = c f^-1.                     (13)

Indeed the first source piece is the transported t(a_0,Bbar). Its
suffix A b_0 a_1 B is a_0 B A b_1 by the bare σ(A,B)=1, so (8) identifies it
with a^-1. The second source piece is h, since (a_1 Bbar)(a_1 B)=1.
The first target piece is c, since (B a_0)(Bbar a_0)=1. The final target
piece is f^-1: the bare τ(A,B)=1 replaces the prefix B a_0 b_1 A by b_0 A B a_1,
then (8) applies to t(a_1,Bbar).

Set

    v_B = F_4(a,Z_B,f).                         (14)

Its two 4-faces are

    source_4(v_B) = a a^-1 h f = h f = Q,
    target_4(v_B) = a c f^-1 f = a c = P.

For W v_B, use the subdivision for BBbar, whose direct term W(A,1) is
the identity on r(A,b_0). First act in global degree three on the right
by a_1 B, giving the identity on c. Then act in global degree four on
the left by a, giving the identity on P=ac. Using (13), (8), and the
right-variation order in (5), the expanded side is W v_B.

For v_B W, use the subdivision for Bbar B. Its direct term is the
identity on r(A,b_1). First act in global degree three on the left by
B a_0, giving the identity on h. Then act in global degree four on the
right by f, giving the identity on Q=hf. The expanded side is v_B W.
Thus

    W v_B=1_P,   v_B W=1_Q.

This proves strict two-sided invertibility in both cases. ∎

### 4. Reduction of all original degree-five queries to atoms

The map from the original free algebra to L kills all original inner
letters. It consequently factors through the original Gray quotient.
Steiner atom generation therefore expresses the image of every original
cell as a paste of contextual lifts of the top basis tensors in its Gray
tableau. Top coefficients are nonnegative before localization.

For a global 5-cell the total tensor hom degree is four. Apart from zero-
degree factors, its positive factor degrees have one of the following
forms:

| Positive factor degrees | Required propagation argument |
|---|---|
| 4 | The corresponding generating 5-cell is marked. |
| 3,1 or 1,3 | An outer unary; (G1) gives propagation from either positive factor. |
| 2,2 | Lemma 2. |
| A permutation of 2,1,1 | Choose a bracketing having no two degree-at-least-two children on the marked leaf's path; then (G1) applies. |
| 1,1,1,1 | The same bracketing choice and (G1). |

Zero-degree factors are inserted by fixed vertex actions; these actions
preserve strict invertibility. Every contextual fixed action preserves a strict
inverse. Every chronological paste of strict isomorphisms is a strict
isomorphism.

For each row, (G3) asserts precisely that at least one of the positive
generating factors is marked. The table proves sufficiency for every top
basis tensor, hence for their entire paste. For degrees one through four, the
same table with smaller total hom degree has no 2,2 case; the existing
outer-unary and generator propagation arguments suffice.

Necessity is exactly (G3)'s separating Gray algebra, which is a model of
L because all of its inner operations are identities. Global degree one
uses (G3)'s separate generator-path condition. This proves the theorem.

### 5. Remaining limitation

The proof relies on the fact that the first mixed tensor with two positive
factors of degree at least two is W=E22. Its 4-boundaries use the two
degree-four squares controlled by the two available split laws.

At E32 in global degree six, a new N_L head on a marked 4-cell's inverse
can have nonidentity value. Both degree-four split laws leave that value
unconstrained. The rank-six countermodel in the recovered report satisfies
both split laws, kills every original inner letter, inverts the marked
4-generator, and sends the original E32 to a nonunit. Thus the argument
cannot be iterated simply by replacing W with the next principal.


---

## Appendix L. The complete original-only degree-six cost model

### Claim and scope

For every switch set S, take

    Gamma = Sigma D^3 vee Sigma D^2,

with global degree-four left generator x and global degree-three right generator B. Mark x and kill every contextual inner letter of the original free algebra. The original principal E_32(x,B), of global degree six, is not strictly invertible in this localized quotient, although its Gray atom has the marked factor x.

The quotient here imposes identities on the inner letters of the original free algebra. It does not impose the universally quantified inner-identity equations on operations applied to subsequently adjoined inverse terms.

The following target works with both degree-four splits, hence with all four switch settings. It also isolates the role of the actual-parallelism premise in the mixed-paste laws.

### 1. Underlying cells and compositions

There are three global objects 0,1,2, terminal diagonal homs, and empty backward homs.

The short hom 0->1 is Sigma^2 BZ. More explicitly, it has two global degree-one cells f_0,f_1, two degree-two cells alpha_0,alpha_1:f_0->f_1, one proper degree-three cell A:alpha_0->alpha_1, and degree-four endomorphisms of A indexed by k in Z. All higher short cells are identities. Composing the degree-four cells adds k. The short hom 1->2 is Sigma BN: two degree-one cells, one proper degree-two cell beta between them, and degree-three endomorphisms of beta indexed by b in N. Its higher cells are identities.

The long hom 0->2 has one degree-one cell and one degree-two cell, its identity. Its remaining cells are:

- degree three: g=(a,b) in N^2;
- degree four: endomorphisms of each g labelled k in Z;
- degree five: endomorphisms of each (g,k) labelled z in Z;
- degree six: arrows between any two degree-five cells (g,k,z_0),(g,k,z_1), labelled n in N;
- above degree six: one cell between each parallel pair, recursively.

At every cut, composition retains matching lower coordinates and adds the active coordinates. In particular, top degree-six composition is

    (g,k;z_0,z_1;n) ; (g,k;z_1,z_2;m)
      = (g,k;z_0,z_2;n+m).

Fixed degree-five padding adds its z-label to both displayed endpoints and keeps n. Fixed degree-four padding adds its k-label to the retained k. Lower padding changes the retained lower coordinates and keeps z,n. Identities have zero active coordinate. Associativity, units, and fixed-action functoriality follow directly from addition.

Pure actions send A to (1,0), the right three-cell b to (0,b), and a left four-cell k to the long four-cell k at (1,0). Short degree-two cells go to the long degree-two identity. All other transported short cells are the prescribed identities. Fixed outer actions with a diagonal partner are the unit actions.

Write k^- = max(-k,0) and k^+ = max(k,0).

### 2. Operations through degree five

Every global degree-three crossing has value (0,0). All global degree-four crossings, naturalities, and joins have k-label zero. Both unrestricted degree-four split laws hold.

The proper inner degree-five unary operations on a four-cell X with k-label k and a spatially adjacent three-cell G have values

    N_L(X,G) = b(G) k^-,
    N_R(G,X) = 0.

Here b(G) is the second coordinate of the long three-cell. Every degree-five positional square on two four-cells has z-label zero.

The shifted join in global degree five is

    h_1(X,Y) = b(s_3 Y) k(X)^-.

It equals N_L(X,s_3Y), and s_3Y=t_3Y in the long hom. This value is required by the shifted-join guard, since its correcting positional square has label zero. When Y is an identity it is exactly the declared unary specialization; when X is an identity it is zero.

On the two proper outer spans, all output-degree-five heads W,H_L,K,J have z-label zero. The right span has no proper degree-four variation, so H_R and the right-variation branches take their identity values. Every output-degree-five outer unary is zero: either its moving short variation is the left k, whose chosen outer unary value is zero, or it is an identity; a long moving input has a diagonal outer partner.

Use the prescribed unit branches throughout. On short homs, inner heads have identity values: no two proper relevant short cells are spatially composable. Exterior transport preserves all displayed labels.

#### Verification through degree five

The low equation table through four has only zero operation labels; its varying-whisker corrections and restricted splits are zero as well. Both full degree-four splits therefore hold.

All cut-zero unary subdivisions and transports in degree five have zero labels. A nontrivial intrinsic spatial whiskering of the proper short four-cell k by another proper short lower cell is impossible: each proper lower cell traverses its unique suspension interval, whose endpoints are distinct. Thus the output-degree-five outer-unary whiskering comparisons reduce to these zero values or the declared unit branches. If the moving cell lies in the long hom, the other outer span is diagonal and the comparison is again its unit branch.

For the guarded H_L factorization, the correcting square is e=iota(B,A). Its variation with respect to x is N_R(B,x)=0. Hence the factorization assigns H_L=0. The middle square b in the abc boundary word is instead iota(A,B), so its variation is N_L(x,B); these two orders must not be conflated. The K factorization uses positional exchange with an outer degree-four unary of label zero, so its exchange is zero and both sides have the same zero W. The surviving J branches have the same value as K or W. All output-degree-five mixed principals W are zero. The shifted-join equation is exactly the displayed definition of h_1. Three-factor laws have a diagonal outer span and reduce to vertex transport or unit specialization. These are the degree-five rows of the presentation's guard table.

### 3. Degree-six operations

For a left short four-cell k and a right short three-cell b, the two degree-five boundaries of E_32 are

    0  and  b k^-.

Indeed the first route W;f_x;H_L has zero label. The second route c_x;b_x;K has only b_x=N_L(x,B) nonzero. Give E_32 the degree-six value

    E_32(k,b) = ((1,b),k;0,b k^-;b k^+).

The retained lower coordinates are those determined by the pure insertions; the displayed (1,b),k apply to the proper pair, and unit branches use their actual lower coordinates. The important data are the two z-boundaries and n-label. When k=0 or b=0, the value is the prescribed identity.

All other degree-six heads have n-label zero, except unit specializations that retain the just specified contextual E_32. In particular the G auxiliary in the double-variation table, when the right variation is an identity, is the prescribed E_32 and retains its label.

Here is an exhaustive check of the proper inner degree-six heads. It also proves that the zero assignments have their declared boundaries:

- A square on degree-five labels compares their two additive orders, which agree.
- A unary on a degree-five variation preserves its degree-four k and degree-three g boundaries. It therefore compares z+b(G)k^- with b(G)k^-+z, or two zero-operation translates of z.
- A square at the intervening cut uses the zero degree-five positional square and again compares the two additive orders.
- An inner W on degree-four X,Y has one nonzero unary boundary N_L(X,s_3Y). Its shifted-join boundary h_1(X,Y) has exactly that value. The other unary and positional contributions are zero.
- For the shifted H_L,H_R,K,J, a degree-five variation leaves k and g fixed. Their routes are permutations of the same z-labels together with the single term b(s_3Y)k(X)^-. Thus their total z-labels agree. Their unit branches agree with the preceding unary, join, and W assignments.
- The next shifted join has a zero correcting square and a zero preceding unary, so its value is zero.

On the two proper outer spans, E_32 is the only proper principal of degree six with two positive nonidentity arguments. Other outer principals have a short identity variation and use their unit values. Outer unary output-degree-six moving arguments are short identities. The other outer degree-six auxiliaries either have such a unit moving variation or retain the contextual E_32 already assigned above. This follows directly from the (3,2),(2,3),(3,3) seed unit table: the right short hom has no proper degree-four cell and the left short hom has no proper degree-five cell.

### 4. A projection verifies every parallel degree-six equation

Use the same short homs in a Gray-enriched algebra. Its long hom is nu K, with zero differential and

    K_0 = Z,
    K_2 = Z^2,
    K_3 = Z,
    K_5 = Z,

and zero in the other positive degrees. The augmentation is the identity on K_0. Use N in degree zero, N^2 in degree two, and all of Z as the positive cones in degrees three and five.

Enriched composition is induced by the following augmented positive chain map from the tensor of the two short chain complexes lambda C and lambda D. Vertices go to 1. A tensor a right vertex goes to the first K_2 basis element; a left vertex tensor B goes to the second. The left generator x tensor a right vertex goes to the K_3 basis element. The pair x tensor B goes to the K_5 basis element. All remaining positive-degree pairs, including A tensor B, go to zero. The pairs are extended linearly, so signed x-value k and right B-value b give top value kb. This is a chain map: all surviving output differentials are zero; the two images selected by a short boundary agree, while each remaining boundary has zero image. Formally use the canonical functors C->nu lambda C and D->nu lambda D, then the lax monoidal map of nu, and then nu of the displayed chain map. No identification of a short hom with nu of its chain complex is needed. There are only two proper composable outer spans, so further enriched associativity only has unit partners.

Define a projection from the displayed target through degree six into this Gray algebra by retaining g,k, forgetting z, and sending a degree-six arrow to signed top value

    w = n - (z_1-z_0).

It preserves all compositions and fixed actions. The operations through five have their specified Gray images. Every proper inner degree-six head has n=0 and z_1=z_0, so it has its identity Gray image. On the principal pair,

    b k^+ - b k^- = bk,

which is exactly the required Gray image of E_32; the unit-retained auxiliaries have the same property. Thus this is a homomorphism of the operation signatures through degree six into the Gray algebra.

For fixed actual degree-five source and target, the map n -> n-(z_1-z_0) is injective. Consequently any two parallel degree-six terms with equal universal Gray tableaux are equal in the target. This proves every guarded mixed-paste, auxiliary, unary-whiskering, and associativity equation in degree six, including equations on arbitrary long-hom assignments. It also proves the unguarded degree-six equations, whose Gray images agree. There is no need to infer parallelism from a low-dimensional guard; actual parallelism is used explicitly in the injection argument.

Above six, take the unique filler for each prescribed parallel boundary. Every higher parallel equation then holds by uniqueness; the unit branches have the unique identity value. Together with the verification through five, this gives a V+both-splits algebra.

### 5. Every original inner letter maps to an identity

Replace the left short group Z by N. In the Gray algebra of the preceding section, replace the degree-three and degree-five positive cones by N. Map this nonnegative Gray algebra into the constructed target by keeping g,k and its degree-six top value n, and setting every z-coordinate to zero.

This preserves operations: k>=0 makes k^-=0, so N_L and h_1 are identities, and E_32 has n=bk and identical zero z-boundaries. The other operations were assigned their strict Gray values on this part. Above degree six there are only identities in this Gray algebra, which map to the unique identity fillers. Hence it is a homomorphism of V+both-splits algebras.

Assign Gamma to this nonnegative Gray algebra by sending the two degree-three faces of its left four-generator to A, sending x to k=1, and sending B to b=1. The lower boundary generators map to the displayed suspension cells. The composite assignment into the constructed target therefore sends every original contextual inner letter, in every degree, to an identity. It sends x to the invertible left short four-cell +1, whose inverse is -1.

The universal property supplies a homomorphism from the requested localized quotient to this target. Its original E_32(x,B) has degree-six label n=1 and both z-boundaries zero. A composable reverse has n>=0, so either cancellation composite has n>=1 and cannot be an identity. Thus E_32(x,B) is not strictly invertible.

### 6. Why the low guards do not prove invertibility

All degree-four inner squares are identities in this target, including those on inverse inputs. In particular both split switches and every rank-four mixed guard hold. But the new inverse-input inner unary has

    N_L(x^-1,B) = 1,

whereas the original N_L(x,B) is zero. Hence E_32(x^-1,B) has different degree-five boundaries from the boundary-reversed original E_32. A putative Gray cancellation pasting diagram is not automatically a parallel pair of terms in this target. The presentation explicitly requires actual parallelism as well as the lower identity tests.

This shows that both global degree-four split laws do not close the gap between killing original inner letters and imposing the whole Gray subtheory after localization.

### Source dependence

The operation and guard checks use the exact tables in `cattexp_sources/directed-interchange-all-degree-presentation-2026-11-22.md`, sections 1 and 2: in particular the E_32 routes, the order of the b and e squares, the shifted-join law, the H_L and K guards, the degree-four-only scope of the two switches, and actual parallelism on every assignment.


---

## Appendix M. Retained low-degree transport directedness proof

### 3. No reverse elementary interchanger

Positivity alone would only exclude strict inverses. The following argument
checks the stronger directedness requirement.

#### Output degrees at most four

Through degree three `Tr` adds no new equation. In degree four the only new
proper top equations are the exterior transports of `h`; the other proper
heads already have their transports. Consequently the collection of
degree-four terms and their degree-three attaching faces is unchanged.
Identifying parallel degree-four terms cannot create a new degree-four term
with reversed degree-three boundary. The original directedness proof applies.

#### Output degree five

The degree-five proof for the completed split theory in r5, Responses 24–33,
uses the following data of degree-four paths:

* the names and chronological orders of their degree-three atomic events;
* the source and target histories of each active degree-four step, with its
  spatial window and fixed degree-three prefix and suffix;
* the Gray degree-four chain and its restrictions to the retained strands;
* incidence and order tests on those event names, and the multiplicities of
  the chosen early and late marks.

For example the final eight-strand score in Response 33 asks whether a named
early event belongs to the fixed degree-three prefix of a later step, or
precedes the marked event in the left history of a later inner product. It
then sums these tests with the projected early and late multiplicities.

For each newly imposed fourth-degree equation

    p · h(A,B) = h(p · A,B),
    h(A,B) · q = h(A,B · q),

both sides have exactly the same data in this list. A fixed global 1-path
contributes no degree-three event. The two terms have the same active
histories and the same event order in each operand. The exterior 1-path is
not a degree-three prefix or suffix and contributes no marked unit. Their
Gray chains, including all strand restrictions, are equal. Thus every
separation predicate and every score used in the complete degree-five proof
is invariant under the new equations.

This invariance also handles new compositions caused by the fourth-degree
identifications. Every degree-four value has an old term representative,
because no lower attaching equality changed. Every degree-five head and
fixed context consequently has an old representative with the same
degree-three typing data. A new degree-five path is a list of such old
directed steps, whose intermediate fourth-degree terms may be identified by
the new `h` transports. The original predicates are preserved along each
step and across each new identification, whereas the designated elementary
rectangle strictly changes its separating score. A reverse remains
impossible.

The argument is stated for the completed split theory because its
degree-five proof covers all the cases. The map from `Vtr` to that theory
with the same transports preserves the positive grades of §1, so it sends
proper active inputs to proper active inputs. It therefore reflects this
nonexistence of a reverse for `Vtr`.

#### Output degrees at least six

Use the window argument of r5, Response 8, with the seed and raising checks
of Responses 9–12. For a degree-`d` path, `d>=5`, its windows are intervals
in the conserved `m_(d-1)` length of its immediate source. A transport pair
identifies one head under an exterior 1-action with that head on transported
operands. The two records have equal transported immediate sources in the
already constructed lower `Vtr` skeleton, the identical window endpoints,
and the identical proper status. Hence
transport preserves the ordered list of windows, including in arbitrary
higher fixed contexts.

The previously checked unary subdivisions remain the only equations that
subdivide this list. Their bidirectional separation check is unchanged.
Unlike the degree-five argument, this does not require old representatives
for newly typed higher inputs. The window calculation applies directly to
each new instance, using its positive and conserved lower row grades.
Every non-exchange proper higher head has source windows covering its active
interval, with the overlaps checked in the seed and raising tables. Section
1 preserves the positive lengths of those overlaps. Each such step stays
entirely on one side of a chosen temporal cut whenever its source is
separated. An elementary exchange puts the earlier interval's updates first.
Thus the persistent early-before-late pair created by the designated
rectangle cannot disappear. Added transport equations cannot erase it,
because they preserve the complete window list.

This proves the no-reverse statement for adjacent rectangles. Godement
expansion reduces any lower-cut rectangle to an adjacent one; the fixed
actions preserve the proper active inputs by §1. Requirement 3 follows in
every degree.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial.** (Cyl-Split) is false. Admissibility of every transport closure and the all-object saturation theorem hold. Q1 and Q2 for arbitrary selectors are open.

- *Scripts.* The evidence zip is in `tools/researcher-checks/free-model-invertibility-r5-followup-evidence.zip`. I extracted it to a fresh directory, copied it to a separate run directory, and ran three scripts with `python3 -B` from the run directory. `proofs-r7/verify_cylinder_split.py` (the finite cylinder witness and its costs), `proofs-r6/verify_fixed_v_commutator.py` (the groupoid commutator obstruction, `commutator_nonidentity: true`) and `verify_package.py` (all digests, both certificates recomputed) all exit 0. The all-degree receiving algebra and the admissibility arguments are paper proofs. The package includes independent audits (`proofs-r7/*audit*.md`).
- *Part A: (Cyl-Split) fails in degree 5, the first possible degree.* I checked the setup by hand:
  - The diagram is Δ = Σ(Σ[2] ∨ Σ[1]), extended by λ : g₀ ⇒ g₁ from 1 to 2, with O_split = {2}.
  - u = I(F₁F₂, G) and v = v₁v₂ are the two sides of the left split at cut 1. They have the same boundary H₀ → H₂ and land at object 1, which is not selected.
  - c = E_{3,1}(u, λ) and d = E_{3,1}(v, λ) are parallel because u ▷ g_j = v ▷ g_j, by exterior transport and then the selected split at 2.
  - The separating invariant counts proper inner four-heads in the old hom: w(u) = 1 and w(v) = 2.
  I did not re-derive the all-degree receiving algebra. I read its construction (§4, unique fillers on parallel boundaries; §5's equation checks) and the independent audit. The same failure holds with left laws only, with both, and after adding exterior transport. A reflected example covers right laws only. The response notes (§8) that selecting the split at u's own target 1 would make c = d by congruence. So the failure is exactly transport from a law selected only at the later target, which is the (Cyl-Split) of `object-marks.md` §10.
- *Consequence for S48(c).* Under the instance reading (I), the edge-component step of the limit clause `lim-spl` needed (Cyl-Split). That route is now closed. `lim-spl` itself is not refuted: the countermodel is not shown to be a lax limit. But it can no longer be derived under (I). Under the congruence reading (II), `lim-spl` holds but `ord` ⇒ `split` is open. The decision belongs to the split-marks thread.
- *Part B.* V + Split(O) + Tr is admissible in every degree, for every selector O, with decidable unmarked equality and reachability (charge invariance as in the inner-split answer). All-object identity saturation is exactly the marked Gray localization, for both theories (Appendix G; this confirms r4 Part A). The target-only degree-six obstruction survives every split selector disjoint from the final target, and survives saturation.
- *Part C.* Adding Split at an identity-selected object is **not** redundant for the original-only quotient: a degree-5 W on ΣD² ∨ ΣD² changes from non-invertible to invertible. It **is** redundant under saturated identity selection. This bears on `design-decisions.md` §12 (ORPH), which treats split instances at `ord` objects as consequences of /O_ord. That holds because the kernel's `ord` semantics is the saturated one (`ord-recovers-two-tier.md` §7). It would be false for the original-only quotient. Also, the complete split family plus killing all original inner letters still fails the Gray invertibility test in degree 6.
- *Part D.* Equality and strict invertibility are uniformly recursively enumerable in every presentation, saturated included. So a non-r.e. instance is impossible, and a decision procedure needs only a co-r.e. half.
- *Part F (open).* Q1 and Q2 for arbitrary selectors have no algorithm and no native undecidability reduction. One proof method is ruled out: in the empty-split subfamily with original inner inversion, the localized commutator C = XYX⁻¹Y⁻¹ of two inner four-loops is not an identity, but there is an invertible five-cell 1 → C. The reduction of guarded equations to their free unit specializations therefore no longer applies after localization. The earlier monoid reduction needs extra unconditional equations, so it does not prove undecidability of the fixed theory.

No follow-up prompt is written here. Whether another E15(a) decidability round is warranted, given that the kernel uses a sound sub-procedure for the mixed row, is up to ORPH (owner of E15(a)). S48(c) goes to the split-marks thread.
