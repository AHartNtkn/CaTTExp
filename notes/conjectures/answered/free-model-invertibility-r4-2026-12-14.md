# Equality and invertibility in localizations and quotients of the least free higher category with directed interchange on pasting diagrams

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations (Researcher Responses 1–34); the convention (K15) is stated in its §2 ("What is already known").*
- *[r6] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r6-2026-11-20.md>: §2, items (K47)–(K50) (requirements 1–5 for T₁₂, summarizing [r5]).*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[r9] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md>: Researcher Responses 2–5 (the laws visible on pasting diagrams).*
- *[r10] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md>: Researcher Responses 1–3 (letters, decidability).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (the constructors, the relation table and its guards).*
- *[T] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md>: Researcher Response, §2 "The equations through dimension 4" (the numbered equations (7)–(21) used in [P]).*

- *[Q] <https://github.com/AHartNtkn/CaTTExp/blob/2416fe8c9d4b2a2aae72481cecad11a8b18e9bdc/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md>: the previous round of this problem (four theories V + S) and Researcher Response 1 (revision 5), whose results are summarized in §1 as (Q3), (Q4), (G3-sharp), (E).*

**What we are asking for.** Take the least admissible theory **V** (no split laws). For a finite pasting diagram Γ, a set M of its generators, and two sets O_inv, O_triv of its objects, form the algebra F_V(Γ)[M⁻¹, O_inv]/O_triv: the free V-algebra on Γ with the generators of M made invertible, every inner letter landing in an object of O_inv made invertible, and every inner letter landing in an object of O_triv set equal to an identity. We ask whether **equality of cells** and **invertibility of cells** in this algebra are decidable, uniformly in (Γ, M, O_inv, O_triv) and the cells, in every dimension, and for an explicit criterion. A decision procedure with an explicit criterion, or an undecidable (or non-r.e.) instance on a pasting diagram, settles the question. It is known ((L) below) that invertibility is not determined letter by letter, and ((G3-sharp) below) that the Gray top-tensor test is exact only through degree 4, so a criterion must read whole cells and must see inner structure.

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
- **(E) Conventions that matter ([Q]).** An inner letter is an original contextual letter whose Gray image is an identity (a semantic selection). The quotient kills or inverts only letters of the original free algebra; it does not impose inner-identity equations on operations applied to adjoined inverse cells. Guarded equations need actual parallelism of their higher faces, not only a low-dimensional identity test.

## 2. Definitions

Fix Γ, M, O_inv, O_triv as above.

- **The algebra.** A = F_V(Γ)[M⁻¹, O_inv]/O_triv is presented by F_V(Γ) together with: for each m ∈ M, a new cell m⁻ with reversed boundary and m ∗ m⁻ = 1, m⁻ ∗ m = 1; the same for every original contextual inner letter whose hom lands in an object of O_inv; and the equation ℓ = 1 for every original contextual inner letter ℓ whose hom lands in an object of O_triv. Write q for the map from F_V(Γ).
- **The saturated algebra.** A^sat is the initial V-algebra under F_V(Γ) in which the cells of M are invertible and, in every hom landing in an object of O_inv (respectively O_triv), every contextual letter whose Gray image is an identity is invertible (respectively an identity), including letters applied to cells that are not in the image of F_V(Γ). Write q^sat.
- **Transport closure.** V^tr is V plus, for every operation ℓ of the signature and every 1-cell p, the exterior transport equation p ▷ ℓ(A₁, …, A_r) = ℓ(p ▷ A₁, …, p ▷ A_r) (and its mirror for post-whiskering on the other side).
- **Invertible / equal.** q(c) has a two-sided inverse; q(c) = q(c′) for parallel cells c, c′ of F_V(Γ). Likewise for q^sat and for V^tr.

## 3. Questions

**Q1 (main).** Are equality and invertibility in F_V(Γ)[M⁻¹, O_inv]/O_triv decidable, uniformly in (Γ, M, O_inv, O_triv) and the cells, in every dimension? Give a decision procedure with an explicit criterion for both (for example, a normal form, or a finite family of separating algebras extending (G3), (D3), the weight algebras and the cost models of (G3-sharp)), or a pasting diagram with M, O_inv, O_triv on which one of the problems is undecidable. Best of all is one argument for every admissible theory given by a finite list of unconditional equation schemas, or a description of the dividing line between decidable and undecidable such theories.

**Q2 (main, the saturated quotient).** The same questions for A^sat. Does saturation make the Gray test (G3) exact in every degree (that is, is q^sat(c) invertible iff π₁(c) passes (G3), and q^sat(c) = q^sat(c′) iff the images in the corresponding quotient of 𝔉(Γ) agree, when O_triv is every object)? If not, give the first failure and the criterion.

**Q3 (main, transport closure).** Is V^tr admissible (requirements 1–5; in particular, is requirement 3 kept: no reverse interchanger becomes derivable, and is F_{V^tr}(Γ) → 𝔉(Γ) still the quotient of requirement 4)? If so, answer Q1 and Q2 for V^tr, and say whether the target-only comparison of (Q3) becomes bijective in every degree for V^tr.

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1 with O_triv = ∅, or with M = ∅, or for pasting diagrams of dimension ≤ 4; Q2 through degree 6.

## 4. What counts as a solution

A complete answer to any of Q1–Q3 (positive or negative) in every dimension; otherwise an answer to Q4.

## 5. Literature (searched 2026-11-25, 2026-11-29 and 2026-12-14)

- Ara–Maltsiniotis, arXiv 1607.00668 (lax Gray tensor); Steiner, *Omega-categories and chain complexes*, HHA 2004; Ara–Lucas, arXiv 1909.13564 (Prop. 6.4); Campion, arXiv 2311.00205.
- Benjamin–Markakis, *Invertible cells in ω-categories*, arXiv 2406.12127; Benjamin–Champin–Markakis (inverses in CaTT).
- Fujii–Hoshino–Maehara, *Weakly invertible cells in a weak ω-category*, arXiv 2303.14907.
- Forest–Mimram, arXiv 2109.05369 and 2310.03503 (Gray categories as 3-sesquicategories with invertible interchangers).

None treats localizations or quotients of free algebras with directed interchange at inner cuts.


# Researcher Response 1

## Free-model invertibility: follow-up results

Date: 2026-12-14. Input: `free-model-invertibility-r4.md`.

## Status

**The follow-up is not fully resolved.** This report proves the all-dimensional
Gray theorem for all-object identity saturation, proves admissibility of the
exterior-transport closure, and disproves its all-dimensional target-only
comparison. It also gives saturated counterexamples for the other proposed
Gray tests. It does **not** prove a uniform decision procedure or a fixed-V
undecidable instance for arbitrary parameters. No complete fallback family
in Q4 is claimed to be settled.

The theory V has no optional split laws. Inverses are exact two-sided inverses.
Original-cell queries, semantic selection, and actual parallelism have the
meanings specified in the follow-up. The proofs explicitly distinguish
contextual letters from arbitrary composite cells.

| Question | Result | Remaining scope |
|---|---|---|
| Q1, fixed V | Semidecidability; a verified obstruction to extending the original positive-grade proof | Uniform decidability or a fixed-V undecidable instance remains unresolved |
| Q2, every object in O_triv | Exact Gray localization and both decision tests in every degree | Fully answered for these selectors |
| Q2, other selectors | Selector-closure theorem; local exact cases; saturated all-inverted failure in degree 5; saturated final-target equality failure in degree 5 | General decision problems remain unresolved |
| Q3, admissibility of Vtr | All five requirements hold; free equality remains decidable | Proved relative to the accepted source presentation and no-reverse theorems |
| Q3, target-only comparison | Not injective in degree 6, even after target-only saturation | Degree 6 is not asserted to be the first failure |
| Q3, localized decision problems | All-object identity saturation is exactly Gray; original-only degree-five unit obstruction persists | Arbitrary selectors remain unresolved |
| Q4 | Explicit counterexamples and a guard obstruction on diagrams of dimension at most 4 | No complete fallback branch is claimed |

Failure of a proposed Gray criterion is not an undecidability proof. A
counterexample to the full target-hom comparison need not be an equality
query between cells that were parallel before quotienting.

## 1. Exact all-dimensional result for identity saturation

Let G_M denote the localization of the free Gray-enriched category on Γ at
M, taken in Gray-enriched categories. For V and for Vtr,

\[
\boxed{O_{\mathrm{triv}}=\operatorname{Ob}\Gamma
\quad\Longrightarrow\quad A^{\mathrm{sat}}\cong G_M.}
\]

This holds for every marking, every inverse-selector set, and every degree.
It identifies the whole algebra, including inverse-generated inputs and
newly typed compositions. Part A proves that universally internal-trivial
V-algebras are Gray-enriched, using the generic disk and basic-whiskering
equations and their substitution into arbitrary algebras. Lower-degree
identities establish actual parallelism before any guarded law is applied.
It then constructs semantic saturation in stages and proves that its Gray
reflection is G_M at every stage. Once all targets are trivialized, the
limit is already Gray and its reflection is an isomorphism.

For original parallel c,c′, equality is therefore exactly equality of their
complete original Gray tableaux. Part I supplies the retained proof that
localizing Gray does not identify distinct original tableaux.

Strict invertibility is exactly (G3). In degree one, every generating
1-cell in the path must be marked. For a global (k+1)-cell with k>0, every
nonzero top-row basis tensor must have a positive-dimensional factor that
is the desuspension of a marked generator. An empty top row passes.
This is a terminating finite tableau test. Ara–Lucas Proposition 6.4
provides the strict tensor-invertibility fact used by (G3) [AL].

The earlier W(A,B) and E32(x,B) obstructions disappear under this
all-object identity saturation. Their original-only countermodels fail
the new identity equations on inverse arguments.

## 2. Other saturation choices retain the obstructions

For Γ=ΣD²∨ΣD², M={A}, O_inv=all objects and O_triv=∅, the original
W(A,B) remains noninvertible after full inverse saturation. Its Gray atom
A⊗B passes (G3). The signed-strip model assigns it nonnegative cost one,
while every inverse would require a cost whose sum with one is zero.
Every selected contextual letter maps to a unit at every saturation stage;
the proof does not stop after the first set of inversions. Part E gives
the stage argument, and Part J gives the complete receiving algebra.
The Gray criterion is exact through degree 4 in this setting, so degree
5 is the first failure.

For Γ=(ΣD³∨ΣD²)∨[1], with no marks or inverse selectors and only the
final vertex trivialized, the old parallel five-cells

\[
(H_L e^1)\triangleright p,
\qquad ((h^0\mathsf E);\mathsf D)\triangleright p
\]

remain distinct after full saturation in V. Their complete Gray tableaux
agree. The receiving algebra counts one proper earlier H_L head in the
first and zero in the second. Part F checks every newly selected letter,
including degree-six raising bridges with nonidentity fixed inputs.
Original equality is Gray equality through degree 4, making degree 5 the
first failure for this target-only saturation.

## 3. Transport closure is admissible; target-only exactness is false

Part C proves all five admissibility requirements for Vtr. The added
equations preserve the free positive grades and finite operand bounds.
The no-reverse proof is separate: at degree 5 the new h transports preserve
the event histories, windows, and prefix tests used by the accepted
separating scores; in higher degrees the source-window argument applies
directly to newly typed terms. The Gray and strict quotients are unchanged
because the added transport equations already hold in them. Part H gives
the independent audit.

Transport identifies the old degree-five target pair, but a new example is

\[
\Gamma=\Sigma D^3\vee\Sigma D^2\vee\Sigma D^1,
\quad M=O_{\rm inv}=\varnothing,
\quad O_{\rm triv}=\{3\}.
\]

Let b:g₀⇒g₁ be the final generating 2-cell. Write u=H_L e¹ and
v=(h⁰𝔈);𝔇 for the old parallel five-cells on the first two summands. Set

\[
c=E_{4,1}(u,b),\qquad d=E_{4,1}(v,b).
\]

Their Gray tableaux agree. The target quotient identifies u▷g_j with
v▷g_j for both j=0,1, so c,d become parallel there. A receiving algebra
gives them six-costs one and zero. The model is valid for Vtr and receives
every stage of target-only saturation. Its degree-seven constructor audit
includes the nonunit fixed-six-input cases: the face costs are
n+w(v), n+w(v), or n+w(sZ), n+w(tZ), as prescribed by the raising recurrence.
Semantic innerness makes the latter pair equal by the earlier balance lemma.
Part D gives the complete construction and all equation checks.

Thus the full target-hom comparison is not injective in degree 6, even
after saturation. The six-terms c,d are not asserted to be parallel before
quotienting, so this is not an original-parallel Q1 query pair. Degree 6
is not asserted to be the first transport-closure failure.

The original-only degree-five invertibility obstruction also survives
Vtr: the signed-strip model satisfies all its added transports. In
contrast, all-object identity saturation for Vtr is G_M by Part A.

## 4. Further exact cases and the remaining decision problem

Part B proves that saturated selectors extend over connected components
of the undirected graph of marked global 1-generators. Fixed action by a
marked 1-isomorphism and its inverse reflects identity and invertibility
in global degrees at least two. If O_triv meets every component, the full
Gray theorem applies. It also applies to original queries on any consecutive
interval all of whose vertices are in that closure. These are sufficient
computable conditions; no necessity is claimed. For original-only selection,
the proved closure instead follows original marked directed 1-paths.

The unresolved part is a decision theorem for arbitrary parameters, or
an undecidable original-query family for one fixed V instance. The same
gap remains for Vtr. Empty selectors make saturation vacuous, giving
exactly the marked V-localization of Q1. The complete fallback families
O_triv=∅, M=∅, dim Γ≤4, and saturated queries through degree 6 are not
decided by the counterexamples in this report.

Part G gives a concrete obstruction to reusing the original positivity
argument. On Γ₂,₄, with M=O_triv=∅ and O_inv={2}, two original inner
four-loops X,Y have C=XYX⁻Y⁻≠1. The native square YX→XY, with fixed right
action X⁻Y⁻, gives a proper invertible five-cell Z:1→C. Thus a proper
higher input can have an identity source row. The original positivity
proof excluded this situation, and merely changing its grades to integers
does not repair it. The note supplies explicit degree-six and degree-seven
identity tests and keeps actual parallelism as a separate requirement.

The verifier recomputes 7 vertices, 34 edges, and 18 subdivision equations;
checks 16 Tietze eliminations; and leaves 12 free generators with no relators.
It sends X,Y to g₁,g₂₂ and their commutator to [1,22,−1,−22], a nonempty
freely reduced word. This verifies the stated finite obstruction, not all
the higher-dimensional theorems.

Part O retains the earlier finite-extension construction: finitely many
additional unconditional equations in a cyclic matching arity can make
localized equality and invertibility undecidable without changing the
unmarked free algebras on pasting diagrams. This does not prove
undecidability for unchanged V. It also retains V's guarded base, so it
does not classify the literal class of wholly unconditional presentations.

## 5. Corrections and verification scope

Exact equality and strict invertibility in an effective presentation are
recursively enumerable: enumerate finite typed derivations and, for an
inverse, a candidate together with both cancellation proofs. Part A extends
this argument to semantic saturation by dovetailing its stages with
Gray-identity proofs. Therefore the non-r.e. background claim (U) cannot
apply to this exact two-sided notion. Coinductive weak invertibility is a
different notion; the cited Benjamin–Markakis paper states that scope [BM].
Also, to make the E_P construction recursively enumerable, the selected
nonrecursive P must itself be recursively enumerable.

Parts A–H contain the new proofs and audit. Parts I–O reproduce the prior
proofs needed for dependencies or the secondary extension question. They
are not counted as new results. The evidence archive preserves the relative
paths used by these notes and includes the complete standard-library Python
verifiers. After extraction:

```sh
python3 proofs-r6/verify_fixed_v_commutator.py
python3 verify_package.py
```

The first command recomputes the commutator certificate; the second checks
all packaged digests and compares the recomputed result with the saved JSON.
No network access or repository checkout is needed. The higher-dimensional
results are paper proofs checked against the pinned presentations, not
Lean or Agda kernel proofs.

## Sources

- [P] [Explicit all-degree presentation](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Response 1, §§1–4.
- [r5] [Guarded construction and directedness](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md), especially the quotient universal property and Responses 24–33.
- [r8] [The least theory V](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md), Response 1.
- [T] [The low equation table](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md).
- [D] [The typed left-variation pair](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-every-level-r4-2026-11-18.md), §3, equations (7)–(9).
- [Q] [The preceding verified report](https://github.com/AHartNtkn/CaTTExp/blob/2416fe8c9d4b2a2aae72481cecad11a8b18e9bdc/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md).
- [AL] Ara–Lucas, [The folk model category structure on strict ω-categories is monoidal](https://arxiv.org/html/1909.13564v2), Proposition 6.4.
- [BM] Benjamin–Markakis, [Invertible cells in ω-categories](https://arxiv.org/abs/2406.12127), stated coinductive scope.

The complete proof notes follow. Their working paths refer to the matching
paths in the evidence archive.


---

## A. Saturation and the all-object Gray theorem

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

## B. Target-selector closure and local exact cases

This applies to V and Vtr. Only the structural fixed-action laws are used;
no optional split or operation-head transport is needed. Inverses are strict
two-sided inverses. Appending a fixed global 1-cell to a contextual letter
gives another contextual letter, by [P, Response 1, Section 1]. This does
not make an arbitrary composite into a letter.

### 1. Fixed action reflects the two properties

For a strict 1-isomorphism p:a→b, right fixed action gives
R_p:C(x,a)→C(x,b), z↦z▷p. In positive hom degrees, namely global
degrees at least two, it preserves top composition and identities.
Associativity and cancellation give R_(p⁻)R_p=id and R_p R_(p⁻)=id.
Thus z is an identity exactly when R_p(z) is an identity, and z is strictly
invertible exactly when R_p(z) is strictly invertible. Apply R_(p⁻) to
the identity or cancellation equations for the reverse implications.

If ℓ has global degree at least two and is a contextual letter with
identity Gray image, so is ℓ▷p, because
the Gray comparison preserves fixed actions and identities. This argument
also applies when a quotient first identifies the actual boundary cells.
There is no extra global-degree-one selection condition: the Gray
reflection changes no one-cells or one-cell equalities, so a one-letter
value with identity reflected image is already an identity. We do not
claim that composition of global one-cells with p preserves identities.

### 2. Saturated selectors extend through marked 1-isomorphisms

Let H_M have the global vertices of Γ as vertices and the marked global
1-generators as undirected edges. Higher-dimensional marks give no edges.
Let cl_M(S) be the union of the connected components of H_M meeting S.

**Theorem.** Replacing O_inv and O_triv by cl_M(O_inv) and cl_M(O_triv)
does not change A^sat, up to its canonical isomorphism under F_V(Γ).
The same holds for Vtr.

**Proof.** A graph path from a to b gives a strict 1-isomorphism p:a→b
in every receiving algebra where M is invertible: use the marked generator
or its inverse for each traversed edge. If b∈O_triv and ℓ is a
semantic-inner contextual letter ending at a, then ℓ▷p is selected at b.
It is an identity, so Section 1 makes ℓ an identity. This works for every
typed assignment of lower arguments, including inverse-generated arguments.
The same reasoning with cancellation equations treats b∈O_inv. Thus the
selectors and their closures specify the same class of receiving algebras;
their initial algebras are canonically isomorphic. ∎

No step moves p through a head. We append a fixed pad, use saturation,
and remove the pad by p⁻.

**Corollary.** If O_triv meets every connected component of H_M, then

    A^sat ≅ F_Gray(Γ)[M⁻¹]_Gray.

Consequently the all-dimensional tableau equality and (G3) invertibility
algorithms from `saturation.md` apply. O_inv is arbitrary. This is a
sufficient condition, not a claimed necessary condition. In particular,
if marked 1-generators connect every vertex to the last vertex, saturated
trivialization at the last vertex suffices.

The hypothesis is a finite graph test. Compute the connected components
of H_M and check that each meets O_triv; then use the Gray algorithms.
No equality search in the localized V-algebra is needed for this case.

### 3. A local exact criterion for saturated queries

Let S=cl_M(O_triv), and let Γ[i,j] be the consecutive subdiagram with
vertices a_i,...,a_j. Suppose all these vertices belong to S. Then the
all-dimensional Gray equality and (G3) invertibility tests are exact for
every original query cell in F_V(Γ[i,j]), viewed in the full A^sat.

Take the full V-subalgebra of A^sat on S. Every internal-family value in
it lands in S and has identity Gray image, so it is an identity. The
arbitrary-algebra theorem in `saturation.md` makes this full subalgebra
Gray-enriched. The assignment of Γ[i,j] therefore factors through its
free Gray category and its Gray localization at the marks of Γ[i,j].
This proves sufficiency of Gray equality and (G3). Necessity follows from
A^sat→G_M: original Gray tableaux remain distinct in G_M and (G3) is
necessary there. Interval tableaux use the same indexed basis factors as
the corresponding hom of Γ, so these tests agree.

This is a sufficient computable range, not a classification of selectors.
It does not assert that ending at a single selected vertex makes a hom
Gray when earlier interval vertices are unselected.

### 4. Original-only selectors give a directed closure

Let pre_M(S) consist of vertices a with an original directed 1-path p:a→b
to some b∈S, all of whose generators are marked. Allow the empty path.
Replacing either selector of A by its pre_M closure does not change A.

For an original semantic-inner contextual letter ℓ ending at a, ℓ▷p
is still original. Its inverse or identity equation is designated at b.
Section 1 reflects that property back to ℓ. Each added relation therefore
already holds, and each requested inverse is uniquely determined. The
presentation universal properties give the canonical isomorphism.

This does not prove the undirected closure statement for A. A path using
an adjoined inverse need not be original, so the padded letter need not
be designated under the original-only convention.

### Sources

The fixed-action laws and letter grammar are [P, Response 1, Section 1](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1).
The all-object saturated Gray theorem is proved in `saturation.md`. The
closure arguments above are deductions from these laws and do not assert
a general localization decision procedure.


---

## C. Admissibility of exterior transport closure

This note treats exterior global-1-cell transport with its typed meaning. For a
positive-cut operation, a prefix or suffix acts on every operand. For an outer
binary operation, a prefix acts on the first outer operand and a suffix on the
last outer operand. It does not impose the separate middle balancing law.

Write `Tr` for these equations and `Vtr = V + Tr`.

### Sources and scope

The constructor, guard, charge, and finite enumeration tables used below are
[P, Response 1, §§1–4](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1).
The all-dimensional no-reverse proof is
[r5, Responses 8–12 and 24–33](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md).
The free-guard conservativity and comparison with the split theory are
[r8, Response 1](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md#researcher-response-1).

The conclusions proved here are:

1. exterior transport preserves the five admissibility requirements;
2. free equality for `Vtr` is decidable by the same finite-weight construction,
   with the transport pairs added to its finite relation list;
3. the previous target-only degree-five counterexample is identified;
4. transport does not repair the degree-five failure of the Gray unit criterion
   after marking generators and killing only original semantic-inner letters.

The note does not prove a full equality or unit algorithm after arbitrary
localization. The separate proof `proofs-r6/transport-target-six.md` disproves
the target-only comparison in degree six, including after target saturation.

### 1. Typed transport and the free grading

First construct the terms with structural equations, declared unit equations,
the unguarded equations of `V`, and `Tr`, before adjoining the proper guarded
rows. Do this in increasing output degree. A transport equation on a head of
degree `d` is parallel: its two boundaries are transported boundary words of
that head, and the degree-`<d` transport equations identify corresponding
letters of those words. This is induction on the declared boundary formulas,
including the signed bridge recursion. Thus `Tr` introduces parallel equations,
not extra face identifications by an ill-typed equation.

Every added equation preserves the positive charges in P §3. Here is the
complete check by head family.

| Head family | Charge and transport check |
|---|---|
| Global degrees one and two | Exterior 1-cells change the fixed 1-boundaries; they add no active higher generator. |
| Global degree three | The atomic advance and crossing count is unchanged. |
| Global degree four | `r,t,iota` already have their exterior transports. For the new `h` transport, the active histories, their atomic counts, their slot moment, and the length of the stationary 2-face are unchanged. Hence the formula `|tB|(C m(A)+J0(A))-m(A)m(B)` has the same value. The Gray cochain correction is exterior invariant, as proved in P §3. |
| Higher proper constant-charge heads | The tag and proper status are unchanged; their charges `1,2,4` are unchanged. |
| Outer unary of output degree `d` | Its charge is `m_(d-1)(z)|b|`. Exterior transport preserves both factors. |
| Outer `H_L(x,B)` | Its charge is `m4(x)|s2 B|`. Exterior transport preserves both factors. |
| Unit branches | Apply the declared unit specialization first. The transported specialization is the specialization of the transported operation, by the boundary/unit recursion. The preceding rows apply to the surviving word. |

In the fourth-degree row, a global 1-cell is a fixed 1-path. Its identity
2-cell contributes no active 2-slot. Thus extending an operand by that path
does not change the slot data used in the displayed formula.

The same checks show conservation between the two faces of every higher head:
the source and target charge calculations of P §3 use precisely these charges
and fixed-action invariance. All proper charges remain strictly positive. In
particular no new equality makes a proper cell an identity, and a fixed
exterior 1-action preserves properness.

Now add the guarded rows. The conservativity proof of P §2 applies unchanged:
every proper test has positive charge; a test which is an identity must have
the same unit specialization as in the original proof. In that specialization
the conclusion is an identity, a declared unit equation, an outer unary
equation, or an exterior transport now explicitly available. Actual
parallelism is still required before using a guarded conclusion. Nothing in
this argument replaces that premise by the low identity test.

Thus the guarded equations add no further proper free equations. This proves
positivity for the actual free `Vtr` algebras, without assuming that quotient
formation is surjective on each cell sort.

### 2. Explicit free cells and decidable free equality

Use P §1's contextual records `(g, operands, pads)` and explicit boundary
recursion. The row-grade bound and the finite operand construction of P §3
remain valid: their proof uses positivity, conservation between faces, and the
fact that each stored operand has a pure insertion in the stated boundary
rows. Section 1 preserves all three facts.

In each finite top-weight layer, add to P §4's relation list all well-typed
instances of `Tr` whose two sides lie in that layer. This is a finite
computable list. All head operands and higher pads are in P's finite operand
list. Global 1-paths are also finite on the fixed pasting diagram and are
unchanged by `Tr`. No unbounded same-rank search is needed to enumerate the
new relations.

One can now use exactly P §4's finite transformation tuple: enumerate every
map from the finite alphabet to transformations of its stated finite ordinal,
retain the maps satisfying the old pairs and the transport pairs, and record
their evaluations on the proposed path. The bounded typed path quotient with
an overflow state separates unequal paths, by the same right-action argument.
The charge ensures that overflow is simultaneous on the two sides of every
relation. Equality of the resulting finite tuples is therefore exactly free
`Vtr` equality.

This gives explicit generators and boundaries and the expanded-basis
description required in requirements 1 and 2. Substitution is term evaluation;
all added laws are uniform typed equations. This gives requirement 5.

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

### 4. Exact Gray and strict quotients

Let `I` be the full inner-identity subtheory used in requirement 4, including
its mixed-family convention. At the level of presented theories,

    (V + Tr) + I = (V + I) + Tr.

The known quotient `V+I` is the Gray-enriched theory. Every equation of `Tr`
holds there. Indeed exterior action by a global 1-cell is the strict functor
obtained by composition with its hom-degree-zero cell. The interpretations
of the principal heads, auxiliaries, and boundary pastes commute with this
action. For an outer binary head this is the endpoint-vertex functor on the
first or last tensor factor, exactly the typed convention at the start.
Consequently `(V+I)+Tr = V+I`.

The same argument applies after imposing the outer identity families as
well: exterior transport holds in the resulting strict omega-category.
Thus both quotients in requirement 4 remain exact. Together with §§1–3,
`Vtr` is admissible.

### 5. The previous target-only pair is identified

Use the old target-only diagram

    Gamma = (Sigma D^3 vee Sigma D^2) vee [1]

and its last 1-arrow `p`. The previously separated original five-cells were

    c = (H_L e^1) · p,
    d = ((h^0 E);D) · p.

Transport moves every displayed head across `p`; in the resulting instance,
the bare correcting test is `e^1 · p`, since the inner square has its exterior
transport. This is an original contextual semantic-inner letter landing at
the final vertex and is one of the designated identities. The transported
sides are actually parallel: the original displayed five-cells are parallel,
and each transport is a parallel equality. The guarded `H_L` equation
therefore applies and gives `c=d`.

This resolves that specific obstruction. It does not imply a full target-only
comparison theorem. The separate construction in
`proofs-r6/transport-target-six.md` appends a proper two-cell instead of a
one-cell and separates two six-cells, including after target saturation.

### 6. Original-only localization still fails the Gray unit test in degree five

The signed-strip algebra from
`r4-recovered/proofs/original-inner-quotient-countermodel.md` is also a
`Vtr` algebra. Here is the complete additional transport check; the original
note verifies all `V` equations, marks, and semantic-inner identities.

It has three outer vertices `0<1<2`, terminal diagonal homs, and no backward
homs. The two short homs have one proper global 2-cell and their global
3-endomorphism labels are `a in Z` and `b in N`. The long hom has

    degree 3: (a,b) in Z x N;
    degree 4: an endomorphism z in Z at (a,b);
    degree 5: an arrow z0 -> z1 of cost n in N;
    degree >5: one cell between each parallel pair.

The inner degree-four square and the outer join have values

    iota(U,V) = b(U) max(-a(V),0),
    h(a,b)   = -max(-a,0)b.

The outer `W(a,b)` has endpoints `0` and `-max(-a,0)b` and cost
`max(a,0)b`. All proper inner degree-five heads are identities. Other outer
degree-five heads have their unit-specialized values.

There are only two kinds of nonidentity exterior 1-actions to check.

1. A short hom is extended into the long hom. A transported short inner
   square has value zero: all its transported inputs have `b=0`, or all
   have `a=0`; equivalently there is no proper spatially composable pair
   in either short suspension. This agrees with the displayed formula.
   Inner degree-five heads are identities on both sides. Outer heads with
   a diagonal factor take their declared unit branches, which are the
   same structural actions after transport.
2. A proper outer head already spans `0->2`, so any further exterior
   1-action has a diagonal source or target hom and is an identity action.

The low crossing and outer unary transports already hold, with zero labels.
For every degree above five, the two transported head values have equal
faces by induction; uniqueness at that parallel pair proves their equality.
This exhausts all head families and all nonidentity exterior 1-actions.

Now assign

    Gamma = Sigma D^2 vee Sigma D^2,
    M = {A},
    O_triv = {0,1,2}.

The original assignment factors through the nonnegative Gray subalgebra
`a>=0`, `z=0`. Since that subalgebra and the target both satisfy `Tr`, this
factorization is also a factorization of the free `Vtr` assignment. Hence
every original semantic-inner letter of `F_Vtr(Gamma)`, in every degree,
is an identity in the model. The marked `A` has value `a=1` and inverse
`a=-1`. The original `W(A,B)` has cost one. Costs add under top composition
and are nonnegative, so a two-sided inverse would have a cost `n` with
`1+n=0`, which is impossible.

Thus

    W(A,B) is not invertible in
    F_Vtr(Gamma)[A^-1]/all-original-inner,

although its Gray top tensor has the marked positive factor `A`. Exterior
transport does not remove the original-versus-new-instance distinction.

### References

* [P](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Response 1, §§1–4.
* [r5](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md), Responses 8–12, 24–33.
* [r8](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md), Response 1.
* Local complete signed-strip proof: `r4-recovered/proofs/original-inner-quotient-countermodel.md`.
* Local previous target-only proof: `proofs-r5/target-quotient.md`.


---

## D. Degree-six target counterexample for transport closure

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

## E. Saturated inversion and its first degree-five failure

The all-object identity saturation and the all-object inverse saturation
have different outcomes. Under identity saturation the algebra is the
Gray localization, as proved in `saturation.md`. Under inverse saturation
alone, the Gray criterion is exact through global degree four and fails
in degree five.

### 1. Statement

Let

\[
\Gamma=\Sigma D^2\vee\Sigma D^2,
\qquad M=\{A\},
\qquad O_{\rm inv}=\operatorname{Ob}\Gamma,
\qquad O_{\rm triv}=\varnothing.
\]

Here \(A\) and \(B\) are the two global generating 3-cells. Then

\[
q^{\rm sat}(W(A,B))
\]

is not strictly invertible, although its Gray top atom is
\(A\otimes B\) and therefore passes (G3). This uses full saturation,
including operations on every newly adjoined inverse argument.

We use the signed-strip \(V\)-algebra already verified in [Q], with the
left-split variant of that model. Its stronger split property is harmless
because the theory under consideration is \(V\). The new argument proves
that the maps to this algebra extend through all stages of inverse
saturation. The old argument only checked the original inner letters.

### 2. The algebra and a full Gray-valued projection

Write \(C\) for the algebra of
`r4-recovered/proofs/original-inner-quotient-countermodel.md`, §§1–6.
We recall all coordinates needed here. It has three global objects
\(0,1,2\), terminal diagonal homs, and empty backward homs. Its short
homs are \(\Sigma B\mathbb Z\) and \(\Sigma B\mathbb N\), respectively.
The active global 3-cells of the two short homs are labelled
\(a\in\mathbb Z\) and \(b\in\mathbb N\). Its long hom has global cells

\[
g=(a,b)\text{ in degree }3,
\qquad (g;z),\ z\in\mathbb Z\text{ in degree }4,
\]

and

\[
(g;z_0,z_1;n),\qquad n\in\mathbb N,
\tag{1}
\]

in degree 5. Every 4-cell is an endomorphism of its retained 3-cell.
The cell in (1) has 4-source \((g;z_0)\) and 4-target \((g;z_1)\).
Top composition adds \(n\); lower compositions and fixed actions add the
active lower coordinates and add the top labels. A fixed 4-cell action
adds the same integer to both \(z\)-endpoints. Above degree 5 there is
exactly one cell on each parallel boundary, recursively.

Put \(a^+=\max(a,0)\) and \(a^-=\max(-a,0)\). The relevant operations
are

\[
\iota(U,V)=b(U)a(V)^-,
\qquad h(a,b)=-a^-b,
\]

and

\[
W(a,b)=((a,b);0,-a^-b;a^+b).
\tag{2}
\]

Every proper inner degree-five head is the identity. Every other
nonidentity degree-five operation value is a fixed-context value of
(2), including any unit-retained auxiliary value. The short homs have
no nonidentity global 4-cells. Thus the proper \(H_L,H_R\) variation
inputs do not exist there; their unit branches apply. All other
degree-five cases and all guarded equations were checked on arbitrary
assignments in the cited model, §§3–4.

There is a Gray-enriched algebra \(D\) with the same short homs and with
long hom, through global degree 5, given by the directed complex

\[
K_0=\mathbb Z,\quad K_2=\mathbb Z^2,
\quad K_4=\mathbb Z,
\quad K_1=K_3=0,
\]

with zero differential, identity augmentation, positive cones
\(K_0^+=\mathbb N\), \(K_2^+=\mathbb Z\times\mathbb N\), and
\(K_4^+=\mathbb Z\). Its enriched composition is the one in the cited
model: the two short 3-advances give the two \(K_2\) coordinates, and
their tensor gives the \(K_4\) coordinate. Thus the top value of a
principal \(W(a,b)\) is \(ab\).

Complete each hom of this truncated Gray algebra by adjoining a unique
cell on every parallel boundary above global degree 5. The prescribed
composition extends uniquely: all its new values are determined by
their lower faces, and uniqueness gives the functor, associativity, and
unit equations. This produces a full Gray-enriched \(D\), retaining all
the coordinates just displayed.

The projection of the cited model now extends to a full
\(V\)-homomorphism

\[
\Phi:C\longrightarrow D.
\]

It retains the short homs and \(g\), forgets \(z\), and sends (1) to
the signed degree-five value

\[
w=n+z_1-z_0.
\tag{3}
\]

At degree 5 this is exactly the signature-preserving map verified in
the cited model. In particular, on (2),

\[
w=a^+b-a^-b=ab.
\tag{4}
\]

Above that degree, send a cell to the unique cell on the images of its
faces. Both its structural and nonstructural operation values agree by
uniqueness. This extension is necessary: the uncompleted directed
complex alone has no 6-cells between different signed degree-five
values.

### 3. Which letter values can fail to be invertible?

A long 5-cell (1) is invertible if and only if \(n=0\). If \(n=0\),
its inverse is \((g;z_1,z_0;0)\). If \(n>0\), composing with any
candidate inverse adds a nonnegative integer to \(n\), and cannot give
the identity label zero. Every long 4-cell has inverse obtained by
negating \(z\). Every cell above degree 5 has an inverse because the
reverse parallel boundary has its unique filler, and both composites
are the unique endomorphism, which is the identity.

The following fact is what saturation needs:

> For a contextual letter obtained from the proper operation-head
> grammar of [P], if its value in \(C\) has identity image under
> \(\Phi\), then that value is invertible. The same assertion holds for
> contextual original generating globes on this \(\Gamma\), and for
> contextual newly adjoined generators already assigned invertible
> values.

Here is the degree-by-degree check.

| Degree | Reason |
|---|---|
| 1–2 | On a short hom \(\Phi\) preserves the displayed cells, so a nonidentity short generating value cannot have identity image. In the long hom the degree-two value is already an identity. |
| 3 | The short values are retained. The long pair \((a,b)\) is retained, and its identity value has \((a,b)=(0,0)\). Thus a value with identity image is invertible. |
| 4 | Every value is invertible: the only proper long coordinate is \(z\in\mathbb Z\). |
| 5 | A head of nonzero natural-number cost is (2), or a unit-retained contextual copy. Its cost \(a^+b>0\) implies \(a>0\), \(b>0\), and hence its signed value \(ab>0\). Fixed pads preserve that value. Thus it cannot have identity image. All remaining head values have cost zero and are invertible. |
| At least 6 | Every value is invertible by unique fillers on reversed parallel boundaries. |

There are no original generating globes of degree 4 or higher in this
\(\Gamma\). The lower original globe cases are included in the table.
Fixed actions preserve inverses, since each is a functor for top
composition. Thus the assertion for an adjoined inverse generator is
automatic once its assigned value is invertible.

The word “letter” in this fact is essential. A path of several signed
\(W\)-values can have zero total signed value without zero total cost.
The problem selects contextual operation letters; it does not select
every cell with identity Gray image. We do not replace its selection
rule by that stronger rule.

### 4. Extension through every saturation stage

Use the stage construction of `saturation.md`, Section 2, with
\(O_{\rm inv}\) all objects and \(O_{\rm triv}\) empty. Denote its stages
by \(A_j\), their canonical Gray comparisons by
\(p_j:A_j\to G_M\), and their colimit by \(A^{\rm sat}\).

Assign \(\Gamma\) into \(C\) by sending \(A\) and \(B\) to their
advances of value one, and the two 2-faces of each to its single short
2-cell. Since \(A\) has inverse \(-1\), the assignment extends to
\(f_0:A_0\to C\). Composing with \(\Phi\) gives a Gray assignment with
\(A\) invertible, hence a unique map

\[
\theta:G_M\longrightarrow D,
\qquad \Phi f_0=\theta p_0.
\tag{5}
\]

Suppose \(f_j:A_j\to C\) has been constructed with
\(\Phi f_j=\theta p_j\), and every previously adjoined inverse
generator has been assigned its actual inverse in \(C\). Let \(\ell\)
be any letter selected for inversion at the next stage. Then
\(p_j(\ell)=1\), so (5) gives
\(\Phi f_j(\ell)=1\). Its head is a proper signature operation, an
original input globe, or an already adjoined inverse generator.
Section 3 therefore gives an inverse of \(f_j(\ell)\).

Assign the newly adjoined inverse to that unique inverse. This extends
\(f_j\) to \(f_{j+1}\). The images of selected new inverse generators
under \(\Phi\) are identities, so the commutation relation in (5)
persists. Induction and the filtered colimit give

\[
f_\infty:A^{\rm sat}\longrightarrow C.
\tag{6}
\]

This proof checks the entire iterative closure. It does not merely
check inverse arguments of bounded depth, and it does not require the
large auxiliary algebra \(C\), with all its extra cells, to itself be
the initial saturated algebra.

Finally, \(f_\infty(W(A,B))=((1,1);0,0;1)\), which has no inverse by
Section 3. A homomorphism preserves any putative inverse. Equation (6)
therefore proves that \(W(A,B)\) is noninvertible in \(A^{\rm sat}\).
Its Gray atom \(A\otimes B\) passes (G3), proving the stated failure.

### 5. Degree five is the first failure for all-object inverse saturation

For completeness, the Gray criterion is exact on original cells of
global degree at most four whenever all objects lie in
\(O_{\rm inv}\), for arbitrary \(\Gamma\) and \(M\). Adding a set
\(O_{\rm triv}\) does not affect this assertion.

Necessity follows from the canonical map to \(G_M\). Sufficiency through
degree three is the established result (D3), which remains true under
further localization or quotient: a positive answer already supplies an
inverse, and a negative answer remains separated by \(G_M\).

For degree four, write an original cell as a chronological path of
contextual letters. Its original Gray top row is the sum of their
nonnegative top rows. If the whole row passes (G3), each contributing
letter does. By [P, §1], the proper heads in this degree are an input
4-globe, an outer unary \(r\) or \(t\), an inner square \(\iota\), or
the join \(h\), with fixed actions.

An input globe passes precisely when that 4-generator is marked. An
inner square is inverted by the given all-object selection. For an
outer unary on a moving 3-cell \(X\) and a stationary 2-cell \(b\),
its top support consists of the pairs of a top-support term of \(X\)
and a generating 2-cell of \(b\), with the fixed exterior vertex
factors. Thus all these pairs pass (G3) if and only if either every top
term of \(X\) passes, or every generating 2-cell of \(b\) is marked.
This is the finite logical identity

\[
(\forall i,j\;(P_i\lor Q_j))
\iff (\forall i\;P_i)\lor(\forall j\;Q_j).
\]

The empty-support cases are the specified unit values. In the two
nonempty cases, respectively, \(X\) or \(b\) is invertible by the
degree-three or degree-two result. Outer unary propagation (G1)–(G2)
then makes the unary invertible. The right-variable case is identical.

For a join, use its unconditional relation

\[
h\,\bar e=\bar r_1.
\]

The corrected unary \(\bar r_1\) has the same Gray top row as \(h\)
and is invertible by the preceding case. The correcting square
\(\bar e\) is selected for inversion. Therefore
\(h=\bar r_1\bar e^{-1}\) is invertible. Fixed actions preserve all
these inverses, and a path of invertible letters is invertible by the
reverse path of their inverses.

This proves exactness through degree four. Section 4 gives a degree-five
counterexample, so degree five is the first failure for this saturated
all-inverted setting. It does not supply a decision procedure in degree
five or six; it disproves the Gray criterion in that range.

### Sources and dependencies

- [P] [Constructor and guard tables, Response 1, §§1–2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md).
- [Q] [The accepted prior answer, revision 5](https://github.com/AHartNtkn/CaTTExp/blob/2416fe8c9d4b2a2aae72481cecad11a8b18e9bdc/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md). The full algebra used here is reproduced locally in `r4-recovered/proofs/original-inner-quotient-countermodel.md`, §§1–6.
- `saturation.md`, Sections 1–2: the Gray reflection, canonical meaning of the semantic predicate, and the filtered stage construction.
- (D3), (G1), (G2), and (G3) are the established premises stated in the attached follow-up. No optional split law is assumed in the resulting saturation theorem or its degree-four argument.


---

## F. Saturated target-only equality for V

Full semantic saturation at a single final object does not make the
original equality problem equal to Gray-tableau equality for \(V\).
The first failure is again global degree five. This assertion concerns
the proposed Gray criterion, not undecidability of the resulting
equality problem.

### 1. Statement and the known cone algebra

Put

\[
\Delta=\Sigma D^3\vee\Sigma D^2,
\qquad \Gamma=\Delta\vee[1],
\]

with outer objects \(0,1,2,3\), final generator \(p:2\to3\), first
global generating 4-cell \(x:A^0\Rightarrow A^1\), and second global
generating 3-cell \(B:\beta_0\Rightarrow\beta_1\). Set

\[
M=O_{\rm inv}=\varnothing,
\qquad O_{\rm triv}=\{3\}.
\tag{1}
\]

In the left-variation disk let \(H=H_L(x,B)\), and use the complete
placements of [D, §3, equation (8)] to form

\[
c=(H e^1)\mathbin{\triangleright}p,
\qquad
d=((h^0\mathsf E);\mathsf D)\mathbin{\triangleright}p.
\tag{2}
\]

These are original parallel 5-cells. Their common original endpoints,
before the final action, are

\[
h^0z_{U_0}e^1\ \Longrightarrow\ z_Sh^1e^1.
\]

Their complete Gray tableaux agree. The common nonzero top tensor is
the contextual \(x\otimes\beta_1\).

We prove

\[
q^{\rm sat}(c)\ne q^{\rm sat}(d).
\tag{3}
\]

Use the algebra \(C\) constructed in
`proofs-r5/target-quotient.md`, §§1–2, and audited in
`proofs-r5/target-quotient-audit.md`. Its restriction to the old vertices
\(0,1,2\) is exactly \(F_V(\Delta)\). On the old degree-five cells let
\(w\) count proper cut-zero \(H_L\) heads after the specified unit
reductions. The previous proof establishes that \(w\) is well defined,
additive under every defined degree-five composition, and preserved by
fixed lower actions.

For each old vertex \(i\), the new hom \(C(i,3)\) has a unique global
1-cell, only its identities through degree 4, degree-five
endomorphisms \(n\in\mathbb N\), and exactly one degree-six cell
\([n,m]:n\to m\) for every pair of labels. Above degree six there is
one cell on every parallel boundary. Degree-five composition adds
labels. Acting on an old 5-cell \(z\) by the new final 1-cell sends it
to \(w(z)\). Acting on its higher cells uses their prescribed faces.

All operations whose output lands at 3 and whose positive cut is
internal to a new hom have their strict identity values. Every
intrinsic cut-zero head of output degree at most five landing at 3
also has label zero: its right positive-degree arguments have degree
at most four and are identities in \(C\). In higher output degree the
model uses the unique cell on its prescribed faces, with the declared
unit values. The cited construction checks all \(V\)-equations,
including every actual-parallelism premise, on arbitrary assignments.

The values of the cells in (2) are \(1\) and \(0\). What remains to
prove is that the assignment extends through every semantic saturation
stage, not only the first quotient of original letters.

### 2. Why the earlier homs remain free

Use the stages \(A_j\to G\) of `saturation.md`, Section 2, where here
\(G=\mathfrak F(\Gamma)\) because there are no marked generators.
There are no backward 1-cells: all generating 1-cells move forward in
the outer ordering, and neither the \(V\)-constructors nor an identity
quotient creates new 1-generators.

An operation whose global target is an old object \(j<3\) cannot have
an argument whose global target is 3. Such an argument could return to
\(j\) only through a backward 1-cell. Hence all terms with old source
and old target depend only on the old generating globes.

At stage zero this restriction is \(F_V(\Delta)\). Suppose a stage map
\(f_j:A_j\to C\), fixing the old free algebra, has been constructed.
It prevents any new equality of old cells, because its restriction
returns their original values in \(F_V(\Delta)\). It also prevents new
old matching faces: if a term in an old hom becomes typed, applying
\(f_j\) shows that the same finite expression is typed in the old free
algebra. Induction on its expression then gives its old representative.
Thus the old restriction at that stage is still exactly
\(F_V(\Delta)\).

Consequently every argument of an earlier head is an original old cell,
with its original Gray value. Every new argument that can appear under
saturation lies in a hom landing at 3. We use this observation in the
stage extension below; the resulting map supplies the same hypothesis
for the next stage.

### 3. Zero Gray values of newly available letters

Write \(p_j:A_j\to G\) for the canonical comparison. We claim that if
\(\ell\) is any contextual letter of \(A_j\) landing at 3 and
\(p_j(\ell)=1\), then \(f_j(\ell)\) is already an identity in \(C\).

The letter convention is the proper operation-head grammar with actual
lower arguments and fixed pads, together with the designated original
globe values. A composite path is not renamed as a new input globe.
There are no inverse generators in the present construction.

#### 3.1 Degrees at most four

Every value in a new hom in global degrees two through four is an
identity. A global one-cell ending at the new vertex has distinct
zero-source and zero-target, as does its image in the unmarked free Gray
category, so it is not selected by the semantic identity predicate.
This handles the contextual images of the original input globes, whose
dimensions are at most four.

#### 3.2 Degree five

An intrinsic head with output target 3 has label zero, on arbitrary
assignments, by the operation values recalled in Section 1. The only
way a contextual degree-five letter can have positive label is to act
on an earlier proper \(H_L\) head by a final 1-cell and then by further
fixed lower pads.

By Section 2, that earlier head has its original arguments in
\(F_V(\Delta)\). On these two globe factors its Gray top tensor is the
nonzero \(x\otimes\beta_1\), with the prescribed contexts. The final
1-cell adds a degree-zero vertex factor. It does not cancel this tensor.
Every further fixed lower action retains its positive top chain.
These assertions apply to the comparison \(p_j\) as well: its target is
the original free Gray category, whose chains have nonnegative
coefficients, and the earlier arguments have not changed.

Thus a letter of positive label cannot have identity image under
\(p_j\). Every selected degree-five letter has label zero and is an
identity in \(C\).

#### 3.3 Degree six: new heads landing at 3

A new intrinsic positive-cut head has its identity value by the strict
new hom structure. For a new cut-zero head, the right input belongs to
a hom landing at 3. Its positive-degree faces through global degree
four are identities in \(C\). The only additional possibility, absent
from the original-letter audit, is a new right degree-five input with
an arbitrary natural-number label.

The complete constructor check is as follows.

| New cut-zero head of output degree six | Degree-five face labels |
|---|---|
| A unary with a moving degree-five input | The moving input is inserted once on each face. The preceding comparison heads of degree five have label zero. The two labels are equal. |
| An \(E_{32}\) or \(E_{23}\) mixed principal | The right positive input through degree four is an identity. The prescribed principal unit branch is an identity on the common route. |
| A double-variation auxiliary \(G\) or \(H\) | The right degree-four variation is an identity. Its unit branch is either an identity or a retained \(E_{32}\); that retained principal also has an identity right input and is an identity. |
| A first raising bridge | In the recurrence, output degree six means \(a=4\) in hom degrees. Since a new bridge has \(a>p\ge3\), one has \(p=3\); its moving input has global degree five. The preceding bridge inserts that moving input once on each face. If the stored fixed input also has global degree five, it contributes its same pure value once to each old row. All degree-five comparison heads at final target have label zero. Thus the two face labels are equal. |
| A vertex input | This is a fixed action; an earlier nonidentity head is handled separately below. |

For a moving degree-five input on either side, a nonidentity label is
allowed: its equal contribution to the two faces is the required check.
The single-insertion statement is the explicit boundary recurrence in
[P, §1], not an assumption that the new moving input is original. In
the fixed-input case, the hemisphere restriction of that recurrence
says that reaching the fixed input's own degree selects its pure row,
with degree-zero factor on the moving side. Consequently the two old
rows use exactly the same fixed degree-five cell, possibly under
different vertex actions; those actions preserve its label. This
covers a fixed degree-five input that is not an identity. There is no
other new proper raising-bridge case in this output degree, by
\(a>p\ge3\).

Thus every intrinsic new output-degree-six head has equal degree-five
face labels. Since there is a unique six-cell on those faces, its value
is the identity \([n,n]\).

#### 3.4 Degree six: earlier heads with final pads

The old degree-six head classification is unchanged because its
arguments remain in the old free algebra. Its positive-cut heads
preserve the number of \(H_L\) heads on the two faces: the square
permutes its inputs, a unary inserts its moving input once on both
sides, and the shifted seeds and joins use the same active inputs once
on both sides. This is the complete table proved in the earlier audit.

The only old proper cut-zero principal with unequal counts is
\(E_{32}(x,B)\), or a unit-retained copy of it. Its Gray tensor
\(x\otimes B\) is nonzero. Neither short hom has a proper moving
global 5-cell; the first has dimension four and the second dimension
three. Hence the other old degree-six constructors either have the
balanced positive-cut faces or reduce to the specified unit cases.

An old \(E_{32}\) with final pads still has that nonzero Gray tensor
tensored with the last vertex. Further fixed lower actions cannot
cancel its positive coefficient. It is therefore not selected by the
condition \(p_j(\ell)=1\). Every selected old degree-six head has equal
face counts and hence identity value \([n,n]\).

#### 3.5 Higher degrees

Two parallel degree-six cells in a new hom are equal, since a six-cell
is uniquely determined by its two degree-five faces. Therefore every
degree-seven cell in that hom has equal faces and is the unique
identity on them. The same argument applies recursively in every
higher degree. All contextual letters of these degrees landing at 3
already have identity value in \(C\), regardless of their Gray image.

This completes the proof of the claim in every degree.

### 4. The saturation stages and the separation

The original generator assignment gives \(f_0:A_0=F_V(\Gamma)\to C\).
Suppose \(f_j\) has been constructed. Stage \(j+1\) imposes the identity
of every contextual letter landing at 3 whose canonical image in
\(G\) is identity. Section 3 proves that every such identity already
holds after applying \(f_j\). The universal property of the presented
quotient therefore extends it to \(f_{j+1}:A_{j+1}\to C\).

Section 2 remains applicable at the new stage, because the extension
still fixes the original old free algebra. Induction and the filtered
colimit yield a map

\[
A^{\rm sat}\longrightarrow C.
\]

It sends the two original parallel cells in (2) to labels 1 and 0.
This proves (3), while their original complete Gray tableaux agree.
The saturation includes every newly typed operation assignment at
every finite stage; the argument is not restricted to original inner
letters.

One should not instead assert that the whole auxiliary cone algebra is
intrinsically saturated. Its Gray reflection can identify more values
than the canonical comparison of the initial algebra. The stage
argument proves exactly the factorization required for (3), without
that stronger and unnecessary assertion.

### 5. First failure and scope

For original cells landing at the final target, equality after the
original target-only quotient is already Gray equality through global
degree four, by [Q] and `proofs-r5/target-quotient-through-four.md`.
Saturation is a further quotient, so every equality proved there
remains true. Conversely, the comparison
\(A^{\rm sat}\to\mathfrak F(\Gamma)\) prevents identification of
different original Gray tableaux. Thus original equality is exactly
Gray equality through degree four under target-only saturation as well.

Equation (3) gives the first failure in degree five. The diagram itself
has dimension four. Together with the all-object theorem in
`saturation.md`, this isolates the remaining obstruction: saturating
the final hom does not make the bare earlier guard \(e^1=1\) true, and
\(V\) has no unconditional exterior transport equation for \(H_L\).

The argument is a counterexample to a Gray-tableau criterion for
partial object selections. It does not decide arbitrary equality or
invertibility through degree six.

### Sources

- [P] [The constructor grammar and guarded equations](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Response 1, §§1–2.
- [D] [The original parallel \(H_L\) factorization pair](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-every-level-r4-2026-11-18.md), §3, equations (7)–(9).
- [Q] [Prior target-only results, revision 5](https://github.com/AHartNtkn/CaTTExp/blob/2416fe8c9d4b2a2aae72481cecad11a8b18e9bdc/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md).
- Local full model and audit: `proofs-r5/target-quotient.md` and `proofs-r5/target-quotient-audit.md`.
- Local stage and reflection proof: `proofs-r6/saturation.md`, Sections 1–2.


---

## G. Verified obstruction to the signed-grade argument

### Scope

This note treats the unchanged least theory `V`, with no additional split
laws or added monoid relations. It does not prove decidability or
undecidability in Q1, and it does not settle any full branch of Q4.

It proves a concrete fact relevant to the `M = ∅, O_triv = ∅` branch:
inverting original inner letters creates a proper 5-cell from an identity
4-cell to a nonidentity 4-cell. Its low source row is therefore a unit
although the higher cell is not. This invalidates an all-degree transfer of
the original guard-specialization proof based only on replacing its natural
number grades by integer grades.

The example uses the original contextual-letter convention. No operation
on a new inverse argument is designated for inversion merely because of
its operation tag.

### Sources

* [P, Response 1, §§1–3](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1):
  the head boundary recursion, the exact guard table, and the positive
  grades on original free algebras.
* [r5, (K35) and Response 2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md):
  the two doubled `H` loops on `Γ_(2,4)` and the temporal square between
  their two orders.
* `r4-recovered/proofs/inner-localization-low-degrees.md`, §§2–3, and
  `r4-recovered/verify_inner_grid_groups.py`: the exact localized
  degree-four groupoid on two-row grids and its finite Tietze certificates.

All word products below are diagrammatic. Products of 4-cells use `*_3`;
products of 5-cells use `*_4`. A 4-cell written after a 5-cell denotes a
fixed right action along dimension three.

### 1. Two explicit original loops and their localized commutator

Let

\[
\Gamma_{2,4}=\Sigma[2]\vee\Sigma[4],\qquad
M=\varnothing,\quad O_{\mathrm{inv}}=\{2\},\quad
O_{\mathrm{triv}}=\varnothing.
\]

Write `(r,j)` for the elementary 3-event in row `r ∈ {0,1}` and
column `j ∈ {1,2,3,4}`. A contextual degree-four tile is specified by

\[
(P,F,G,Q):PGFQ\longrightarrow PFGQ.
\]

The two tiles used here are the following literal records. Event strings
inside a row are concatenated in the displayed order.

| Record | `P` | `F` | `G` | `Q` |
|---|---|---|---|---|
| `X` | `(0,4)` | `(0,3)` | `(1,4)` | `(1,3)(0,2)(0,1)(1,2)(1,1)` |
| `Y` | `(0,4)(0,3)(1,4)(1,3)(0,2)` | `(0,1)` | `(1,2)` | `(1,1)` |

The contextual `(K15)` relations identify all four displayed boundaries
with the same original 3-cell `w`, represented by

\[
w=(0,4)(0,3)(0,2)(0,1)(1,4)(1,3)(1,2)(1,1).
\]

Thus `X,Y : w ⇒ w` are original 4-endomorphisms. They are precisely the
`H` loop on the earlier columns `3,4` and the `H` loop on the later
columns `1,2`, each acted on by the unchanged history in the other block.
Both are contextual inner letters with global target `2`, so their exact
two-sided inverses `X⁻,Y⁻` exist in the specified localization.

The exact localized degree-four category in this interval is the finite
groupoid presentation from the cited two-row calculation. For width four
it has 7 vertices, 34 edges, and 18 binary subdivision equations. Collapsing
the recorded spanning tree gives 28 group generators. Sixteen checked
Tietze eliminations leave 12 generators and no relators. Tracking the two
displayed records through those eliminations gives

\[
X\longmapsto g_1,\qquad Y\longmapsto g_{22}.
\]

Here `1` and `22` are the surviving generator identifiers used by the
certificate; they denote distinct free generators. Consequently

\[
C=XYX^{-}Y^{-}\ne1_w. \tag{1}
\]

This assertion is mechanically checked by

```sh
python proofs-r6/verify_fixed_v_commutator.py
```

The script recomputes the grounded presentation, checks every Tietze
elimination using the original verifier, and tracks linear words without
cyclic reduction. Its final word for `C` is

```text
[1, 22, -1, -22]
```

which is freely reduced and nonempty. The grounding digest is
`88153a4ff29d5a43d1ac124ecfde115a8f2c595bc9e50aa081da0c6356dc7b93`.

This uses the exact presentation of unchanged `V`: on these two-row
intervals both relevant subdivisions are already restricted base laws,
because the opposite operands are literal crossings. No optional split
law is being added.

### 2. A proper new 5-cell with an identity source

The earlier and later `H` loops have consecutive 3-history intervals.
Their native positional square, with the fixed contexts just displayed,
is the original contextual inner 5-letter

\[
\delta:YX\longrightarrow XY. \tag{2}
\]

The notation in (2) uses the placed loops at the complete block. The
underlying operation is applied to the earlier and later interval loops,
before inserting those common exterior history contexts; it is not an
attempt to apply a binary operation to two copies of the same full
3-interval.

Apply the fixed right action of the 4-cell `X⁻Y⁻` to (2). Its two faces
are

\[
YX X^{-}Y^{-}=1_w,
\qquad
XY X^{-}Y^{-}=C.
\]

Hence there is a well-typed new 5-cell

\[
Z=\delta\,\mathbin{\triangleright_3}(X^{-}Y^{-})
   :1_w\longrightarrow C. \tag{3}
\]

It is not an identity, since (1) says that its faces differ. Moreover,
`δ` is an original inner letter landing in `2`; therefore `δ` is
invertible by the given selection. A fixed action is functorial for top
composition, so `Z` is invertible, with

\[
Z^{-}=\delta^{-}\,\mathbin{\triangleright_3}(X^{-}Y^{-})
   :C\longrightarrow1_w. \tag{4}
\]

The same right action occurs in (3) and (4). Replacing it by the inverse
4-cell would give the wrong boundary. Functoriality gives the two exact
5-cancellation equations using the same fixed right action.

Thus the statement

> every proper cell in degree at least four has a proper immediate source

fails after this localization, already in degree five, with no marked
original generators and no identity quotient.

### 3. A proper higher input whose specified low-row test is an identity

To place another proper input consecutively, use

\[
\Gamma_{4,6}=\Sigma[4]\vee\Sigma[6],
\qquad M=O_{\mathrm{triv}}=\varnothing,
\qquad O_{\mathrm{inv}}=\{2\}.
\]

Use the first two row generators and the first four column generators
for the preceding construction. Write the generating 1-cells in the two
outer homs as `α_0,…,α_4` and `β_0,…,β_6`. The global 1-source and
1-target of `Z` are `α_0β_0` and `α_2β_4`. In the next region take

\[
B=H(a_3,a_4;b_5,b_6).
\]

Its global 1-source and 1-target are `α_2β_4` and `α_4β_6`.
Thus `Z` and `B` are composable at cut one. `B` is a proper 4-cell.

The inclusion of the first region has a retraction which sends the last
two row generators and last two column generators to identities. This is
a substitution of the finite pasting diagrams. It sends selected original
inner letters to original inner letters or identities and hence extends
to the localizations. It fixes `C`; therefore (1) still holds in the
larger localization. A complementary retraction to the last `2 × 2`
region sends `B` to the nontrivial `H` generator of its infinite cyclic
degree-four vertex group. Thus both `Z` and `B` are proper in the larger
algebra.

At cut one, `Z` has relative degree three and `B` has relative degree
two. The mixed principal `E_(3,2)(Z,B)` therefore has global output
degree seven. The prescribed relative degree-two source row of `Z` is
its global 4-source:

\[
A=s_4Z=1_w.
\]

In P's exact mixed guard, the tested square is

\[
\iota(f_0\triangleleft B,\ A\triangleright g_1). \tag{5}
\]

The symbols `f_0,g_1` are the matching relative vertices from the guard
table, so both arguments of (5) are the stated consecutive global
4-cells. Since fixed actions preserve identities, its second argument is
an identity. The declared square unit law makes (5) an identity. Both
higher inputs `Z,B` remain nonidentities.

There is already a related example among the degree-six auxiliary
tests. At cut one the left-variation auxiliary `H_L(Z⁻,B)` has output
degree six. Its test `U(e¹)` reads the target layer

\[
t_4Z^{-}=1_w;
\]

the corresponding correcting square is therefore an identity although
the variation `Z⁻` and the fixed input `B` are both proper.

The same retractions verify properness after the positional fixed actions:
collapsing the last region sends `C ▷ g_1` back to `C`, and collapsing
the first region sends `f_0 ◁ B` back to `B`. Thus these actions do not
erase the proper operands used in the subsequent naturality calculation.

These are assertions about the identity tests. A guarded conclusion
still requires that its two expressions be defined and actually parallel.
Nothing here substitutes an identity test for that separate premise, and
nothing here claims that a particular mixed principal becomes an identity.

### 4. Why the integer-grade proposal fails

The original proof in P has two properties:

1. proper cells have positive grades;
2. the grades of immediate faces of a higher cell agree.

Together they imply that a higher cell cannot have one identity face and
one proper face. This implication is used when the guard table reads low
source rows of higher inputs.

After the inversions in §1, any additive integer grade which assigns
`X⁻` and `Y⁻` the negatives of the grades of `X` and `Y` satisfies

\[
m_4(C)=m_4(X)+m_4(Y)-m_4(X)-m_4(Y)=0.
\]

Equation (1) proves that this zero-grade cell is not an identity. Equation
(3) then exhibits the precise input excluded by original positivity:
the low source row is an identity, the target row is a proper zero-grade
cell, and the higher input is proper. The mixed guard calculation in §3
therefore cannot be reduced to an identity substitution in the whole
higher input.

There is a further incompatibility with simply retaining P's constant
charges for higher proper squares. Apply the unary naturality recursion
to an identity-to-commutator variation and a consecutive proper 4-input,
with the positional contexts of (5). Its two routes have the form

\[
e(1,B)\,T[Z]\quad\text{and}\quad L[Z],e(C,B).
\]

The first square is a unit specialization; the second has two proper
4-inputs. Retaining charge `0` for the first and `1` for every proper
global 5-square, while fixed actions preserve the charge of `Z`, gives
route charges differing by one. Thus that proposed extension either
fails to be a well-defined grade or fails conservation across this
degree-six naturality. The original conservation proof explicitly
excluded such a change from a unit layer to a proper layer.

This does not prove that an unrelated grading, normal form, or decision
procedure cannot exist. It disproves this specific transfer of P's
original proof.

### 5. Remaining decision-theoretic gap

The finite groupoid calculation above decides only the specified
degree-four interval. Even for `M=∅, O_triv=∅`, higher inverse terms
produce new proper inputs with unit source rows and therefore require a
fresh analysis of the guarded rules.

A fixed-V undecidability proof would still need an explicit finite
pasting diagram and a computable family of original queries whose
equality or strict invertibility realizes an undecidable problem. An
arbitrary-monoid separating model does not supply that reduction, and
the previous construction which adds finitely many extra equations
does not apply to unchanged `V`.

No such reduction, or complete all-degree normal form, is established
in this note.


---

## H. Independent transport and constructor audit

### 1. Admissibility argument in `transport-closure.md`, §§1–3

No missing hypothesis was found in this argument, with the following
distinction made explicit.

For output degree five, each new head and fixed context has an old
representative: the fourth-degree transport equations do not change the
skeleton through degree three, and all the relevant attaching conditions
are tested there. A whole new degree-five path need not have an old
representative, since adjacent fourth-degree faces can agree only after
the new transport equations. The original separation predicates descend
through these identifications because the new `h` transport preserves
the active event names, order, actual 3-history states, fixed 3-prefixes
and suffixes, Gray chain, and restrictions to retained strands.

For output degrees at least six, higher inputs need not have old
representatives at all. The window proof must instead be applied
directly to the new free `Vtr` algebra. A transport pair has equal
transported immediate sources in the already constructed lower `Vtr`
skeleton, hence equal conserved row lengths. It has the same temporal
prefix and suffix and the same proper status. The seed and raising
overlap checks are schematic checks on every typed substitution; they
use positive immediate boundary lengths, conservation, and fixed-action
invariance, all established in §1. They therefore apply to newly typed
inputs and paths as well. No lifting assertion is needed here.

The fourth-degree charge check also has the required interpretation:
a fixed global 1-cell supplies only vertex factors, so it adds no active
global 2-slot to the slot moment used in the `h` charge. Its Gray
cochain term is exterior invariant by P §3. Positivity prevents an
exterior action from changing a proper input into an identity. Unlike
the localization in `fixed-v.md`, this argument retains both positivity
and conservation between immediate faces.

### 2. Prospective degree-six target cone: dangerous law families

The following checks concern the construction described in the team
discussion. Let the old prefix be `F_Vtr(ΣD³ ∨ ΣD²)` and append
`ΣD¹`, with generating 2-cell `b:g_0⇒g_1`. In each new final hom,
keep two 1-cells, the unique nonidentity 2-cell `b`, identities in
dimensions three through five, and 6-loops labelled by `N` at the
iterated identity on `b`. Supply one 7-cell between each parallel pair
of 6-cells and the corresponding higher unique fillers. Prefix 1-actions
preserve `b` and its 6-label; old positive-dimensional cells acted on
by `g_j` have label zero.

Let `w(z)` count proper cut-zero `H_L` heads in an old 5-cell `z`.
The proposed special output is

\[
U(z,b)\text{ in degree six, with label }w(z).
\]

All other proper 6-heads receive zero, after recursively applying their
declared unit branches. A unit branch which retains `U(z,b)` must retain
its label rather than be assigned zero.

#### Degree-six equations

The following are the relevant checks.

* Moving subdivision of `U` holds because `w` is additive on old
  5-paths. Stationary subdivision has only the unit factorizations of
  the new edge. Exterior transports preserve `w`; middle unary
  balancing has zero old `H_L` count whenever it moves the old input
  into an adjacent short hom.
* The basic-whiskering equations for `U` replace structural lower
  actions by the corresponding atomic paste. The generic top input
  remains the same moving 5-cell, so the count is unchanged. Such a
  law does not replace a proper old auxiliary `H_L` by its Gray atom.
* Degree-six triple principal equations have an old degree-five
  principal as their old-prefix value. These are the old `W` and
  unary heads; their `H_L` counts are zero. A proper old `H_L` is an
  auxiliary, not a principal in that equation schema.
* At outer split vertex 1, the left short hom `ΣD³` has no proper
  5-cell. At split vertex 2, the final short hom has no proper cell
  in dimension at least three. Therefore potentially troublesome
  mixed or raising 6-heads either receive zero or reduce by their
  prescribed unit branch to the already assigned unary. Positive-cut
  proper 6-heads in a final hom have only identity lower inputs.

#### Original semantic-inner letters in degree seven

There is a proper raising-auxiliary case in addition to the unit
branches. A global output-seven auxiliary is `b_5^ε` in P's hom-degree
recursion. Its stored fixed operand can have hom degree five, hence can
be a nonidentity new global 6-cell of label `n`. It would be incorrect
to classify every such operand as a unit.

Here is the direct recurrence check. Write `p` for the old moving hom
degree, as in P. First assume the fixed new 6-cell is based on `b`.

| Direction and moving degree | Source 6-label | Target 6-label |
|---|---:|---:|
| Left raise, `p=3`, old moving 5-cell `v` | `n+w(v)` | `n+w(v)` |
| Left raise, `p=4`, old moving 6-cell `Z` | `n+w(s₅Z)` | `n+w(t₅Z)` |
| Right raise, `p=4`, new moving 6-cell `n` | `n` | `n` |
| Right raise, `p=3` | Unit moving 5-cell | Unit moving 5-cell |

For a left raise with `p=3`, the bottom bridge `b_3` is the old moving
5-cell transported by a final 1-cell, hence is a new-hom identity.
The next bridges `b_4^±` see the hom-degree-four hemispheres of the
fixed operand, which are identities above `b`. Their unit recursion
retains `U(v,b)`, of cost `w(v)`. The old `E_(3,5)` rank-five rows
have label `n`. Consequently P's context recurrence gives

\[
C_5^0[r_5^\epsilon(x^0,n)]
  =r_5^\epsilon(x^0,n)\,b_4^+,
\qquad
C_5^1[r_5^\epsilon(x^1,n)]
  =b_4^-\,r_5^\epsilon(x^1,n),
\]

with labels `n+w(v)` on both sides.

The rank-five assertion about `E_(3,5)` also follows from the recurrence,
not from a unit assumption on `n`. It is obtained by the right raise
from `E_(3,4)`. The moving endpoints in that raise are new 5-identities.
The old rank-five rows therefore have label zero. Its bottom `b_4`
is the pure insertion of `n`, of label `n`. The contexts at rank five
append or prepend that insertion, giving label `n` on both rows.
The odd right-moving sign exchanges source and target indices at that
step but does not change these equal labels.

The preceding left raise also computes the rank-five rows of `E_(4,5)`:
for an old moving 5-cell `x` they have label `n+w(x)`. Now raise once
more with `p=4` and variation `Z:s₅Z→t₅Z`. Its bottom `b_4` is the
old 6-cell `Z` transported by a final 1-cell, with label zero.
Thus `C_5^i` adds zero to the respective old rank-five row, giving
exactly `n+w(s₅Z)` and `n+w(t₅Z)`.

If the fixed input has hom rank above five, P's hemisphere-restriction
rule replaces it, before declaring `b_5^ε`, by its one selected
rank-five hemisphere. The same selected 6-label is used in both moving
layers. It may depend on `ε`, but it is the same additive offset in
the two faces of that particular auxiliary. If the fixed input is based
on an identity 2-cell instead of `b`, then `n=0` and every surviving
unary cost in these formulas is zero.

For a left `p=4` auxiliary, P's Gray-top formula is

\[
Z\otimes z_{5-4}^{\epsilon\mathbin{\mathrm{xor}}4}
  = Z\otimes z_1^\epsilon.
\]

The retained relative degree-one face is `b` in the nonzero case.
Thus a semantic-inner instance has an old 6-input with zero Gray top
chain, and the old balance lemma makes its two `w` values equal.
The offset `n` cancels. The `p=3` auxiliaries are already balanced,
irrespective of their Gray top chain.

The remaining cases are as follows. An outer unary on an old 6-cell
has labels `w(s₅Z),w(t₅Z)` and uses the same balance argument. A right
outer unary inserts a new 6-label once in each route. Positive-cut
heads in a final hom add or permute labels in the commutative monoid.
Old heads transported by a final 1-cell have zero labels on both
faces. At outer split vertex 1 the left short hom has no proper 5- or
6-cell; the above formulas therefore give zero differences there.

The complete reduction uses both proper fixed-six-input auxiliaries
and recursive unit branches. Every possible nonzero difference is
`w(t₅Z)-w(s₅Z)` for an old 6-input, with the old top chain tensored
against the retained new edge.

#### Why one tempting associativity objection does not apply

There is a degree-seven triple expression whose left bracketing is
`U(E_(3,2)(x,B),b)`. Its 6-faces can have labels `1` and `0`.
An alternative bracketing may specialize to an identity in the new
final hom. The low identity guard can hold, but the two degree-seven
expressions are then not parallel as 7-cells: one has unequal 6-faces,
whereas the other is an identity. The actual-parallelism premise
therefore prevents this from becoming a forced equality.

This audit supports the proposed model conditional on the old-prefix
`H_L` balance lemma and the full explicit definitions of its structural
actions. It is not a substitute for specifying those actions and the
recursive unit values in the final proof.


---

## I. Retained proof: Gray equality survives localization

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

## J. Retained proof: complete signed-strip algebra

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

## K. Retained proof: original target-cone algebra

### Theorem and explicit pair

For each of the four theories \(T=V+S\), the comparison in Q3 is not injective. One finite pasting diagram of dimension four has **original parallel degree-five cells** with the same Gray image that remain distinct after every original contextual inner letter landing in the final vertex is made an identity. This uses the semantic definition of an inner letter: its Gray image is an identity.

Put

\[
\Delta=\Sigma D^3\vee\Sigma D^2,\qquad \Gamma=\Delta\vee[1].
\]

The outer vertices are \(0,1,2,3\). Let \(p:2\to3\) be the last generating 1-cell. The first short hom has generating global 4-cell \(x:A^0\to A^1\); the second has generating global 3-cell \(B:\beta_0\to\beta_1\).

Use the left-variation disk notation of [D], §3, and write \(H=H_L(x,B)\). The expressions

\[
u=H e^1,\qquad v=(h^0\mathsf E);\mathsf D
\tag{1}
\]

are degree-five cells with exactly the same original source and target:

\[
h^0z_{U_0}e^1\ \Longrightarrow\ z_Sh^1e^1.
\tag{2}
\]

The path \(v\) passes through \(h^0e^0z_{U_1}\). Here \(e^1\) is the correcting inner square, \(\mathsf E\) its inner unary variation, and \(\mathsf D\) the placed outer unary variation of \(\bar r_1\), including the fixed prefixes and suffixes in [D]. This is exactly the typed pair in equation (8) of [D]. In the current theory [P], its equality is guarded by \(U(e^1)\). Parallelism already holds before that guard, by (2).

Our final-hom pair is

\[
c=u\mathbin{\triangleright}p,\qquad d=v\mathbin{\triangleright}p.
\tag{3}
\]

In Gray, \(e^1\) and \(\mathsf E\) are identities, and the complete tableau of \(H\) is that of \(\mathsf D\), with nonzero top tensor \(x\otimes\beta_1\). Thus \(\pi_1(c)=\pi_1(d)\). We construct a \(T\)-algebra receiving \(\Gamma\), killing all designated original final-target inner letters, and separating (3).

### 1. A function on the earlier free algebra

Let \(\mathcal C=F_T(\Delta)\), retained without any quotient. For a degree-five cell \(z\), collect its chronological word of unit-normalized contextual letters and let \(w(z)\) be the number of proper cut-zero \(H_L\) heads. Fixed lower prefixes and suffixes do not affect this count. Evaluate every unit specialization by its declared unit rule before counting.

#### Well-definedness

The original-free presentation [P], §§2 and 4, says that above degree four the only nontrivial top-word equations are the subdivisions and transports of outer unary heads. Other proper top heads are rigid. The guarded rows have only their unit specializations on original free pasting diagrams. None changes \(w\). Equal lower arguments cannot change whether an input is an identity, by positivity. Therefore \(w\) is well defined on cells.

Chronological concatenation and structural collection give

\[
w(1)=0,\qquad w(z\ast_kz')=w(z)+w(z')
\tag{4}
\]

for every defined degree-five composition; fixed actions by cells below degree five preserve \(w\). A lower-cut product in (4) is expanded into its two fixed actions. Every degree-five outer unary has count zero. These facts hold for each switch setting, since the switches act at degree four.

#### Inner degree-five letters have count zero

The two short homs of \(\Delta\) are individual globes. A proper cut-zero \(H_L\) uses their proper cells \(x,B\); its Gray tensor \(x\otimes\beta_1\) is nonzero. The uniform grammar's hemisphere restriction gives that same seed, not a new proper degree-five case. Fixed lower actions preserve this positive top tensor. Hence every contextual letter counted by \(w\) is Gray-positive. Every semantic inner degree-five letter has count zero. The short homs have no proper degree-five cells at all.

#### Inner degree-six letters balance the count

For every original contextual semantic inner degree-six letter \(z\) of \(\mathcal C\),

\[
w(s_5z)=w(t_5z).
\tag{5}
\]

Here is the complete positive-cut check from [P], §1. All degree-five comparison heads at positive cuts contribute zero.

| Degree-six head | Contributions on each degree-five face |
|---|---|
| Square on degree-five inputs | Each input once, in opposite orders |
| Unary with a degree-five moving input | That input once, plus preceding inner heads of count zero |
| Shifted \(W\) on degree-four inputs | Only inner degree-five moves; both counts zero |
| Shifted \(H_L,H_R,K\) | The degree-five moving input once, plus inner moves of count zero |
| Shifted \(J\) | Each degree-five variation once, plus inner moves of count zero |
| The next shifted join | Each degree-five input once, plus a positional comparison of count zero |

At cut one the possibilities are the unary raises, \(W\), and the \(H_L,H_R,K,J\) auxiliaries. At cut two there are two unary variations and the join; at cut three only the square. A new raising bridge above these seeds has positive-cut output degree at least seven. The list includes composite inputs, and all fixed contexts preserve the counts.

At cut zero the only proper degree-six principal on the two short homs is \(E_{32}(x,B)\), with nonzero tensor \(x\otimes B\). The left short hom has no proper degree-five variation, and the right short hom has no proper degree-four variation. Thus \(E_{41},E_{14},E_{23}\) and higher raising bridges needing such variations take their unit values. In the double-variation seed the right variation is an identity: \(G\) retains \(E_{32}\), and \(H\) is an identity. Every remaining unit branch is an identity or a contextual copy of that Gray-positive principal. There are no degree-six input globes. This proves (5), including semantic inner letters written with cut-zero head names.

### 2. A cone algebra

Adjoin vertex (3), keeping the restriction to vertices \(0,1,2\) exactly equal to \(\mathcal C\). Backward homs are empty and the diagonal hom at (3) is terminal. For each old vertex \(i\), the new hom \((i,3)\) has:

* one 1-cell \(p_i\), with only its iterated identities in degrees two through four;
* degree-five endomorphisms labelled \(n\in\mathbb N\) at the unique 4-cell;
* one degree-six cell \([n,m]:n\to m\) for every ordered pair \(n,m\in\mathbb N\);
* one cell on each parallel boundary in every higher degree.

Degree-five compositions add labels. A fixed degree-five action adds its label to both endpoints of a degree-six cell. Top degree-six composition is \([n,m];[m,r]=[n,r]\); other composites are the unique cells with the prescribed faces. This is a strict omega-category in each new hom: addition is commutative, and degree-six cells are unique for fixed faces.

Left action by an old 1-cell \(f:i\to j\) preserves each new degree-five label. Right action by \(p_j\) on an old cell in \((i,j)\) gives the unique new cell through degree four, sends \(z\mapsto w(z)\) at degree five, and takes the unique new cell on the images of the faces above degree five. Equation (4) makes these actions preserve structural compositions. Fixed-action invariance of \(w\) gives associativity with consecutive old outer spans. Same-dimensional cut-zero products are their prescribed Godement composites.

#### Operation values

Retain every old operation. At positive cuts in new homs use the identity comparison values of their strict structure. For a cut-zero head with final target (3) and output degree at most five, the right positive-degree arguments have degree at most four and are identities. Its declared unit value is therefore an identity. A vertex argument gives the already defined fixed action; it is not a new comparison head and can preserve the label of an earlier \(H_L\). In particular a new \(H_L\) with identity right input reduces to an outer unary, whose stationary edge is also an identity. Above output degree five take the unique cell on the prescribed parallel boundary. Use every declared unit branch throughout.

#### Axiom check

1. Old instances hold in the unchanged algebra \(\mathcal C\).
2. Structural instances hold by (4), fixed-action invariance, addition, and uniqueness on fixed higher boundaries.
3. New instances through degree four have unique values.
4. Every intrinsic new degree-five head has label zero, so all degree-five defining pairs built from such heads agree. Exterior transports of old outer unaries also have label zero. The separately prescribed transport of the degree-four square was covered in item 3.
5. An old guarded instance under an exterior action keeps its old premise. Since \(w\) is well defined on the old algebra, right action preserves every equality valid there. It need not preserve the stronger implication obtained by replacing the old identity premise with identity of its transported image.
6. Every new equation of degree at least six holds when its terms are defined and parallel, by uniqueness. The face recursion supplies globular boundaries, and declared unit branches agree with these values. This explicitly uses actual parallelism; equal Gray tableaux are not assumed to supply it.

Item 5 is exactly the supplied partial-Horn presentation. [r5], Response 10, “Quotient equations and the window induction,” specifies the auxiliary premise as identity of the **bare inner comparison** on the source histories. [P], §2, closes established equations under fixed contexts. It gives no rule replacing \(U(e^1)\) by \(U(e^1\triangleright p)\). The exterior/balancing schemas for principal mixed operations do not supply this transport for \(H_L\).

This defines a \(T\)-algebra \(\mathcal A\) separately for every switch set. Alternatively choose the both-switch old algebra; the resulting model also separates the same original pair in either weaker theory.

### 3. Every designated final-target inner letter is killed

Assign \(\Delta\) by its generators in \(\mathcal C\), and assign \(p\mapsto p_2\). We check every original contextual semantic inner letter with global target (3).

**Through degree four**, every image in a new hom is an identity.

**In degree five**, an intrinsic new head has label zero. An old head transported to the final target has count zero if semantic inner, by the degree-five lemma. A nonzero old Gray top chain remains nonzero after tensoring with the final vertex; thus an old proper \(H_L\) cannot become an additional semantic-inner exception merely from this transport. Fixed lower contexts preserve the count.

**In degree six**, a positive-cut inner head has equal counts on its degree-five faces by the table above, so its image is \([n,n]\), an identity. An old semantic inner head transported to the final target has this property by (5). On the original diagram \(\Delta\vee[1]\), the only proper cut-zero degree-six principal with two positive short inputs is still \(E_{32}(x,B)\), possibly transported across the final vertex; its Gray tensor is nonzero, as is that of a unit-retained copy. All other relevant cut-zero unit branches are identities. A proper degree-five moving input in the old long hom has only the terminal vertex on its right, so any outer unary there has its stationary-unit value. Thus no original semantic inner head carries an unbalanced \(H_L\) count.

**From degree seven onward**, parallel degree-six cells in a new hom are equal. Hence the next cell on that parallel boundary is the identity on the common cell. This applies recursively at every higher rank.

The assignment therefore factors through

\[
F_T(\Gamma)/\{3\}\longrightarrow\mathcal A.
\tag{6}
\]

### 4. Separation

The values of (3) have labels

\[
w(He^1)=1,\qquad w((h^0\mathsf E);\mathsf D)=0.
\]

Fixed 4-cell actions preserve the count. The first expression has one proper \(H_L\); \(\mathsf E\) is an inner unary and \(\mathsf D\) an outer unary. Equation (6) proves

\[
q(c)\ne q(d),\qquad \pi_1(c)=\pi_1(d).
\tag{7}
\]

They are original parallel cells by (2). The parameters are \(M=O_{\rm inv}=\varnothing\), \(O_{\rm triv}=\{3\}\), and \(\dim\Gamma=4\).

The obstruction is the unreduced earlier auxiliary. Killing \(e^1\triangleright p\) does not make \(e^1\) an identity in its earlier hom. Taking faces of a proposed higher principal transport does not repair this: the two candidate principal cells need not satisfy its actual-parallelism premise, precisely because their candidate \(H_L\) faces can have labels 1 and 0.

This answers the target-only Gray identification negatively for all four settings, and also settles that assertion through degree five in Q5. It gives an explicit nontrivial fibre. It is not a decision procedure for all fibres and does not by itself settle Q1 or Q2.

### Sources

All links are pinned to commit `c2cdef046006f3bc3dab12db61bed38d969599b3`.

* [P: constructor and relation tables](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Response 1, §§1–2 and 4: seeds, unit branches, guards, and original-free top equations.
* [D: typed factorization](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-every-level-r4-2026-11-18.md), §§2–3, especially equations (7)–(9): the originally parallel pair (1) and its complete Gray tableau.
* [r5: disk and quotient equations](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md), Responses 8–10, especially “The two variations at once” and “Quotient equations and the window induction”: \(H_L\)'s tensor, unit-retained \(E_{32}\), and bare guards.
* [r8: minimum on pasting diagrams](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md), Response 1: guarded conservativity on original free algebras and optional degree-four splits.


---

## L. Retained proof: target-cone head audit

This checks the target-only countermodel being written in `target-quotient.md`. The original prefix algebra is kept in full; the degree-5 label below is a readout used by the action into the new final hom, not a replacement of the old cells. The underlying diagram is

\[
  \Delta=\Sigma D^3\vee\Sigma D^2,\qquad
  \Gamma=\Delta\vee[1].
\]

Write its outer vertices as `0,1,2,3`, its final 1-generator as `q:2→3`, the left top 4-generator as `X:A⁰⇒A¹`, and the right top 3-generator as `B:β₀⇒β₁`.

### 1. Guard scope

P, Researcher Response 1 §2, first specifies typed substitution instances and then allows their chronological replacement under fixed actions. The guarded `H_L` relation has premise `U(e¹)`, where `e¹` is its correcting degree-4 square in the original `(0,2)` hom. Applying the fixed action by `q` to a valid instance retains the premise `U(e¹)`. It does not replace that premise by `U(e¹q)`.

The current base has exterior transports for cut-zero unaries and for the degree-4 positional square. It has no unconditional exterior transport for `H_L`. The guarded vertex/bracketing rules for principal binary tensor operations do not supply such a transport for `H_L`. Higher principal transport equations additionally require their actual two immediate boundaries to agree; this premise cannot be inferred from equality of their Gray images.

In the original prefix 4-skeleton, `e¹` is proper. Both its 3-inputs are proper globe faces, and its positive degree-4 weight is nonzero. Thus the `H_L` guard fails in the prefix in every switch setting. This remains true in the model because its prefix skeleton through degree 4 is the original free skeleton.

### 2. An originally parallel separating pair

The full placement of the relevant relation is given by [directed-interchange-every-level-r4-2026-11-18.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-every-level-r4-2026-11-18.md), §3, equations (7)–(9).

With the source's notation,

\[
 H_L:h^0z_{U_0}\Longrightarrow z_Sh^1,
\]

and the two 5-cells

\[
 H_Le^1,
 \qquad
 (h^0\mathsf E)\,;\,\mathsf D
\]

have the same original source and target:

\[
 h^0z_{U_0}e^1
 \Longrightarrow
 z_Sh^1e^1.
\]

The second route passes through `h⁰e⁰z_U1`. This is a typing statement before any quotient and does not require `e¹=1`. The later V presentation retains their equality only under that identity guard.

Consequently

\[
 c=(H_Le^1)q,
 \qquad
 d=((h^0\mathsf E)\,;\,\mathsf D)q
\]

are original parallel 5-cells on `Γ`. Their entire Gray tableaux agree: `e¹` and `E` have identity Gray values, and `H_L` and `D` have the same specified Gray tableau. In the proposed model `c` has degree-5 label 1 and `d` has label 0. Neither the `H_L` letter nor the `D` letter has zero Gray top chain; their common top atom is the contextual tensor `X ⊗ β₁`.

### 3. Output-degree-5 axioms

The only positive head readout in the prefix is the proper cut-zero `H_L(X,B)`. Its unit branches have readout zero: a unit `X` gives an identity, and a unit `B` gives an outer unary. Every other proper degree-5 head has readout zero.

The only positive top equations in the original prefix concern outer unaries; their readouts are zero on both sides. P's original-free-object theorem reduces the guarded rows to their unit specializations there. It follows that the number of these proper `H_L` letters is invariant under every old degree-5 equation. The prefix algebra is unchanged, so all its identity tests retain their original truth values. The only factorization conclusion using the exceptional `H_L` has the false rank-4 proper-square test above; its unit instances have readout zero on both sides. The two switches act only in degree 4.

At final target 3 the skeleton through degree 4 is singleton in each populated globular sort. Direct degree-5 heads are assigned label zero. Guards can newly succeed here, including guards that test a degree-5 positional cell. This is harmless: every intrinsic output-degree-5 conclusion has label zero on both sides, and its required actual parallelism makes both sides the same cell. The unit branches are identities or zero-labelled unaries, `W`, `K`, or `H_R`. No unit branch of a different output-degree-5 constructor introduces the exceptional proper prefix `H_L` after `q`.

Fixed actions preserve degree-5 labels and top composition adds them. A contextual instance of a valid prefix equation has equal labels after the action by `q`. In particular the cone construction does not assume that an arbitrary contextual guard can be reevaluated after whiskering.

### 4. Original semantic-inner letters through degree 5

Every original letter of degree at most 4 landing in 3 is sent to an identity by the singleton lower skeleton. For degree 5, a positive label can arise only from an exterior-whiskered proper `H_L(X,B)` from the prefix. On these two short globes its Gray image has top atom `X ⊗ β₁`, with coefficient one; fixed exterior vertex factors preserve that nonzero tensor. Such a letter is not semantic-inner. Every original degree-5 letter whose Gray value is an identity therefore has label zero and is an identity in the target hom.

This qualification is necessary. An earlier candidate based on an outer unary `E31(ℓ,b)` with a semantic-inner moving input `ℓ` would itself be semantic-inner and would be killed by the stated quotient. The `H_L` witness has nonzero Gray image and avoids that problem.

### 5. Exhaustion of output-degree-6 heads

The short homs of `Δ` are the globes `D³` and `D²`. In the original free algebra they have no proper cells above global degrees 4 and 3, respectively. In particular there is no proper original moving 5-cell in either short hom. The final new span `[1]` has only its vertex in hom degree zero. A proper cut-zero operation must therefore use the original two positive short spans.

The complete grammar is P §1. In output degree 6 it gives the following cases.

| Family | Effect on the number of prefix `H_L` labels |
|---|---|
| Proper cut-zero `E32(X,B)` | The negative route `W;f_x;H_L` has one label; the positive route `c_x;b_x;K` has zero. Its Gray top atom is `X ⊗ B`, nonzero, so this head is not semantic-inner. |
| Cut-zero `E23` | A proper right 4-variation would be needed; the original right short globe has none. The principal is a prescribed unit specialization. |
| Cut-zero unary `E41` or `E14` | A proper original moving 5-cell in a short hom would be needed; there is none. Across the final span the stationary edge is an identity, so the head is the specified identity on the transported moving cell. |
| Double-variation auxiliaries `G,H` of output degree 6 | The right variation `y` is a unit. The declared branches are `G=E32`, `H=1`. The only retained nonzero imbalance is again the Gray-positive `E32`. |
| First raising auxiliaries of output degree 6 | Their new moving input would be a proper original 5-cell in a short hom. Unit evaluation reduces them to existing heads or identities. Any retained `E32` is covered above. |
| Positive-cut unary or positional heads | Each original degree-5 argument is inserted once on each side. Every proper degree-5 comparison introduced in their defining boundaries is at positive cut and has label zero. Thus the two boundary labels are equal. |
| Positive-cut `E22` | Its degree-5 boundary comparisons are shifted unaries, the shifted join, and positional comparisons, all labelled zero. |
| Shifted `H_L,K,J` of output degree 6 | Their boundary words are respectively `hx→xh`, `axbc→xhf`, and `yaxbc→xhyf`. Each degree-5 input `x` or `y` is used once on each side; the degree-5 comparison heads `a,b,c,h,f` have label zero. |
| Shifted `H_R` or shifted join of output degree 6 | The two words use the same degree-5 inputs once each, and the lower comparison heads have label zero. |
| Input 6-globes | None exist in `Γ`. |

Structural contexts add identical contributions on both sides and preserve these conclusions. A contextual letter with the proper `E32` head remains Gray-positive: in the tensor of the two short globes, the top basis tensor is positive and cannot be cancelled by a fixed context.

It follows that every original semantic-inner degree-6 letter landing in 3 has equal degree-5 labels on its two faces. The target's lower 4-faces are already equal. The unique degree-6 filler of that equal pair is therefore an identity.

### 6. Degrees at least 7

The model has a unique cell between each parallel pair above degree 5. Any two parallel degree-6 cells are consequently equal. The two faces of every original degree-7 head are parallel degree-6 cells, so its value is an identity; induction gives the same conclusion in all higher degrees. This proves that all original semantic-inner letters landing in 3 are killed, including those whose outer head is not a positive-cut constructor.

All equations of output degree at least 6 that have parallel sides hold by uniqueness. The presentation's explicit parallelism premises are used here; they must not be discarded.

### Audit conclusion

The construction separates the stated original parallel pair while satisfying the specified target-only killing condition. The distinction depends on the guard being evaluated before the final exterior action. It does not assume an inverse or cancellation and is independent of both degree-4 switch choices.


---

## M. Retained proof: target quotient through degree four

Let

\[
 \Gamma=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_n,
 \qquad t=a_n,
\]

and let `Q=F_{V+S}(Γ)/{t}`, with no marked generators and no inverted letters. Here a designated original inner letter means a contextual letter whose image under `π₁` is an identity, as in the problem statement. For every initial outer vertex `a_i`, the comparison

\[
 Q(a_i,t)\longrightarrow\mathfrak F(\Gamma)(a_i,t)
\]

is bijective in global degrees at most four. This is independent of `S`. Together with the degree-five `H_L` countermodel, it makes degree five the first possible failure of the target-only comparison.

### Sources

The constructor and guard presentation is [P, Researcher Response 1 §§1–2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md). The explicit low equations are [T, §2, equations (7)–(18)](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md). T §5.2 proves that these equations, after the inner identities, give the Gray tensor presentation through global degree four. The later join `h` has the unconditional equation `h e = r̄₁` recorded in P §2.

### 1. Degrees at most three

The first proper inner constructors have global degree four. Killing them can identify their 3-faces, but it cannot change ranks at most two: their faces are already parallel. Killing higher-dimensional letters does not give additional equalities in ranks at most two for the same globularity reason. These ranks therefore coincide with the Gray ranks.

Every nonstructural degree-three head has operands of ranks at most two. Accordingly, a relation between 3-cells can enter another 3-term only through structural composition or a fixed action. Any such structural context lifts to a context on the 4-cell witnessing the relation. If the resulting 3-term lands in `t`, the lifted contextual 4-letter lands in `t` as well and is designated inner.

The global Gray quotient identifies 3-cells by the source and target relations of the original inner 4-letters, under those structural contexts. All of these relations are consequently already imposed at final target `t`. Conversely every imposed relation has equal Gray images. Hence the comparison is bijective through degree three.

No new kinds of 3-terms are needed after this quotient: every 3-composition attaches along a face of degree at most two, and those faces have not changed. Every quotient 3-cell has an original representative.

### 2. The degree-four generating letters

The proper degree-four heads are input globes, the outer unaries `r,t`, the inner positional square `ι`, and the join `h`, with their fixed contexts. There are no other proper degree-four heads in P.

At target `t`, the contextual `ι` letters are identities by definition. The contextual joins contribute no additional generators. Indeed, apply any final-target context to the unconditional equation

\[
 h\,\bar e=\bar r_1.
\]

The contextual correcting square is a designated inner 4-letter, hence an identity. Structural functoriality then gives the equality between that contextual `h` and the contextual `r̄₁`. This does not require a guarded relation or cancellation of a nonidentity cell.

Thus input 4-globes and outer unaries suffice, together with structural composition and fixed actions.

### 3. Earlier 3-equalities are respected by the outer unaries

Let `ℓ:F⇒F′` be an original contextual inner 4-letter in an earlier hom. Its Gray image is an identity. For any suitable stationary edge `b`, the outer unary variation

\[
 E_{31}(\ell,b)
\]

has identity Gray image as well. After any exterior action making its target `t`, it is therefore one of the designated semantic-inner 5-letters. Its two 4-faces are the two values of the preceding outer unary, with one pure insertion of `ℓ` on each side. Those pure insertions are contextual inner 4-letters landing in `t` and are identities there. Killing the 5-letter therefore identifies the two preceding outer-unary values. The right-variable constructor `E13` gives the identical argument for `t`.

This handles one generating earlier 3-relation. Functoriality handles its structural contexts, and concatenation of equality derivations handles every earlier Gray 3-equality. Therefore the final-target outer unaries depend only on the Gray classes of their 3-inputs. This argument uses the semantic definition of inner letter; merely killing positive-cut heads would not suffice.

For `h`, the same property follows from its already proved reduction to `r̄₁`; no additional transport law for `h` is needed.

### 4. Newly composable 4-paths and interchange

Identifying 3-cells can enable new top compositions of 4-cells. They must not be omitted. Every resulting 4-cell is a path of original contextual 4-letters over the quotient set of 3-vertices. A nonstructural 4-head has only lower-dimensional operands. Each 3-operand has an original representative, and every lower attachment of its pads is along a face of degree at most two. Those attachments have not changed, so an original contextual-letter representative exists.

The earlier-3 invariance from §3 makes the value of each generating letter independent of the chosen representatives. Top composition is then ordinary concatenation over quotient 3-vertices.

The final hom is strict through global degree four. For two original generating 4-letters in interchange position, the prescribed elementary 5-comparison is an original semantic-inner contextual letter at target `t` and is killed. Its typing only requires the appropriate lower attaching faces, which have original representatives. Interchange for arbitrary newly composable 4-paths follows by induction on the two path lengths: structural functoriality expands each lower composite into a succession of exchanges of individual letters, and each such exchange is one of these killed comparisons. Thus this argument does not assume that every newly formed 5-head was individually designated.

### 5. Identification with the Gray presentation

After the preceding reductions, the remaining generators have precisely the tensor-degree patterns

\[
 (3),\quad (2,1),\quad(1,2),\quad(1,1,1)
\]

in global degree four: input 4-globes, left and right outer unaries, and the triple represented equally by `r(χ(a,b),d)` and `t(a,χ(b,d))`.

All required tensor relations are available at target `t`. Equations (7)–(13) provide the subdivisions and exterior transports. In (14)–(17), every correction is a contextual inner 4-letter landing in `t`, so it is an identity. Equation (18) gives the two names for the three-factor atom. These are exactly the generators and relations whose Gray exactness through degree four is established in T §5.2. Section 3 above ensures that the earlier input classes used in that presentation are respected even though those earlier homs were not themselves quotiented.

Consequently the Gray generators give a well-defined inverse to the comparison in degrees at most four. Its composite with the comparison is the identity on every Gray atom. Conversely, every final-target quotient cell is a composite of the listed generators by §4, and the reductions and relations identify it with the corresponding Gray expression. Hence the other composite is also the identity.

Neither optional split changes the conclusion: after the final contextual inner squares have become identities, both split equations are already identities. The proof therefore applies to all four `V+S`.


---

## N. Retained proof: degree-four localized grid

### Scope

These results concern the four theories V+S defined by the supplied repository. They establish a finite equality algorithm through queried degree three for arbitrary object selections when M is empty, and finite certificates for specified degree-four groupoids on seven two-row grids. They do not decide the full M=empty branch of Q3, nor the branch in which only the dimension of the generating diagram is bounded by four.

The degree-four calculations are exact for the seven stated diagrams and boundary intervals. They are not evidence that may be substituted for a proof covering all widths or all dimensions.

### 1. Equality through degree three for arbitrary object selections

#### Theorem

Let Γ be a finite globular pasting diagram and M=empty. For arbitrary O_inv and O_triv, equality and strict invertibility of original cells of dimensions one, two, and three in

\[
F_{V+S}(\Gamma)[O_{\rm inv}]/O_{\rm triv}
\]

are decidable uniformly in the supplied data. A cell in these dimensions is invertible exactly when it was an identity before this localization and quotient.

This does not bound the dimension of Γ. Its bound is on the queried cells.

#### Finite data

The all-degree presentation, Response 1, §3, supplies global finite bounds on the first three ranks. With its notation, ranks one and two have bounds g, and each 3-history has at most

\[
M_3=g+\binom g2
\]

atomic events. An event is an input-globe advance or a named adjacent slot crossing. Therefore the entire 3-skeleton of the original free algebra is finite and computable. This includes all choices of its lower faces, all partially defined operations with output degree at most three, and their values. Equality in those original finite sets is computed by the given original normalizer.

There are also finitely many original contextual inner 4-letters. Their fields have ranks at most three; their contexts have one pair of pads at each smaller rank; and every field ranges over the preceding finite skeleton. The uniform constructor table lists their tags. Thus one can list the letters, their two 3-faces, and their global 0-targets.

#### Algorithm

1. Compute the original finite skeleton through rank three, including its operation tables.
2. For every original contextual inner 4-letter ℓ whose global 0-target belongs to O_triv, put its source and target 3-cells into the same proposed class.
3. Compute the least congruence on the finite 3-skeleton containing these pairs. Repeatedly apply every partially defined operation of output rank at most three to equal inputs, merge the output classes, and stop when no new merge occurs.
4. Compare the final classes of the queried cells. For invertibility, test whether the original cell is an identity.

This algorithm is finite: each iteration merges classes in a fixed finite set, and all operation tables are finite.

#### Completeness

The first proper inner letters have degree four. Inverting such a letter adds a degree-four inverse and two degree-four cancellation equations. Their faces give only the already valid equations on its source and target, so no additional equality in ranks at most three results. Inverses of inner letters of larger rank likewise impose no lower-rank equality.

Killing an inner 4-letter ℓ:s→t imposes exactly the new degree-three equation s=t at the level under consideration. Killing an inner letter of degree at least five identifies cells of degree at least four that were already parallel; its lower faces therefore give no additional equations through degree three. The original presentation explicitly checks parallelism for guarded equations. Its constructor boundary identities are the lower consequences already included in the original skeleton.

The new degree-three equations are parallel: they do not change any degree-two face. Consequently they do not enable any previously undefined operation of output degree at most three. The domains of those operations are determined by faces of ranks at most two. Every value of such an operation in the quotient therefore has an original representative among the finite table entries. This proves that finite congruence closure computes the complete quotient 3-skeleton.

The contextual-letter convention also includes the effect of earlier selected objects. A letter into a selected object can be right-whiskered to a later object; congruence closure under the finite fixed-action tables propagates its source-target equation to that later interval. Merely testing whether the query's final target lies in O_triv would not implement the algorithm.

#### Invertibility

The original rank-one and rank-two lengths and rank-three atomic event count are nonnegative, additive under top composition, and positive on every proper original cell. Every new degree-three equation above preserves the event count: the two faces of an inner 4-square have the same named events, in different orders. There are no inverse terms of ranks at most three because M is empty. These nonnegative counts therefore descend to the quotient skeleton and rule out a two-sided inverse for every proper cell. Identities remain invertible.

#### Sources

- `directed-interchange-all-degree-presentation-2026-11-22.md`, Response 1, §§1–3: contextual-letter grammar, guards and their parallelism test, and the global bounds in ranks one through three.
- `lax-interchange-every-dimension-r10-2026-11-20.md`, Response 8: the complete finite slot/history description through rank three.
- The original question's (M6), for deciding equality in the original finite skeleton.

### 2. The exact degree-four presentation on a two-row grid

Let

\[
\Gamma_{2,n}=\Sigma[2]\vee\Sigma[n].
\]

Its outer vertices are 0,1,2. Set M=empty, O_inv={2}, and O_triv=empty. Fix the two extreme 2-cells: all n column advances before the two row advances, and the two row advances before all column advances.

The degree-three cells between these extremes are the finite schedule classes of r10, Responses 6–7. A schedule is recorded by a sequence of named events (row,column), with row either 0 or 1. A state (x,y), with 0≤x≤y≤n, records the numbers of columns still before the two rows. Event (0,x) changes (x,y) to (x−1,y). Event (1,y) is allowed when x<y and changes (x,y) to (x,y−1).

The (K15) equations identify the binary rectangular expansions. The program computes exactly their finite contextual congruence, without cancellation of a prefix or suffix.

Every proper 4-letter in this interval is a contextual inner interchange

\[
(P,F,G,Q):PGFQ\longrightarrow PFGQ,
\]

where F and G are nonempty consecutive event runs of row 0 and row 1 on disjoint spatial intervals. The exterior 3-pads P and Q are normalized as 3-cells. The two split equations are

\[
\begin{aligned}
(P,F_1F_2,G,Q)
&=(P,F_1,G,F_2Q)\,(PF_1,F_2,G,Q),\\
(P,F,G_1G_2,Q)
&=(PG_1,F,G_2,Q)\,(P,F,G_1,G_2Q).
\end{aligned}
\]

Both splits already hold in V on these two-row grids: the opposite operand is a literal crossing after the indicated stationary balancing. They, lower-label equality, and the structural identifications are the complete degree-four equations here. Therefore all four switch choices have the same degree-four presentation on this interval. This is the completeness statement proved in r10 Response 6, drawing on r9's doubled-grid description.

Every listed 4-letter has global target 2 and is designated for inversion. There is no inversion through degree three, and no new lower cell values are introduced. Every degree-four term in the localization is consequently a path in these letters and their formal inverses, with the listed split equations. Higher inverses introduce no extra equation in this 4-skeleton. Thus its degree-four category on the chosen degree-three vertices is precisely the groupoid given by this finite presentation.

### 3. Finite free-group certificates

For each width n=2,...,8, the supplied program constructs that finite groupoid presentation and a spanning tree of its underlying connected graph. Collapsing the tree gives the presentation of one vertex group. A non-tree edge is a group generator. A binary split a·b=c gives the relator abc⁻¹ after tree edges are replaced by the identity.

The subsequent proof steps are elementary Tietze eliminations. Whenever a generator g appears exactly once, with either sign, in a relator, solve that relator for g, replace g by the resulting word in all remaining relators, and delete g and the solved relator. Each such step is an isomorphism of presented groups. No heuristic conclusion is drawn if this process leaves relators.

For all seven widths it leaves no relators:

| n | Degree-three vertices | Proper contextual 4-letters | Binary split equations | Generators after tree collapse | Verified eliminations | Free rank |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 1 | 0 | 1 |
| 3 | 2 | 7 | 2 | 6 | 2 | 4 |
| 4 | 7 | 34 | 18 | 28 | 16 | 12 |
| 5 | 25 | 147 | 106 | 123 | 86 | 37 |
| 6 | 85 | 610 | 528 | 526 | 400 | 126 |
| 7 | 285 | 2,488 | 2,428 | 2,204 | 1,748 | 456 |
| 8 | 964 | 10,050 | 10,690 | 9,087 | 7,404 | 1,683 |

Each row certifies the exact isomorphism type of every vertex group in that connected interval. The groupoid itself is determined up to isomorphism by its displayed finite vertex set and the free group at one chosen vertex. Once tree paths are fixed, parallel paths are compared by replacing tree edges by the identity, applying the recorded generator eliminations, and freely reducing the resulting words. This gives a terminating equality procedure for the indicated intervals and widths. All their original degree-four cells are invertible by the selected marking.

The list of ranks is not an all-width theorem. No claim is made here that the elimination process always succeeds, or that the localized higher-dimensional categories have free vertex groups.

#### Reproduction

The complete standard-library program is `verify_inner_grid_groups.py`. It grounds the actual finite presentations, emits every elimination as a JSON certificate, and then checks the serialized certificates by replaying the stated elementary transformations.

Run:

```sh
python verify_inner_grid_groups.py --output inner-grid-certificates
python verify_inner_grid_groups.py --verify inner-grid-certificates/width-8.json
```

The first command writes `width-2.json` through `width-8.json` and `summary.json`. Each width certificate records the spanning tree, hashes of the grounded presentation, every solved relator and replacement word, the surviving generators, and the complete remaining relator set. The replay checker recomputes the initial finite presentation, checks every eliminated generator appears exactly once in the asserted current relator, checks the replacement word solves that relator, applies the replacement everywhere it is needed, and compares the final presentation.

The grounding functions are adapted from these exact repository blobs:

- `scripts/e6/grid_loop_words.py`, blob `c70ef2079e8fd72717b5b861eaa22bdab699c9a4`.
- `scripts/e6/check_interchange_grid_contractions.py`, blob `85b300ac27b08d691865de3afd1eebcdacac3b8b`.

The only source files required to run the new verifier are included in the one program; it does not import the repository or any third-party package.

### 4. Two obstacles to extending these results

First, the localization is not faithful on original degree-four cells, even with M empty. On Γ_(2,4), the two rectangular expansions of a 2-by-2 4-tile have equal first corners a and last corners b but distinct middle routes u and v. The original theory gives a·u·b=a·v·b. After the marked inner corners become invertible, cancellation gives u=v. The distinctness of the original middle routes and equality of the padded routes are checked in `check_interchange_grid_five.py` and explained in r10 Response 9. Both splits used in this example already hold in V on the two-row grid, so it applies to all four S.

Second, a normal form for ordinary semigroup diagrams cannot be imported without checking the exchange relations. Ordinary diagram groups identify exchanges of independent rewriting steps. Here an arbitrary exchange of degree-four steps is a degree-five cell, not an equation between degree-four paths. Cancellation of rectangular subdivision corners supplies some such equations, but only when the two routes extend to the specified composite-input rectangle. It has not been proved that this generates precisely the exchange relation needed for a general diagram-group model.

These are precise gaps in that proposed extension. The finite calculations do not close them.


---

## O. Retained proof: finite unconditional extensions

### Precise scope

For each of the four theories `T = V + S`, and each finitely presented monoid `Q`, the construction below adds finitely many **unconditional equations in one finite cyclic matching arity**, using only the existing signature. The resulting theory `E_Q`:

* has exactly the same free algebras as `T` on every unmarked finite pasting diagram;
* is admissible and has the same Gray and strict quotients;
* realizes `Q` as a retract of a degree-five endomorphism monoid after marking one degree-two generator on the fixed diagram `Σ[2] ∨ Σ[4]`;
* reduces the word problem and unit problem of `Q` to queries about original, unlocalized degree-five cells of that fixed diagram.

The added equations have no inverse or cancellation premises. The auxiliary reverse-directed variable is subject only to its globular typing conditions. No new operations are added.

This is a result about **finite unconditional extensions of `V+S`**, not an undecidability result for any of the four unchanged theories. The actual presentation of `V` is partial Horn: its identity guards are semantic premises. Consequently this construction is not, by itself, a completely unconditional presentation of the entire theory `E_Q`. It also uses a cyclic matching arity for the new laws, rather than requiring every axiom arity to be a pasting diagram.

### 1. Source facts used

The construction uses the following explicit facts from the repository:

1. On `Γ = Σ[2] ∨ Σ[4]`, the doubled-block construction gives degree-four loops `X,Y` on consecutive degree-three intervals. After inserting the fixed flanks, both are degree-four endomorphisms of the same full degree-three block. If the first degree-two generator `a₁` is an identity, both loops are identities. See `free-model-invertibility-2026-11-27.md`, Response 1, “Two loops and their crossing”; and `lax-interchange-every-dimension-r5-2026-11-20.md`, Response 2.
2. For every positive integer `j`, the native degree-five square `c_j = δ(X^j,Y)` has, with those fixed flanks, faces `YX^j` and `X^jY`. The composites below are actual chronological paths in the original free algebra. See the same source and `directed-interchange-all-degree-presentation-2026-11-22.md`, Response 1, §5.
3. The outer square splits in both arguments. The degree-four inner square splits in either argument whenever the other argument is a literal outer crossing. These restricted laws belong to the common base and therefore hold in every switch setting. See the all-degree presentation §2 and the low equation table (7), (20), (21).
4. The separating algebra in the first free-model-invertibility response allows arbitrary degree-five monoid labels on temporal squares, subject to the identity-operand cases, while all other proper degree-five heads have identity labels. The arbitrary-monoid version is checked explicitly in §7 below.

All compositions below are in diagrammatic order. Products of `X,Y` are degree-four compositions along degree three; products of degree-five arrows are along degree four. A displayed degree-four prefix or suffix on a degree-five arrow means the corresponding fixed whiskering.

### 2. Why a reverse-directed degree-two variable is invisible on unmarked pasting diagrams

Let `Θ = ΣΘ₁ ∨ ··· ∨ ΣΘ_n` be an ordinary finite globular pasting diagram. Its global degree-one cells on an interval `(i,j)` are tuples of vertices of `Θ_{i+1},...,Θ_j`. Order each factor's vertices in the string order of the pasting diagram and define the height of such a tuple to be the sum of its vertex indices.

A nonidentity degree-two generator, with any permitted degree-one whiskers, advances at least one factor vertex and decreases none. Thus it strictly increases this height. Top composition adds the increases. There are no additional proper operation heads in degree two: elementary interchangers begin in degree three. The degree-two equations preserve the two endpoint tuples. Consequently every nonidentity degree-two cell strictly increases height.

Therefore, if a free unmarked algebra on `Θ` has degree-two cells

\[
a:f\Rightarrow g,\qquad a':g\Rightarrow f,
\]

then both are identities. This is also the low-rank acyclicity behind the rank-two bound in the all-degree presentation §3.

Let `K` be the finite matching arity obtained from `Γ` by adding one variable

\[
a':t(a_1)\Rightarrow s(a_1)
\]

with the opposite degree-one faces to `a₁`. There are **no** equations `a₁a'=1` or `a'a₁=1` in this arity. Every assignment of `K` into an unmarked free algebra on a finite pasting diagram nevertheless sends `a₁` and `a'` to identities. Hence it sends `X,Y`, all the `c_j`, and all routes built below to identities.

This fact is what permits arbitrary finite native equations in the following terms to be added without changing any unmarked free algebra.

### 3. Finitely many common-boundary routes

Fix a finite monoid presentation

\[
Q=\langle \gamma_1,\ldots,\gamma_r\mid u_\ell=v_\ell\;(1\le\ell\le m)\rangle,
\]

where each `u_ℓ,v_ℓ` is a finite word in the displayed generators, possibly empty. Take `r≥1`; an unused generator with a relation making it the identity can be added when needed.

Set

\[
N=r+1,\qquad P=X^N,\qquad S=YP,\qquad T=PY.
\]

Define native degree-five routes `U₀,U₁,...,U_r:S→T` as follows.

* `U₀` moves `Y` past the `N` copies of `X` one at a time, using `c₁` at every step.
* For `1≤i≤r`, put `j_i=i+1`. First apply `c_{j_i}` to the initial `YX^{j_i}`, with the remaining `X^{N-j_i}` fixed. Then move `Y` past each remaining copy of `X` using `c₁`.

For example, `U_i` begins

\[
YX^N\xrightarrow{\;c_{j_i}X^{N-j_i}\;}X^{j_i}YX^{N-j_i}
\]

and ends at `X^NY`. Every step has its required native prefix and suffix. These routes exist before any localization or additional equation.

For a nonempty word `w=i₁···i_k` over the alphabet `{0,1,...,r}`, define the native route

\[
C(w):Y^kP\longrightarrow PY^k
\]

by moving the rightmost pending `Y` across `P`, choosing the route `U_{i_j}` at step `j`. Its exact chronological factors are

\[
C(w)=\prod_{j=1}^k
  Y^{k-j}\,U_{i_j}\,Y^{j-1}.
\tag{1}
\]

The state after `j` steps is `Y^{k-j}PY^j`. Thus (1) is well typed in the original algebra. In particular all `C(w)` with the same length have identical original source and target.

The symbol `0` is a neutral route index, not a new monoid generator.

### 4. The finite list of additional unconditional equations

All the following equations are universally quantified over the single arity `K`. The variable `a'` does not occur in their terms; it only restricts assignments by its opposite globular boundary.

1. Equate the degree-four cells `S=T`.
2. Equate `U₀=1_S`. This degree-five equation is parallel after equation 1.
3. For each `1≤i≤r`, impose the native parallel-path equation

   \[
   C(i0)=C(0i).
   \tag{2}
   \]

4. For each presentation relation `u_ℓ=v_ℓ`, interpret its letters as route indices, put

   \[
   k_\ell=\max(1,|u_\ell|,|v_\ell|),
   \]

   and impose the native parallel-path equation

   \[
   C\bigl(u_\ell 0^{k_\ell-|u_\ell|}\bigr)
   =
   C\bigl(v_\ell 0^{k_\ell-|v_\ell|}\bigr).
   \tag{3}
   \]

There are `r+m+2` equations, all in degrees four and five. No displayed term requires a formal inverse. Apart from the explicit lower identification before `U₀=1_S`, every new degree-five relation is between native parallel routes already present before imposing any new relation. Thus the construction does not conceal an inverse premise in a typing condition for a monoid product.

Let `E_Q` be `T` with these equations.

### 5. Admissibility and preservation of the free pasting-diagram algebras

For any unmarked finite pasting diagram `Θ`, §2 shows that every assignment of `K` into `F_T(Θ)` makes `X,Y` identities. Every added equation therefore evaluates to an identity equation. Hence `F_T(Θ)` is already an `E_Q`-algebra.

Conversely every `E_Q`-algebra is a `T`-algebra. The free extension of an assignment of the generators of `Θ` into an `E_Q`-algebra is the unique `T`-homomorphism from `F_T(Θ)`; it preserves the additional equations because its source and target are `E_Q`-algebras. Thus

\[
F_{E_Q}(\Theta)\cong F_T(\Theta)
\]

by an isomorphism fixing every generator, naturally under substitutions. This preserves the combinatorial description, expanded basis, and absence of reverse elementary interchangers on unmarked diagrams.

The new terms `X,Y` are inner degree-four loops. In every Gray algebra both are identities; the `c_j` and every `U_i,C(w)` are then identities as well. The additional equations consequently hold in every Gray algebra, and in every strict algebra. Since `E_Q` extends `T`, its inner-identity algebra class is exactly the same as that of `T`; the same holds after all interchangers are identities. Both quotient universal properties remain unchanged. Therefore `E_Q` is admissible, lies between `T` and the Gray quotient, and retains the chosen switch setting on unmarked pasting diagrams.

### 6. Relations in the marked localization and the monoid homomorphism

Use the fixed marking `M={a₁}` and no object-level inversion or trivialization. Write

\[
L_Q=F_{E_Q}(\Gamma)[a_1^{-1}].
\]

The assignment `a'↦a₁⁻¹` makes all the new equations available at the generating assignment of `Γ`. Thus `S=T`, and each `U_i` is now a degree-five endomorphism of `S`, with `U₀=1_S`.

Equation (2), expanded by (1), reads

\[
(YU_i)(U_0Y)=(YU_0)(U_iY).
\]

Using `U₀=1`, it gives

\[
YU_i=U_iY.
\tag{4}
\]

These are parallel arrows: `S=T` says `YP=PY`, which also implies `YS=SY` and `YT=TY`. Repeated use of (4) and strict functoriality of fixed whiskering yields, for `|w|=k≥1`,

\[
C(w)=Y^{k-1}(U_{i_1}\cdots U_{i_k}).
\tag{5}
\]

#### Why the whisker in (5) can be cancelled

The degree-four loop `Y` is invertible in `L_Q`, already using only the common base laws. More precisely, (K34) expresses its unpadded block loop as `[p | ι(F,G) | q]`, where `F=χ(a₁,b₁)`, `G=χ(a₂,b₂)`, and `p,q` are the fixed first and last crossing events. Since `a₁` is invertible, the outer subdivision and unit equations make `F` invertible. The fixed-action transports (8),(9) put the middle square in the stated form. Its right operand remains the literal crossing `G`, so the common restricted left split applies to both cancellation composites of `F` and its inverse and makes `ι(F,G)` invertible. Its fixed degree-three prefix and suffix preserve this inverse; the exterior pads defining `Y` do as well. This proves invertibility of `Y` in all four switch settings without assuming an unrestricted higher split.

Consequently fixed degree-four whiskering by `Y^{k-1}` has the inverse functor given by whiskering by `Y^{-(k-1)}`. In particular it is faithful and both preserves and reflects invertibility of degree-five arrows.

Apply (5) to both sides of (3), cancel the fixed `Y^{k_ℓ-1}` whisker, and remove neutral `U₀` factors. This gives

\[
U_{u_\ell}=U_{v_\ell}
\]

in the degree-five endomorphism monoid at `S`. Hence the assignment `γ_i↦U_i` defines a monoid homomorphism

\[
\eta:Q\longrightarrow \operatorname{End}_5(S;L_Q).
\tag{6}
\]

### 7. An arbitrary-monoid separating algebra

The following is the model `D_r` from the first free-model-invertibility response with its degree-five map monoid replaced by `Q` and its square-label function replaced as below.

Take global objects `0,1,2`, terminal endomorphism homs, and empty backward homs. The adjacent homs are the one-object arrow group `(ℤ,+)` and the category `[4]`, with identities in higher dimensions.

The long hom has a unique global degree-one cell and degree-two cell. Its degree-three cells are integers `x`. At each `x`, degree-four endomorphisms have integer labels `u`; composition adds labels. Lower fixed actions add the appropriate degree-three values and degree-four labels. Set the outer crossing on short arrows of values `a∈ℤ` and length `b` to the degree-three value `ab`; set the inner degree-four square on degree-three values `x,y` to label `xy`. These obey both unrestricted degree-four split laws by distributivity, and hence all four switch settings.

At every long degree-four cell, take degree-five endomorphisms labelled by `Q`, with composition the multiplication of `Q`. Fixed lower pads preserve labels. The temporal square on degree-four operands with integer labels `u,v` receives label

\[
B_Q(u,v)=
\begin{cases}
\gamma_i,&v\ne0\text{ and }u=(i+1)v\text{ for }1\le i\le r,\\
1,&\text{otherwise}.
\end{cases}
\tag{7}
\]

The cases are disjoint because `v≠0`. Give every other proper degree-five mixed head identity label, and use the prescribed unit specializations. Above degree five, add the unique filler between every parallel pair, recursively.

#### Verification of the original theory

The low-rank verification is unchanged from `D_r`: the outer and inner split equations are distributivity of integer multiplication, outer proper higher variations have no assignments to the short homs, and the unit branches are the prescribed ones. In degree five:

* cut-zero proper higher mixed heads require higher short variations and therefore degenerate;
* the cut-one naturalities and shifted join compare sums of the same integer labels, so their declared identity-labelled values have the correct equal degree-four faces;
* any successful shifted-join guard compares two identity-labelled degree-five heads;
* the only unrestricted proper cut-two head is the temporal square, whose source and target have the same degree-four label `u+v`, and (7) assigns the identity if either operand is an identity;
* the other guarded degree-five families require higher short variations or a third proper outer span, so only their unit branches occur;
* there is no top subdivision equation for temporal squares in `V+S`, in any switch setting;
* higher equations hold by uniqueness of the recursively supplied fillers.

This checks why replacing the old map-label monoid by an arbitrary monoid and replacing its square function by (7) introduces no missing relation. Noncommutativity of `Q` is permitted: fixed whiskering is functorial, while a lower Godement product performs the two degree-five labels in its specified order.

#### Verification of every new equation on every assignment

If the two outer spans of `Γ` do not map to the two proper short homs in order, one partner is terminal and `X,Y` are identities. Otherwise write the left values as `α₁,α₂∈ℤ` and the four right arrow lengths as `β_j≥0`, with

\[
\beta_1+\cdots+\beta_4\le4.
\]

The labels of `X,Y` are respectively

\[
u=\alpha_1\alpha_2\beta_3\beta_4,
\qquad
v=\alpha_1\alpha_2\beta_1\beta_2.
\tag{8}
\]

If both are nonzero, all four `β_j` are positive and hence all equal one. Therefore `u=v≠0`. In this case `c₁` has identity label, `c_{i+1}` has label `γ_i`, `U₀` has identity label, and `U_i` has label `γ_i`. If either `u` or `v` is zero, every one of these routes has identity label. Thus, on every assignment, either all route generators degenerate together or their labels are exactly the generators of `Q`.

The new degree-four equation holds because addition of integer labels is commutative. Equation `U₀=1` and the sliding equations hold because `U₀` has identity label and pads preserve labels. Each relation (3) holds because it evaluates either to its defining equality in `Q` or to an identity equality. This verifies the additional equations on every assignment of the whole cyclic arity, not just at the chosen generators.

The resulting model is an `E_Q`-algebra.

### 8. A split embedding and the two exact reductions

Choose the generating assignment sending both `a_i` to `+1∈ℤ` and each `b_j` to the corresponding unit-length arrow in `[4]`. It sends the mark `a₁` to a strict isomorphism with inverse `−1`. Thus it induces an evaluation homomorphism from `L_Q` to the model in §7.

At this assignment `u=v=1`, so evaluation sends each `U_i` to `γ_i`. Restricting evaluation to the degree-five endomorphisms at `S` gives

\[
\pi:\operatorname{End}_5(S;L_Q)\longrightarrow Q,
\qquad \pi\eta=1_Q.
\tag{9}
\]

Thus (6) is a split injective homomorphism. In particular `η(q)` is invertible exactly when `q` is a unit of `Q`: one direction follows from preservation by `η`, and the other from preservation by `π`.

Together with the invertible-whisker formula (5), this proves the exact unit reduction

\[
q(C(w))\text{ invertible in }L_Q
\quad\Longleftrightarrow\quad
[w]\in Q^\times,
\tag{10}
\]

where index `0` denotes the identity of `Q`.

For words `u,v`, append neutral `0` indices to make their lengths equal to `k≥1`. Formula (5), faithful whiskering, and injectivity in (9) give

\[
q\bigl(C(u0^{k-|u|})\bigr)
=q\bigl(C(v0^{k-|v|})\bigr)
\quad\Longleftrightarrow\quad
[u]=[v]\text{ in }Q.
\tag{11}
\]

The two cells in (11) are parallel already in the original unlocalized free algebra. Thus the reduction respects the restricted input convention of the supplied problem.

### 9. Choosing one fixed monoid with both problems undecidable

Take a fixed finitely presented group `G` with undecidable word problem. Such groups exist by Novikov's theorem: P. S. Novikov, *On the algorithmic unsolvability of the word problem in group theory*, Trudy Mat. Inst. Steklov 44 (1955), 3–143, https://www.mathnet.ru/eng/tm1180.

Let

\[
Q=G*\langle p,q\mid pq=1\rangle.
\]

This is a finitely presented monoid, using separate positive alphabet symbols for each group generator and its inverse.

The second factor has unique normal forms `q^a p^b`, for `a,b≥0`, by deleting adjacent `pq` pairs. In particular `q` has no right inverse. The free product has unique alternating sequences of nonidentity elements of its two factors.

For a group word `w` with value `g∈G`, if `g=1` then `p w q=pq=1`. If `g≠1`, the free-product normal form of `p w q` is `(p,g,q)`. Multiplying on the right cannot remove the last `q` factor: when the next factor is from `G`, it does not combine with `q`; when it is a bicyclic factor `b`, the product `qb` is nonidentity. Hence `p w q` has no right inverse. Therefore

\[
p w q\in Q^\times\quad\Longleftrightarrow\quad w=1\text{ in }G.
\]

The word problem of `G` also embeds into equality in `Q`. Apply (10) to the original native cells `C(pwq)`, and apply (11) to `w` versus the empty word. This proves that both requested localized problems are undecidable for the one fixed `E_Q`, on the one fixed two-dimensional diagram `Γ`, with the one fixed marking `{a₁}`, with `O_inv=O_triv=∅`, and with varying degree-five inputs.

### 10. What this does and does not settle

The construction supplies an explicit finite-relation realization and retraction. It strengthens the previous arbitrary-r.e.-family extension by replacing that family with finitely many unconditional equations and an ordinary cyclic matching arity. It proves that neither a finite number of extra laws nor a prohibition on inverse premises is sufficient for a decidability theorem over all such admissible extensions.

It does not make the extra equations consequences of any unchanged `V+S`. Their interpretation in the separating algebra depends on the chosen presentation of `Q`, and they are new laws. Hence the main four fixed-theory questions remain separate. A theorem restricted to equations whose generic arities must themselves be pasting diagrams would also require a different construction.

### 11. Why the cyclic arity matters

There is a precise obstruction to replacing the cyclic matching arity by a pasting-diagram arity while retaining the same unmarked free algebras.

**Proposition.** Suppose an extension `E` of a theory `T` adds only unconditional equations between `T`-defined terms over finite pasting-diagram arities. Suppose the canonical maps `F_T(Theta) -> F_E(Theta)` are isomorphisms fixing the generating cells for every such arity `Theta`. Then every added equation already holds in every `T`-algebra; the extension adds no new law.

**Proof.** Consider an added equation `s=t` with pasting arity `Theta`. It holds at the generating assignment in `F_E(Theta)`, and therefore in `F_T(Theta)` by the generator-fixing isomorphism. Every assignment of `Theta` in any `T`-algebra `A` extends to a homomorphism `F_T(Theta) -> A`. Applying that homomorphism to the equality proves the equation on that assignment. This holds for every algebra and every assignment. Apply the argument to each added equation. ∎

The proposition concerns preservation of all the free pasting-diagram algebras, not decidability of arbitrary theories with pasting arities. It explains the role of the extra reverse-directed variable in the construction: that cyclic arity is exactly where the unchanged unmarked free algebras do not test the new law.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified at construction level (summary §§1–5 and Parts A, C, D, G read against the pinned presentations; not re-derived line by line).** Evidence `tools/researcher-checks/free-model-invertibility-r4-followup-evidence.zip`; `proofs-r6/verify_fixed_v_commutator.py` and `verify_package.py` re-run here (23 digests verified, commutator certificate recomputed: 7 vertices, 34 edges, 18 subdivision equations, 16 Tietze eliminations, 12 free generators, commutator a nonempty reduced word).

1. **Q2 for O_triv = every object: exact, every degree.** The saturated algebra A^sat is the Gray localization G_M (for V and for V^tr), for every marking and every inverse selector. So equality of original cells is equality of Gray tableaux and invertibility is exactly (G3). The key step (Part A) is that a V-algebra in which every inner letter is an identity, universally (also on inverse-generated inputs), is Gray-enriched; saturation is built in stages whose Gray reflection is G_M. The W(A, B) and E₃₂(x, B) obstructions of the previous round disappear because their models fail the identity equations on inverse arguments. Read; correct.
2. **Other selectors keep the obstructions.** O_inv = all with O_triv = ∅: W(A, B) stays non-invertible after full inverse saturation (degree 5 first failure). Target-only saturation in V: the degree-5 pair (H_L e¹) ▷ p vs ((h⁰E); D) ▷ p stays distinct. Selector closure along components of marked 1-generators (Part B) gives sufficient conditions for the Gray theorem on intervals.
3. **Q3: V^tr is admissible** (all five requirements; free equality still decidable). Its target-only comparison is still not injective, now in degree 6 (c = E₄,₁(u, b), d = E₄,₁(v, b) on ΣD³ ∨ ΣD² ∨ ΣD¹; these are not originally parallel, so not a Q1 query pair).
4. **Q1 open.** Semi-decidability holds; Part G shows the original positivity argument cannot be reused (an invertible proper 5-cell Z : 1 → C with C = XYX⁻Y⁻ ≠ 1 on Γ₂,₄ with O_inv = {2}; checked by the script).
5. **Corrections to our prompt's background.** Exact two-sided invertibility in an effective presentation is r.e., so background (U) applies only to coinductive (weak) invertibility, which is what `marking-alternatives.md` §10 states; our r4/r5 prompts dropped that qualifier. And the E_P construction needs P r.e. for E_P to be r.e. Both noted; no note other than the prompts carries the wrong form.

**Consequences.** E15: for heads all of whose objects are `ord`, the saturated reading is exactly 𝔉 with M inverted, so (COH-ord)'s reading and the top-row test (G3) are exact in every degree, under the saturated convention. For mixed heads (some objects `ord`), the original-only and target-only conventions both fail from degree 5; the saturated convention with selectors not covering every object is open. S36/(PW): adding the transport laws (V^tr) is admissible, so the transport route is available if the contextual reading (PR #722) needs it. The follow-up `free-model-invertibility-r5.md` (V + Split(O_split), written before this answer) is already with researchers; it states (U) without the "coinductive" qualifier, which the researcher will likely flag again.
