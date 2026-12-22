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


# Researcher Response 1

## Free-model invertibility: revision 5

This revision proves negative answers to the target-only Gray identification and to exterior preservation of inner constructors, and gives sharp new dimension bounds for a restricted invertibility criterion. It does **not** resolve the unrestricted decision problems.

The current problem statement is [free-model-invertibility-r3.md at commit 68f0b55d40d496492a09b75e21b9638c67050e35](https://github.com/AHartNtkn/CaTTExp/blob/68f0b55d40d496492a09b75e21b9638c67050e35/notes/conjectures/outbox/free-model-invertibility-r3.md). That version adds Q3, on the target-only quotient, and Q4, on exterior transport. The earlier attachment's fallback Q3 is now part of Q5. The defining presentations are pinned by that problem to commit `c2cdef046006f3bc3dab12db61bed38d969599b3`; all source-dependent proofs below use those exact versions.

## 0. Status and new conclusions

| Question | Established result | Remaining scope |
|---|---|---|
| Q1: equality and strict invertibility for the unchanged four theories | Earlier equality theorem when every original inner letter is killed; new exact invertibility theorem through degree five with both splits | No uniform all-dimensional algorithm or fixed-theory undecidability instance is proved here |
| Q2: a finite whole-cell unit criterion | The Gray top-tensor criterion is exact through degree four for every switch set, and through degree five with both splits, when every original inner letter is killed | The unrestricted criterion remains unresolved |
| Q3: target-only quotient versus the Gray hom | Bijective through global degree four; false in degree five for all four theories, with an explicit original parallel pair and an all-dimensional separating algebra | A classification of every fibre is not supplied |
| Q4: exterior 1-whiskering preserves every inner constructor | False in degree five for all four theories; degree five is the first possible inner failure. The secondary outer-head assertion already fails in degree four | Both universal assertions are disproved |
| Q5: fallback problems | The target-only and inner-transport questions through degree five are decided by the preceding results | The unrestricted-query decision problems under each listed input restriction remain unresolved |

All assertions of invertibility mean exact two-sided cancellation for top composition. A bound on the queried cell's dimension is not a bound on the dimension of the generating pasting diagram.

### The two minimal counterexamples

For Q3 use
\[
\Gamma=(\Sigma D^3\vee\Sigma D^2)\vee[1],
\quad M=O_{\rm inv}=\varnothing,
\quad O_{\rm triv}=\{3\}.
\]
Let \(p:2\to3\) be the last generating arrow. The fully placed degree-five cells
\[
c=(H_L e^1)\mathbin{\triangleright}p,
\qquad
d=((h^0\mathsf E);\mathsf D)\mathbin{\triangleright}p
\]
are originally parallel and have equal complete Gray tableaux. They remain unequal in the target-only quotient. The separating algebra records the number of proper earlier \(H_L\) heads after the final action, giving values \(1\) and \(0\). The proof checks every original semantic-inner letter in all dimensions, including higher cut-zero letters with identity Gray value.

For Q4 use
\[
\Gamma=[1]\vee\Sigma(D^3\vee D^2).
\]
The degree-five cells
\[
p\,N_L(X,G),\qquad N_L(pX,pG)
\]
are parallel but distinct in the original free algebra. Their boundaries agree by the degree-four transport law. Their normalized degree-five letter records differ, and no defining top equation identifies those records.

The secondary outer-head question has an earlier failure: on
\[
 [1]\vee\Sigma D^2\vee\Sigma D^2,
 \qquad p\,h(A,B)\ne h(pA,B).
\]
These are originally parallel degree-four cells. They become equal after the same proper correcting square is appended; cancelling that square would be invalid.

### Sharp boundary for the Gray unit test after all original inner letters are killed

In this paragraph only, \(O_{\rm triv}=\operatorname{Ob}(\Gamma)\); the generator marks are arbitrary. For a global cell of degree at least two, the Gray test is
\[
 \forall\,\mathbf b\in\operatorname{supp}(\pi_1(c)_{\rm top}),\quad
 \exists i\;[\deg b_i>0\ \text{and}\ \Sigma b_i\in M].
\]
For degree one, every generator of the path must be marked.

| Switches | Degrees in which this test is always exact | First degree where it fails |
|---|---:|---:|
| None | 1–4 | 5 |
| Left split only | 1–4 | 5 |
| Right split only | 1–4 | 5 |
| Both splits | 1–5 | 6 |

The degree-five obstruction for the first three rows is retained from revision 4 below. The positive degree-five theorem in the last row is new. Its key step constructs a strict inverse of \(W(A,B)\) when either original input is invertible. The proof kills the **bare** inner squares in both argument orders, extends those identities to inverse inputs using the two different split laws, checks the guarded subdivision's actual boundaries, and then writes both required levels of fixed action in the inverse and in all four cancellation calculations. No \(\chi\)-flank is cancelled.

The degree-six failure now holds even when **both** positive tensor factors are marked:
\[
 \Gamma=\Sigma D^3\vee\Sigma D^2,
 \quad M=\{x_4,B_3\},
 \quad c=E_{32}(x,B).
\]
The separating model gives \(x\) and \(B\) strict inverses but gives \(c\) nonnegative cost \(1\), so it has no strict inverse. A variant already works with only \(B_3\) marked. Thus limiting the degree of the marked generators to three does not extend the positive degree-five theorem to all queried dimensions.

### Conventions that affect these answers

1. A designated inner letter is an **original contextual letter whose Gray image is an identity**, not merely a constructor with a positive-cut name. The target-only proof handles this larger, semantic selection.
2. The identity guard of an earlier operation is evaluated in its earlier hom. Acting on a valid guarded equation preserves that premise. It does not replace the premise by identity of the acted-on test. This distinction is the source of the Q3 counterexample.
3. A guarded equation also requires actual parallelism. A successful low-dimensional identity test does not establish equality of the higher immediate boundaries. This distinction is used by the degree-six countermodels.
4. The new proofs are paper proofs against the full operation and relation schemas. The evidence archive retains the earlier executable grid certificates; those finite computations do not formally verify the new all-dimensional proofs.

The following parts give complete proofs. Prior results and their proofs are retained afterward so that the mathematical record remains usable without retrieving the earlier report.


## A. The target-only quotient through degree four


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


## B. The target-only counterexample in degree five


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


## C. Failure of exterior transport for inner naturality


### Statement

For every `S ⊆ {left split, R}`, exterior left 1-whiskering does **not** preserve every inner constructor of `V + S`. It already fails for the degree-5 left naturality constructor `N_L`. Both compared cells belong to an original free algebra on one finite pasting diagram; no localization or quotient is required.

The counterexample uses the same diagram and terms for all four switch settings. Since the only proper inner heads below degree 5 are degree-4 positional interchangers, whose exterior transport is a defining law, degree 5 is the first possible dimension of this failure.

### Sources and scope

The presentation used here is Researcher Response 1 of:

* [P: directed-interchange-all-degree-presentation-2026-11-22.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), §§1, 2, 4 and the `N_L` row in §5.
* [T: lax-interchange-construction-or-impossibility-2026-11-19.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md), Researcher Response / Followup, §2.1, equation (9) and its exterior-1-whiskering clause.

Two facts from this presentation are used. First, a normalized contextual letter retains the head, its actual operand values, and its pads at every lower rank; structural functoriality does not move a pad across an operation head. Second, on an original free pasting diagram, the guarded equations reduce to unit specializations. In degree greater than 4 the only positive top-word equations are the subdivisions and transports of **cut-zero outer unaries**. The two switches act on lower labels only. These are stated and proved in P §§1, 2 and 4. These facts are used only for an original free algebra, not for a localization.

### The finite pasting diagram

Let `D^j` denote the j-globe and let `[1]` denote a single 1-arrow. Take

\[
  \Gamma=[1]\vee\Sigma(D^3\vee D^2).
\]

Its generating data can be listed without suspension notation:

| Dimension | Generating cells and boundaries |
|---|---|
| 0 | `x′, x, c` |
| 1 | `p : x′ → x`; `f₀, f₁, f₂ : x → c` |
| 2 | `u₀,u₁ : f₀ ⇒ f₁`; `v₀,v₁ : f₁ ⇒ f₂` |
| 3 | `F₀,F₁ : u₀ ⇒ u₁`; `G : v₀ ⇒ v₁` |
| 4 | `X : F₀ ⇒ F₁` |

There are no generators of higher dimension. The first wedge is at the outer vertex `x`; the wedge inside the suspension identifies the terminal vertex of `D³` with the initial vertex of `D²`. Consequently this is a finite globular pasting diagram, not a presentation with cyclic matching equations.

Work in `A_S = F_{V+S}(Γ)`. For a cell `Z` with 0-source `x` and 0-target `c`, write `pZ` for left 1-whiskering by `p`.

### The two parallel 5-cells

The cut-one unary

\[
  n=N_L(X,G)
\]

is defined and proper. Define

\[
  a=p\,N_L(X,G),\qquad
  b=N_L(pX,pG).
\]

Both are 5-cells with 0-source `x′` and 0-target `c`, and both are inner: P assigns every positive-cut comparison its identity Gray value.

Here is the full boundary calculation. Let juxtaposition denote the indicated fixed 2-whiskering, let `;` denote composition of 3-cells, and let `·` denote composition of 4-cells. For a 4-cell `Z:H⇒H′`, write `[P | Z | Q]` for its fixed 3-prefix and 3-suffix. The two immediate faces of `n` are

\[
\begin{aligned}
 L &=\iota(F_0,G)\cdot[1\mid Xv_0\mid u_1G],\\
 R &=[u_0G\mid Xv_1\mid1]\cdot\iota(F_1,G).
\end{aligned}
\]

Both run from `(u₀G);(F₀v₁)` to `(F₁v₀);(u₁G)`. Thus `n:L⇒R`.

Structural functoriality transports the displayed compositions and fixed actions. The base law preserving the degree-4 interchanger gives

\[
  p\,\iota(F_i,G)=\iota(pF_i,pG)
  \qquad (i=0,1).
\]

It follows that `pL` and `pR` are exactly the defining immediate faces of `N_L(pX,pG)`. Hence `a` and `b` are parallel. This checks actual parallelism, rather than only equality of their Gray images.

### Separation in the free algebra

There is only one outer interval of `Γ` that has any generator above dimension 1, namely `(x,c)`. The preceding interval `(x′,x)` has only `p`. Therefore no pair of consecutive outer intervals supports two proper positive hom-degree inputs. Every cut-zero operation on `Γ` has an identity positive input or a vertex input and reduces by the declared unit values to an identity or a fixed action. In particular there are no proper cut-zero outer unaries of output degree 5.

Apply the normalized-letter presentation P §§1–4. The degree-5 top words therefore have no nontrivial generating equations: the general positive top equations would require a proper cut-zero outer unary, and there is none. The guarded rows supply only the already normalized unit specializations on this original free algebra. Thus each degree-5 cell is its typed word of proper contextual letters over normalized data in degrees at most 4.

The normal word for `a` has length one. Its letter has:

* head `N_L` at cut one;
* operands `(X,G)`, both with 0-source `x`;
* left rank-1 pad `p`;
* identity pads at the other unused positions.

The normal word for `b` also has length one. Its letter has:

* head `N_L` at cut one;
* operands `(pX,pG)`, both with 0-source `x′`;
* identity left rank-1 pad;
* identity pads at the other unused positions.

These are distinct records. A lower-label equation cannot identify `X` with `pX` or `G` with `pG`: their 0-sources are different generating vertices. Structural normalization cannot remove `p` or move it across the head. There is no degree-5 head-transport equation that does so. The preceding free-word description therefore gives

\[
  p\,N_L(X,G)\ne N_L(pX,pG)
  \quad\text{in }F_{V+S}(\Gamma).
\]

The argument is independent of `S`: the switches change only degree-4 operand labels and cannot change a label's 0-source. This is an algebra satisfying every axiom of the specified `V+S`, not merely a model of its low-dimensional fragment.

### Consequences and non-consequences

This answers Q4 negatively for all four theories, in the first possible inner dimension. Exterior-whiskering preservation of the degree-4 interchanger does not imply preservation of its chosen degree-5 naturality cell: it proves equality of the two pairs of faces, which was used above, but does not identify the two fillers.

The same witness gives the negative answer to the Q5 request concerning Q4 through degree 5. It does not settle Q1 or Q2. It also does not separate the target-only quotient in Q3: if `c` is a killed target, then both `a` and `b` are designated original contextual inner letters landing in `c`, and both become identities there.


## C.1. Exterior transport of the outer join


For all four theories `T=V+S`, the secondary outer-head question in Q4 has a negative answer in global degree four. The counterexample is an original free algebra, with no localization or quotient.

### Diagram and terms

Take

\[
 \Gamma=[1]\vee\Sigma D^2\vee\Sigma D^2.
\]

Write its four outer vertices as `x′,x,y,z`. Let the first 1-generator be `p:x′→x`. In the two subsequent short homs write

\[
 A:\alpha_0\Longrightarrow\alpha_1,
 \qquad
 B:\beta_0\Longrightarrow\beta_1
\]

for the generating global 3-cells, where `α₀,α₁` are parallel 2-cells from `x` to `y`, and `β₀,β₁` are parallel 2-cells from `y` to `z`.

In `F_T(Γ)` compare

\[
 a=p\,h(A,B),
 \qquad
 b=h(pA,B).
\tag{1}
\]

For this outer binary operation, the exterior prefix acts on the first input; `pB` would not be typed. Both cells in (1) have outer endpoints `(x′,z)`.

The join's immediate 3-faces are the source and joining histories `BCA` and `ABC` of the binary disk table, with the prescribed layer-dependent crossing `C=χ`. Exterior transport for `χ`, together with structural functoriality, identifies the two faces of `h(pA,B)` with the corresponding faces of `p h(A,B)`. Hence (1) is an originally parallel pair.

### Separation

Use the complete original-free contextual-letter presentation in [P], §§1, 2 and 4. A contextual letter records its head, actual operand values, and fixed pads at all lower ranks. Structural normalization combines pads and distributes an action through a path, but moves no pad across a head without a defining transport equation.

The two normalized 4-words in (1) each have length one:

| Word | Head operands | Exterior left 1-pad |
|---|---|---|
| `a` | `(A,B)` | `p` |
| `b` | `(pA,B)` | identity |

These are distinct records. In particular, the 0-source of the first operand is `x` in the first row and `x′` in the second; no lower equality can identify those operand values.

The only positive degree-4 equation that involves a proper `h` is the join factorization

\[
 h(A,B)\,\bar e(A,B)=\bar r_1(A,B),
\tag{2}
\]

including its structural contexts. This is the equation in [P] §2; the same fact is explicitly used by known result (L) of the current problem. Here `ē` is the placed correcting inner interchanger on the two proper 3-inputs. It is a nonidentity contextual 4-letter, by the original positive grading.

No nontrivial top rewrite can start from either word in (1):

* The left side of (2), with proper inputs, requires an `h` letter followed by a nonidentity correcting 4-letter. A one-letter word has no such suffix.
* The right side of (2) is a contextual outer unary, whereas each word in (1) has head `h`.
* All remaining low equations, including both optional splits, have no proper `h` in their normalized sides.
* Successful guarded equations on an original free pasting diagram are their unit specializations. Neither input in (1) is a unit. If a unit specialization introduces an `h` spelling for an identity or a unary, unit normalization removes that spelling; it does not produce either proper record in (1).

The same statements hold after any lower-label rewrite: lower equalities preserve the input's identity status and 0-source. No equation can insert a nonempty positive 4-word in an empty interval, because the conserved grading of every proper contextual 4-letter is positive. Thus reverse unit or context rules cannot supply the missing correcting suffix.

Consequently no equality derivation connects the two distinct one-letter records. Therefore

\[
 p\,h(A,B)\ne h(pA,B)
 \quad\text{in }F_{V+S}(\Gamma)
\tag{3}
\]

for every `S`.

This argument addresses possible Godement expansions as well: by [P] §1, expansion of structural compositions and fixed actions has the stated normalized chronological record. A fixed lower pad does not supply a second top-dimensional letter. The complete positive-equation list applies to these normalized records, not to an arbitrarily chosen raw spelling.

### What the available transports do prove

The two cells become equal after appending the same proper correcting suffix. Exterior transport of `ι` identifies

\[
 e=p\,\bar e(A,B)=\bar e(pA,B),
\]

with the prescribed placements, and exterior transport of the outer unary identifies the two corresponding `r̄₁` values. Applying (2) on both sides gives

\[
 a\,e=b\,e.
\tag{4}
\]

Equation (3) shows why cancellation of this suffix would be invalid in the original free algebra. No cancellativity assumption is part of the theory.

The first proper outer comparison is `χ` in degree three, and its exterior transports are defining equations. Hence the degree-four join is the first possible failing outer comparison head. This does not alter the separate minimal inner-head failure at degree five, given by `N_L`.

### Sources

* [P: directed-interchange-all-degree-presentation-2026-11-22.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Researcher Response 1 §§1–2 and 4: contextual records, complete low equations, original-free unit specialization, and exactness of the resulting word presentation.
* [T: lax-interchange-construction-or-impossibility-2026-11-19.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md), equations (8)–(9): exterior transport for `χ,r,t` and `ι`.
* [Current problem](https://github.com/AHartNtkn/CaTTExp/blob/68f0b55d40d496492a09b75e21b9638c67050e35/notes/conjectures/outbox/free-model-invertibility-r3.md), known result (L): the only degree-four relation involving a proper `h` is its join factorization.


## D. The exact degree-five unit test with both splits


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
- `proofs-r4/gray-localization-equality.md` proves the equality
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


## E. The degree-six obstruction with both factors inverted


### Theorem

For every S⊆{left split,R}, let

    Γ = ΣD^3 ∨ ΣD^2,

and denote its left global 4-generator by x and its right global 3-generator
by B. Put M={x,B}, O_triv={0,1,2}, and let O_inv be arbitrary. Then the
original global 6-cell E32(x,B) is not strictly invertible in

    F_(V+S)(Γ)[M^-1,O_inv]/O_triv.

Thus even strict inverses for both positive generating factors of this
single Gray atom do not imply strict invertibility of its original lift.
The theorem uses exactly the original-inner-letter convention of the question.

The construction also permits M={B} alone, by restricting the left k
coordinate to nonnegative integers. Hence bounding the marked generators
to degree three does not extend the degree-five theorem to all degrees.

### 1. The algebra

Use global objects 0,1,2, terminal diagonal homs, and empty backward homs.
The short hom 0→1 is Σ²BZ. Concretely its two global 1-cells are f_0,f_1,
its two global 2-cells are α_0,α_1:f_0→f_1, its proper global 3-cell is
A:α_0→α_1, and its global 4-endomorphisms at A have labels k∈Z. Its
higher cells are identities. The short hom 1→2 is ΣBZ: it has two
global 1-cells, one proper global 2-cell β, global 3-endomorphisms b∈Z
at β, and only higher identities.

The long hom 0→2 has one global 1-cell and its global 2-identity. Its
remaining cell data are:

| Global degree | Data |
|---:|---|
| 3 | g=(a,b)∈N×Z |
| 4 | an endomorphism at g labelled k∈Z |
| 5 | an endomorphism at (g,k) labelled z∈Z |
| 6 | an arrow (g,k,z_0)→(g,k,z_1) labelled n∈N |
| >6 | one cell for every parallel pair, recursively |

All defined compositions add active labels and retain their matching lower
labels. Fixed global-5 actions translate both z-endpoints and leave n
unchanged. Fixed global-4 actions translate k. Lower actions translate the
corresponding g-coordinate. These formulas give associativity, units and
fixed-action functoriality by integer addition. An identity has active
label zero.

The pure actions send A to (1,0), the short right cell b to (0,b), and
the short left 4-cell k to the long 4-cell k at (1,0). Short 2-cells map
to the long 2-identity.

For integers k,b define

    D(k,b) = max(−kb,0),
    P(k,b) = max(kb,0).

The identities used below are

    D(k,0)=D(0,b)=0,
    P(k,b)−D(k,b)=kb,
    D(k,b)=0 and P(k,b)=kb when k,b≥0.           (1)

There is no assumption that D is additive in k or b.

### 2. Heads through global degree five

Every global 3-crossing has value (0,0). All global 4-crossings,
naturalities and joins have k-label zero. In particular both full
global-degree-four split laws hold.

The positive-cut global 5-unaries and shifted join have values

    N_L(X,G) = D(k(X),b(G)),
    N_R(G,X) = 0,
    h_1(X,Y) = D(k(X),b(s_3Y)).                  (2)

Every global 5-positional square on 4-inputs has value zero. Every
global 5-outer unary and each proper outer W,H_L,K,J has value zero.
The right short hom has no proper 4-variation, so outer H_R and the
corresponding right-variation branches take their prescribed unit values.
All other unit branches are those of the presentation.

Here and below the fields in (2) include the retained g,k data. A global
5-variation changes its z-label but leaves g and k fixed.

#### Verification of all degree-five equations

This is the exhaustive check from the preceding rank-six model, with its
dependence on the formula D made explicit.

- The entire low table through degree four has zero labels. Thus both
  unrestricted splits, every restricted split, and all varying-whisker
  corrections hold.
- The correcting square for h_1 is zero and has equal endpoints. Its
  shifted-join guard is active; its conclusion is exactly
  h_1(X,Y)=N_L(X,s_3Y), which is (2). The unit branches use D(0,b)=0.
- In the H_L factorization, the varying correcting square has operand
  order (B,A), so its x-variation is N_R(B,x)=0. The placed outer unary
  variation is also zero. Hence H_L=0 satisfies the equation. The
  possibly nonzero N_L(x,B) belongs to the middle square with order
  (A,B), not to this correcting square.
- K's factorization uses a positional exchange with the zero outer
  unary and the zero W. Both sides are zero. J's available unit branch
  is K or a zero W; H_R is zero.
- The only global 5-principal with both input hom degrees at least two
  is the outer E22=W. Its value and all its contextual pastes are zero.
  There are no degree-five interior raising bridges. Therefore every
  applicable generic mixed-principal or auxiliary equation has equal
  zero labels.
- The unguarded moving/stationary unary subdivisions apply at cut zero
  and have zero values here. They do not assert a subdivision law for
  the positive-cut N_L in (2).
- The guarded basic-whiskering equation is likewise a statement about
  an outer unary. A proper lower short cell cannot attach intrinsically
  to the proper short 4-cell at the indicated cut: its suspension
  endpoints are distinct. Only unit attachments remain. If the moving
  input is long, the other outer span is diagonal, so the unit branch
  applies. These equations therefore have zero values on both sides.
- There are only two proper consecutive outer spans. A three-factor
  outer equation has a diagonal factor. The vertex/unit specializations
  compare zero W values or the already specified unary unit values.

Every check is valid for b∈Z. No check uses b≥0 or additivity of D.

### 3. Degree six and higher

For the proper short pair x=k, B=b, the two global 5-boundaries of E32
have labels

    0  and  D(k,b).

In the seed, the route W;f_x;H_L has value zero, while c_x;b_x;K has
only b_x=N_L(x,B) nonzero. Set

    E32(k,b) = (0 → D(k,b); P(k,b)),              (3)

with the lower labels determined by its pure insertions. Equation (1)
gives the declared unit branches when k=0 or b=0.

Every other proper global 6-head has cost zero, except a unit branch
that retains E32: notably G=E32 when the right variation in the E33
seed is an identity. Retain its value from (3).

The complete inner-head check is the following table. The symbol D means
the value in (2) at the fixed lower data of the displayed variation.

| Global 6-inner head | Its two global 5-boundary labels |
|---|---|
| E31 at cut 1 | z+D and D+z |
| E13 at cut 1 | z and z |
| E22 at cut 1 | D and D |
| E21,E12 at cut 2 | z and z |
| E11 at cut 3 | z+w and w+z |
| shifted join at cut 2 | z+w and w+z |
| H_L at cut 1 | D+z and z+D |
| H_R at cut 1 | w+D and D+w |
| K at cut 1 | z+D and z+D |
| J at cut 1 | w+z+D and z+D+w |

In each row the labels agree. The arguments of D are the same on both
sides because a 5-variation preserves its g and k. Thus each such head
has its declared boundary and cost zero for the present, possibly
nonadditive D. At cut zero the only proper two-argument principal in
degree six is E32. The other short moving 5-inputs and the right short
moving 4-input are identities. The first raising interior bridges have
a moving global 5-input and hence take their unit values. This exhausts
the degree-six head table.

Above degree six use the unique filler for every parallel pair. All
higher parallel equations hold by uniqueness.

### 4. Verification of all degree-six equations

Use the same short homs in a Gray-enriched target. Its long hom is νK,
where K has zero differential and

    K_0=Z,  K_2=Z²,  K_3=Z,  K_5=Z,

and is zero in the other positive degrees. The augmentation K_0→Z is
the identity. The positive cones are N in degree zero, N×Z in degree
two, and all of Z in degrees three and five.

The composition chain map from the tensor of the two short complexes
sends vertices to 1, A tensor a right vertex to the first degree-two
basis vector, a left vertex tensor B to the second, x tensor a right
vertex to the degree-three basis vector, and x tensor B to the
degree-five basis vector. All other positive-degree pairs have value
zero. These assignments commute with the differential: every surviving
boundary selects two equal images. The positive cones permit signed b
and k as required. Use the canonical maps into νλ of the short homs,
the lax monoidal map of ν, and ν of this chain map.

The projection from the constructed algebra through degree six retains
g,k, forgets z, and sends a 6-arrow to the signed top value

    n − (z_1−z_0).                               (4)

It preserves every structural operation. Its value on (3) is
P(k,b)−D(k,b)=kb, the required Gray value. Its value on every other
proper inner 6-head is zero because that head has equal z-endpoints
and cost zero. The unit-retained G value has the same image as E32.
The assignments through degree five have their stated Gray images.
Thus (4) preserves the entire operation signature through degree six.

For each fixed actual pair of 5-endpoints, the function in (4) is
injective in n. Every defining degree-six equation has equal universal
Gray tableaux. Whenever its sides are actually parallel in this target,
their values under (4) are equal, so injectivity proves the equation.
This includes all guarded equations on arbitrary assignments and all
unguarded equations. In particular it uses the actual-parallelism
premise; it does not infer that premise from the low identity guards.

This proves that the displayed structure is an algebra of V with both
degree-four splits, hence a model for every switch choice in the theorem.

### 5. The marked diagram and the nonunit

Restrict both short integer coordinates k,b to N. In the associated
Gray target use nonnegative cones also for the k and degree-five chain
coordinates. Its map into the constructed algebra sets every z-label
to zero. Equation (1) makes all N_L and shifted h_1 values zero and
sets the E32 cost equal to kb. Consequently this is a homomorphism of
the full V+both-splits signature. Above six the Gray source has only
identities, which map to the unique identity fillers.

Assign Γ to this nonnegative Gray algebra by x↦1 and B↦1, with the two
3-faces of x both sent to A. Its composite into the constructed algebra
therefore sends every original contextual inner letter to an identity,
in every degree. The left short x-image has inverse k=−1; the right
short B-image has inverse b=−1. Thus the assignment factors through
the localized quotient with M={x,B}.

The original E32(x,B) has z-endpoints 0,0 and cost P(1,1)=1. Every
composable reverse has cost n≥0, so either cancellation composite has
cost at least one. Identities have cost zero. This proves that the
original E32(x,B) has no strict inverse.

To mark only B, use k∈N in the short left and long degree-four data,
keep b∈Z, and use N for the Gray degree-three cone. All preceding
checks still hold. The same original E32 has cost one and is a nonunit.

### Source dependence

The exhaustive head and guard table is
[P, Response 1, §§1–2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md).
The initial model and its independent audit are
`proofs-r4/original-inner-rank-six-countermodel.md` and
`proofs-r4/original-inner-rank-six-audit.md`.
The present argument verifies the changed signed-b model explicitly;
it does not rely on an assumption that their old formula remains
additive after the change.


## F. Independent audit of the target-only model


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


## G. Retained proofs from revision 4

The parts labelled B–I below retain the earlier paper proofs. Their references to the earlier fallback Q3 concern the present Q5. The new results above strengthen, rather than replace, the earlier degree-six and restricted unit statements.

**Audit correction.** In the degree-six table, the shifted join at cut two has degree-five faces with labels \(z+w\) and \(w+z\), rather than two zero labels. They agree; the degree-six head still has assigned cost zero. The table below and the copies in this evidence package are corrected. This does not change the countermodel or its conclusion.

## Retained A. Conventions and earlier corrections

Write

\[
L_T(\Gamma;M,O_{\rm inv},O_{\rm triv})
=F_T(\Gamma)[M^{-1},O_{\rm inv}]/O_{\rm triv},
\qquad T=V+S.
\]

The designated inner letters in this notation are letters of the **original** algebra `F_T(Gamma)`, with their complete lower whiskering contexts. An operation subsequently applied to an inverse term is not automatically among those designated letters.

Thus even when `O_triv` includes every original object, the whole localized algebra need not satisfy the universally quantified Gray inner-identity equations. Parts C and D give explicit countermodels. Nevertheless, equality of original inputs is exactly Gray equality in this case; Part B proves that separate statement.

This distinction also explains the ambient category of localization. Localizing the original Gray quotient as a `V+S`-algebra need not give the localization taken in the category of Gray algebras. The canonical map to the latter need not reflect strict invertibility.

### A.3. Corrections required in the input note

**(U) is a coinductive result.** The repository source `invertibility-certificates-r3-2026-11-23.md` explicitly defines invertibility coinductively: its cancellation data are higher invertible cells, iterated without a fixed dimension bound. Its use of the word “strict” refers to the ambient Gray categories, not to exact two-sided cancellation for the queried cell. That non-r.e. result does not apply to §2 of the attached note. Part H gives the finite-certificate proof that exact strict invertibility is r.e. on every effective finite computad presentation.

**The r.e. choice in (U′) must be stated.** To obtain a nonrecursive example with an r.e. family of axioms by that construction, choose a nonrecursive **r.e.** set `P`. Nonrecursiveness alone does not imply recursive enumerability. The longer original repository proof makes this distinction.

**The two switches are global degree-four laws.** The all-degree relation table does not impose both-input subdivision for every higher inner square. In particular, a temporal square `delta(X X,Y)` in degree five remains a single head; it is not equated to its two-step atomic-operand route merely by enabling both switches.

**The base has semantic guards.** The actual presentation of `V` is partial Horn: a test `U(z)` means that the assigned cell is an identity, and the two sides of a guarded equation must also be defined and actually parallel. The free-object replacement of these tests by unit specializations is proved only for unmarked free pasting-diagram algebras. It cannot be reused after localization without proof. Part D shows that even passing all relevant degree-four identity tests does not establish the separate parallelism premise.

**Original finite weight slices are not a localization algorithm.** Inverse insertion and cancellation can relate distinct original paths. For example, on the two-row four-column grid there are distinct middle paths `u,v` and common inner corners `a,b` with `aub=avb`; inversion of the corners gives `u=v`. The positive finite-layer computation alone does not decide which additional equalities result. Part G records the exact source and finite examples.

### A.4. Reading the proofs

Each following part retains its own local section numbers. The source list at the end gives permanent links for every repository document used. No proof in this report treats the new finite-extension equations as consequences of the unchanged four theories. No finite grid calculation is extrapolated to all widths.

## B. Equality of original Gray cells survives localization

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


## C. Killing original inner letters does not generally recover Gray invertibility after localization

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


## D. A rank-six obstruction after killing all original inner letters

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


## E. A finite unconditional extension with undecidable localized equality and invertibility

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


## F. Exact degree-four and degree-five unit tests on two-row grids

### Statement and scope

Let

\[
\Gamma_{2,n}=\Sigma[2]\vee\Sigma[n],\qquad n\ge0,
\]

and let `M` be any subset of its **degree-two** generators. No degree-one generator is marked. Take `O_inv=O_triv=∅`. For every one of the four theories `V+S`:

1. An original degree-four cell becomes strictly invertible exactly when the atomic weight defined in §2 is zero.
2. An original degree-five cell becomes strictly invertible exactly when it was an identity in the original free algebra.

The transpose `Γ_{m,2}` has the same conclusions. These are effective finite tests. They do not settle equality after localization, other diagram shapes, marks of degree-one generators, or the general object-level operations in the question.

The second assertion is stronger than saying that one higher interchanger can fail to preserve invertibility: it covers **every original degree-five path** on the indicated grids, even when every degree-two generator is marked and every original degree-four cell has become invertible.

### 1. The native letters on the grid

The exact head list is in `directed-interchange-all-degree-presentation-2026-11-22.md`, Response 1, §5.

The original degree-three cells are positive crossing histories. An atomic event is `χ(a_i,b_j)`, with `i∈{1,2}` and `1≤j≤n`. Each original degree-four proper head is an inner square `ι(F,G)` on two disjoint spatial intervals, with positive degree-three histories `F,G`.

Each positive input history requires an `a` slot. Since the two spatial intervals are disjoint and there are only two `a` slots, each input uses exactly one. A one-row history crosses that `a` past one consecutive block of `b` slots, in the uniquely prescribed event order. The outer subdivision equations express it as a literal crossing `χ(a_i,b_j···b_k)`, with its fixed exterior flanks. The fixed-action transports put the inner square in this form. Consequently the **restricted** split laws apply to these heads in both arguments, independently of the switch setting: first split one input while the other is a literal crossing, then split the other input while its partner is an atomic literal crossing.

Thus every original degree-four cell can be expanded into a chronological path of fixed-context atomic squares exchanging two atomic outer crossing events.

At degree five the only proper heads on a two-row grid are temporal squares `δ(X,Y)` on two proper degree-four paths in consecutive temporal intervals. The other three heads from the general grid list—two inner naturalities and the shifted join—require at least three, three, and four `a` slots respectively. No positive top equation identifies degree-five paths on these grids. The original normal form is a typed list of temporal-square records over normalized lower fields.

### 2. The degree-four criterion

For an original atomic degree-three event, set

\[
\rho\bigl(\chi(a_i,b_j)\bigr)
=[a_i\notin M]\,[b_j\notin M].
\]

Add `ρ` along a crossing history. For an original degree-four head, set

\[
\omega_4(\iota(F,G))=\rho(F)\rho(G),
\]

retain this value under fixed whiskering, and add it along a degree-four path. Equivalently, after the atomic expansion of §1, an atomic square contributes one exactly when all four degree-two slots underlying its two crossing events are unmarked.

#### Sufficiency

If the weight is zero, every atomic square in the expansion has an outer-crossing operand involving a marked degree-two generator. The outer crossing is invertible by its subdivision and unit equations applied to the marked generator and its inverse. The other operand is a literal crossing, so the common restricted inner split applies to both inverse-cancellation composites of the invertible operand. It follows that the atomic inner square is invertible. Fixed whiskering and chronological composition preserve these inverses. Hence the original degree-four cell is invertible after localization.

#### Necessity

Use a three-object algebra with the two short homs the one-object categories `(ℕ,+)`. Its long hom has one global degree-one and one degree-two cell; its degree-three cells are `x∈ℕ`; and its degree-four cells over `x` are endomorphisms labelled `u∈ℕ`. The corresponding compositions add values and labels. Set

\[
\chi(a,b)=ab,\qquad \iota(x,y)=(x+y,xy).
\]

All outer proper higher variations degenerate because the short homs have only identities above their arrows. Give the remaining outer degree-four heads their prescribed unit values. Both unrestricted inner split laws hold by distributivity; the low transports and unit equations hold as well. Above degree four take the unique filler between every parallel pair, recursively. This satisfies all higher guarded parallel equations. It is the nonnegative version of the low-rank model used below and of the four-crossing model in the repository.

Send every marked degree-two generator to zero and every unmarked one to one in its short hom. Every mark is an identity and therefore invertible. The image of an original three-history has value `ρ`, and the image of an original degree-four cell has label `ω₄`. A degree-four endomorphism labelled `u` is invertible only if `u=0`, because a putative inverse would have label `v∈ℕ` with `u+v=0`. This proves necessity and also proves that the displayed weight respects every original equation.

### 3. The signed model separating every nonidentity degree-five cell

Define `D_ZZ` as follows. All monoids in this section use addition.

#### Globular sets and structural operations through degree five

There are global objects `0,1,2`. The backward homs are empty and endomorphism homs are terminal. The two adjacent homs are one-object arrow groups `ℤ`, with identities in higher dimensions. Thus the adjacent global degree-one arrows are unique, while their degree-two endomorphisms have integer labels.

The long hom has one global degree-one cell and one global degree-two cell. Its higher cells are:

| Global degree | Cells and immediate faces | Top composition |
|---|---|---|
| 3 | `x∈ℤ`, all endomorphisms of the sole degree-two cell | addition of `x` |
| 4 | `(x,u)`, where `u∈ℤ`, an endomorphism of the degree-three cell `x` | addition of `u` at fixed `x` |
| 5 | `(x,u,k)`, where `k∈ℕ`, an endomorphism of `(x,u)` | addition of `k` at fixed `(x,u)` |

Identities have zero top label. A fixed degree-three flank adds its integer to the degree-three base and preserves the degree-four and degree-five labels. A fixed degree-four flank adds its degree-three base and degree-four label and preserves the degree-five label. Lower long-hom flanks preserve the higher labels; terminal exterior flanks do as well. Pure higher identities from a short hom map to the appropriate identities in the long hom. Godement products use these fixed actions in the prescribed order.

Associativity, units, and strict functoriality of every fixed action follow from integer and natural-number addition. All the relevant additions in this particular model commute, so the possible structural action orders give the same stated values. This does not impose any additional equation on the source theory.

#### Operation values through degree four

For short degree-two values `a,b∈ℤ`, put

\[
\chi(a,b)=ab.
\]

For long degree-three values `x,y∈ℤ`, put

\[
\iota(x,y)=(x+y,xy).
\]

Use the specified unit values for outer naturalities and the outer join. There is no proper short variation of global degree at least three. A long input can only have a terminal partner at cut zero, which again gives its prescribed unit specialization.

The outer crossing split laws are distributivity of integer multiplication. Both unrestricted degree-four inner splits are distributivity as well. Fixed-action transports preserve the labels. The varying-whisker correction equations have a unit variation or a unit crossing in this three-object model; the outer join factorization is consequently one of its unit branches. The triple equation has no three consecutive proper outer spans. These checks cover the low table and apply with either sign of either short integer. Thus the model satisfies all four switch settings.

#### Degree-five operation values

For the temporal square on degree-four operands `(x,u),(y,v)`, give the degree-five label

\[
\delta(u,v)=
\begin{cases}
1,&u\ne0\text{ and }v\ne0,\\
0,&u=0\text{ or }v=0.
\end{cases}
\tag{1}
\]

Both boundary schedules have the same degree-four value `(x+y,u+v)`, so this is well typed. An identity operand has top label zero, giving the required identity specialization.

Give every other proper degree-five mixed head label zero. The cut-one naturalities compare the labels `xy+u` and `u+xy`, or their right-variable versions, so their two degree-four faces agree. The shifted join compares two orders of the labels `u,v,xy`, so its faces also agree. The prescribed unit branches agree with these zero labels.

#### Every degree-five equation and guard

The all-degree relation table §2 has no top subdivision equation for `δ`; the two switches are degree-four laws. The degree-five equations are checked as follows.

* Outer unary subdivisions and transports have zero labels because there is no proper higher short input and a terminal stationary edge gives the unit specialization.
* A guarded shifted-join equation compares its shifted join with a padded unary. Both have label zero, whether or not the correcting temporal square passes the identity guard.
* At cut zero, mixed principals with both hom input degrees at least two require proper short higher cells, which do not exist. Their identity branches have the specified identity values.
* The degree-five auxiliary and mixed-paste guards likewise have only these unit branches. With a long input and a terminal partner, the strict atomic lift and the declared operation both reduce to the same pure action or its identity.
* The outer whiskering guard requires either a proper moving cell in a short hom, which is unavailable at the relevant degree, or a unit stationary edge. In the latter case both sides are the same prescribed identity.
* The triple guards have no three consecutive proper outer spans, so the corresponding unit transport equations apply.
* Nonadjacent elementary placements are the prescribed fixed-context placements of the square; its label depends only on `u,v`, which these lower fixed contexts preserve.

These checks do not assume the operands are positive. They apply to arbitrary integer labels and therefore remain valid on every assignment involving inverses.

#### Higher cells and equations

For every degree `d≥6` and every parallel pair of `(d−1)`-cells, take exactly one `d`-cell with those faces, recursively. Identities are the unique cells with equal faces. Define top composition and every fixed action by their required computed source and target. Associativity, unitality, and functoriality hold because the two resulting `d`-cells have the same two faces and are therefore equal. Interpret each higher operation by the unique cell between its prescribed parallel faces; the constructor boundary induction supplies parallelism. Every higher equation in the presentation has matching faces, including the hypotheses of the guarded ones, so uniqueness proves it.

This completion does not identify distinct degree-five labels: the new fillers are higher cells, not equations between their faces. In particular a positive degree-five natural-number label still has no strict degree-five inverse.

### 4. Evaluation of the original grid and the exact degree-five test

Send every degree-two generator of the grid to `+1` in its short group `ℤ`. Every such value is strictly invertible, so this assignment satisfies every choice of `M` allowed in the statement, including the choice marking all degree-two generators.

Every original atomic degree-three crossing has value one. A nonempty original degree-three history therefore has strictly positive integer value. Every original proper degree-four letter is an inner square on two such histories, so its label is the product of two positive integers. Every proper original degree-four path has a positive label by addition.

By §1, each proper original degree-five head is `δ(X,Y)` on two proper degree-four paths. Both input labels are positive, so (1) assigns label one. Fixed contexts preserve it. Consequently an original degree-five cell represented by a normalized list of `k` proper letters maps to the natural-number label `k`.

If `k>0`, the image has no strict inverse: no natural number can add to `k` to give zero. Therefore the original cell cannot become invertible in the localization. If `k=0`, the original cell is an identity, so it is invertible. This proves assertion 2.

### 5. Dependence on the marking and object operations

For the degree-four criterion, marking either `a` generator makes every atomic degree-four weight zero. Thus marking just `a₁` already makes **every original degree-four cell** on the two-row grid invertible. Marking all degree-two generators is another such case.

The degree-five obstruction survives all these choices: the algebra `D_ZZ` makes every degree-two generator invertible while keeping the image of every proper original temporal square noninvertible.

The assumption `O_inv=∅` is essential to this statement. All proper original degree-five letters on this diagram are inner and land in the long hom `0→2`. If `2∈O_inv`, the definition explicitly makes every one of those letters invertible, so every original degree-five path is invertible. If `2∈O_triv`, those letters are identities. Selections involving only `0` or `1` impose no additional proper inner-letter condition on this particular diagram.

### 6. Remaining equality problem in this slice

The degree-five top words have no positive δ-subdivision relations, but after marking degree-two generators their lower degree-three and degree-four fields can acquire new equalities by cancellation. Equality of the original degree-five paths therefore cannot be decided merely by comparing their original records. A proof of a conservative localized lower normal form is still required. The two exact unit tests above do not supply that normal form, and no equality decision procedure for this slice is asserted here.


## G. Inner localization with no marked generators: exact low-degree results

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


## H. Finite certificates, excluded criteria, and a complete restricted unit test

### 1. Equality and strict invertibility are recursively enumerable

Consider an effective finitary essentially algebraic presentation, including the actual partial-Horn schemas of V+S. Assume its operation tags, boundary formulas, domain premises, and axiom instances are effectively enumerable. An equality or identity premise is witnessed by a finite derivation. An index condition comparing two generic Gray tableaux is computable. The finite original diagram and the designated original letters are effective data.

Enumerate raw terms together with finite typing derivations. A composition a *k b carries a proof of t_k(a)=s_k(b); other partial operations carry proofs of their domain equations. Enumerate equality derivations using reflexivity, symmetry, transitivity, congruence, the defining axioms, and the partial-Horn inference rules. For an r.e. axiom family, a certificate for an axiom includes a finite trace of its enumerator. Checking a proposed finite derivation is then decidable.

For each designated d-cell m:a→b add m^-:b→a and the two equations m m^-=1_a and m^- m=1_b. For a designated letter l:a→b to be killed, add a=b and l=1_a. Equivalently the boundary equation follows by applying the target map to the identity equation. The original-letter inverse constants are indexed by original typing certificates, so their enumeration is effective even if there are infinitely many of them.

The quotient of derivably typed terms by derivable equality is the initial algebra of this presentation. To check the only subtle point, suppose the domain equations of a partial operation hold on equivalence classes. Each such equality has a finite derivation by the definition of the quotient; appending the formation rule therefore supplies the required value. Thus the construction includes compositions newly enabled by quotient equations. Evaluation into any model is defined by induction on typing derivations and respects equality derivations. It is the unique homomorphism extending the generators, proving initiality and completeness of this finite proof system.

Consequently equality of two given terms is witnessed by a finite derivation. A strict inverse is witnessed by a finite term u with reversed boundary and finite proofs of

\[
c u=1_{s(c)},\qquad u c=1_{t(c)}.
\]

Enumerating and checking these certificates semidecides equality and strict invertibility. Each successful certificate uses finitely many dimensions, so no fixed dimension bound is required. This proof works for arbitrary effective finite computads, not only pasting diagrams. It rules out the attachment's transferred non-r.e. claim (U) for the strict predicate used here, while permitting undecidable r.e. predicates such as Part E's examples.

### 2. Why conical additive weights cannot supply the general criterion

Use the attachment's proved example (L), in each of the four theories. It supplies a composite c=h e_1 that becomes invertible, while h does not.

Let w be any additive invariant of the localized cells with values in a conical commutative monoid C: x+y=0 implies x=y=0. Require w(1)=0 and w(ab)=w(a)+w(b) whenever the top product is defined. Every invertible cell has weight zero, because w(u)+w(u^-1)=0. Hence

\[
0=w(c)=w(h)+w(e_1)
\]

forces w(h)=0. This applies separately to every member of any family of such invariants. Therefore no finite or infinite family of conical additive weights can characterize invertibility by simultaneous vanishing in all four theories. In particular a larger list of nonnegative integer counts cannot repair the obstruction.

An analogous limitation applies to separating targets that identify all the relevant boundary vertices and hence evaluate the example in a directly finite monoid. In a directly finite monoid, if ab is a unit then a and b are units: writing v=(ab)^-1 gives a(bv)=1, direct finiteness gives (bv)a=1, and a is a unit; then b=a^-1(ab) is a unit. Finite monoids are directly finite, since multiplication by an element with a one-sided inverse is a surjection of a finite set and hence a bijection. Such targets cannot detect the noninvertibility of h in (L).

This argument does **not** exclude finite categories with distinct source and target vertices. For example, an inclusion i:{0}→{0,1} and the unique retraction r:{0,1}→{0} satisfy ir=1_{\{0\}} in diagrammatic order, although neither is an isomorphism. An algorithm using finite category-valued separators would need its own completeness proof; the preceding monoid obstruction does not refute it.

### 3. A complete all-dimensional unit test when every inner letter is selected and M is empty

Suppose M is empty and every original contextual inner letter is either designated for inversion or designated to be an identity. A sufficient way to ensure this is

\[
O_{\rm inv}\cup O_{\rm triv}=\operatorname{Ob}(\Gamma).
\]

Then, for every original positive-dimensional cell c and every S,

\[
q(c)\text{ is strictly invertible}
\quad\Longleftrightarrow\quad
\pi_1(c)\text{ is an identity}.
\]

For necessity, the canonical map to the unmarked free Gray algebra respects every selected inner inversion or identity: all these inner letters already have identity images there. With no marked generating cells, the positive top-chain criterion (G3) makes an original Gray cell invertible only when it is an identity.

For sufficiency, write c as its original chronological path of contextual letters. Its Gray top chain is the sum of the nonnegative top chains of those letters. If it is zero, every summand is zero. Every such contextual letter is an inner letter or an identity by the original letter classification. Every one has been selected and is therefore invertible after q. Their composite is invertible. In degree one, an original identity Gray image likewise means the empty original path.

The test is finite because the original Gray tableau is computable. This proves an all-dimensional invertibility result with the displayed additional coverage assumption. It does not decide equality for arbitrary mixtures of O_inv and O_triv, and therefore is not the full M-empty alternative of the earlier Q3, now Q5.


## I. Independent audit of the rank-six countermodel

This audits `original-inner-rank-six-countermodel.md` against Researcher Response 1, §§1–2, of `cattexp_sources/directed-interchange-all-degree-presentation-2026-11-22.md`, and the sections “The test for whiskering the moving input” and “Associativity and the quotient universal property” in `cattexp_sources/lax-interchange-every-dimension-r5-2026-11-20.md`.

**Conclusion:** no mathematical defect was found in the proposed target. The argument establishes its stated counterexample for the quotient killing the contextual inner letters of the original free algebra. It does not establish undecidability or answer the full equality and invertibility questions. The checks below make the head enumeration and low guarded equations explicit.

### 1. Complete enumeration of heads in the two critical degrees

Write `c=k+1` for the shift at cut `k`. A principal `E_pq` has global degree `c+p+q`. The join has output hom degree three; `H_L,H_R,K,J` have output hom degree four; `G,H` have output hom degree five.

| Global output degree | Cut | Principal heads | Other heads |
|---|---:|---|---|
| 5 | 0 | `E31,E13,E22` | `H_L,H_R,K,J` |
| 5 | 1 | `E21,E12` | shifted join `h_1` |
| 5 | 2 | `E11` | none |
| 6 | 0 | `E41,E14,E32,E23` | `G,H`, first raising interior bridges |
| 6 | 1 | `E31,E13,E22` | `H_L,H_R,K,J` |
| 6 | 2 | `E21,E12` | shifted join |
| 6 | 3 | `E11` | none |

There are no interior raising bridges in degree five. In the raising schema the old moving degree is at least three. The bridge at the bottom row is the pure insertion, so the first interior bridge has output hom degree five. In global degree six it is therefore at cut zero, and its new moving input has global degree five. Such an input in either proper short hom is an identity. The declared moving-unit branch makes this bridge an identity. With a long moving input the other outer interval is diagonal, and the fixed-unit branch again reduces it to an identity. Hemisphere restriction of a higher fixed operand does not create a different case: it changes the stored fixed face, while the new moving input still has degree five.

The only proper two-argument principal in the first line for global degree six is `E32`. The right short hom has no proper degree-four cell, so `E23` is in its moving-unit branch. Both `E41` and `E14` have an identity moving input. The `G,H` unit table is essential: when the right variation is an identity, `G=E32` and `H=1`; thus `G` cannot be assigned cost zero independently of `E32`.

### 2. The degree-five guards

Put `D(X,G)=b(G) max(-k(X),0)`. All long degree-five cells are endomorphisms of a fixed degree-four cell, and their label is an integer `z`.

#### Shifted join

The correcting square is the positional square on two degree-four cells, assigned label zero. It is an identity because its degree-four endpoints agree under the additive structural compositions. The shifted-join equation is consequently active on arbitrary long assignments. It reads exactly

`h_1(X,Y)=N_L(X,s_3 Y)=D(X,s_3Y)`.

The proposed value satisfies it, including both unit branches. A unit `Y` retains the unary on its degree-three base; a unit `X` has `k(X)=0` and gives zero.

#### Left and right variation factorizations

These degree-five auxiliary heads are at cut zero. In the `H_L` factorization the square `e` has operand order `(B,A)`. Its variation in `x` is therefore the right-variable inner unary `N_R(B,x)`, whose value is zero. The placed outer unary variation of `r_1` is also zero. Both sides of the guarded equation have label zero. This is distinct from the middle square `b`, with order `(A,B)`, whose variation has the possibly nonzero value `N_L(x,B)`.

The `K` factorization uses the positional exchange of `x` with the outer unary `t_0`. That positional square has value zero. The remaining top-degree terms are `W` and `K`, also assigned zero. Fixed degree-four contexts alter retained degree-four coordinates and do not add a degree-five label. Thus the guarded equation is satisfied wherever it is defined.

`H_R` is zero. On the proper short pair its varying right input is an identity; on a diagonal outer interval it is a prescribed unit specialization. The equal-endpoint condition of its guard is therefore respected.

#### Mixed principal and auxiliary equations

The only principal with both positive input hom degrees at least two and output degree five is the cut-zero `E22=W`. Every such value is zero, including long-input cases with a diagonal partner. Its contextual pastes therefore all have label zero. The only relevant auxiliary from the generic lift row is `J`; the right variation is an identity on the proper short pair, so `J=K=0`. There are no degree-five raising interior bridges.

#### Outer unary whiskering equations

The guard in the cited r5 section is explicitly an equation for an **outer** unary: the moving input is paired with an edge in the other outer interval. It does not impose moving-input subdivision or whiskering equations on the positive-cut `N_L` operation.

For a proper short moving degree-four cell, the possible intrinsic lower whiskers in this guard have degrees two or three. A proper such short cell traverses the same suspension interval as the moving cell, whose relevant endpoints are distinct. Consequently it cannot be attached to that moving cell at the cut required by this guard. The available attachments are units. Their specialized strict atomic paste is the same outer unary, with value zero.

For a long moving input, the other outer interval is diagonal. Its stationary edge is an identity. The direct outer unary and every top principal in the specified strict atomic paste are then identities, with label zero. This includes arbitrary long input values, not only values generated by the original diagram.

The cut-zero moving and stationary subdivisions and exterior transports also have zero labels. No positive-cut moving subdivision is among these unguarded schemas.

#### Three-factor and vertex equations

There are only three global objects with two proper consecutive intervals. Three positive outer inputs therefore include an input in a diagonal interval, and the prescribed unit specialization applies. The two-operand vertex laws compare zero `W` values or unary unit values. These checks exhaust the degree-five guard rows.

### 3. Inner degree-six boundaries

Every degree-five variation in the long hom leaves its degree-three label `g` and degree-four label `k` fixed. Let its integer label be `z`, and let a second such variation have label `w`.

| Inner head | Total labels on its two degree-five faces |
|---|---|
| `E31` at cut 1 | `z+D` and `D+z` |
| `E13` at cut 1 | `z` and `z` |
| `E22` at cut 1 | `D` and `D` |
| `E21,E12` at cut 2 | `z` and `z` |
| `E11` at cut 3 | `z+w` and `w+z` |
| shifted join at cut 2 | `z+w` and `w+z` |
| `H_L` at cut 1 | `D+z` and `z+D` |
| `H_R` at cut 1 | `w+D` and `D+w` |
| `K` at cut 1 | `z+D` and `z+D` |
| `J` at cut 1 | `w+z+D` and `z+D+w` |

In the `E22` row, the only nonzero unary contribution to `abc` is `c=N_L(X,s_3Y)`. The other route has `h_1(X,Y)` with the same value and zero `f`. In the `J` row the source is `yaxbc` and the target is `xhyf`; the values of `a,b,f` are zero, and `c=h=D`. The two rows use the same `D` because a degree-five variation preserves both `g` and `k`.

For the next shifted join, the correcting square and preceding unary are both zero, so its zero value also satisfies its active guard. Every unit specialization agrees with the lower zero or `D` assignments. Thus every listed inner head has equal actual degree-five endpoints and admits cost zero. Their signed Gray images are identities.

### 4. The signed Gray projection

The short-chain description is consistent with the displayed cell structures. On the left, the relative degree-two cell `A` has boundary `alpha_1-alpha_0`, and the relative degree-three group generator has zero differential. On the right, `beta` has its two vertex faces and the relative degree-two generator has zero differential. In the proposed tensor map, both images selected by each nonzero short boundary agree. In particular, the two images of `x tensor vertex` agree, and the two images of `vertex tensor B` agree. Hence assigning `A tensor B` and the other omitted positive pairs to zero is compatible with the differential. The map is positive for the stated cones.

At fixed actual degree-five endpoints, the projection

`(z_0,z_1;n) |-> n-(z_1-z_0)`

is injective. It preserves top composition because both `n` and the endpoint difference add. Lower degree-five padding translates both endpoints equally; padding in still lower degrees does not change this expression. On `E32(k,b)` its value is

`b max(k,0)-b max(-k,0)=bk`.

The enumeration above verifies every other degree-six head: an inner head has equal endpoints and zero cost, a unit head has its prescribed identity value, and a unit-retained `G` has the already checked `E32` value. Thus the projection is a homomorphism of the full operation signature through degree six, rather than only a map on a selected family of principals.

Every equation in degree six has equal Gray images. If its sides are actually parallel in the proposed target, injectivity at those fixed endpoints proves the equation. This is exactly the parallelism premise in the guard table; the proof does not infer it from the lower identity guard. The same reasoning verifies the unguarded degree-six equations, whose sides are parallel by their typing rules.

### 5. Original inner identities and the conclusion

Restricting the left group coordinate to nonnegative integers, and taking nonnegative cones for the signed Gray coordinates, makes `D=0`. The map from that nonnegative Gray algebra into the proposed target then sets every degree-five label to zero and sends the degree-six chain value to the same cost. It preserves all the displayed operations. Above degree six the source has only identities, whose images are the unique identity fillers of the target. Therefore every contextual inner letter formed in the original free algebra maps to an identity in every degree.

The marked original left generator maps to the invertible short cell `k=1`, with inverse `k=-1`. The original `E32(x,B)` maps to a degree-six endomorphism of cost one. Every reverse has a nonnegative cost, and composition adds costs. Neither cancellation composite can have cost zero. Hence this original cell is not strictly invertible in the specified localized quotient.

This conclusion holds for all four switch settings because the target satisfies both global degree-four split laws. It depends on killing original contextual inner letters. It does not identify this quotient with the theory imposing inner identities on every new assignment after inverses have been adjoined.




## H. Earlier source references and verification limits

### Source references

All repository links below refer to commit `c2cdef046006f3bc3dab12db61bed38d969599b3`. Section and response references in the proofs are local to the named document.

| Key | Source and use |
|---|---|
| Input | [free-model-invertibility-r3.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/outbox/free-model-invertibility-r3.md): definitions, Q1–Q3, stated completion criterion. |
| Presentation | [directed-interchange-all-degree-presentation-2026-11-22.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md): Response 1 §§1–2, exact constructors and guards; §3 finite lower bounds; §5 grid heads. |
| Low table | [lax-interchange-construction-or-impossibility-2026-11-19.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md): equations (7)–(21), placements and argument order. |
| Round 5 | [lax-interchange-every-dimension-r5-2026-11-20.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md): seed tables, raising, whiskering tests, mixed guards and unit branches. |
| Round 8 | [lax-interchange-every-dimension-r8-2026-11-20.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md): least theory and free-object guard conservativity. |
| Round 9 | [lax-interchange-every-dimension-r9-2026-11-20.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md): doubled grids and switch comparisons. |
| Round 10 | [lax-interchange-every-dimension-r10-2026-11-20.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md): Responses 6–9, two-row presentations, degree-four scope of switches, and noncancellation. |
| Earlier localization | [free-model-invertibility-2026-11-27.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/free-model-invertibility-2026-11-27.md): doubled loops and the earlier arbitrary-family extension. |
| Gray and whole-cell examples | [free-model-invertibility-r2-2026-12-03.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/free-model-invertibility-r2-2026-12-03.md): G3, L, and contextual object selection. |
| Signed strips | [invertibility-in-directed-interchange-r2-2026-11-25.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/invertibility-in-directed-interchange-r2-2026-11-25.md): original signed-strip constructions and operation propagation. |
| Coinductive source of U | [invertibility-certificates-r3-2026-11-23.md](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/invertibility-certificates-r3-2026-11-23.md): explicitly coinductive definition and non-r.e. theorem. |
| Grid code | [grid_loop_words.py](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/scripts/e6/grid_loop_words.py) and [check_interchange_grid_contractions.py](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/scripts/e6/check_interchange_grid_contractions.py): grounding adapted by the standalone certificate program. |
| Steiner | Richard Steiner, [Omega-categories and chain complexes](https://arxiv.org/abs/math/0403237), HHA 6(1), 2004: augmented directed complexes, the adjunction, and monoidal construction. |
| Ara–Lucas | Dimitri Ara and Maxime Lucas, [The folk model category structure on strict omega-categories is monoidal](https://arxiv.org/abs/1909.13564), §6, especially Proposition 6.4: strict tensor invertibility. |
| Novikov | P. S. Novikov, [On the algorithmic unsolvability of the word problem in group theory](https://www.mathnet.ru/eng/tm1180), Trudy Mat. Inst. Steklov 44, 1955: existence of a finitely presented group with undecidable word problem. |

### Reproducibility and verification limits

The evidence archive includes the complete report, the standalone standard-library Python verifier, certificates for widths 2–8, their summary, the individual proof notes, and a SHA-256 manifest. The verifier reconstructs each finite grid presentation and checks the recorded Tietze transformations; it does not take the asserted free rank on trust. The width-eight certificate was replayed after the construction, obtaining 964 vertices, 10,050 directed letters, 10,690 binary subdivision equations, 7,404 verified eliminations, 1,683 surviving free generators, and no remaining relators.

The all-dimensional algebra constructions and the reduction from finitely presented monoids are paper proofs. The audit in Appendix I checks the critical finite operation table of the rank-six construction. Neither the certificate program nor those audits amount to a proof-assistant formalization of the entire all-degree presentation.


## I. What remains unresolved

This report does not establish a full resolution of the user's request.

* **Q1 for the unchanged four theories:** no all-dimensional decision procedure for both equality and strict invertibility is proved here, and no undecidable pasting-diagram instance for an unchanged \(V+S\) is proved here. The earlier finite-extension reduction uses essential additional equations.
* **Q2:** no unrestricted whole-cell unit criterion is proved. The dimension bounds above are sharp for the Gray criterion under all-original-inner trivialization, but they do not classify units beyond those bounds.
* **The full fibre request in Q3:** the comparison is disproved by a complete countermodel, and its first failure is located exactly. A classification of every pair in every fibre is not supplied.
* **The decision-problem alternatives in Q5:** none of the restrictions \(O_{\rm triv}=\varnothing\), \(M=\varnothing\), or \(\dim\Gamma\le4\), by itself, has been proved here to yield a complete all-query-dimension equality-and-invertibility algorithm or an undecidable fixed-theory instance. The degree-five target counterexample uses \(M=\varnothing\) and \(\dim\Gamma=4\), but a counterexample to Gray exactness is not a proof of undecidability.
* **The proposed dividing line for finite additional unconditional theories:** the explicit undecidable extensions are retained above. They do not constitute a complete classification of which such theories have decidable localizations.

The new target model does identify a necessary feature of any positive algorithm: it must retain information about an auxiliary's earlier target and its earlier guard. Replacing all such data by the final Gray tableau loses the distinction between the explicitly separated degree-five cells. This is an obstruction to that proposed algorithm, not an impossibility theorem for all algorithms.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified at construction level (paper proofs read against the pinned presentations [P], [T], [r5]; not independently re-derived line by line).** The researcher worked through internal revisions 4 and 5; the full package, including the separate proof files `proofs-r4/`, `proofs-r5/` and the degree-four grid certificates, is `tools/researcher-checks/free-model-invertibility-r5-evidence.zip`. All seven grid certificates (widths 2–8) re-verify with `verify_inner_grid_groups.py`.

What is settled:

1. **Q3 (target-only quotient) is false in degree 5, for all four V + S; true through degree 4.** Pair c = (H_L e¹) ▷ p, d = ((h⁰E); D) ▷ p on (ΣD³ ∨ ΣD²) ∨ [1], O_triv = {3}. They are originally parallel with equal Gray tableau. The separating cone algebra counts proper cut-zero H_L heads (w = 1 vs 0) on the final hom. Checked: w is well defined because above degree 4 the only top-word equations on free pasting diagrams are the outer-unary subdivisions and transports ([P] §§2, 4, verified earlier), which do not change w; every semantic-inner letter of degree 5 or 6 landing in the final object has balanced count (the degree-6 table, §B.1). The mechanism: killing e¹ ▷ p does not kill e¹ in its earlier hom, and the guarded H_L equation keeps its earlier premise. The degree ≤ 4 bijection (§A) reduces to the Gray presentation of [T] §5.2.
2. **Q4 (exterior transport across inner heads) is false in degree 5, for all four V + S.** On [1] ∨ Σ(D³ ∨ D²), p N_L(X, G) ≠ N_L(pX, pG): they are parallel (faces agree by the degree-4 transport of ι) but have distinct one-letter normal words with different 0-sources, and V + S has no degree-5 head-transport equation. Correct given [P]'s normal form. Degree 5 is the first possible failure. For outer heads it already fails in degree 4: p h(A, B) ≠ h(pA, B). Note that the failure is a property of the presentation V + S, which simply lacks these transport laws; it is not a model-theoretic obstruction to adding them.
3. **Q2 partial, with all original inner letters killed (O_triv = all objects):** the Gray top-tensor test (G3) is exact through degree 4 for every S, and through degree 5 **only with both splits** (new: W(A, B) is strictly invertible when A or B is, using both split laws on the bare squares in both argument orders, §D); it fails in degree 5 for the other three settings (r4 countermodel) and in degree 6 even with both splits and both factors inverted (E₃₂(x, B) on ΣD³ ∨ ΣD² has cost 1 in an ℕ-cost model, §E). Read: §D's reduction table to atoms and §E's cost model.
4. **Equality after killing all original inner letters** is equality of Gray tableaux in every degree and setting (retained r4 separating algebra). Correct.
5. **Q1 open:** no decision procedure or undecidable instance for equality or invertibility in F_S(Γ)[M⁻¹, O_inv]/O_triv in general.

**Bearing on the split marks** (thread "Decide whether split marks belong in the kernel"): both splits buy exactly one more degree of exactness for the Gray invertibility test (5 instead of 4), and no setting is exact in degree 6. The degree-6 obstruction comes from an inner head (N_L) applied to an adjoined inverse, which the convention does not kill. So the splits do not give an all-dimensional criterion; a convention that also kills or inverts inner heads on adjoined inverses (a saturated quotient) is the untested alternative.

**Consequences.** E15(b): no; the target object alone is not enough from degree 5 (mixed `ord` heads must use the full quotient or a criterion that sees earlier homs). S36(a)/(PW): exterior transport fails for inner heads of degree ≥ 5 (and for h in degree 4) in V + S as presented; either the theory adds transport laws as equations (a new admissible theory to be checked against requirements 1–5) or the inner-mark half of the limit rule must avoid (PW). Q1 remains with T1M; no follow-up prompt until the split-mark and transport decisions fix which theory is asked about.
