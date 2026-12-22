# Agda plan: "universally internal-trivial V-algebras are Gray-enriched"

> **Archived 2026-12-22.** Agda plan for trivialized algebras of V (ledger E15, closed), about uniform L (directed interchange inside objects). The kernel is two-tier L since 2026-12-16 (`kernel-uniform-vs-two-tier.md`), so no rule uses it.

Owner: thread "Machine-check the (PW) counterexample in Agda". Ledger: E15.
Source: `conjectures/answered/free-model-invertibility-r4-2026-12-14.md`, Part A §1.

## Done

- `Uniform/InnerTrivial.agda` (PR 809, 810): `trivialize P In` adds o(x⃗) = id(src o(x⃗)) for a family
  In of operations of any all-degree presentation P (FreeAll). `faces-agree` (free algebra) and
  `FacesM.faces-agreeM` (every model): the faces of a trivialized operation agree, in every degree.
- `Uniform/GrayHom.agda` (PR 810): `interchangeTop n` (hom-wise strict interchange at the top positive
  cut, n ≥ 3), `HomStrictTop`, `SquareOps`, `hom-strict` (trivialized squares give it in every model).

Finding: FreeAll/SigP raw syntax has comparison constructors only up to dimension 4, so `SquareOps`
has no faithful instance until V gets degree-indexed comparison constructors (S50(b), owner FIMG;
told 2026-12-14).

## Next: a formal Gray-enrichment statement that does not wait on S50(b)

A definition of "Gray-enriched" independent of V is needed, or the theorem is a tautology. The
ω-dimensional notion (enrichment over strict ω-categories with the lax Gray tensor, Ara–Maltsiniotis
1607.00668, App. A–C) needs a formal Gray tensor of strict ω-categories, which is a large separate
development. The dimension-3 truncation needs none of that:

**Target D3.** Define `LaxGrayCat`, a lax Gray-category in the explicit cubical form: objects, hom
strict 2-categories, strictly associative and unital whiskering by 1-cells, and for α : f ⇒ f′,
β : g ⇒ g′ composable at an object a one-way 3-cell Σ_{α,β} with the faces of V's ι. Axioms:
naturality of Σ in each argument (with respect to 3-cells), compatibility with vertical composition
in each argument, with whiskering by 1-cells, and Σ_{1,β} = 1 = Σ_{α,1}. (The invertible version is
Gray 1974 / Gordon–Power–Street; the lax one is the 3-truncation of Ara–Maltsiniotis's ∞-Cat_lax.
The axiom list must be checked against Gurski, *Coherence in Three-Dimensional Category Theory*
(2013), the Gray-category chapter, before encoding.) Cells are setoids (values of a FreeP model).

Theorem D3: every model of FreeP's P through degree 4 with the positive-cut comparison operations of
degree 4 trivialized gives a `LaxGrayCat` on its cells of dimension ≤ 3. Strict homs come from
`faces-agreeM` on the cut-1 interchangers; Σ is the cut-0 interchanger; each axiom is a degree-≤4
equation of SigP or a face of a trivialized degree-4 operation.

Steps: (1) the record, with sources; (2) the data from a model; (3) the axioms one by one;
(4) an example (the free algebra on a small pasting diagram) to show the hypotheses are met.
The all-degree theorem (Part A §1.3–§1.5) waits on S50(b) and a formal ω-dimensional Gray tensor.

## D3 refined (2026-12-14): Forest–Mimram's lax Gray categories as the independent definition

Source for the definition: S. Forest, S. Mimram, *Coherence of Gray categories via rewriting*
(FSCD 2018; journal version, §2.2 "Gray categories"): a **lax Gray category** is a 3-precategory with
an interchanger 3-cell X_{φ,ψ} : (φ *₀ g) *₁ (f′ *₀ ψ) ⇛ (f *₀ ψ) *₁ (φ *₀ g′) for 0-composable 2-cells
φ : f ⇒ f′, ψ : g ⇒ g′ (not required invertible), subject to
(i) compatibility with identities, *₁-composition in each argument, *₀-whiskering on the outside, and
sliding a 1-cell across (X_{φ *₀ f, ψ} = X_{φ, f *₀ ψ}); (ii) the exchange law for 3-cells along
1-cells; (iii) compatibility of X with 3-cells in each argument (two equations).

In V's signature through degree 4 (SigP): X is χ (cmp chiO, (2,2), cut 0). The degree-4 operations are
r, t (naturality of χ in a 3-cell), ι (3,3, cut 1: in-hom interchange of 3-cells), h (join). A
3-dimensional Gray category has no non-identity 4-cells, so the D3 statement trivializes **all** four
degree-4 comparison operations (more than Part A's internal families: r, t, h sit at cut 0; their
trivialization is the 3-truncation). Expected matching:

| FM axiom | in P_{4-ops = 1} |
|---|---|
| (i) identities | SigP "chi left/right degeneracy" |
| (i) *₁ in first / second argument | outerEqs "7a" / "7b" |
| (i) outer whiskering, sliding | "chi left/right/balanced whisker" |
| (ii) exchange of 3-cells | faces of ι agree (`faces-agreeM`), cf. `GrayHom.interchangeTop 3` |
| (iii) naturality in each argument | faces of r, t agree (`faces-agreeM`) |
| 3-precategory axioms | `sesqui n`, n ≤ 3 (to be matched against FM's definition of precategory) |

Plan: write FM's axioms afresh as SigP schemas (`Gray3.agda`), define a model to be a lax Gray
category when it satisfies them, and prove every model of P (through degree 4) with the degree-4
comparison operations trivialized is one, each axiom by `sat-eq` on the matching SigP schema (after
checking the two schemas agree) or by `faces-agreeM`.

## D3 done (2026-12-14)

`Uniform/Gray3.agda`: `gray3` (the ten axioms, V's orientation of χ), `Def.LaxGray3`,
`Theorem.lax-gray`. Only r, t, ι are trivialized (h is not needed). The definition is from
Forest–Mimram, *Rewriting in Gray categories with applications to coherence* (arXiv:2109.05369, §2.2);
the FSCD 2018 paper has the invertible version. Remaining toward Part A §1 in all degrees: lower
positive cuts (placements), strict ω-homs, the Gray tensor composition (S50(b) and a formal
ω-dimensional Gray tensor).

## Next (2026-12-15): lax Gray 3-categories as Gray-enriched categories with 2-truncated homs

The Gray tensor thread's cellwise characterization is merged (PR 867, `GrayTensor/CellwiseExist.agda`
`AtomBim`, `Cellwise.agda`; word-system bridge `CellwiseWords.fromW`, PR 869). The general
construction from a V-algebra needs hom ω-categories (interchange at every cut, S50(b) step 3) and
atom values in every bidegree (S50(b)); the planned 5d input (Crans' presentation: generators on globe
pairs, boundaries the explicit 5b words, compatibility with composition and identities in each
variable, congruence) reduces the data to globe pairs. For 2-truncated homs only bidegrees i, j ≤ 2
are non-trivial, so the target is: every model with r, t, ι trivialized (`Gray3.lax-gray`) gives a
`GrayCat` with 2-truncated homs.

- **H1 (done):** `Strict/TruncCat.agda`: `CatT≈ k` (single-set strict k-category up to ≈) and
  `ToOmega.toω : CatT≈ k → ωCat≈` (indices ≥ k trivial).
- **H2a (done):** `Strict/Sesqui2.agda`: `Sesq2≈` (single-set setoid sesquicategory with interchange) →
  `Derived.toCat : CatT≈ 2`; c0 x y = (x ▷ s₁y)·(t₁x ◁ y); interchange used only for c0/c1 interchange.
- **H2b (done for free algebras, `Uniform/HomSesq.agda`; H2c = the model version and one-hom restriction, open):** the hom of a FreeAll model as a `Sesq2≈`. Design: the hom cells are model-defined
  terms of dimension 1–3 between two fixed 0-cells, with ≈ = equality of values after raising to
  dimension 3 by identities (so a cell and its identity are identified, as single-set ω-categories
  require). Faces, c1 = comp 3 and the whiskers are SigP's, chosen by dimension. Each `Sesq2≈` field is
  one or a few `sat-eq` instances of `sesqui n` (n ≤ 3), and the interchange field is the faces of the
  trivialized cut-1 interchanger ι (`InnerTrivial.FacesM`). Free-algebra lemmas (`FreeUnit`, ≐) cannot be
  reused directly, because model hypotheses are value equalities, not ≐; a model-level copy of the unit
  lemmas is needed. Partial results go in `Uniform/HomSesq.agda`.
- **H3 (unblocked for globe pairs, 2026-12-15):** the Gray tensor thread's `GrayTensor/GlobExist.GlobePairData`
  (PR 880) is the input: κ₀(x, y) for globe cells x : λDᵖ → 𝒞, y : λDᵠ → 𝒟, with ≃F-congruence,
  src_{p+q} κ₀ ≈ κ₀, and boundaries equal to the attaching words of the top atom (`topW`; for p, q ≤ 2
  the 5b words of `GrayAtoms`). For hom(a,b) × hom(b,c) → hom(a,c) of a model with r, t, ι trivialized:
  κ₀ is whiskering/composite when p or q is 0, χ for (1,1), and identities for (2,1), (1,2), (2,2) (hom
  3- and 4-cells are trivial in 2-truncated homs); the boundary condition for p + q ≥ 3 is that the
  words' two sides agree, which for (2,1), (1,2) is r, t trivialized (`Gray3`) and for (2,2) is
  `GrayAtoms.W22` with r, t trivialized. Needs first: H2c's one-hom restriction (hom(a,b) as `ωCat≈`).
  Naturality in shape maps and non-globular shapes are still open on the Gray tensor side (Crans
  compatibility, prompt `crans-presentation-gray.md`, answered 2026-12-22: `conjectures/answered/crans-presentation-gray-analysis-2026-12-22.md`).
- **H4:** composition bimorphism, associativity and units: the `GrayCat` fields.
