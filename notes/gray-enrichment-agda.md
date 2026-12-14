# Agda plan: "universally internal-trivial V-algebras are Gray-enriched"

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
