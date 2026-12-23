# Agda plan: the lax Gray tensor of strict ω-categories

> **Archived 2026-12-22.** Agda plan for the Gray tensor of strict ω-categories (ledger E16, closed). Built in `archive/agda/src/CaTTExp/Strict/GrayTensor/`; its only consumer was the uniform-L item E15.

Owner: thread "Formalize the Gray tensor of strict ω-categories" (GTEN). Ledger: E16.
Consumer: thread "Machine-check the (PW) counterexample in Agda", E15 / `gray-enrichment-agda.md`: a
V-free definition of "Gray-enriched" in every degree, to state that a V-algebra with its internal
operations trivialized is Gray-enriched (r4 answer, Part A §1).

## Source

Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes* (arXiv:1607.00668), App. A:
the lax Gray tensor ⊗ on ∞-Cat (strict ω-categories) is the unique functor that preserves colimits
in each variable and satisfies ν(K) ⊗ ν(L) ≅ ν(K ⊗ L) for strong Steiner complexes K, L (Steiner,
*Omega-categories and chain complexes*, 2004, §7; ⊗ of complexes with the Leibniz rule). ∞-Cat with
⊗ is monoidal (biclosed); a Gray-enriched category is a category enriched in (∞-Cat, ⊗).

## Design

**No quotients.** The library is `--safe` without quotient types, so C ⊗ D for arbitrary C, D is not
built as an ω-category. It is given by its universal property: maps C ⊗ D → E are *lax Gray
bimorphisms*. This is all that enrichment uses.

**Shapes.** A shape is a finite basis with `Hyp` (ordered unital, `Strict/Generation`) and the degree
conditions `DegP`, `DegM`. Every Batanin tree gives one (`Strict/GlobBasis.treeG`), so Θ ⊆ shapes;
shapes are closed under ⊗ (`Strict/TensorBasis`, `Strict/TensorUnit.Hyp⊗`, plus `DegP`/`DegM` of
the tensor, to be added). A *cell of shape K* in C is a strict functor ν(K) → C. A map of shapes
K′ → K is a morphism of complexes (`Strict/NuMap.Hom`).

**Bimorphism.** A lax Gray bimorphism C, D ⇝ E assigns to every pair of shapes K, L and cells
x : ν(K) → C, y : ν(L) → D a functor F(x, y) : ν(K ⊗ L) → E, such that
- F respects ≈ of cells (pointwise), and
- F(x ∘ ν θ, y) ≈ F(x, y) ∘ ν(θ ⊗ L) and F(x, y ∘ ν φ) ≈ F(x, y) ∘ ν(K ⊗ φ) for maps of shapes θ, φ.

Why this is Hom(C ⊗ D, E): C is the colimit of its Θ-cells (density of Θ in ∞-Cat, Berger 2002;
Weber 2007), ⊗ preserves colimits in each variable and ν(K) ⊗ ν(L) ≅ ν(K ⊗ L) on shapes, so
Hom(C ⊗ D, E) is the end over pairs of cells of Hom(ν(K ⊗ L), E). Indexing over all shapes rather
than Θ alone gives the same end (Θ is a dense full subcategory of shapes, and shape maps are all the
functors ν(K′) → ν(K) by Steiner's full faithfulness on strong Steiner complexes, cited, Steiner
2004 Thm 5.11; not formalized). This comparison is cited, not proved; the in-repo validations below
test the definition.

**Setoid targets.** Targets are setoid strict ω-categories (Steiner's axioms up to an equivalence ≈;
composability up to ≈), since the consumer's FreeAll models are setoid partial algebras.
`Strict/Omega.ωCat` embeds (≈ is ≡). Sources ν(K) are ordinary `ωCat`s.

**Gray-enriched category.** Objects; hom setoid ω-categories 𝒢(a, b); composition bimorphisms
m : 𝒢(a, b), 𝒢(b, c) ⇝ 𝒢(a, c); identities 1_a, a 0-cell of 𝒢(a, a); associativity
m(m(x, y), z) ≈ m(x, m(y, z)) ∘ ν(α) with α the Steiner associator (K ⊗ L) ⊗ M → K ⊗ (L ⊗ M)
(the forward map suffices; its inverse is increment 2b); unit
laws m(1_a, y) ∘ ν(λ) ≈ y and m(x, 1_b) ∘ ν(ρ) ≈ x with the unitors (1_a read as a cell of the point
shape λD⁰). Applying m to m(x, y) is possible because ν(K ⊗ L) is itself a shape: this is why the
indexing is over a ⊗-closed class and not Θ alone. Functoriality of composition in each variable is
not a separate law: composites in 𝒢(a, b) are restrictions of pasting cells along shape maps, so it
is carried by naturality, via the cited density of Θ and Steiner's full faithfulness (2004 Thm 5.11).

## Increments (each reviewed for honesty, standard 8, then merged)

1. Setoid strict ω-categories and functors into them; the embedding of `ωCat`; shapes and their
   closure under ⊗ (`DegP`, `DegM` of the tensor basis).
2. Maps of shapes: the tensor θ ⊗ φ of morphisms of complexes (Leibniz sign), functoriality; the
   associator and unitors as isomorphisms of complexes; ν of each.
   **Status (2026-12-14), part 2a, in the PR after 819:** `MapTensor` (θ ⊗ φ on matrices, its
   chain condition `chainM` and the checks `ch⊗`, `dq⊗`, `aq⊗`), `ShapeMaps` (`idM`, `_⊗M_`),
   `Assoc` (`assocM : (S ⊗ T) ⊗ U → S ⊗ (T ⊗ U)`, via the rearrangement α and the sign lemma
   `sg-+`, compared on the Leibniz expansions), `Unitors` (`lunitM : T → D⁰ ⊗ T`,
   `runitM : S → S ⊗ D⁰`), `Layout` (flatten/unflatten lemmas), `Examples2` (computed matrices).
   Every map comes with ChainQ, DegQ, AugQ, so ν of it is a strict functor (`νM`). In the snake
   layout (rows of odd degree reversed) the matrix of α is the identity in general (on both sides
   the innermost index runs backwards exactly when deg k + deg l is odd), and so are those of λ, ρ;
   this is checked on examples only and not used by the proofs. **Part 2b, part 1:** done (2026-12-15): `Compose` (action `MapFacts.f` of a shape map on all
   chains; composition `_∘M_`; `invM`: a matrix inverse to θ on chains is a shape map, its checks
   following from θ's), `Inverses` (`lunitInv`, `runitInv`, `assocInv` with both inverse laws on
   chains). **Part 2b, part 2:** done on chains (2026-12-15), `Functor`:
   identity and associativity of `_∘M_`, `⊗-id`, `Funct.⊗-comp`, `λ-nat`, `ρ-nat`, `ANat.α-nat` (all as
   equalities of actions on chains, which determine the matrices, `lin-ext`). `NuFunctor` (2026-12-15): `νM-cong` (same action on chains ⇒
   same ν), `νM-id`, `νM-comp` (ν(ψ ∘ θ) ≃F νψ ∘ νθ; entries above len T vanish by Top0), from which
   the chain-level facts lift to the ω-category level by composing the lemmas (the lifted forms are
   not instantiated as separate statements). Increment 2 is complete. Increment 3's definitions need only part 2a; part 2b is needed for increment 4.
3. Bimorphisms and Gray-enriched categories (the definitions above).
   **Status (2026-12-15):** `Enriched.agda`: `Bimorphism 𝒞 𝒟 ℰ` (F S T : CellOf S 𝒞 → CellOf T 𝒟 →
   CellOf (S ⊗S T) ℰ, respecting ≃F, natural in each shape along `θ ⊗M idM`, `idM ⊗M φ`) and
   `GrayCat` (Ob, Hom : setoid ω-categories, `comp` bimorphisms, `idc a : CellOf pointS (Hom a a)`,
   `assoc` reindexed along `assocS`, `unit-l`/`unit-r` along `lunitS`/`runitS`); sanity instance
   `terminal`. Reindexing `x ⟨ θ ⟩ = x ∘F νM θ` is opaque with `⟨⟩-app` (its action on cells), and
   `_⊗S_`, `idM`, `_⊗M_` are defined by copatterns: otherwise Agda unfolds ν of maps between
   tensor shapes while checking the law types. The comparison with AM's tensor (density of Θ,
   AM Thm A.15) is cited in the module header, not formalized; increment 4 checks it on cases.
4. Validation: (a) every category enriched in (ωCat, ×) is Gray-enriched, through the comparison
   ν(K ⊗ L) → ν(K) × ν(L) (built from the augmentation L → λD⁰); (b) on shapes,
   bimorphisms ν(K), ν(L) ⇝ E correspond to functors ν(K ⊗ L) → E (needs λ of functors, i.e.
   Steiner's full faithfulness, which then gets formalized).
   **Status (2026-12-15), part (a) done:** `Bang` (the augmentation `bang T : T → D⁰`, the
   projections `projL S T = ρ⁻¹ ∘ (id ⊗ !)`, `projR S T = λ⁻¹ ∘ (! ⊗ id)` : S ⊗ T → S, T, with
   their actions on chains u ⊗ v ↦ ε(v)·u, ε(u)·v), `Prod` (product `_×≈_` of setoid
   ω-categories, `pairF`), `ProjFacts` (chain identities: naturality of the projections along
   θ ⊗ id and id ⊗ φ and the three identities π ∘ α, each by extension from generators k ⊗ l;
   π ∘ λ = id, π ∘ ρ = id directly on all chains), `Cartesian` (`CartCat`: hom setoid ω-categories, composition functors
   out of `Hom a b ×≈ Hom b c`, identity 0-cells, laws up to ≈; `toGray : CartCat → GrayCat`
   with composite cells comp ∘ (x ∘ νπL, y ∘ νπR) and identity cells the constant functors;
   naturality, associativity and unit laws from the chain identities via `νM-cong`, `νM-comp`,
   `νM-id`). Nothing is postulated. Part (b) open.
5. Cellwise characterization, for constructing instances: bimorphisms correspond to an assignment
   x ⊗ y on pairs of globular cells with the boundaries of the atoms of ν(λDⁱ ⊗ λDʲ) and the
   compatibilities with composition and identities. Needs freeness of ν on atoms (`Strict/Lift`)
   for setoid targets.
   **Status (2026-12-15), part 5a done: freeness for setoid targets.** `Free/` ports the
   unique-lifting proof of `Strict/Lift` (A5, N2) to setoid targets, the ν(K) side unchanged:
   `EvalS` (evaluation up to ≈, closed under ≈; `FromWords` gives a `Functor≈` from (Def), (Inv)),
   `BdElimS`, `StdSemS`, `StdS` (boundary elimination and standardisation are sound in every
   setoid ω-category), `LiftS` (`LiftS.Hyps.unique`: composition-only expressions with equal
   ν-values have ≈ values; `FreeS.functor`), `ShapeFree` (for a shape S: `AtomData S 𝒞`, values
   on atoms of the right dimension whose boundaries are the values of the attaching words
   `bdWord`; `extend`, `extend-atom`, `restrict`, `unique`, so cells of shape S are their atom
   data). **Part 5b done:** `ShapeFree.WithWords` (the same against any `WordSys`, words checked
   to compute the atom boundaries in ν(S)), `WordCheck` (a decision procedure, run by the type
   checker, that returns the proof objects: CO, degree bound, and the ν-evaluation of every word),
   `GlobeWords` (explicit words for φ ⊗ ψ, dim φ, dim ψ ≤ 2, in the module header; checked for
   λD¹⊗λD¹, λD²⊗λD¹, λD¹⊗λD², λD²⊗λD²; a wrong word makes the check fail). The orientation
   is the lax one: source(φ⊗ψ) = (sφ⊗ψ) #₀ (φ⊗tψ) for 1-cells, matching V's χ. Part 5c (the
   cellwise characterization of bimorphisms) follows.
   **Part 5c done.** `Globes` (λDⁿ for every n as a shape, `globe-top<`), `AtomMap` (for an atom
   ⟨k⟩ of degree n of a shape S, the shape map ι_k = `atomMap S k kN` : λDⁿ → S whose matrix is
   the rows of the atom's table; `νι-top`: ν(ι_k) sends the top cell to ⟨k⟩), `AtomSend`
   (`Sends θ k k′`: θ sends every row of ⟨k⟩ to the matching row of ⟨k′⟩; `sends-deg`: then
   deg k = deg k′, derived from DegQ, not assumed; `νM-atom`: then ν(θ) sends the cell ⟨k⟩ to
   ⟨k′⟩; `Send⊗.sends⊗`: if θ sends ⟨k⟩ to ⟨k′⟩ and φ sends ⟨l⟩ to ⟨l′⟩ then θ ⊗ φ sends
   ⟨k⊗l⟩ to ⟨k′⊗l′⟩, by Steiner's atom formula `TensorUnit.Pair.entF` on both sides;
   `SendsGlobePair.νιι-top`), `TensorBasis.TensorOrd.pos⊗` (the position of the generator k ⊗ l,
   converse of `gen⊗`), `Cellwise` (`Atomic.atomic`: the value of Φ(x, y) on ⟨k⊗l⟩ is the value
   of Φ(x⟨ι_k⟩, y⟨ι_l⟩) on the top atom of λDⁿ ⊗ λDᵐ, by naturality along ι_k ⊗ id and id ⊗ ι_l;
   `unique`: bimorphisms agreeing up to ≈ on the top atom of every globe pair agree up to ≃F on
   every pair of shapes), `CellwiseExist` (`AtomBim`: atom values on S ⊗ T for all x, y, with
   ≃F-congruence and naturality checked on atoms only; `toBim`, `toBim-atom`, `fromBim`,
   `fromBim-toBim`: bimorphisms are exactly such families). So a bimorphism is constructed by
   giving atom data and checking naturality for each atom g, where the value on g is compared
   with the extension's value on ν(θ ⊗ id)(g) (in general not an atom); and it is determined by
   its values on globe pairs. `AtomBim` is stated with `extend`; using the checked words of 5b
   (`ShapeFree.WithWords`, `extendW`) goes through `CellwiseWords.fromW` (extend along the words, restrict; `fromW-κ`: same values up to ≈).
   Performance: in statements about tensor shapes, implicit shape arguments, terms like
   λDⁿ ⊗ λDᵐ, and the steps of each ≈-chain are spelled out with their types (two spellings of
   the same cell make Agda expand tensor bases or evaluate ν of a tensor map), and `extend` is
   used through the opaque `extO` in record fields.
   **Open (5d, this thread):** existence from globe-pair data alone: which conditions on values
   Φ(x, y) given only for pairs of globes (natural in maps of globes, compatible with the
   boundary words of λDⁿ ⊗ λDᵐ) make the atom family of `AtomBim` natural on atoms for all
   shapes. `Cellwise` gives uniqueness; the existence half needs the image of an atom ⟨k⊗l⟩
   under ν(θ ⊗ id) for an arbitrary map θ of shapes, in terms of globe-pair values.
   **Plan for 5d.** Naturality along face maps alone is too weak: the value on ⟨k⊗l⟩ in S ⊗ T is
   forced to be κ(x⟨ι_k⟩, y⟨ι_l⟩) (`Cellwise.atomic`), but the boundary of ⟨k⊗l⟩ involves
   x⟨ι_k ∘ s⟩, a composite in 𝒞 of the values of x on the atoms in the row ⟨k⟩⁻. So the input is
   Crans' presentation of the tensor of ω-categories (Crans 1995 thesis; Crans, TAC 5 (1999) n2;
   nLab "Crans-Gray tensor product"): generators x ⊗ y for pairs of cells, (a) boundaries given by
   the explicit words of 5b on face data, (b) compatibility with composites #_p in each variable,
   (c) identities to identities, (d) congruence in ≈. The theorem to prove: such data gives an
   `AtomBim`, hence a bimorphism. In the 2-truncated case (lax Gray 3-categories à la
   Forest–Mimram) only i, j ≤ 2 matter, and (b), (c) should be the interchange and identity axioms
   on χ, r, t (consumer: the PW thread).

   **5d, first step done (globular shapes).** `GlobSends`: atom maps between globular shapes
   (globS of a GData: globes, Batanin trees) send every generator to a generator (`Descent`: a
   map sending ⟨x⟩ to ⟨x′⟩ sends ⟨s x⟩ to ⟨s x′⟩ and ⟨t x⟩ to ⟨t x′⟩, from s s = s t, t s = t t;
   `reach`: every non-top generator of λDⁿ is a face one degree down; `Images.img`, `agree`: two
   maps λDᵈ → globS D sending the top atom to the same ⟨k⟩ agree on all chains). `GlobExist`:
   `GlobePairData` = κ₀(x, y) for all globe pairs with (K) ≃F-congruence, (D) src_{p+q} κ₀ ≈ κ₀ (a (p+q)-cell),
   (B) the boundaries of κ₀(x, y) are the 5a attaching words of the top atom of λDᵖ ⊗ λDᵠ read with
   the values κ₀(x⟨ι_a⟩, y⟨ι_b⟩) on its lower atoms. `GlobCell.cell`: for globular S, T and any
   x, y, a functor ν(S ⊗ T) → ℰ with value κ₀(x⟨ι_k⟩, y⟨ι_l⟩) on each atom ⟨k⊗l⟩ (words: the top
   words of λDᵖ ⊗ λDᵠ renamed along ν(ι_k ⊗ ι_l), which sends atoms to atoms here).
   `GlobExistBim`: every bimorphism gives such data (`FromBim.globeData`), and `cell` recovers
   Φ(x, y) on globular shapes (`Recover.recover`). `GlobNat` (`NatL.natL`, `NatR.natR`): `cell` is
   natural in maps θ between globular shapes that send every generator to a generator (`SendsGens`;
   every atom map, `atomMap-gens`). Still open in 5d (GTEN): naturality in maps sending a generator
   to a composite, and non-globular shapes (S ⊗ T itself, needed because bimorphisms quantify
   over all shapes), where an atom map is not generator-to-generator and composite compatibility
   (b) is needed; the general statement is the researcher prompt
   `conjectures/outbox/crans-presentation-gray.md` (answered 2026-12-22, `conjectures/answered/crans-presentation-gray-analysis-2026-12-22.md`; E16 closed, no consumer).

   **5d, composite compatibility: reduction (2026-12-15, in house).** For the binary composite
   c : λD¹ → P = (• →f • →g •) (top generator ↦ f + g), naturality of `cell` along c ⊗ id says
   κ₀(g ∘ f, y) ≈ cell_P(x, y) evaluated on ν(c ⊗ id)(top), and ν(c ⊗ id)(top) is the composite in
   ν(P ⊗ λDᵠ) of ⟨f ⊗ y⟩, ⟨g ⊗ y⟩ and lower atoms. So with `GlobCell.cell` in hand, condition (b) of
   the plan becomes a finite family: naturality along the composition maps
   c_{n,p} : λDⁿ → λDⁿ ⊔_{λDᵖ} λDⁿ (and its mirror on the right), one equation per (n, p, q), each
   stated with `cell` on a globular shape. What is not in house yet: (i) that every map between
   globular shapes factors through generator-to-generator maps (done, `GlobNat`), composition maps
   and identities (maps sending a generator to 0 are not covered by `SendsGens` either), so that
   these equations give naturality for all maps of globular shapes; (ii) the step from globular to
   all shapes (S ⊗ T). Both are the content of the prompt `crans-presentation-gray.md` (answered 2026-12-22, see above)
   (Q1–Q3); (i) is the classical generation of Θ₀-style maps between pasting diagrams by faces,
   degeneracies and composition maps, which would need a factorization theorem for `ShapeMap`
   between `globS` shapes in Agda. Next in house (GTEN): 4b, then (i).

## Interface agreed with the consumer (2026-12-14)

- Carriers stay plain types with ≈ (no quotient); composability is up to ≈; composites are partial
  (only defined on composable pairs).
- The consumer states its theorem against the **cellwise form** (increment 5): atoms x ⊗ y ↦ V's
  principal disk operation on the two cells. The equivalence of the cellwise form with the
  bimorphism form is proved here.
- The boundary words of x ⊗ y are explicit functions, first for i, j ≤ 2, to compare with SigP faces
  and `Uniform/Gray3.agda`.
- Orientation: Steiner/AM (`conventions.md` §2). For φ : f ⇒ f′ in 𝒢(a, b), ψ : g ⇒ g′ in 𝒢(b, c),
  composition diagrammatic, φ ⊗ ψ : (f ◁ ψ)·(φ ▷ g′) ⇛ (φ ▷ g)·(f′ ◁ ψ), which is V's χ (and
  Forest–Mimram's X reversed). To be confirmed against the computed boundary of ⟨e ⊗ e⟩.
