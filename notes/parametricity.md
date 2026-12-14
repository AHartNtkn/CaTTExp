# Parametricity for every term, not only coherences (ledger S46)

*Thread "Find a parametricity rule for non-coherence terms", 2026-12-14. Anthony asked (project chat, 2026-12-14) what stands in the way of making the theory significantly more elegant and uniform. One blocker had no owner: the kernel builds naturality of a term in its variables only for coherences (the RC construction, `relative-coherence.md`), not for terms built from lim, colim, INIT, inverses or the closed-structure formers. That is why universal constructions cannot all be presented as limits: the limit form of INIT needs a family over every model that is natural along every model morphism (thread "Decide colimit and free-object primitives", Proposition U4.4, `unified-engine.md` §5.5). Fixed constraints: no universes, no definitional equalities beyond CaTT's, universal properties witnessed by cells, rule classes in the style of published CaTT variants, most general version first.*

*Markers as in the other notes. **[paper]** checked against the cited source this session (abstract or introduction level unless said). **[recall]** background, not re-checked. **[proved here]** a proof written out here. **[sketch]** a proof whose steps are given but not all checked. **[conj]** unproved. **[agda]** machine-checked in `src/`.*

---

## 0. Summary

| Result | Status |
|---|---|
| **Naive lax parametricity is false.** "Every term t has t↑ : a_t → b_t along every lax cylinder" fails for strict pullbacks (in both orientations) and for the internal hom's first argument. Inverses (DES) fail too. | **[agda]** for the first two (`CaTTExp.Parametricity.LaxNaturalityFails`), **[proved here]** for DES (§3) |
| **Reduction to heads.** If every head h has a naturality cell in its own arity context Γ_h, for every selection its variance check admits, then every term has one, by substitution. The binder INIT is the only extra case. | **[proved here, sketch]** (§4) |
| **Form D (directed).** A variance-and-tightness calculus: each head gets a signature (covariant, contravariant or tight per argument). Coherences: no condition (Conjecture N, settled). Strict limits: tight on the marked arrows. Internal-hom sources and DES: tight. μΔ: functorial in its parameters with variance tracked; a parameter of mixed variance must be tight (corrected 2026-12-14: covariance along arbitrary maps is false, [agda] `CaTTExp.Parametricity.InitParamNotCovariant`). rec: tight gives an invertible cell by J2. Lax gives a non-invertible cell in one orientation by a comma lemma, which needs a lifting hypothesis (§5.4). | per row, §5; μ↑ **[proved here]** for the corrected statement; comma lemma **[sketch, with hypothesis]** |
| **Form D is not enough for U4.4.** A term in context Δ may use the carrier X contravariantly in a subterm (e.g. through [X, X]). Form D then has no naturality cell for that subterm, even when the whole term is natural. | **[proved here]** (§7, Example 1) |
| **Form R (relational, spans).** Interpret every term over spans of models (diagrams on Λ = · ← · → ·). The internal hom gets Reynolds' arrow, a limit, so contravariance is no obstacle. Identity extension and the graph lemma then give naturality along every strong model morphism for every term t : W → X, whatever X does inside t. This is exactly U4.4's premise. | **[sketch]** (§6). The per-head translations are written out, and μΔ's uses the same limit-preserving-target condition as positivity. μΔ over a general parameter span reduces to INIT over a base, which the kernel already has (§6.4) |
| **The general statement.** Diagram parametricity P_K: the interpretation lifts to Fun(K, 𝒦) for every finite shape K, with evaluation at maximal objects and the constant diagrams preserving everything. K = Λ is Form R. K = the walking arrow with lax squares is Form D. Spines of spans give all-level coherence. | **[conj]**, outbox: `conjectures/outbox/diagram-parametricity.md` |

Recommendation from the evidence (standard 3): Form R is the principle U4.4 needs, and the uniform one. It needs no tightness checks, and it accepts every head the kernel has, with DESC and dcoh_S still to be checked (§8). Form D remains useful as a refinement for positive subterms, where it gives *lax* (non-invertible) naturality cells, which Form R cannot give. Partially lax INIT (S44) needs those. Both are instances of P_K, so the outbox prompt asks for P_K.

---

## 1. What exists and what is missing

- **Coherences.** For a term t of plain CaTT over Γ and an up-closed selection Y ⊆ Var(Γ), the cylinder context Γ↑Y and the naturality term t↑ : a_t → b_t exist at every depth (Conjecture N, settled via RC_id(∞) on strong-Steiner contexts; `relative-coherence.md` §0, ledger C1). The construction is admissible: t↑ is built from coherences by structural recursion, with no new rule.
- **Marks.** S8 classified which marks the derived constructions need across objects (`uniform-marks.md` §6). That is about the coherence fragment only.
- **Every other head is missing.** No note builds lim_Γ[γ]↑, λ↑, uni↑, colim↑, ⟦Γ⟧↑, ⟨–⟩↑, (t⁻ˡ)↑, ⊗↑, \↑, /↑, (μΔ)↑, rec↑, the DESC conclusions or dcoh_S↑.
- **Who needs it.**
  1. **The limit form of INIT** (U4.4). μΔ ≃ lim of the forgetful functor U : Mod_Δ → 𝒦 is a correct second presentation on positive contexts, but its universal property quantifies over families indexed by all models and natural along all strong model morphisms. The only finite syntax for such a family is an open term `Γ, Δ ⊢ t : W → X` (W a type over Γ alone, not merely X-free: the 2026-12-14 researcher response needs this for the naturality cell). The family it denotes is natural only if t is parametric in Δ, along strong model morphisms, coherently at every level.
  2. **Uniform presentation of universal constructions.** Under U4, lim, colim, ⟦Γ⟧ and INIT are instances of two representability schemata. Collapsing these into a single "(∞,∞)-limit" schema is item 1 again.
  3. **Partially lax INIT (S44).** A lax comparison cell between rec_σ⁺ ∘ μ↑ and A↑ ∘ rec_σ⁻ is lax naturality of rec. That is Form D, §5.4.

## 2. Literature (standard 2)

- **Naturality of CaTT coherences.** Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types* (arXiv:2501.11620) **[paper, title and abstract]**: functoriality and naturality of coherences, the depth-0/1 cases the project's N extends.
- **Limits for lax morphisms.** Lack–Shulman, *Enhanced 2-categories and limits for lax morphisms* (Adv. Math. 229, 2012; arXiv:1104.2111) **[paper, introduction and §3]**. In T-Alg_l, the tight maps are the strict morphisms. Limits lift when they are "rigged": the projections are tight and jointly detect tightness (Prop. 3.6). Lifting examples include all oplax limits of loose morphisms (Lack 2005, Thm 3.2), and comma objects g/f with g strict. Lax limits of loose morphisms lift instead for *colax* morphisms. This is the 2-categorical form of two facts used below: orientation must match, and strict limits need tight legs. Ko, *Limits of (∞,1)-categories with structure and their lax morphisms* (arXiv:2505.15598) **[paper, introduction]**: the (∞,1) analogue, with rigged n-inserters, comma objects and equifiers of loose arrows when only the codomains (dually, the domains) are tight.
- **Dinaturality and polarity in directed type theory.** Laretto–Loregian–Veltri, *Di- is for Directed: first-order directed type theory via dinaturality* (POPL 2026; arXiv:2409.10237) **[paper, abstract]**: terms are dinatural in mixed-variance variables, and directed equality's eliminator is valid only under a polarity discipline. Neumann–Altenkirch, *Synthetic 1-categories in directed type theory* (arXiv:2410.19520), and Neumann, *A generalized algebraic theory of directed equality* (thesis, 2025): polarity on contexts **[recall; thesis located, not read]**. *A judgmental construction of directed type theory* (arXiv:2510.17494): "neutral" and "polar" variables with different functoriality requirements **[paper, abstract]**. Licata–Harper, *2-dimensional directed type theory* (MFPS 2011): variance annotations ± on variables **[recall]**. Together, these show that a *directed* naturality principle for all terms needs a variance discipline. §3 confirms this here.
- **Automatic functoriality in simplicial type theory.** Riehl–Shulman (2017): every function between Segal types is functorial, because arrows are maps out of the shape 2 and functoriality is composition **[recall]**. Gratzer–Weinberger–Buchholtz, *Directed univalence in simplicial homotopy type theory* (arXiv:2407.09146), handle contravariance with an op modality **[paper, abstract]**. This route needs the interval as a type and a universe for directed univalence, so it is outside our constraints. It is useful as a model of what "the cylinder is substitution into a cotensor" buys.
- **Relational parametricity and naturality.** Reynolds (1983), Wadler, *Theorems for free!* (1989): for types positive in X, the relational interpretation at the graph of h gives naturality along h, even when the terms use X with mixed variance internally **[recall]**. Hermida–Reddy–Robinson, *Logical relations and parametricity: a Reynolds programme for category theory and programming languages* (ENTCS 303, 2014): parametricity versus naturality and dinaturality, via reflexive graphs **[recall]**. Ghani–Johann–Nordvall Forsberg–Orsanigo–Revell, *Bifibrational functorial semantics of parametric polymorphism* (MFPS 2015): the graph lemma in a fibrational setting **[recall]**. Johann–Sojakova, *Cubical categories for higher-dimensional parametricity* (arXiv:1701.06244) **[paper, title]**: proof-relevant (higher) relations. Bernardy–Coquand–Moulin (2015), Cavallo–Harper (2021), Kolomatskaia–Shulman, *Displayed type theory and semi-simplicial types* (arXiv:2311.18781): internal parametricity, by syntax that adds definitional equalities or a new interval/display sort **[recall]**, so not directly usable here (standard 5). They are used here only as evidence that the relational form is the one that composes through mixed variance.
- **Searched for and not found:** a parametricity or naturality theorem for a CaTT-style theory with limit, colimit or initial-model formers, and any (∞,∞)-categorical graph lemma. The general question appears to be open.

## 3. Obstructions: no variance-blind lax principle

Write a **lax cylinder** on Γ for a model of Γ↑Y: two instances of Γ and, for each selected variable x, a cell x↑ : a_x → b_x. In 𝒦 = Cat_ω, it is a lax transformation between two Γ-diagrams. The naive principle asks for t↑ : a_t → b_t for every term t, along every lax cylinder.

**(A) Strict pullbacks [agda].** Γ = (A, B, C : ⋆, f : A → C, g : B → C), t = lim_Γ (strict). Minus diagram: everything ⊤, so lim⁻ = ⊤. Plus diagram: A⁺ = B⁺ = ⊤, C⁺ = [1], f⁺ = 0, g⁺ = 1, so lim⁺ = ∅. Cylinder: A↑ = B↑ = id, C↑ = const 0. The f-square commutes, and the g-square is the cell 0 ≤ 1. So t↑ : ⊤ → ∅ would have to exist. The mirror cylinder (C↑ = const 1, the lax cell on the f-square) refutes the other orientation. Both squares can be invertible only if 0 = 1. `CaTTExp.Parametricity.LaxNaturalityFails` checks all of this on finite posets: `no-lim↑`, `f-square-tight`, `g-square-not-tight`, the mirror's `f-square'-not-tight` and `g-square'-tight`, and `no-tight-cylinder`. The positive direction, that tight cylinders make strict limits natural (§5.1), is not encoded.

**(B) Internal hom, first argument [agda].** t = [A, B] with Y = {A}, A⁻ = ∅, A⁺ = ⊤, B = ∅. Then [A⁻, B] is inhabited and [A⁺, B] is empty, so there is no map [A⁻, B] → [A⁺, B] at all (`no-hom↑`). Only the reverse map exists (`hom↓`). The same holds for `\` and `/` in their contravariant argument, since they restrict to [–, –] on sets **[standard; not encoded]**.

**(C) Inverses [proved here].** Let (u, v : ⋆… , t : u → v) carry t `inv`, with the cylinder cell t↑ : v↑ ∘ t⁻ ⇒ t⁺ ∘ u↑ (schematically, in one hom). Whiskering with the inverses gives t⁺⁻¹ ∘ v↑ ⇒ u↑ ∘ t⁻⁻¹. That is the reverse of the cell (t⁻¹)↑ must be, namely u↑ ∘ t⁻⁻¹ ⇒ t⁺⁻¹ ∘ v↑. In Cat with u↑, v↑ identities and t↑ a non-invertible cell, there is no cell of the required direction, since a cell in the required direction, whiskered back, would be inverse to t↑. Inverting is contravariant on the cylinder cell, so DES needs t↑ invertible.

**Conclusion.** Any directed principle has to carry a **tightness set** T ⊆ Y (cylinder cells that must be invertible) and an **orientation**, and each head must declare which of its arguments it uses covariantly, contravariantly or tightly. This matches the literature (§2: Lack–Shulman's tight legs, the polarity disciplines of directed type theory).

## 4. Reduction to heads [proved here, sketch]

Every non-binder term is h[σ] for a head h with arity context Γ_h (spec §1.6). Suppose:

- **(H_h)** for every selection (Y, T) of Var(Γ_h) that passes h's variance check, the type a_h → b_h of the generic term h[id] is inhabited in Γ_h↑_T Y;
- **(S)** for every substitution σ : Γ → Γ_h and selection (Y, T) of Γ, the induced selection on Γ_h is up-closed, and σ↑ : Γ↑_T Y → Γ_h↑ σ*(Y, T) is well typed.

Then t↑ := h[id]↑[σ↑] for t = h[σ]. **(S)** is Lemma 2 of `conjectures/naturality-arbitrary-depth.md`, whose proof is by induction on Γ_h and uses only that each component σ(x) already has its naturality term. That is the induction hypothesis here, so the proof transfers verbatim once every head occurring in σ passes its check. The variance check of a term is therefore **compositional**: the selection induced on Γ_h is the set of arity variables whose argument mentions a selected variable, and an argument is tight when any variable it mentions requires tightness. The binder INIT is the one former outside this shape (§5.3).

So the whole problem is: **one naturality cell per head, in its own arity context.** For coherences, that is N on pasting contexts, which is settled.

## 5. Form D: the directed variance calculus

### 5.1 Signatures

| Head | Arguments | Variance in Form D | Construction of h↑ | Status |
|---|---|---|---|---|
| coh_{Δ,A} | pasting Δ | any Y, T = ∅ | N via RC | settled |
| lim_Γ, partially lax, marked arrows M | the diagram | covariant along cylinders of the orientation that matches the cone convention; tight on Y ∩ M. **Strict = all marked**, so a strict limit needs every selected arrow tight | lim↑ := λ applied to the cone "projections of lim⁻ followed by the cylinder": a valid cone exactly under the check. λ↑ and uni_n↑ from uni_{n+1} into lim⁺ | **[sketch]**; the orientation statement is Lack–Shulman's (oplax limits lift for lax morphisms) **[paper]**; (A) shows the check is necessary **[agda]** |
| colim_Γ, couni | the diagram | dual of lim | dual | **[sketch]** |
| ⟦Γ⟧, η_{Γ,x} | none (constants) | nothing to select | identity cells | trivial |
| ⟨–⟩_Γ, LIFT cells | C and a diagram in C | covariant in C and the diagram | as for colim (⟨–⟩ is ⟦Γ⟧'s cocone map) | **[sketch]** |
| t⁻ˡ, t⁻ʳ, λ_t, ρ_t (DES) | t `inv` | t tight | invert t↑ | (C) **[proved here]** |
| ⊗ | A, B | covariant in both on objects and maps. On cells in both arguments at once, the Gray interchange forces one argument tight or a fixed orientation | the Gray interchange cell | one-argument-tight confirmed: f₀ ⊗ g₀ ⇒ f₁ ⊗ g₁ fails for two non-invertible comparisons (researcher, verified 2026-12-14); the rest **[conj]** |
| \, / | A, B | contravariant in the source argument, so tight there; covariant in the other. The two homs carry **opposite** outer orientations: I ⊗ f₀ ⇒ I ⊗ f₁ exists only oplax and f₀ ⊗ I ⇒ f₁ ⊗ I only lax (researcher, verified 2026-12-14 on the strict 2-category I ⊗ I) | from the closed structure's counit | (B) **[agda]**; the rest **[sketch]** |
| μΔ (binder) | parameters P of Δ | **variance-tracked**: maps in the direction each parameter's variance allows; a parameter used with both variances must be tight (§5.3, corrected 2026-12-14) | rec | **[proved here]** for the corrected statement |
| rec_σ, uni (J2) | a model (A, σ) | tight σ: invertible cell by J2. Lax σ: a non-invertible cell in one orientation (§5.4) | J2, or J1 into a comma model | tight **[proved here]**, lax **[sketch]** |
| DESC conclusions | descent data | no heads to translate yet (S41(b)) | — | open, §8 |
| dcoh_S | a lax-functor variable F : A ⇝ B | needs cylinders on lax-functor variables | — | open, §8 |

### 5.2 Why the check is decidable

The signatures are finite per head family and the propagation in §4 is syntax-directed, exactly like positivity for INIT. Tightness can only grow along the induction, so the check is a least fixed point over the term's syntax tree.

### 5.3 μΔ is functorial in its parameters, with variance tracked [corrected 2026-12-14]

**Correction.** This section first claimed functoriality along *arbitrary* maps of parameters, on the grounds that sources are covariant in P. That is false: positivity allows a parameter as a cotensor exponent in a source, which is contravariant. Counterexample (researcher, verified 2026-12-14): for Δ = (X, op : [A, X] → X) in sets, μΔ = 1 when A = 0 (op : 1 → X) and μΔ = ∅ when A = 1 (op : X → X), so there is no map μΔ[0] → μΔ[1] along 0 → 1. In a cartesian closed setting with strict initial object, μ(X^A → X) = 0^A. Source: `conjectures/answered/diagram-parametricity-2026-12-14.md`. The non-existence of the map is machine-checked in sets, for any models with the morphism into the empty model that INIT-J1 supplies: `CaTTExp.Parametricity.InitParamNotCovariant` (`no-μ↑`) **[agda]**. The exact carriers 1 and ∅ are not checked.

**Corrected statement [proved here].** Let Δ be positive in X with parameters P, and r : P⁻ → P⁺ maps on the parameters. Call r **variance-correct** if for each parameter A, r_A is invertible whenever A occurs with both variances, and otherwise the sources S(–, X) are covariant and the targets T(–, X) contravariant in P along r (equivalently: reverse r_A for a parameter that occurs only contravariantly in sources and only covariantly in targets). For variance-correct r we get μ↑ : μΔ[P⁻] → μΔ[P⁺], by INIT-J1 into a Δ[P⁻]-model on μ⁺ := μΔ[P⁺]. For an operation op : S(P, X) → T(P, X):

- S(r, μ⁺) : S(P⁻, μ⁺) → S(P⁺, μ⁺) exists by variance-correctness on sources;
- T(r, μ⁺) : T(P⁺, μ⁺) → T(P⁻, μ⁺) exists by variance-correctness on targets (precomposition with r for a cotensor exponent).

Set op' := T(r, μ⁺) ∘ op⁺_η ∘ S(r, μ⁺). Whiskering op⁺'s cells with S(r, –) and T(r, –) gives op''s cells. So (μ⁺, op') is a model and μ↑ := rec_{op'}. No cell of the cylinder is used, so no tightness is required beyond the invertibility of mixed-variance parameters. ∎

The variance of a parameter in Δ is read off syntactically, as in §4, so the condition is decidable.

### 5.4 rec↑

rec_σ↑ must be a cell between the two maps A↑ ∘ rec_{σ⁻} and rec_{σ⁺} ∘ μ↑, both from μ⁻ to A⁺.
- **σ tight** (all cylinder cells on σ invertible). Then A↑ is a strong model morphism from σ⁻ to the model (A⁺, σ⁺ pulled back along r), so both maps are strong model morphisms out of μ⁻ into that model, and INIT-J2 gives an invertible cell. **[proved here]**
- **σ lax.** A↑ is only a lax model morphism. Run INIT-J1 into the comma object (rec_{σ⁺} ∘ μ↑) ↓ A↑ with its induced model. **Comma lemma [sketch]:** positive targets preserve commas, because they are built from X, ⊤, homs, cotensors, lax cotensors and finite limits, and a comma is a lax cotensor followed by pullbacks. So the comma carries a Δ-model whose operations are induced through the target's comparison. This requires the lax structure cell of A↑ to point the right way. That gives one orientation only, matching Lack–Shulman's "g/f with g strict". **Lifting hypothesis (added 2026-12-14).** The comma lemma is false without a further hypothesis: for Δ = (X, p : 1 → X, m : I ⊗ X → X) a six-vertex model C = I ⊔ S has no uniform lax recursor comparison in either orientation (researcher, verified 2026-12-14). The "positive targets preserve commas" step fails for *sources* that tensor X with a fixed object, since then the induced operations on the comma need a comparison the comma does not supply. The lemma holds when the comma lifts to a Δ-model whose projections are strong (Lack–Shulman's enhanced lifting condition); which positive signatures satisfy this is part of the outbox question. The leg of the J1-map into the comma is the non-invertible cell rec↑. Whether higher cells (between two such comparison cells) exist is the all-level part: settled under the lifting hypothesis by the INIT fillers (§8 item 3). This is the lemma S44 needs for partially lax INIT.

### 5.5 What Form D cannot do

See §7, Example 1: a subterm can use X contravariantly while the whole term is natural. Form D rejects the subterm, so it cannot supply U4.4's premise for all terms.

## 6. Form R: relational parametricity over spans

### 6.1 Set-up

Let Λ be the walking span `e⁻ ← r → e⁺`. A **span-model** of Γ is a Λ-diagram of models of Γ with strong (invertible-cell) transition maps. Syntactically it is the context Γ^R: two copies Γ⁻, Γ⁺; for each object variable A, an apex A^R : ⋆ with legs A^R → A⁻ and A^R → A⁺; for each map or cell variable, its apex component and invertible leg cells. All of this is ordinary CaTT context syntax. The **R-translation** of a term t over Γ is a term t^R over Γ^R, of the apex type, with invertible leg cells to t⁻ and t⁺.

Semantically this is the interpretation of the theory in Fun(Λ, 𝒦) with pointwise structure where it exists. Three facts organise everything **[proved here, sketch]**:
1. **Evaluation at the ends** e± preserves limits, colimits and the Gray tensor (pointwise), and also the internal homs: the exponential in Fun(Λ, 𝒦) at e± is computed from the representable at e±, which is just e±, because no arrow leaves e±. The same holds at any object of a shape K with no non-identity arrow out of it.
2. **The constant-diagram functor** c : 𝒦 → Fun(Λ, 𝒦) preserves limits, colimits and internal homs. For the homs: at r, the exponential is the end over Λ(r, –) = all of Λ, which on constant diagrams is [A, B]. This is **identity extension.** It holds for any K with an initial object.
3. **At the apex** the internal hom is **Reynolds' arrow**: the limit of [A^R, B^R] → [A^R, B⁻ × B⁺] ← [A⁻, B⁻] × [A⁺, B⁺]. It is a limit of kernel formers, so it is expressible.

### 6.2 The translation, head by head

| Head | t^R | Leg cells |
|---|---|---|
| coh | the coherence at the apex | N along the two *tight* cylinders (the legs). **Correction 2026-12-14:** this cannot come from relative coherence against strict images, which is false in L (D² ∨₀ D², `conjectures/answered/diagram-parametricity-r2-2026-12-14.md` Part I). The exact requirement is the head-local reification lemma (HR): for each head c, the track type between c[Δ⁻] and c[Δ⁺] in the generic strong-cylinder context has an invertible L inhabitant, compatibly with substitution and cylinder composition. Necessary and sufficient for the L fragment (researcher, verified). **[open]**, outbox `diagram-parametricity-r3.md` |
| lim, colim (any laxness and marking) | the same limit at the apex | induced maps. The legs are strong, so every marking is satisfied. No check, unlike Form D's lim row |
| ⟦Γ⟧, η, ⟨–⟩ | constants by identity extension; ⟨–⟩ at the apex | identity or induced |
| DES | the inverse at the apex | invertible cells conjugate (the obstruction (C) disappears because legs are strong) |
| ⊗ | ⊗ at the apex | pointwise |
| \, / | Reynolds' arrow (§6.1 item 3) | projections |
| μΔ | **Semantically**, the initial model in Fun(Λ, 𝒦) exists, and ev_{e±} preserves it. ev_{e±} has a right adjoint on models, right Kan extension, Ran(M) = (M at r and at e±, ⊤ at the other end). Ran(M) is a model because positive targets preserve ⊤ and limits, and [P, Ran X] ≅ Ran[ev P, X] since evaluation preserves products. **Syntactically**, two cases are settled. For constant parameter spans, use identity extension. (A graph-shaped shortcut, μ⁻ as apex with legs id and §5.3's μ↑, was listed here and is withdrawn 2026-12-14: for Δ = (X, [A, X] → X) the span 0 ← 0 → 1 has initial span-model 1 ← 0 → ∅, whose apex is not μ⁻.) For every non-constant parameter span, the apex is μ_B(Δ_r), with B = μ⁻ × μ⁺, an instance of INIT over a base (spec §9.3, "several sorts, over bases"); see §6.4 | the counit, or the structure map of μ_B | semantics **[sketch]**; constant case **[proved here]**; general apex **[proved here, sketch]** (§6.4, confirmed by the 2026-12-14 researcher response) |
| rec, J2 | J1, J2 in Fun(Λ, 𝒦) | strong, so J2 applies |

Nothing in this table needs a tightness or variance check. The positivity condition, already imposed on INIT, is the only side condition, and it is used once (for μΔ). The apex of μΔ over a non-constant parameter span needs INIT over a base (§6.4). That case matters for the graph lemma, because a term in context Δ may contain μΔ' with a parameter such as [X, X], whose span over Gr(h) is Reynolds' arrow, not a graph.

### 6.3 Graph lemma: naturality along strong model morphisms [sketch]

Let Δ be positive in X and h : (X⁻, σ⁻) → (X⁺, σ⁺) a strong model morphism. Its graph Gr(h) := (X⁻ ←id– X⁻ –h→ X⁺), with apex operations σ⁻ and leg cells those of h, is a span-model of Δ. Positivity is used here: sources and targets are built from formers that act pointwise on a span whose parameters are constant.

For a term `Γ, Δ ⊢ t : W → X` with W over Γ alone (no variable of Δ, not merely X-free), the R-translation over Gr(h) (Γ's variables taken as constant spans) gives t^R : W → X⁻ together with leg cells id ∘ t^R ≅ t⁻ and h ∘ t^R ≅ t⁺. Here W^R is the constant span by identity extension. Together these give **h ∘ t⁻ ≅ t⁺**, the naturality U4.4 needs, with no condition on how t uses X internally.

**All levels.** A k-cell between model morphisms is a model morphism into the cotensor [⟦Dᵏ⟧, A] (`ordinary-math.md` Prop. 5.3(2)), so higher naturality is the same lemma at cotensor models. Coherence with composition (the cell for h'h against the pasted cells for h and h') needs the translation over the **spine of spans** (the Λ-zigzag for a composable pair) and the comparison between the composite graph and the graph of the composite. That is P_K for K a finite spine, which is part of the outbox question. **[conj]**

### 6.4 μΔ over a general parameter span is INIT over a base [proved here, sketch]

Let P be a parameter span of Δ, with μ± := μΔ[P±] and generic models η±. Let Δ_r be the context whose sort X_r lies **over B := μ⁻ × μ⁺**, and whose operations are Δ's operations at the apex. Each target T is replaced by its apex component T_r(X_r; μ±, P). On a parameter span that is pointwise except for cotensors by parameters, which become Reynolds' arrow: a pullback of [A_r, X_r] over fixed objects built from μ± and the parameters. That is a finite limit, so Δ_r satisfies the target condition over B, and its sources are pointwise except that a cotensor [A, X] by a parameter also becomes a Reynolds'-arrow pullback at the apex, which is still accessible and covariant in X_r.

*Claim.* The initial span-model of Δ[P] has ends μ± and apex μ_B(Δ_r).

*Proof.* The ends are μ±, because ev_{e±} preserves initial models (§6.2). A span-model whose ends are (μ±, η±) is the same thing as a Δ_r-model over B: the legs are the structure map to B, and the apex operations are the Δ_r-operations. Now let M be any span-model. A span-model map from the candidate to M has end components, which are rec_{M±} up to invertible cells by INIT-J1/J2 at the ends, and an apex map over them. Pull M_r back along rec_{M⁻} × rec_{M⁺} : B → M⁻ × M⁺. Positive targets preserve pullbacks, so this pullback is a Δ_r-model over B. Apex maps over rec_{M±} are exactly slice maps into it. So maps out of the candidate correspond to maps out of μ_B(Δ_r) in Mod(Δ_r)/B, which exist and are unique up to invertible cells. Higher levels go through cotensors, as for INIT itself. ∎

So the R-translation needs no new rule for μΔ. It uses INIT over a base, which the kernel already has.

## 7. Comparison of the two forms (standard 3)

**Example 1 (pointed objects with an internal hom).** Δ = (X : ⋆, a : ⊤ → X). Take t := ev ∘ ⟨⌜id_X⌝, a⟩ : ⊤ → X, where ⌜id_X⌝ : ⊤ → [X, X] is the name of the identity. Semantically t ≅ a, so t is natural.
- *Form D*: the subterm ⌜id_X⌝ needs [X, X]↑ : [X⁻, X⁻] → [X⁺, X⁺] from a non-invertible X↑ = h. By (B), with X in the source position of [–, –], that requires X tight. So Form D accepts t only along invertible h, which is useless for INIT.
- *Form R*: [X, X]^R over Gr(h) is Reynolds' arrow {(u, v) : h ∘ u ≅ v ∘ h}, which contains (id, id). Then t^R exists and the graph lemma gives h ∘ t⁻ ≅ t⁺.

**Example 2 (strict pullback inside a model).** Δ = (X, a : ⊤ → X, s : X → X), and t uses the strict pullback of s along a. Form D needs s tight, which is automatic for strong morphisms, so it passes, but only because the morphisms are strong. Form R needs nothing.

**Example 3 (where Form D wins).** For partially lax INIT (S44) one needs the *non-invertible* comparison cell of §5.4 along a lax model morphism. Spans of strong maps carry only invertible cells, so Form R cannot produce it. Form D does, under its check.

| | Form D (directed) | Form R (relational) |
|---|---|---|
| Side conditions | tightness and orientation per head | none beyond positivity |
| Mixed-variance subterms | rejected | accepted (Reynolds' arrow) |
| Gives U4.4's premise for every term | no (Example 1) | yes, given §6.3's coherence |
| Gives lax (non-invertible) naturality | yes, for positive subterms | no |
| New kernel rule needed | none if admissible (the translation is a meta-operation) | none if admissible |

Both are admissible translations rather than rules, provided each head's translation is built from that head's own universal property (the tables in §5.1 and §6.2). That matches how N is admissible for coherences. If some head's translation turns out not to be definable, the fallback is one rule per such head ("h has an R-translation"), sound by P_Λ in 𝒦.

**Most general version (standard 4).** Both forms are instances of **P_K**: for a finite shape K (a category, or a computad for lax shapes), the interpretation lifts to Fun(K, 𝒦), or to Gray-lax functors for lax K, so that evaluation at each maximal object of K and the constant-diagram functor preserve every former. K = Λ is Form R. K = the walking arrow, read Gray-laxly, is Form D. The variance checks of Form D are where evaluation at the *non*-maximal object fails to preserve a former (§6.1 item 1). Spines of spans give the all-level coherence. This is what the outbox prompt asks.

## 8. Open items (all owned by this thread, ledger S46)

1. **P_K in general**, with the R-translation of every head admissible. First round answered 2026-12-14 (`conjectures/answered/diagram-parametricity-2026-12-14.md`): the prompt had taken plain CaTT as the base, which has no lax-cell model (the reverse interchanger is not interpretable in I ⊗ I); with base L that objection disappears. Its usable results: Q2 (graph parametricity of the recursors gives the naturality cell at all levels when W depends only on Γ) [researcher, verified]; parameter covariance false (§5.3 corrected); comma lemma needs lifting (§5.4); §6.4 confirmed. Re-posed as `diagram-parametricity-r2.md`, **answered 2026-12-14, verified** (`conjectures/answered/diagram-parametricity-r2-2026-12-14.md`): (i) for cyclic K (BC₂) the literal finite copy/transition interface cannot encode coherent diagrams, so P_K is stated for finite **direct** K (no directed cycles), which covers spans, spines and the walking arrow; (ii) for those K the INIT case is compiled from multisorted INIT over bases (with slice-typed based operations), and graphs, graph composition, the coherent cone and the full limit form of INIT follow, all conditional on (HR) (coh row of §6.2); (iii) no decidable criterion accepts exactly the valid lax comparisons (halting reduction through a marked pullback), so Form D's check must be certificate-based; (iv) the comma lemma holds exactly under the lifting hypothesis (item 3). Remaining: (HR). Round 3 (`conjectures/answered/diagram-parametricity-r3-2026-12-14.md`, **answered 2026-12-14, verified**): our r3 prompt stated L without the inverse destructors (DES)/(DES-inv). For that calculus (HR) is false already at the unary composition head on D¹: mark erasure preserves derivations, and a finite 2-category has p ⇒ q but no q ⇒ p. With (DES) the reverse paste exists. With (DES), every dimension-1 head has an invertible, substitution-compatible track (Appendix A.1). The open part is heads of dimension ≥ 2 and coherence across composed cylinders, where the boundary corrections make a naive induction circular. Re-posed with (DES) explicit, with relative fullness against 𝔉(C)[inv⁻¹] as the general lemma: `conjectures/outbox/diagram-parametricity-r4.md`, **answered 2026-12-14, verified, partial** (`conjectures/answered/diagram-parametricity-r4-2026-12-14.md`): Q2 is false as posed (two marked 3-globes glued along both marked 2-faces, ELid₄/FULL₅ fail); ELid₂₋₃/FULL₃₋₄ hold without marked 1-variables, tracks are pointwise for heads of dimension ≤ 3, and point-arity (HR) holds in every dimension; (HR) itself is not refuted, since the countercontext is not a cylinder retract. Follow-up, general only: `conjectures/outbox/diagram-parametricity-r5.md`: (HR) in every dimension, and ELid/FULL in every dimension on generic strong cylinders and their composites. **Answered 2026-12-14, verified, partial** (`conjectures/answered/diagram-parametricity-r5-2026-12-14.md`): on every cylinder stack, a term of ambient dimension ≥ 2 is inv iff its diagonal image is an identity, so (HR) reduces to inhabitation (every track-type inhabitant is inv); the strict homs are ordered-time strong Steiner complexes collapsing onto the tensor homs by marked elementary collapses; the pairwise-face criterion for ELid is false. The missing step is the relative elementary-extension action (exact-boundary comparison of H[σ] with H[(jr)∘σ], generic in H, coherent in every dimension). Follow-up `conjectures/outbox/diagram-parametricity-r6.md` (sent 2026-12-14, with researchers) adds the verified CaTT strong-Steiner fullness theorem (relative-coherence r10, items 55–56) as known, which the researcher did not have. In-house attempts continue: the coh row (tight N from RC with inverted generators) and the μΔ row (the Ran argument) are the first to write out in full.
2. **All-level coherence** of the graph lemma (spines of spans; composite graph against graph of composite): **constructed 2026-12-14, conditional on (HR)**, in r2 (graph composition and the coherent cone). It now reduces to item 1's (HR).
3. **The comma lemma** (§5.4): **settled 2026-12-14** (`conjectures/answered/diagram-parametricity-r2-2026-12-14.md` §IV.5): if (id_B ↓ h) lifts to a Δ-model with strong projections, INIT gives r_B ⇒ h r_A (the opposite comma gives h r_A ⇒ r_B), at all levels via the INIT fillers; a sufficient arity-level condition is that S acts on lax cells and T preserves the comma universal property in that enrichment (strict 2-monads are an instance). For S44. This is shared with S44's owner (UFREE), and §5.4 is the input.
4. **DESC and dcoh_S.** DESC has no heads to translate until S41(b) gives it a descent-data shape. dcoh_S needs cylinders and spans on lax-functor variables (S43).
5. **Agda (standard 9).** The obstructions are checked, including parameter non-covariance of μΔ (`InitParamNotCovariant`). The finite cochain calculation behind the BC₂ obstruction is checked too (`BC2Cochains`: normalized 𝔽₂-coboundaries of N(BC₂) vanish, so φ_m is a nonzero class in every degree). The Eilenberg–MacLane and classification steps are cited, not encoded. A marked pullback cannot transport a non-invertible cone comparison; that is obstruction (A) of `LaxNaturalityFails`. r2's undecidability reduction (two-register machines) is not a finite check and is not encoded. Next, encode the R-translation over an abstract model interface, as `CaTTExp.Ops` does for the recursor: Reynolds' arrow, μΔ in span-models, and the graph lemma for a one-operation positive context.
6. **Limit-form INIT as a binder.** Constructed in r2 conditional on (HR). Once (HR) holds, `Γ, Δ ⊢ t : W → X ⟹ Γ ⊢ Λ_Δ t : W → μΔ` with β-cells is a sound presentation of INIT whose premise is a single open term. This would merge the maps-in and maps-out schemata of U4 (S37(e)) into one.
7. ~~**μΔ over a general parameter span**~~ Settled 2026-12-14 (§6.4): the apex is INIT over the base μ⁻ × μ⁺ [sketch].
