# The groupoid core by comprehension on cells (ledger S64(c⁗)(ii))

*Thread "Get the groupoid core by comprehension", 2026-12-16. Follows `full-any-mark.md` §5, which recorded that comprehension on k-cells is a different former from FULL (wide, not full, and needing closure of the mark under composition), and that its `inv` case is the groupoid core Y^≃ that `universe-free-principles.md` §6a (T-init-grpd) and ledger S43(b) (A^lax over (∞,1)-categories) lack. Task: first decide whether the core is derivable from the existing formers; then settle the former's rules and soundness. Kernel: two-tier L. No universe (standard 5).*

*Markers as in the other notes. **[proved here]** a proof written out here. **[sketch]** steps given, not all checked. **[conj]** unproved. **[agda]** machine-checked in `src/`. **[paper]** checked against the cited source this session.*

---

## 0. Results

| Item | Result | Status |
|---|---|---|
| Derivability, lax-functorial fragment | **No.** No construction built from formers that act on lax (or on oplax) transformations of their Y-argument gives a groupoid over Y with a point over every point. Fragment: all limit formers of chapter 6 (lax, marked, weighted, commas, cotensors), FULL with a property preserved by every map, colimits, A ⊗ – and the residual A\– with A not mentioning Y (Proposition N1) | **[proved here]**; the test case **[agda]** (`Descent/WideSemantic`, `Obstruction`) |
| Derivability, whole kernel | **Open.** The formers outside the fragment are those that use Y with mixed variance (the other residual, INIT/BREP with Y as a parameter of mixed variance, FULL with an object mark on a Y-dependent object, DESC). No countermodel can be a presentable model, because the core exists in every such model of the kernel (Proposition N2). So a proof of non-derivability has to be a parametricity argument. Candidate derivations through the mixed formers are checked in §1.3 and all fail | **[conj]** not derivable; outbox prompt `conjectures/outbox/groupoid-core-definability.md` |
| The former SUB | **Adopted.** Sub(L; ms₁, …, ms_n; τ) is the wide sub-object of L on the cells that carry, at level j, the marks ms_j (for j ≤ n), and above level n either nothing (τ = ∅) or `inv` (τ = inv). Each ms_j must be closed under identities, composition and whiskering. `inv` is closed by chapter 3's rules, and any other mark needs a closure certificate. The core is L^≃ := Sub(L; ; inv) (§2) | rules §2.1; soundness **[proved here]** in Cat_ω, any closed reading (Proposition W); invariance **[sketch]** (§2.4); **[agda]** semantics in locally posetal 2-categories (`Descent/WideSemantic`) |
| Core is a groupoid, and maps out of groupoids factor | SUB-grpd gives L^≃ grpd_1. Every h : G → L with G grpd_1 satisfies SUB-uni's premise by (OBJ-1) and whiskering. So L^≃ is the coreflection of L into `grpd_1` objects | **[proved here]** from the rules; **[agda]** (`core-grpd₁`, `core-grpd₂`, `core-from-grpd`) |
| T-init-grpd (`universe-free-principles.md` §6a step 1) | Now derivable over SUB: for groupoid parameters, μΔ is a retract of a model carried by (μΔ)^≃, hence a groupoid (§3.1) | **[sketch]** |
| S43(b) | The core former that A^lax over (∞,1)-categories needed is now in the kernel. The construction of A^lax itself stays open under S43(b) | handed back to S43(b)'s owner (§3.2) |
| Syntax encoding | `Binder/Sub` on the shared `Binder/Comprehension`: SUB's heads (sub, ι, intro, ε, ε⁻, η, η⁻, mk) with the premises as telescope entries typed by the kernel's mark parameter (a generic j-cell of W per level; a generic X and a level-(n+1) cell of 𝒦(X, W) for the tail); SUB-grpd as a former mark; SUB-mark and the tail's use rule as a MarksBG term-hook clause. `Binder/SubOnly(Examples)`: core, Loc, ⟨g⟩ from a grpd_1 source, rejections, η and ⟨f ; ι⟩, domain check | **Agda-checked** (honesty review PASS WITH FIXES, applied). **2026-12-16 (S64(c⁗)(ii″)):** defect found and **Agda-checked** (`Binder/SubSideUnstable`): with n found by matching L, the side condition was not stable under L := ⊤; repaired by making the selector the level count. Then BinderLaws (`Binder/SubLaws`, `SubScope`), stability of the former marks and the term hook (`Binder/SubMarkStable`), MarkSub/MarkRen (`Binder/SubOnly`), and the inverse laws of ε and η as inv-marked formers are **Agda-checked**. **(ii‴):** the higher clause on k-cells with fixed boundary (introC, εC, ηC, inverses and laws) is **Agda-checked** in the cases whose premises are a left whisker at a generic point or β inv (soundness by Lemma L, §2.2); η^C at every k the side condition admits, its well-formedness through a reassociation clause of the term hook (argued for every admitted k; tested at Core(L), Loc(L)); the cases needing naturality components are rejected by the side condition (ledger S64(c⁗)(ii⁗); lax components, from `GrayCtx/Natural`) |

## 1. Is the core derivable?

### 1.1 The obstruction: the core does not act on lax transformations

The core is a functor on maps but not on non-invertible cells between maps. A natural transformation α : f ⇒ g : A → B has components α_a that need not be invertible, so they are not cells of B^≃. nLab records the same fact: the core is a functor on Cat_g, with natural isomorphisms only, and not on the 2-category Cat **[paper: nLab "core in a 2-category"]**.

Call an operation Y ↦ C(Y) on objects, with maps ι_Y : C(Y) → Y, **lax-functorial** if it is functorial on maps and comes with comparison maps κ_B : C([⟦D¹⟧, B]) → [⟦D¹⟧, C(B)] such that ev_i ∘ κ_B = C(ev_i) (i = 0, 1) and ι is compatible with them: [⟦D¹⟧, ι_B] ∘ κ_B = ι_{[D¹,B]}. Here [⟦D¹⟧, –] is the lax cotensor of chapter 6. Then a lax transformation σ : f ⇒ g : A → B, which is a map A → [⟦D¹⟧, B] over (f, g), gives C(A) → C([⟦D¹⟧, B]) → [⟦D¹⟧, C(B)], a lax transformation C(f) ⇒ C(g) lying over σ under ι. Oplax-functorial is the same with the oplax cotensor.

**Proposition N1 [proved here].** No lax-functorial (or oplax-functorial) (C, ι) has both of the following properties: C(⊤) has a point, and C(Y) is `grpd_1` for every Y. In particular the core is not such an operation.

*Proof.* Take Y = Wk, the walking 2-cell (objects 0, 1, 1-cells f, g : 0 → 1, a 2-cell f ⇒ g; any object with a non-invertible 1-cell 0 → 1 will do). The points 0, 1 : ⊤ → Wk are related by the lax transformation σ with component f. A transformation out of ⊤ has no naturality data, so σ is also oplax. Let p be a point of C(⊤). Then C(σ)_p is a 1-cell of C(Wk) from C(0)(p) to C(1)(p). Under ι it lies over σ_p = f, so ι(C(σ)_p) = f. Since C(Wk) is `grpd_1`, C(σ)_p is invertible, and functors preserve invertibility. So f would be invertible, which it is not. ∎

For the core, C(⊤) = ⊤^≃ = ⊤ has a point. Agda (`Descent/WideSemantic`, module `Obstruction`): σ is a lax transformation const o0 ⇒ const o1 : One → Wk; Core Wk has no 1-cell between o0 and o1 in either direction; and no lifts of const o0 and const o1 to Core Wk are related by a lax transformation in either direction (`no-lift`, `no-lift-op`).

**The fragment that is lax-functorial [proved here, per former].** The fragment is closed under composition, because the comparison maps compose. Each former has a comparison:
- *Limits of chapter 6* (lim_Γ[γ] with Y-covariant diagrams; lax, marked and weighted limits; commas; cotensors [K, –] and [⟦D¹⟧, –]): limits commute with the cotensor, [⟦D¹⟧, lim D] ≅ lim [⟦D¹⟧, D], so κ is an isomorphism.
- *Colimits* (chapter 6 §6.3; INIT instances with Y only in colimit position): the canonical map colim [⟦D¹⟧, D_i] → [⟦D¹⟧, colim D_i] is κ.
- *A ⊗ –* (A not mentioning Y): A ⊗ [⟦D¹⟧, B] → [⟦D¹⟧, A ⊗ B] is the transpose of A ⊗ ev, by associativity of ⊗.
- *A\–* (the residual right adjoint to A ⊗ –, A not mentioning Y): both A\– and [⟦D¹⟧, –] are right adjoints, and (A ⊗ X) ⊗ D¹ ≅ A ⊗ (X ⊗ D¹), so A\[⟦D¹⟧, B] ≅ [⟦D¹⟧, A\B].
- *FULL* with a property preserved by every map (for example c(x) inv, with c built in the fragment): a point of Full(L([⟦D¹⟧, B]); …) maps under κ to an arrow whose two ends are images of that point under L(ev_i), so they satisfy the property, and fullness of ι lifts the arrow. (`Descent/FullSemantic`'s `liftTr` is this with no premise.)

**What escapes N1.**
- *The other residual –/A, and – ⊗ A.* The lax Gray tensor is not symmetric, so these are oplax-functorial, not lax. A term that mixes a lax-functorial and an oplax-functorial former in the same Y-path has no comparison of either kind.
- *Mixed variance.* This covers Y in the first argument of a residual (for example End(Y) = Y\Y), INIT/BREP with Y as a parameter of mixed variance (parameter covariance of μΔ is false in general, `parametricity.md` §5.3, Agda `Parametricity.InitParamNotCovariant`), and FULL with an object mark on a Y-dependent object (Full(Y; x. Y grpd_1) is not functorial in Y). The same wall stopped Form D parametricity in `parametricity.md` §7 (Example 1).
- *DESC.* Its gluing conclusions are colimit statements, but its descent clauses state equivalences of families, which are not formers with a Y-argument.

### 1.2 No presentable countermodel

**Proposition N2 [sketch].** In every model of the kernel whose underlying (∞,1)-category is presentable and which satisfies (O-colim) (colimits of `grpd_1` objects are `grpd_1`, a kernel clause), the full subcategory of `grpd_1` objects is coreflective. So the core exists semantically.

*Proof.* The `grpd_1` objects form a full subcategory closed under colimits by (O-colim). It is accessible, because it is the class of objects local for the maps X ⊗ D¹ → X ⊗ J (J the walking invertible 1-cell), X ranging over a set of generators; that is (GRPD-intro)'s reading, `grpd-locality.md` §9. A full subcategory of a presentable category that is accessible and closed under colimits is coreflective (Lurie HTT 5.5.2.9's dual, through the adjoint functor theorem for the colimit-preserving inclusion). ∎

So a proof of non-derivability for the whole kernel cannot be a countermodel among ordinary models. The core exists there and is just not named by a term. The `< ℶ_ω` submodel trick that showed (REC-core) existence is not derivable (`full-subobjects.md` §6) fails here too, because a sub-object of a small object is small. A proof has to be **syntactic**: an invariant of definable operations that the core violates, as N1 does for its fragment. That is a directed-parametricity statement that survives mixed variance. The core is only 1-functorial, so 1-dimensional diagram shapes cannot separate it (Form R, P_K for K a 1-category: the core is pointwise in Fun(K, 𝒦)). The invariant must see 2-cells.

### 1.3 Candidate derivations through the mixed formers (all fail)

- **Through localisation and a right adjoint.** Maps A → Y^≃ are maps |A| → Y, where |A| := Loc_A(A) (DESC/INIT) is the groupoid reflection. So Y^≃ is the right adjoint of A ↦ |A| at Y. The kernel builds right adjoints only to A ⊗ – and – ⊗ A (residuals) and to diagonals (limits). |–| is neither kind: a tensor A ⊗ G with |⊤| ≃ ⊤ forces G ≃ ⊤, which gives A, not |A|.
- **Through Inv(Y).** Inv(Y) = Full([⟦D¹⟧, Y]; x. x inv) ≃ Y via the source map. It describes invertible arrows as points, but its 1-cells are all squares.
- **Hom-wise.** Full(Hom_Y(a, b); f. f inv) describes the core's homs, but gives no object whose homs they are (`full-any-mark.md` §5).
- **Through End(Y) = Y\Y and Full on equivalence points.** This gives automorphism data of Y, not the groupoid of its objects.
- **Through BREP.** ∀Δ.Φ is the limit Φ evaluated at the initial model μΔ. With Y a parameter of Δ, the initial models of positive contexts are generated by Y's cells under operations, so they are "left" constructions. A right construction that keeps exactly the invertible cells of Y would be a final model (largest sub-thing closed under inverse-taking), and final models of copositive contexts are unsound in general (spec §0.2).
- **Through DESC.** It provides colimits and their descent, which are left constructions again.

**Literature [paper, abstract or relevant section].** Directed type theories that need the core add it as a primitive type former or modality, not a definable type. Gratzer–Weinberger–Buchholtz, *Directed univalence in simplicial homotopy type theory* (arXiv:2407.09146), use a ♭ modality. *A judgmental construction of directed type theory* (arXiv:2510.17494) has A^♭ as a primitive type former with its own rules, interpreted as the fibrewise core. Neither proves non-definability. This is consistent with Conjecture C below.

**Conjecture C [conj].** The core is not derivable from the kernel's formers without SUB. Posed in general form (standard 11) in `conjectures/outbox/groupoid-core-definability.md`: a directed-parametricity invariant of all definable operations that survives mixed variance, or a definition of the core.

The verdict does not wait on C. SUB is sound and is needed now (§3). If C fails, SUB becomes a derived rule, as (T-hom) etc. did under (GRPD-intro).

## 2. The former SUB

### 2.1 Rules

A **level profile** is (ms₁, …, ms_n; τ): finite lists ms_j of cell marks for levels 1..n, and a tail τ ∈ {∅, inv} for all levels above n. The profile is **closed** if every m ∈ ms_j is closed at level j under identities on cells of the sub-object, under composites ∗_i (i < j) of m-cells, and under whiskering by cells of the sub-object. `inv` is closed by chapter 3's (COH) clauses (composites and whiskerings of inv cells are inv, identities are inv). Any other mark, or a user property scheme, needs a closure certificate with the status of Inv's closure rules in §3.9. That covers `ps`: its closure under whiskering by arbitrary cells is not established here.

Let Γ ⊢ L : ⋆ and let π be a closed profile.
```
(SUB-form)  Γ ⊢ Sub(L; π) : ⋆            Γ ⊢ ι : Sub(L; π) → L

(SUB-mark)  θ a j-cell of 𝒦(⊤, Sub(L; π)), 1 ≤ j ≤ n   ⟹   (ι ∘ θ) ms_j

(SUB-grpd)  τ = inv   ⟹   Sub(L; π) grpd_{n+1}

(SUB-uni)   Γ ⊢ h : W → L
            Γ, α : a generic j-cell of W  ⊢  (h ∘ α) ms_j        for each 1 ≤ j ≤ n
            Γ, X : ⋆, α : a generic level-(n+1) cell of 𝒦(X, W)  ⊢  (h ∘ α) inv     if τ = inv
            ⟹  ⟨h⟩ : W → Sub(L; π),   ε_h : ι ∘ ⟨h⟩ ⇒ h  and  ε⁻_h,  both inv

(higher)    a k-cell between maps W → Sub(L; π) is ⟨–⟩ of a k-cell β of 𝒦(W, L) between their
            ι-images for which SUB-uni's premises hold at W ⊗ Dᵏ (chapter 6's horn form, fixed boundary)

(SUB-η)     f : W → Sub(L; π)   ⟹   η_f : ⟨ι ∘ f⟩ ⇒ f  and  η⁻_f,  both inv
```
- A "generic j-cell of W" is a j-cell variable over a generic boundary (2j point and cell variables), so the premise is a mark judgment over a binder, as for FULL and (GRPD-intro). The tail premise is (GRPD-intro)'s pattern: one level, with genericity in X reaching the higher levels.
- SUB-η is well formed. For finite levels, SUB-mark gives the premise of ⟨ι ∘ f⟩, because f ∘ α is a j-cell of 𝒦(⊤, Sub). For the tail, SUB-grpd and (OBJ-k) make f ∘ α inv, and whiskering by ι keeps it inv.
- Unlike FULL, ι is **not** full on cells. The (higher) clause is SUB-uni at W ⊗ Dᵏ, whose generic cells include the components and naturality cells. Agda: `liftTr` takes the component and naturality premises.
- **(higher), as encoded** (`Binder/Sub`, fixed boundary). Given s, t : B₀ (cells of 𝒦(W, Sub)) and β : s ▹ ι ⇒ t ▹ ι a k-cell of 𝒦(W, L), ⟨β⟩ : s ⇒ t, with ε^C_β : ⟨β⟩ ▹ ι ⇒ β, η^C_θ : ⟨θ ▹ ι⟩ ⇒ θ, their inverses and the four inverse laws, all inv-marked cells. Premises: if k ≤ n, the tail is ∅ and ms_ℓ = [] for ℓ ∈ (k, n], and the premise is mk^{ms_k}(x ▹ β) for a generic point x : ⊤ → W; if k > n and τ = inv, the premise is β inv; if k > n and τ = ∅, none. At k = 1 the components at 1-cells of W (level 2) are premises too (§2.2). Other cases need lax naturality components at j ≥ 2 or with k ≥ 2 (`GrayCtx/Natural`) and are not yet formers (§2.2). η^C has the same side condition as ⟨–⟩, except that it is not a former where the level-2 component premise is present (the hook does not discharge it for ⟨θ ▹ ι⟩). Its well-formedness for k ≤ n (the premise of ⟨θ ▹ ι⟩ is mk^{ms_k}(x ▹ (θ ▹ ι))) uses a reassociation clause of the term hook: x ▹ (α ▹ v) gets the marks of (x ▹ α) ▹ v, sound because precomposition by x and postcomposition by v commute strictly in Fun_lax.
- **Instances.**
  - *Core:* L^≃ := Sub(L; ; inv). It has all objects and the inv cells at every level ≥ 1. Its universal property: maps W → L sending every cell to an inv cell, which by the tail premise at n = 0 is "h ∘ α inv for a generic 1-cell α of 𝒦(X, W)".
  - *Locally full sub-object on equivalences:* Sub(L; [inv]; ∅). It has the inv 1-cells and all higher cells between them. In (∞,2)-terms this is the locally full sub-2-category on the equivalences.
  - *k-core:* Sub(L; [], …, []; inv) with n = k − 1 empty levels. It keeps every cell below level k and only the inv cells from level k on. This is the maximal sub-(∞, k−1)-category, the right adjoint of the inclusion of `grpd_k` objects.
  - *Full and wide combined:* Full(Sub(L; π); x. c ms) ≅ Sub(Full(L; x. c ms); π). Full restricts points and Sub restricts cells, and the two restrictions commute. So FULL and SUB together give comprehension at every level, and no merged former is needed.

### 2.2 Soundness

**Proposition W [proved here].** Let M be Cat_ω (or any model) in which the mark judgment is sound for readings ⟦m⟧. Let π be a profile whose readings are closed in the sense of §2.1, and read the tail inv as weak (coinductive) invertibility. Interpret Sub(L; π) as the sub-ω-category S of ⟦L⟧ whose cells are defined by induction on dimension: all objects; and a j-cell β is in S iff its boundary is in S and β ∈ ⟦ms_j⟧ (j ≤ n), or β is invertible (j > n, τ = inv), or nothing more is asked (j > n, τ = ∅). Then every rule of §2.1 is sound.

*Proof.*
- *SUB-form.* S is closed under identities and composites. The boundary of a composite is a composite of boundaries, so it is in S by induction, and the cell is in the reading by closure. So S is a sub-ω-category and ι is its inclusion.
- *SUB-mark.* This is the definition of S at level j.
- *SUB-grpd.* Let β be a j-cell of S with j > n. β is invertible in ⟦L⟧, with an inverse β′ and witnesses ω : β′ ∗ β ⇒ 1, ω′ : β ∗ β′ ⇒ 1 that are themselves invertible (coinductively). Their boundaries are composites of cells of S and identities, so they are in S, and they are invertible, so they are in S. By coinduction, β is invertible in S. So every cell of S above level n is invertible in S, which is S ∈ Cat_n, the reading of grpd_{n+1}.
- *SUB-uni.* The premises are derivable judgments, so soundness of the mark judgment at every valuation gives:
  - for every j-cell α of ⟦W⟧ (j ≤ n), ⟦h⟧(α) ∈ ⟦ms_j⟧;
  - for the tail, every level-(n+1) cell of 𝒦(X, ⟦L⟧) of the form h ∘ α is invertible. For a j-cell β of W with j ≥ n + 1, take X = D^{j−n−1} and α = β ∘ q, where q : D^{j−n−1} ⊗ D^{n+1} → D^j is the collapse of `grpd-locality.md` §9.3′. Then Lemma L (§9.3′ Q1, proved in Cat_ω) makes the component at the top generator, ⟦h⟧(β), invertible.
  
  So ⟦h⟧ sends every cell of W into S, by induction on dimension. A strict functor factors through a sub-ω-category iff it does so on cells, and the factorisation is unique. ε_h and ε⁻_h are identities.
- *Higher and SUB-η.* A k-cell of Fun_lax(W, ⟦L⟧) is a functor W ⊗ Dᵏ → ⟦L⟧, so it lies in Fun_lax(W, S) iff that functor factors through S, which is SUB-uni at W ⊗ Dᵏ. η is an identity.
  - *The encoded cases (fixed boundary, `Binder/Sub`).* Let β : W ⊗ Dᵏ → ⟦L⟧ with boundary s ▹ ι, t ▹ ι, where s, t already factor through S. The cells of W ⊗ Dᵏ not on the boundary are α ⊗ top_k for j-cells α of W; their images, the components β_α, sit at level j + k. (a) k > n, τ = inv, premise β inv in 𝒦(W, L): every β_α is at a level > n and is invertible by Lemma L (`grpd-locality.md` §9.3′ Q1, **sketch**, independently checked: an invertible cell of a lax hom has invertible components, naturality cells included). The same holds for the components at cells α : X ⊗ Dʲ → W of any domain X, as the tail's genericity in X needs: precompose β with α and apply Lemma L at Y = X ⊗ Dʲ. (b) k > n, τ = ∅: nothing is asked of β_α. (c) k ≤ n, τ = ∅, ms_ℓ = [] for ℓ ∈ (k, n], premise mk^{ms_k}(x ▹ β) for a generic point x: the j = 0 components carry ms_k, and those with j ≥ 1 sit at levels in (k, n] or above n, where nothing is asked. In each case the premises imply SUB-uni at W ⊗ Dᵏ. The remaining cases (some ms_ℓ ≠ [] for ℓ ∈ (k, n], or k ≤ n with τ = inv) need premises on the naturality components β_α with j ≥ 1, whose syntax is the Gray cylinder generator of `GrayCtx/Natural` (lax, not C1d's pseudo cylinders); the encoding's side condition rejects them (ledger S64(c⁗)(ii⁗)).
  - *Plan for the rejected cases (ledger S64(c⁗)(ii⁗)(1)).* The premise at a generic j-cell α of 𝒦(T, W) is mk^{ms_{j+k}} of the image of the top generator α ⊗ top_k under β, a lax Gray interchange cell (not invertible in general; MarksBG may judge it inv only through (OP-inv), never (COH-inv)). For j = 1, k = 1 this cell is the coherence coh(D² ∨₀ D², b_c ⇛ a_c) with C1's ends reversed, admitted by `sideG` through `opCaseC` (checked by evaluation by the naturality-filler thread). **Encoded 2026-12-16** (`Binder/Sub`, `compEs`): at k = 1 the premise list adds x₀, x₁ : T → W, α : x₀ ⇒ x₁, a generic v : W → L, and mk^{ms₂} of `Binder.CylTop`'s component of α ▹ v with v moved to β; the kernel types and marks it. *Soundness:* with ms_ℓ = [] for ℓ ∈ (2, n] and τ = ∅, the components at j-cells with j ≥ 2 sit at levels ≥ 3 where nothing is asked, so the j = 0 and j = 1 premises are SUB-uni at W ⊗ D¹ (given that the coherence denotes the interchange cell, the lax kernel's reading of an operation-case coherence; in the Agda encoding profiles carry only `inv`, which is symmetric, so the component's direction does not affect the premise). Checked: into Sub(L; [], [inv]; ∅), ⟨β⟩ from a `grpd_1` source for any β (naturality cells at invertible α are invertible) and from an unmarked source only for β inv (Lemma L). For j ≥ 2 the ends contain the lax components at ∂α, so the cell is the top generator of D^j ⊗ D¹ (`GrayCtx/Natural`, types certified for j ≤ 5) with each lower generator replaced by its own component, recursively. Open: (a) that this recursive coherence is admitted by `sideG` for every j (test by evaluation at j = 2, 3 first); (b) a bridge from `CaTTExp.Pure` (where `GrayCtx` lives) to binder syntax, with substitution and scope lemmas; (c) k ≥ 2 (cylinders of cylinders).
- *Substitution.* The premises are kernel judgments, and the mark judgment is stable under substitution (`Gray/MarksGSubst`). So SUB commutes with substitution like any binder.

Nothing about the readings was used beyond closure, and invertibility for the tail. ∎

In 𝒦, the (∞,ω) reference model, L^≃ is the maximal sub-∞-groupoid (the space of objects with its equivalences), the right adjoint of the inclusion of ∞-groupoids. More generally, Sub(L; ; inv) after n empty levels is the right adjoint of Cat_{(∞,n)} ↪ Cat_{(∞,ω)}. These adjoints exist in every presentable model (Proposition N2's argument at each level) **[recall]**.

### 2.3 Decidability

- The side condition (closed profile) is syntactic: membership of each mark in the closed list, which is `inv` plus certified schemes.
- The finite-level premises are mark judgments in Γ extended by a generic cell, and the tail premise is one in Γ extended by X and a generic cell. Chapter 3's syntax-directed rules decide them.
- SUB-mark is a syntactic match: a cell of 𝒦(⊤, Sub) composed with ι, with the domain ⊤ checked, as for FULL-mark. With domain W ≠ ⊤, the conclusion fails for finite-level marks: a lax transformation's components are not the cell.

### 2.4 Invariance [sketch]

For profiles built from inv (core, k-core, locally full on equivalences), S is replete. Its definition uses only invertibility in the ambient ω-category, which is invariant under equivalence (`full-any-mark.md` Lemma R, item 2). For a certified scheme, repleteness is part of what its certificate must give. The duality D_S sends Sub(L; π) to Sub(L^D; π^D), and `inv` is self-dual.

## 3. Consequences

### 3.1 T-init-grpd (`universe-free-principles.md` §6a step 1) [sketch]

Let Δ be a positive context without cell variables whose parameters are all `grpd_1`. Write X^≃ := Sub(X; ; inv).
1. *(μΔ)^≃ carries a model.* For an operation o : S(X) → X of Δ, the object S((μΔ)^≃) is built from ⊔, ×, finite limits and groupoid parameters out of a groupoid. So it is `grpd_1` by the existing clauses: (T-lim) for grpd_1 at limits, (O-colim) at coproducts, and the parameters' marks. Hence o ∘ S(ι) : S((μΔ)^≃) → μΔ has a groupoid source, satisfies SUB-uni's premise by (OBJ-1) and whiskering, and factors through (μΔ)^≃. This is "the sources commute with the core" of §6a, needed only in this weak form.
2. *ι is a model morphism* (up to the invertible ε cells), so ι ∘ rec : μΔ → μΔ is a model endomorphism, invertible-cell-equal to id by INIT-J2.
3. So μΔ is a retract of the groupoid (μΔ)^≃, and a retract of a `grpd_1` object is `grpd_1`. Use (GRPD-intro) with the witness transported along the retraction: a generic cell α into μΔ is invertible because ι ∘ rec ∘ α is, and the retraction cells are invertible.

This removes the "no core former" obstruction of §6a step 1. The rest of the T-init derivation (encode–decode and the n = −2 base case) is unchanged and remains with its owner (F10g).

### 3.2 S43(b)

`ordinary-math.md` §7.4 needs a core former for the (∞,1) coend in A ↦ A^lax. That former is now SUB's core. Building A^lax for arbitrary A stays S43(b)'s open problem, with its existing owner (UFREE).

## 4. Agda

`src/CaTTExp/Descent/WideSemantic.agda` (type-checked locally, Agda 2.7.0.1, `--safe`, no postulates), in locally posetal 2-categories, the shape of `FullSemantic`:
- `Profile`, `Wide`: SUB for any closed profile: SUB-mark (`mark₁`, `mark₂`); SUB-uni at level 0 (`intro`, `eps₀`, `eps₁`, `ι-faithful`) and SUB-η on 1-cells (`sub-η`); level 1, lax transformations into Sub are exactly those into L with premise-satisfying components and naturality cells (`lowerTr`, `liftTr`, `lift-lower`, `lower-lift`). Closure is asked only among cells of the sub-object, as in §2.1.
- `CoreOf`: the core (P = invertible 1-cell, Q = invertible 2-cell). It is a groupoid (`core-grpd₁`, `core-grpd₂`), and 2-functors out of groupoids factor through it (`core-from-grpd`). It also has the locally full variant (`Loc`).
- `Obstruction`: Proposition N1's test case in the walking 2-cell.

Independent honesty review (2026-12-16): PASS WITH FIXES, applied (closure fields weakened to P-cells, `lower-lift` and `sub-η` added, comments corrected).

Not encoded here: the ω-dimensional statement and the tail via Lemma L (paper, §2.2); the per-former comparison maps of N1 (paper).

SUB's binder syntax is `Binder/Sub` on the shared `Binder/Comprehension`, with kernel instance `Binder/SubOnly` and examples `Binder/SubOnlyExamples` (§0). Its BinderLaws (`Binder/SubLaws`, `SubScope`), mark stability (`Binder/SubMarkStable`) and MarkSub/MarkRen cover every former, including the (higher) clause's introC, εC, εC⁻, ηC, ηC⁻ and their inverse laws (2026-12-16). Examples: ⟨β⟩ into Core(L) typed iff β is inv, into Loc(L) via the left-whisker premise, into Sub(L; ; ∅) unconditionally, at k = 2 into Sub(L; [], [inv]; ∅) iff β inv; the side condition's rejection of Sub(L; [inv]; inv) at k = 1; εC, ηC and their laws typed and inv; ηC and ⟨θ ▹ ι⟩ typed at Core(L) and Loc(L) (the latter through the hook's reassociation clause, whose stability under substitution is part of `SubMarkStable`). At k = 1 the level-2 component premise (`Binder.CylTop`) is encoded, with its laws (the component kept opaque in the proofs) and examples into Sub(L; [], [inv]; ∅). Not encoded: the (higher) cases that need components at j ≥ 2 or with k ≥ 2 (ledger S64(c⁗)(ii⁗); lax components, from `GrayCtx/Natural`).
