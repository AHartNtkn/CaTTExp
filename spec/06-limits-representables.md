# Chapter 6. Limits and representables

The limit rules are the kernel's universal-construction schema BREP (chapter 9, §9.3) with an **empty bound part**. No model varies, so BREP's cone rule is vacuous, and what remains is a former, its universal cone, and the universal filler `uni` in horn form. The cone and horn shapes are the specified shapes of chapter 5 (Cone, Tr_n, combined into Horn_n). Limits of every finite diagram, lax, pseudo or partially lax, are this one instance. Colimits are BREP's other pure instance: initial models of cocone contexts (§6.3). Elements, hom objects, comma objects and cotensors are derived.

This chapter states the empty-bound instance in the form a checker uses. Chapter 9, §9.3 states the whole schema, which needs positivity and so comes after the ordinary-mathematics material it serves. The rules here are Mikhail's CaTT_lim (arXiv 2412.13310) with three repairs, restated over the lax core.

## 6.1 The limit object and its universal cone

**Rule.**
```
Γ ⊢    Δ ⊢ γ : Γ                                   Γ ⊢    Δ ⊢ γ : Γ
───────────────────── (lim)                       ─────────────────────────────── (ucone)
Δ ⊢ lim_Γ[γ] : ⋆                                  Δ ⊢ λ : Cone(Γ; lim_Γ[γ])[γ]
```
Γ is any finite context, the base of the diagram (chapter 4: read weakly, no homotopicality check). The universal cone λ is a substitution into the specified cone shape (chapter 5, §5.4), with apex the limit. A diagram context may **label** some of its positive-dimensional variables `inv` (chapter 3, §3.2, "Labels"). The label says that the cone cell at this variable is invertible: the context of cones has the entries of Inv for it. It says nothing about the diagram. This chapter also says that such a variable is "marked".

**Side condition and decision procedure.** Γ ⊢ and the substitution's well-typedness (chapter 1). The cone shape is computed, not checked: it is a function of Γ.

**Example.** Γ = (x, y : ⋆, f : x → y) with γ = (A, B, F). lim_Γ[γ] is the lax limit of the arrow F, Fun^oplax([1], B) ×_B A in ∞Cat. With f marked, it is the pseudo limit, A itself up to equivalence.

**Semantics.** In strict ω-Cat with the Gray tensor, every diagram over a finite computad has a lax limit whose universal property is an isomorphism between 𝒦(c, lim) and the ω-category of lax cones with unrestricted Gray-shaped transfors (Theorem A of `notes/limits-metatheory.md` §1). In ∞Cat as an oriented category, the arrow case holds with non-invertible comparison cells in every dimension (verified researcher answer, `notes/conjectures/oriented-lax-limits.md`). Partially lax limits must respect their marked legs coherently: m_b invertible in every dimension.

**As BREP.** (lim) is BREP-form with an empty bound part and cone target (Γ, γ), so lim_Γ[γ] = ∀().(Γ, γ). (ucone) is its leg. BREP-intro, β, η and the higher clauses are the horn-form filler of §6.2: Horn_n is the cone data on W ⊗ Dⁿ with a fixed boundary. The Agda kernel's limit operations translate into BREP terms with their stated types (`Binder/BrepLim`, checked on examples).

**Status.** Strict soundness for every finite computad: **proved** (Theorem A). (∞,ω) for the arrow: **proved**; for general Γ: open (ledger B17). Shapes: chapter 5 (B5). **Source:** `notes/limits-representables.md` §4.1–4.2; `notes/limits-metatheory.md` §1, §5.

## 6.2 The universal filler (horn form)

**Rule.** For a diagram Δ ⊢ γ : Γ with L := lim_Γ[γ], define
- Horn₀(Γ, γ; c) := Cone(Γ; c)[γ];
- for n ≥ 1, Horn_n(Γ, γ; c): the apex c, a boundary sphere ∂w of (n−1)-cells of 𝒦(c, L), and the variables of Tr_n(Γ; c)[γ] not over its boundary. The boundary variables are substituted by F(∂w), the image of ∂w under the universal cone.

Then, for Θ ⊢ σ : Horn_n(Γ, γ; c):
```
(J1)  Θ ⊢ uni^w_{Γ,n}[σ] : the n-cell of 𝒦(c, L) with boundary ∂w[σ]
(J2)  Θ ⊢ uni^y_{Γ,n}[σ] inv     for every component y of the comparison transfor E : T ⇛ F(uni^w)
```
where T is the transfor σ supplies.

**The image of a cell under the universal cone.** For w a cell of 𝒦(c, L):
- F(w)_x := w ▷ λ_x for an object generator x (an operation-case coherence over ΣD^{n−1} ∨ ΣD⁰);
- F(w)_g for a k-generator g, k ≥ 1: the cell of Tr_n's shape over g. Its type is fixed by Tr_n's bracketing, so it is **not** the bare wedge cell. For n = 0 and an arrow f : a → b it must have type u ∗₀ λ_b ⇒ (u ∗₀ λ_a) ∗₀ f, while the operation-case coherence over ΣD⁰ ∨ ΣD¹ substituted by (u, λ_f) has target u ∗₀ (λ_a ∗₀ f). F(w)_g is that wedge cell pasted with rebracketing coherences:
  - n = 0, arrow: one associator, F(u)_f = (u ▷ λ_f) ∗₁ assoc(u, λ_a, f);
  - n = 0, 2-cell α : f ⇒ g over a → b: u ▷ λ_α, then distributivity of whiskering over vertical composition and the naturality of the associator in α, with two vertical associators;
  - n = 1, arrow: the forward interchanger of (U, λ_f), with associators and their naturality in U (five steps).

  Every step is a coherence over a pasting context, and the interchanger is the only one that is directed under L.

So the cells the limit rules need from the core are coherences over pasting contexts: the wedge cells and the rebracketing coherences (associators, their naturality, distributivity of whiskering). In general F(w)_g is the lift of u's cone cell along the n-fold cylinder (`notes/specified-cones.md` §4.3, rules R0, RW, RP, RC); at n = 0 this is the list above. `CaTTExp.Lim.HornGen` builds it for every globular Γ of dimension ≤ 1 and every n, and for dimension 2 at n = 0; both the CaTT and the L checkers accept the resulting horns on a suite of diagrams (`Lim/HornGenExamples` by refl at n ≤ 1, `tools/agda-run/HornGenRun.agda` compiled at n = 2 on four diagrams and n = 3 on the point only), which is checked case by case, not proved for all Γ. For n ≥ 1 over 2-dimensional diagrams the lift reaches 2-cells and needs depth-2 lifts (naturality of a 3-cell in a 1-cell), which are not implemented; those horns are not built (ledger S77(e), C1d).

**Side condition and decision procedure.** The transfor comparison variables of Tr_n over **marked** diagram generators come with the entries of Inv, so σ must supply elements of Inv for them. Over unmarked generators they are unrestricted. Everything else is a substitution check.

**Example (cone morphisms are lax).** Γ the arrow f : x → y, unmarked. A cone morphism (n = 1) from a cone T to F(w) may have a non-invertible comparison m_f. With f marked, m_f needs an element of Inv, and the collapse instance (an arbitrary 3-cell over 1_Y) is rejected without one.

**Semantics.** As §6.1. J2's certification: an invertible transfor in a Gray hom has invertible components and invertible comparison cells (proved for 2-categories; the (∞,ω) form is the claim behind Lemma 2.2 of chapter 3).

**Why the repair.** Mikhail's unchanged rules force every cone-morphism comparison cell, and with `uni` at every level every ambient cell of dimension ≥ 3, to be invertible (proved; `notes/limits-metatheory.md` §3). Their models are exactly the (∞,ω)-categories whose cells of dimension ≥ 3 are invertible and which have finite lax limits (§4 there). Under L, exactly one step of that argument fails: the image F(w)_g is a directed operation-case cell, not an invertible coherence.

**Status.** Design: **done** (ledger B7, B11). Agda: the horn form for n ≤ 1 over the arrow in both cores (`Lim/Horn.agda`, B15); the P/L switch on the cone-morphism shapes, with the collapse instance accepted unrestricted under L and rejected under P or when f is marked (`Lim/OverL.agda`, O1–O3); general horns `Lim/HornGen.agda` (ledger S27 (e′)): Horn_n(Γ) with F(w)_g for every globular Γ of dimension ≤ 1 and every n, and of dimension 2 at n = 0, checked on a suite of diagrams in both cores (`Lim/HornGenExamples`, which also reproduces `Lim/Horn`'s arrow horn at n = 0; compiled run at n = 2 on four diagrams, n = 3 on the point only) and used as the shape of uni's arity (`Binder/UniHornGenExamples`); n ≥ 1 over 2-dimensional diagrams open, needing depth-2 cylinder lifts (the naturality fillers of ledger C1d, not built). As operation symbols (`Binder/UniHeads`), with J2's "every uni^y[σ] is inv" as the mark clause (UNI-inv) (`Binder/UniMark`, S27 (e″)). **Source:** `notes/limits-metatheory.md` §2–§5; `notes/catt-lim-formalization.md`.

## 6.3 Colimits

**Rule (derived).** colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), the initial model of the cocone context, which is BREP at Φ = X (chapter 9, §9.3). The cocone context is positive in X: each leg q_x : γ(x) → X has an X-free source, each higher q_t has target a composite ending in X, and a marked diagram variable gives the label `inv` on q_t. In dimension 1 the cocone cell reverses the leg: for f : x → y, q_f : q_x → f ∗ q_y. The user-facing rules are derived forms:
- (colim) is BREP-form, and (ucocone) is the generic model;
- couni at level 0 is INIT-J1 with J2, and couni at level n is INIT's level n through the cotensor [⟦Dⁿ⟧, c]: a cocone model in that cotensor is a coTr_n datum over the cocone-transfor shapes of chapter 5, §5.4.3 (`notes/unified-engine.md` Lemma U4.5, argument level; the orientation agrees, diagram index first).

**The coTr_n syntax.** couni's coTr_n premise is derived syntax over INIT in L, for every finite Γ and every n. coTr_n(Γ; c) is defined as a decoration (chapter 5, §5.4.3), and it is base-fixing equivalent to the transposed cocone context, whether or not Γ is coherent (`notes/conjectures/answered/gray-catt-base-fixing-decorations-analysis-2026-12-22.md`, verified, argument level; ledger S37(e′)). So colimits are BREP terms, and chapter 1's table has no entry for colimits. The equivalence has to fix the base: comparing the whole contexts by relative coherence fails across objects for some non-pasting Γ (`notes/conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md`).

**Why not by duality.** Full duality is not a symmetry of L: it reverses the interchanger. So colimit rules are not obtained by dualising derivations. Colimit transfors have the opposite Gray factor order (diagram index first) and need no second interchange direction.

**Status.** Consistent as a design: **proved** (`notes/limits-metatheory.md` §8). Sound in Cat_ω at every level, by INIT's soundness theorem (chapter 9, §9.3). Shapes: chapter 5, §5.4.3. **Source:** `notes/design-decisions.md` §7 (the reading as an initial model); `notes/limits-representables.md` §4.3; `notes/unified-engine.md` §5.3.

## 6.4 Weighted limits

**Rule (derived).** A weight is a **display**: a substitution π : Ψ → Γ with a marking of Ψ (the Grothendieck construction of the weight). Then
```
lim^{(Ψ,π)} γ := lim_{Ψ^μ}[γ ∘ π]
```

**Side condition.** None in the kernel: any π gives some partially lax limit. That π is a (co)cartesian display is needed only for the comparison theorem with weighted limits, and it is checked by the finite fibration test where one exists (B14; chapter 4 for bases).

**Example.** A comma object f ↓ g is the cospan with one leg marked. A hom object Hom_C(b, a) is the comma of ⊤ →a C ←b ⊤ with the coherent marking, and it is the full hom.

**Semantics.** Weighted limits are marked lax limits in every dimension, with the marking variance alternating by dimension (verified, `notes/limits-representables.md` §10.4). The alternation is a condition on the index (π, μ), not on the cone schema.

**Status.** **Proved** in Loubaton's model. Finite fibration test: set-valued weights over graphs **proved**; FT with one generator per pair **false** from base dimension 4 (pentagon counterexample, Agda-checked, `Fibration/PentagonCounterexample.agda`); finite presentations with auxiliary generators exist over every base (chapter 4, Proposition W). **Source:** `notes/limits-representables.md` §4.2; `notes/limits-metatheory.md` §8–9; ledger B14.

## 6.5 Derived objects

| Object | Construction | Under L |
|---|---|---|
| terminal ⊤ | lim over the empty context | — |
| product A × B | lim over two points (marking irrelevant) | — |
| pullback, equalizer | all-marked lim over the cospan, the parallel pair | — |
| comma f ↓ g | cospan, one leg marked | arrows are all cells, not only invertible ones |
| hom object Hom_C(b, a) | comma of two elements | the full hom (`notes/limits-metatheory.md` §5.4) |
| lax cotensor [⟦Θ⟧, C] | lim over Θ° (Θ with every direction reversed) of the constant diagram | directly from the limit rules; Θ° because cone cells over a constant diagram run backwards (below) |
| ℕ-like object Hom_{⟦x, s : x → x⟧}(x, x) | hom object in a free object | discrete (proved) |

**Why Θ°.** A cone over the constant diagram at C with apex W has, for f : x → y, a cell p_f : p_y ⇒ p_x ∗₀ 1_C ≅ p_x, and for α : f ⇒ g a cell p_α : p_g ⇛ p_f (the cone of chapter 5, §5.4.1, with the diagram constant). So lim_Θ(const C) represents maps W ⊗ Θ° → C, and its elements are Θ°-diagrams. For a globe, (Dⁿ)° ≅ Dⁿ with source and target swapped at every level, so the two readings differ only in which end is called the source. For a general pasting shape they differ (D¹ ∨ D² against D² ∨ D¹). Θ° is again a pasting context (`notes/unified-engine.md` §5.3).

## 6.6 Elements and representables

**Rule (no new rule).** With ⊤ := lim_ε, an element of C is a 1-cell ⊤ → C, an arrow between elements is a 2-cell between them, and so on. Composition of elements is the ambient's composition in the hom 𝒦(⊤, C), which is reached by suspension. A functor acts on elements by whiskering, F x := x ; F, and its functoriality cells are ambient coherences. Components of α : F ⇒ G are α_x := x ▷ α.

**Example.** Example (a) of chapter 3, §3.3: the naturality cell of α at an element arrow f is the Gray cell of f ⊗ α, directed unless α is pseudo.

**Semantics.** Hom(1, C) ≃ C in ωCat. Disks are not dense; pasting diagrams Θ are, so extensionality principles must be indexed by Θ (`notes/free-objects-proofs.md` §6; chapter 9, §9.5).

**Chapter 8's points.** A point of C in chapter 8 is a nullary multimap ( ▸ C). Chapter 8 has one sort of objects and its unit is this chapter's ⊤ = lim_ε (§8.1, §8.8), so a point is the same as an element ⊤ → C by the unit row. (Without one sort, nothing would relate them: a graded countermodel separates them, `notes/ordinary-math.md` Theorem 6.4 (a).) Likewise the lax cotensor of §6.5, defined here as the limit over Θ°, is equivalent to chapter 8's C/⟦Θ⟧: both represent maps W ⊗ Θ → C.

**Status.** Elements elaborate to well-typed kernel terms: **Agda-checked** (`CaTTExp.Suspension`, `elements-at`; ledger C8(1)). **Source:** `notes/limits-representables.md` §5.1.

## 6.7 Open surface questions

**Q6.1. Element notation.** Same as Q0.2: `x : ⊤ → C` (kernel) or `x : C` (elaborated). The choice decides whether lax naturality at elements is visible in the notation. **Decision (with Q0.2): kernel form, `x : ⊤ → C`.**

**Q6.2. How diagrams are given to `lim`.**
- *Option A: a base context and a substitution,* as in the kernel. Uniform; the user writes the base context once per diagram shape and reuses it.
- *Option B: named shapes* (`pullback f g`, `equalizer f g`, `comma f g`) elaborated to bases with markings. Familiar; each name hides a marking choice, so the reader must know that `comma` marks one leg.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A, with named shapes as user abbreviations. `04-limits` defines `pb`, `pbmap` and `comma` as `let`s, and each one's marking is visible at its single definition.

**Q6.3. Whether lax is the default marking.** The kernel has no default: an unmarked variable is lax.
- *Option A: lax unless marked* (kernel reading). Most general; every ordinary pullback must mark both legs.
- *Option B: pseudo unless written `lax`.* Ordinary limits need no marks; forgetting `lax` silently computes the pseudo limit, a different object. Parallel to Q3.1's M2.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (lax unless marked). Pseudo by default flips the vignette's comma negative control and saves 3 marks across the files.

## 6.8 Full sub-objects: the full image

*Replaces the former FULL, with its four rules (form, pr, uni, lift), and (G-abs) (§6.10). 2026-12-23, ledger E32 and S108. Draft and readings: `notes/full-image-and-core-draft.md`, `notes/full-by-image.md`, `notes/reviews/full-by-image-check-2026-12-23.md`, `notes/reviews/full-mark-2026-12-23.md`.*

**What is wanted, and why no limit gives it.** A full sub-object of L is the full subcategory on some of its objects: it has all the arrows of L between them, in every dimension. No limit of this chapter is one. The full sub-object of the lax arrow object [⟦D¹⟧, Y] on the invertible arrows is not a marked cotensor of Y, for any shape (`notes/full-subobjects.md` §1, Theorem 1; **Agda-checked**, `Descent/InvNotMarkedCotensor`). Nor can it be stated by maps into it, as the core is (§6.9). That would need a cone entry with source the objects of the apex, W ↦ Core(W), which does not preserve colimits. So the full sub-object is given by maps **out of** it, an initial model, together with one rule, (full), that says what its objects are.

**Families of objects.** A family of objects of L is a map g : G → L, with a `grpd_1` datum on G. It is **monic** if G → Core(L) is, that is, with an element of Inv(G → G ×_{Core L} G).

**The full image** is an initial model (chapter 9, §9.3), with no new rule:

    Img(g) := μ( X over L by p;   j : G → X over g;
                 d, d′ : (X × X) ×_{L×L} [⟦D¹⟧, L] → [⟦D¹⟧, X]  over X × X,   with  c ∘ d ≡ 1  and  d′ ∘ c ≡ 1 )

Here c : [⟦D¹⟧, X] → (X × X) ×_{L×L} [⟦D¹⟧, L] is the comparison. It gets an inverse on each side. One map d with both equations would not be a property, and the initial model would have an extra cell c ≡ c. So Img(g) → L is fully faithful, and it has the objects of g and all the arrows of L between them. Maps Img(g) → X over L, for X → L fully faithful, are the same as maps G → Core(X) over Core(L), by initiality.

**The rule (full).** One statement, read in both directions. Its arity is a finite context:
```
L : ⋆,   X : ⋆,   p : X → L,   an element of Inv(c_p)          (p fully faithful; c_p the comparison above, with X for Img(g))
G : ⋆ with a grpd_1 datum,   g : G → L,   an element of Inv(G → G ×_{Core L} G)          (g a monic family)
k : G → Core(X),   a cell Core(p) ∘ k ≡ ⟨g⟩ over Core(L)
```
By initiality k gives h : Img(g) → X over L. Then
```
(full)    Inv(k)  ⟺  Inv(h)
```
As operations this is two symbols, one for each direction: (full⇒) takes an element of Inv(k) to one of Inv(h), and (full⇐) the converse. Neither binds a variable, and neither has a premise at a generic point.

**What it says.** Initiality makes Img left adjoint to Core, between the monic families G → Core(L) and the fully faithful maps X → L. (full) says that a map out of a full image is invertible exactly when it is so on objects, so *Img and Core are inverse equivalences between families of objects and full sub-objects*. Its two directions are its two familiar instances (`notes/rules-from-wanted-results.md` §7.2, checked in `notes/reviews/img-derivability-2026-12-23.md` §6):
```
(img)   Inv( ⟨j⟩ : G → Core(Img g) )        (full⇐) at X := Img(g), h := 1.           Taking the full image adds no objects.
(gen)   Inv( Img(ι_B) → B )                 (full⇒) at L := X := B, G := Core(B), k := 1.   The core misses none.
```
Conversely (img) and (gen) give (full): (⇐) k is ⟨j⟩ followed by Core(h); (⇒) for k invertible, h is, up to k, Img(ι_X) → X, since p is fully faithful, and (gen) at X applies. So (full) is exactly the pair, stated once.

(gen) says that Core is fully faithful from full sub-objects to families of objects, and (img) that it is essentially surjective: every monic family is the core of *some* fully faithful map (`notes/reviews/img-derivability-2026-12-23.md` §1). Whether one direction follows from the other with the rest of the kernel is **open**. The model once offered against it, ω-categories over D¹, is not known to satisfy the closed structure (same note, §4). (img) does not come from descent, which glues fibrations, and the results about the objects of glued and free objects, such as Core(⟦D¹⟧) ≃ ⊤ ⊔ ⊤, use (img) together with descent (§3 there).

**Wanted results.**
- *For (img): an object of a full sub-object has the property.* Let h : W → Inv(Y), the full image of the invertible arrows of Y. Then h ∘ ι_W factors through Core(Inv Y) by (CORE-uni), and so through the invertible arrows by (img). That gives inverse data for the arrows ι ∘ h over Core(W). Similarly, a property that holds at the vertices of a free category holds at all its objects (the homs of free categories, T-graph; `notes/full-by-image.md` §4).
- *For (gen): maps into a full sub-object.* (FULL-uni) below, and (CORE-uni) for a general W (§6.9).

**Properties as loci.** The objects with a property are given by their locus, a monic family.
- *A cell of a fixed object.* For a cell c of a fixed Z, given over Core(L), take G := Core(L) ×_{C_k Z} C_{k−1} Z, the locus where c is degenerate up to an invertible cell. It is a limit, and it is monic by `notes/collage-rule.md` §5, Proposition 3, step 2. This covers Inv(Y), Ps(Y) and lim^pt.
- *A map between objects that depend on the point.* For m : A → C over K := Core(L), the locus of "m_x is an equivalence" is the universal X over K with inverse data s, s′ : X ×_K C → X ×_K A on both sides. It needs the cone entry with source X ×_K C over a groupoid (`wanted-results.md` §4, (F)). It is monic, because inverse data with separate left and right inverses is a property.

**Derived.**
```
(E′)          f : P → B fully faithful,   s : Core(B) → P,   f s ≡ ι      ⟹   Inv(f)
(FULL-uni)    h : W → L,   h ∘ ι_W factors through G                  ⟹   h factors through Img(g), essentially uniquely
(FULL-lift)   cells between maps into Img(g) lift along Img(g) → L, at every level
(FULL-pr)     a map W → Img(g) restricts on Core(W) to a map into G over L
(INV-pt)°     α a pseudo k-cell between maps W → Z,  α ∘ ι_W invertible   ⟹   α invertible
```
- (E′) follows from (gen) and initiality. P is a model of the signature of Img(ι_B), which gives a section of f, and a monic map with a section is an equivalence (`notes/core-and-points-operations.md` §2A).
- (FULL-uni): (E′) for the pullback Img(g) ×_L W → W, which is fully faithful.
- (FULL-lift): d.
- (FULL-pr): (CORE-uni) and (img).
- (INV-pt)°: (E′) with steps 1–3 of `notes/collage-rule.md` §5, Proposition 3.

**What is not given.** The versions at a generic point ⊤ → W of (FULL-uni), (FULL-pr), (EQ-pt) and (INV-pt) are not derived. The model of `notes/without-fibration-types.md` §3 refutes them, and no wanted result needs them. (T-hom-pt) keeps the present definition of `trunc n`, and its version over the core is open (ledger S108).

**Semantics.** In Cat_ω, Img(g) for a monic g is the full sub-ω-category on the objects of G. (img) holds because a monic G → Core(L) is a union of components, and (gen) holds because an ω-category is its groupoid of objects with the arrows between them. Both hold stagewise in presheaf models.

**Status.** Argued, and read (the reviews above). The former FULL's Agda encoding (`Binder/Full` and its companions) is of a rule that is no longer in the kernel. Img is an instance of the Agda INIT, and (img) and (gen) are not encoded.

## 6.9 The groupoid core, defined

The groupoid core of an object is a limit term, exported as an opaque definition (chapter 1, §1.6) with five derived rules. There is no comprehension former on cells (ledger S64(c⁗), S90; `notes/groupoid-core.md` §§1.6, 1.30; `notes/collage-rule.md` §8, checked in `notes/reviews/core-without-sub-check-2026-12-22.md` with four repairs, applied).

**Definition.** With I := ⟦D¹⟧, the cylinder Y ⊗ I, its lax cotensor (Y ⊗ I)/I, and the marked residual I\ᵐ(Y ⊗ I) of chapter 8:
```
Core(Y) := lim( Y --η--> (Y ⊗ I)/I <--j-- I\ᵐ(Y ⊗ I) ),     ι := pr₁ : Core(Y) → Y
```
It is the **all-marked** limit over the cospan, the pullback of §6.5. With the unmarked limit, the lax pullback, it is not the core. η is the unit of the cylinder. j is the comparison from the marked residual to the cotensor, built from the marked evaluation e^m by the (×-out) cut, the swap and κ (`notes/groupoid-core.md` §1.6, "Auxiliary terms"). No primitive rule mentions Core.

**Derived rules.** Each is a derivation from limits, chapter 8's rows (×-out) and marked evaluation, (MIX-intro), closure and `conj` for `mix`, (S-conj) and (LIFT-inv). (CORE-uni), (CORE-cons) and (CORE-η) keep their proofs. (CORE-tail) and (CORE-grpd) used DESC₀, DESC₁ with DJ-cocart_L and (FIB-tr) (`notes/collage-rule.md` §8.4), and are **not derived** since the removal of the fibration types (ledger S108); whether Core(Y) is a groupoid by the remaining rules is an open question there. It reduces to: ι ∘ θ invertible for cells θ into Core(Y) (`notes/reviews/without-fibration-types-check-2026-12-23.md`). None uses (EQ-pt), (INV-pt), FULL or an object mark defined from Core.
```
(CORE-uni)   h : W → Y,   Γ, X : ⋆, α : a generic 1-cell of 𝒦(X, W) ⊢ an element of Inv(h ∘ α)
             ⟹  ⟨h⟩ : W → Core(Y),   ε_h : ι ∘ ⟨h⟩ ⇒ h,  inv
(CORE-cons)  f, g : V → Core(Y),   e : ι ∘ f ⇒ ι ∘ g,  e inv          ⟹  ē : f ⇒ g,  inv,  ι ▹ ē ≅ e  inv
(CORE-η)     f : V → Core(Y)                                            ⟹  η_f : ⟨ι ∘ f⟩ ⇒ f,  inv    ((CORE-cons) at ε_{ι∘f})
```
- *(CORE-uni).* Put t := m ∘ (h, 1_I) : (W, I ▸ Y ⊗ I). (MIX-intro) gives t mix(W | I) from the premise. Then λ^m of its transposed form is a map g into I\ᵐ(Y ⊗ I) with j ∘ g ≅ η ∘ h, and ⟨h⟩ is the pullback's tupling (`groupoid-core.md` §1.6). On cells it is the same with the block (W, ⟦Dᵏ⟧ | I).
- *(CORE-cons).* Whisker e with η and conjugate by the cone cells. This gives an `inv` cell c into (Y ⊗ I)/I. As a multimap with its slot in the gap, c has mix(V, ⟦D¹⟧ | I): its source face is a cut along κ, so its `mix` comes from closure and `conj` (the derived (MIX-iso)). So c factors through the rows and lifts to an `inv` cell c₂ with j c₂ ≅ c. (e, c₂) is the lift, `inv` by (LIFT-inv) for the pullback. For a k-cell, replace ⟦D¹⟧ by ⟦Dᵏ⟧ (`collage-rule.md` §8.3).

*Order of definitions.* The rows and `mix` come first, then Core(Y) with (CORE-uni), (CORE-cons) and (CORE-η).

*Universal property.* Every map from an object with a `grpd_1` datum factors through Core(Y), by use_1 and (CORE-uni). That every cell of Core(Y) above level 0 is `inv`, so that Core(Y) is the coreflection of Y into `grpd_1` objects, is **not derived** since the removal of the fibration types (ledger S108).

*Why the core is not one of the lax-functorial formers.* It does not act on non-invertible transformations (`notes/groupoid-core.md` Proposition N1; test case **Agda-checked**, `Descent/WideSemantic`). The definition uses the oplax-functorial – ⊗ I and –/I and the marked residual, which is not lax-functorial.

**Semantics.** In Cat_ω, Core(Y) is the maximal sub-∞-groupoid (`groupoid-core.md` §1.4, Theorem P, independently checked). The derived rules hold wherever the rules they use hold: in the coinductive model, in the marked gluing, and in C (`notes/kernel-soundness.md` §53.2; no cell of type ≡ comes from an infinite tower, chapter 3, §3.2). The duality D_S sends Core(Y) to Core(Y^D).

**Uses.** (O-colim) and (O-init-g) at k = 1 computed their data by (CORE-uni); both are **not derived** since the removal of the fibration types (ledger S108). The (∞,1) coend in A ↦ A^lax (§9.8, not part of the system) uses Core.

**Status.** The rules are derivations at argument level, checked. Agda: `Descent/WideSemantic` for the universal property in locally posetal 2-categories. The binder former `Binder/Sub` encodes a former that the kernel no longer has. Its results are about that former. Rocq: no comprehension former.

**The k-cores, k ≥ 2** (formerly from (EQ-pt), `notes/k-core-theorem.md`): T_k(Y) with t : T_k(Y) → Y, through which every map sending cells of level ≥ k to `inv` cells factors. **Not derived** since the removal of the fibration types (ledger S108).

## 6.10 Abstraction over the points of a groupoid (removed)

(G-abs) was removed on 2026-12-23 (ledger E32). Its uses with a proof are served by (gen) through (E′) (§6.8), except Lemma A1 (chapter 8), which stays **not derived**. Its two outer positions are argued without (G-abs) in `notes/core-and-points-operations.md` §2C, and the inner one is open. No derivation used its data at a generic point (`notes/reviews/full-mark-2026-12-23.md` §7.3). Its former text is in the history of this file.

