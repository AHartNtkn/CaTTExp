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
Γ is any finite context, the base of the diagram (chapter 4: read weakly, no homotopicality check). The universal cone λ is a substitution into the specified cone shape (chapter 5, §5.4), with apex the limit. A diagram context may **mark** some of its positive-dimensional variables (`(x : A)^{inv}` in the sense of chapter 3); marked variables get invertible cone cells.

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

**Side condition and decision procedure.** The transfor comparison variables of Tr_n over **marked** diagram generators are marked declarations (chapter 3), so σ must supply `inv` derivations for them. Over unmarked generators they are unrestricted. Everything else is a substitution check.

**Example (cone morphisms are lax).** Γ the arrow f : x → y, unmarked. A cone morphism (n = 1) from a cone T to F(w) may have a non-invertible comparison m_f. With f marked, m_f must be certified, and the collapse instance (an arbitrary 3-cell over 1_Y) is rejected unless certified.

**Semantics.** As §6.1. J2's certification: an invertible transfor in a Gray hom has invertible components and invertible comparison cells (proved for 2-categories; the (∞,ω) form is the claim behind Lemma 2.2 of chapter 3).

**Why the repair.** Mikhail's unchanged rules force every cone-morphism comparison cell, and with `uni` at every level every ambient cell of dimension ≥ 3, to be invertible (proved; `notes/limits-metatheory.md` §3). Their models are exactly the (∞,ω)-categories whose cells of dimension ≥ 3 are invertible and which have finite lax limits (§4 there). Under L, exactly one step of that argument fails: the image F(w)_g is a directed operation-case cell, not an invertible coherence.

**Status.** Design: **done** (ledger B7, B11). Agda: the horn form for n ≤ 1 over the arrow in both cores (`Lim/Horn.agda`, B15); the P/L switch on the cone-morphism shapes, with the collapse instance accepted unrestricted under L and rejected under P or when f is marked (`Lim/OverL.agda`, O1–O3); general horns `Lim/HornGen.agda` (ledger S27 (e′)): Horn_n(Γ) with F(w)_g for every globular Γ of dimension ≤ 1 and every n, and of dimension 2 at n = 0, checked on a suite of diagrams in both cores (`Lim/HornGenExamples`, which also reproduces `Lim/Horn`'s arrow horn at n = 0; compiled run at n = 2 on four diagrams, n = 3 on the point only) and used as the shape of uni's arity (`Binder/UniHornGenExamples`); n ≥ 1 over 2-dimensional diagrams open, needing depth-2 cylinder lifts (the naturality fillers of ledger C1d, not built). As operation symbols (`Binder/UniHeads`), with J2's "every uni^y[σ] is inv" as the mark clause (UNI-inv) (`Binder/UniMark`, S27 (e″)). **Source:** `notes/limits-metatheory.md` §2–§5; `notes/catt-lim-formalization.md`.

## 6.3 Colimits

**Rule (derived).** colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), the initial model of the cocone context, which is BREP at Φ = X (chapter 9, §9.3). The cocone context is positive in X: each leg q_x : γ(x) → X has an X-free source, each higher q_t has target a composite ending in X, and a marked diagram variable gives an `inv` mark on q_t. In dimension 1 the cocone cell reverses the leg: for f : x → y, q_f : q_x → f ∗ q_y. The user-facing rules are derived forms:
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

## 6.8 Full sub-objects (FULL)

No limit of this chapter is a full sub-object on a property of points. The full sub-object of the lax arrow object [⟦D¹⟧, Y] on the invertible arrows is not a marked cotensor of Y for any shape (`notes/full-subobjects.md` §1, Theorem 1; **Agda-checked**, `Descent/InvNotMarkedCotensor`). FULL adds such sub-objects directly, as a comprehension of an object by a mark judgment at its points. It is the kernel's second binding former, beside BREP (§1.6). **FULL-inv** is its case ms = [inv]. (`notes/full-subobjects.md`, `notes/full-any-mark.md`; ledger S64(c″), (c‴).)

**Rule.** Let Γ ⊢ L : ⋆, let Γ, x : ⊤ → L ⊢ c(x) : A be a term whose only variable besides Γ is the point x (a cell, a map or an object term, with A = ⋆ in the last case), and let ms be a finite list of marks of the mark judgment (chapter 3: cell marks, object marks, property schemes). Write `c(p) ms` for "c(p) m for every m ∈ ms". The type A is part of the raw term, `Full(L; x. c : A ms)`, and so are W in ⟨h⟩ and the faces of u, u′ and α in ᾱ (chapter 1, §1.1, "Displayed boundaries"). After (FULL-form), `Full(L; x. c ms)` abbreviates it.
```
(FULL-form)   Γ, x : ⊤ → L ⊢ c : A
              ⟹  Full(L; x. c : A ms) : ⋆,   ι : Full(L; x. c : A ms) → L

(FULL-mark)   at points:  p : ⊤ → L a point that factors through ι (p = u ; v with v = ι, or v itself such a composite, or v an identity and u such a composite)
              ⟹  c(p) ms

(FULL-uni)    Γ ⊢ h : W → L      Γ, w : ⊤ → W ⊢ c(w ; h) ms
              ⟹  ⟨h⟩ : W → Full(L; x. c ms),   ε_h : ι ∘ ⟨h⟩ ⇒ h,  inv

(FULL-lift)   u, u′ parallel k-cells of 𝒦(W, Full(L; x. c ms)), k ≥ 0 (maps at k = 0),
              α : ι·u ⇒ ι·u′
              ⟹  ᾱ : u ⇒ u′,   E_α : ι·ᾱ ≅ α  inv          (no premise; ᾱ inv when α is, by LIFT-inv)
```
**Derived cells** (ledger S66(c), S83; `notes/comparison-triangles.md` §4, checked in `notes/reviews/comparison-triangles-check-2026-12-22.md`).
- *η.* η_f := the lift of ε_{ι∘f} : ι·⟨ι ∘ f⟩ ⇒ ι·f, a cell ⟨ι ∘ f⟩ ⇒ f, `inv` by (LIFT-inv). Its triangle ι·η_f ≅ ε_{ι∘f} is E. On a cell γ : f₀ ⇒ f₁, η_γ is the lift of the conjugate of ε_{ι·γ} by the triangles of η_{f₀} and η_{f₁}, and so on upwards.
- *Lifts between ⟨–⟩'s.* For α : h ⇒ h′ between maps W → L that satisfy the premise, ⟨α⟩ := the lift of ε_{h′}⁻ˡ α ε_h, between ⟨h⟩ and ⟨h′⟩.
- *Inverses.* ε⁻ and η⁻ are (DES)'s ε⁻ˡ and η⁻ˡ, with (DES)'s laws. There is no separately chosen inverse.
- *Uniqueness.* Two lifts v, v′ of α are joined by the lift of E_{v′}⁻ˡ E_v, one dimension up.

*Why η is not a primitive.* If η were chosen independently of ε, surface conservativity would fail at dimension 1: reading η on one substitution component as η composed with a central automorphism would respect every rule and separate ≈-equal loops (verified researcher answer, `notes/conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md`). The same holds for primitive inverses with no law, or with two unrelated laws.

*Why FULL-lift needs no premise.* A (k+1)-cell into L is a functor W ⊗ D^{k+1} → L, and its objects lie on its boundary, which already factors through ι. So the lift is sound for any marks ms and any u, u′.

FULL-mark makes the premise of ⟨ι ∘ f⟩ derivable, so the derived η is well formed. The premise of FULL-uni is a judgment in a context extended by one point variable w, the same kind of binder as BREP's Λ_Δ. Its conclusion is witnessed by invertible cells, with no definitional equality. The marks of ε, η and E are `inv` whatever ms is: they are comparison cells, not property cells. The lift ᾱ of an `inv` cell α is `inv` by (LIFT-inv) (chapter 3, §3.3; **(FULL-inv)**). FULL-uni's premise may be met by evidence at every mark that has an evidence form, as SUB-uni's may: `inv` and `ps` (chapter 3, §3.7), gap marks (chapter 8, §8.1), an object mark by its datum (chapter 3, §3.2), and any scheme by (S-conj) (chapter 3, §3.9). This makes FULL invariant along `inv` cells between points at every mark, user property schemes included. An object mark without its datum is not (`notes/reviews/kernel-soundness-39-1-39-4-check-2026-12-22.md` §3).

**Instances.** (LIM-pt) is the case L = lim_Γ[γ] with c the cone cell at a `pt`-marked variable and ms = [inv]: lim^{pt}_Γ[γ] := Full(lim_Γ[γ]; x. (λ_v ∘ x) inv). In particular Inv(Y) := Full([⟦D¹⟧, Y]; x. (λ ∘ x) inv) is the full sub-object of invertible arrows. The object of cocartesian maps with all lax cells (Gepner–Heine's Fun^{oplax,cocart}) is Map^{cc}_C(E, E′) := Full(Map_C(E, E′); i. κ_i inv), with κ the mate comparison of chapter 9 (`notes/universe-classifiers.md` §3.1). The marked limit gives only its pseudo-cell version, Map^{cc,ps}. Other marks: Ps(Y) := Full([⟦D¹⟧, Y]; x. (λ ∘ x) ps), the pseudo arrows; Full(B; b. E_b trunc n), for p : E → B with fibre E_b at b, the part of B over which p has n-truncated fibres (`notes/full-any-mark.md` §1).

**Example.** In the walking 2-cell Y = (f ⇒ g : 0 → 1), the square (f, g, f ⇒ g) from 1₀ to 1₁ is a 1-cell of Inv(Y), and its filler is not invertible. It is not a 1-cell of the marked cotensor [J, Y] (`Descent/FullSubInvArrows`), and ⟨–⟩ lifts it (`Binder/FullExamples`, the 2-cell α).

**Side condition and decision procedure.** FULL-form checks that c mentions only x among the binder's variables. Which marks c can carry is the mark judgment's business, so there is no dimension condition. FULL-uni's premise is a mark judgment in Γ, w, decided by chapter 3's syntax-directed rules for every mark (cell marks §3.3, object marks §3.2, schemes §3.9), together with FULL-mark, whose pattern (a composite with domain ⊤ ending in ι, in any bracketing) is a syntactic match. The clause at points checks that the domain is ⊤. There is no clause at maps; its one sound instance, a body x ; α with α ps, is derived from (EQ-pt) below. Every coherence the rule builds (the composites w ; h and ι ∘ ⟨h⟩) has a pure, operation-free pasting context and type, and operation symbols occur only in its substitution. That is the operation-free coherence-type restriction (chapter 1, §1.4; ledger S69).

*Invertibility on F at maps is derived* (ledger S90): for F := Full(L; x. (x ; α) ms) with inv ∈ ms, α ps, and h = u ; ι, the cell h ; α is `inv` **by evidence**, from (EQ-pt) (chapter 3, §3.3): ι ; α is ps by whiskering, it is `inv` at a generic point of F by the clause at points, so (INV-pt) gives (ι ; α) inv, and whiskering with u and (S-conj) along the associativity cells finish (`notes/collage-rule.md` §5, Corollary). The judgment does not find (h ; α) inv by a syntactic match; the evidence is a fixed term built from the evidence for α ps. The kernel's assumption that points detect is (EQ-pt), for maps, and cells follow. *α ps is still needed:* for L = [⟦D¹⟧, Y] and α := λ, which is lax, F is Inv(Y), and ι ; λ is not `inv`.

(`notes/rule-replacements.md` Part A; checked in `notes/reviews/inv-pt-full-mark-merge-check-2026-12-22.md`; ledger E26.)

*Closed under units (ledger S66(c); `notes/r222-full-kernel.md` §4.4).* The matcher of FULL-mark's pattern reads only the last factor, so it accepts every bracketing, and it skips an identity last factor: (u ; ι) ; 1_L matches. This makes FULL-mark and SUB's hook invariant under the surface's unit and associativity laws on composites of maps (condition 2′ of the conservativity criterion). It is sound because u ; 1_L and u are equal in the strict model. In (∞,ω) they are only equivalent, and soundness uses that the comprehension is replete: a point equivalent to one that factors through ι also factors through ι. Agda: `Binder/Comprehension` (`endsIn`, `isIdTm`, `lastIn`), stability under substitution in `Binder/ComprehensionLaws` (`EndsIn`), example in `Binder/FullExamples`.

**Semantics.** In Cat_ω, Full(L; x. c ms) is the full sub-ω-category of L on the objects x for which c(x) has the reading of every m ∈ ms. Every rule is sound for any mark with a sound reading, because the proof uses only that the property picks a set of objects (`notes/full-any-mark.md` Proposition G): a strict functor factors through a full sub-ω-category iff it does so on objects, and the objects of Dⁿ ⊗ W are pairs of objects, so the universal property holds at every level through [⟦Dⁿ⟧, –]. The former is invariant under equivalence when the reading is replete, which holds for every mark of the kernel in its weak reading (sketch, Lemma R there). Proof-relevant schemes are not marks (§3.7) and are not covered: FULL-mark would have to choose evidence at every point. The duality D_{2,3,…} fixes objects and 1-cells, so the dual of Full(L; x. c ms) is Full(L^D; x. c^D ms^D), with each mark replaced by its dual (`inv` and the object marks are self-dual). FULL makes no judgment a term, and its points are points of L, so it is not a classifier (§0.2).

**Status.** Agda (η derived, ledger S83):
- `Binder/Full`: full, ι, ⟨–⟩ on maps and cells, ε, and (FULL-lift)'s ᾱ and E_α (at every k, between arbitrary parallel u, u′; a premise-free variant and an `inv` variant whose premise is α inv, LIFT-inv) as binder heads beside BREP, for any mark list (carried on c's telescope entry). η is derived (`etaOf`, the lift of ε_{ι∘f} at maps, with triangle `etaTriOf`), and there are no primitive ε⁻, η⁻ or inverse laws (2026-12-22, ledger S83; the twist the old rules allowed is `FullTwist`), with FULL-mark in the mark judgment (`fullMark`). FULL-uni's premise is checked by the **kernel's mark parameter** in Γ extended by the telescope, through one telescope entry per base map that types a mark ascription mk^ms(c(g ∘ w)); so the marks of Γ are seen (`notes/full-any-mark.md` §4);
- `Binder/FullExamples`: Inv(Y) over the lax limit of id_Y, ⟨ι⟩, ε, η, a non-invertible 2-cell lifted through ι, FULL-mark, a premise discharged by a marked variable of Γ, an object-mark instance (grpd_1), Ps(Y) with FULL-mark at `ps`, and negatives;
- `Binder/FullBG`: FULL under the kernel's mark judgment on binder syntax (`Gray/MarksBG`, chapter 3's clauses), with FULL-mark as MarksBG's term hook (a clause on arbitrary terms, joined to the judgment; its substitution hypothesis is `TermStable`). `Binder/FullBGExamples` re-runs the FULL examples there and adds premises that need (COH) (a whiskered inv cell, an identity cell), accepted under MarksBG and rejected under `fullMark`;
- ε on cells of every dimension (naturality cylinders along ε, as BREP's β on cells), and the lift on cells (`Binder/Full`, defined at every dimension; ε typed on 2- and 3-cells and the lift on 2-cells in `Binder/FullCellsExamples`). η on cells (the lift of a conjugate) is not encoded;
- `Binder/FullLaws`, `Binder/FullScope`: the substitution laws (BinderLaws) of the whole interface; `Binder/FullMarkStable`: FULL-mark is stable under substitution; `Binder/FullOnly`: CaTT + FULL under MarksBG with these laws, hence admissible renaming and substitution of marks (MarkRen, MarkSub), instantiated in `Binder/FullOnlyExamples`; the lemmas about the comprehension pieces FULL shares with SUB (substitution, scoping, subterms, the composite matcher) are in `Binder/ComprehensionLaws`;
- `Descent/FullSemantic`: the universal property in locally posetal 2-categories at levels 0–2, with Inv(Y) as an instance and Map^{cc} as a schematic instance (the maps object and κ abstract; κ_F inv ⟺ F cocartesian is `dj-over-l.md` §9.3, paper).

Gaps in the encoding: ε⁻ and η⁻ are (DES)'s and are not present in the FULL-only signatures, which have no DES; η is derived at maps only. The laws for BREP + FULL together (`Full.Sig`) need BREP's own BinderLaws (ledger S52 (b1)); the FULL lemmas are generic in the injection of FULL's formers and apply at FULL's formers there. MarkRen/MarkSub are proved for CaTT + FULL alone under MarksBG with FULL-mark (`Binder/FullOnly`), not for the smaller judgment `fullMark`. Ledger S64(c⁗).

## 6.9 Wide sub-objects (SUB) and the groupoid core

FULL restricts the points of an object. SUB restricts its cells: it is comprehension on cells by a mark at each level, and its `inv` case at every level is the groupoid core L^≃. It is the kernel's third binding former (§1.6; `notes/groupoid-core.md`; ledger S64(c⁗)). The core is not derivable from the lax-functorial formers (limits, colimits, A ⊗ –, A\–, FULL with a map-stable property), because it does not act on non-invertible transformations (`notes/groupoid-core.md` Proposition N1; test case **Agda-checked**, `Descent/WideSemantic`). In the (∞,ω) reading, however, the object of every level profile (a choice, for each dimension, of whether the cells must be `inv`; defined below) is definable without SUB. The core is L^≃ ≃ L ×_{[I, L⊗I]} I\ᵐ(L⊗I), the all-marked pullback of the marked cotensor of the Gray cylinder along the unit (`notes/groupoid-core.md` §1.4, Theorem P; independently checked). It uses the oplax-functorial – ⊗ I and –/I and the marked cotensor, which is not lax-functorial. The k-cores, the p-low cores and every Y_S for a definable level set S are images of families of globes, an INIT instance over L (§1.7, verified researcher answer). SUB stays primitive for its **rules**. Deriving them would need a density rule for SUB-uni, a mark clause per kind of profile for SUB-tail, and two gap-mark clauses for the core (§1.6, §1.8). So SUB is a definitional extension in the semantics, but not in the rules.

**Rule.** A *level profile* π = (ms₁, …, ms_n; τ) consists of an entry ms_j ∈ {∅, inv} for each level 1..n and a tail τ ∈ {∅, inv} for the levels above n. Equivalently it is a set S of levels at which cells are invertible: {j ≤ n : ms_j = inv}, plus every level above n when τ = inv. Only `inv` is allowed as a mark (ledger S64(c⁗)(ix); `notes/groupoid-core.md` §1.9). It is closed under identities, composites and whiskering by (COH), so no closure certificate is needed. A profile with another mark would need one, and its object is not known to be definable. Let Γ ⊢ L : ⋆. As for FULL, the raw terms ⟨h⟩, β̄ and ē display W or V and the faces of their arguments (chapter 1, §1.1).
```
(SUB-form)  Γ ⊢ Sub(L; π) : ⋆            Γ ⊢ ι : Sub(L; π) → L
(SUB-mark)  θ a j-cell of 𝒦(⊤, Sub(L; π)), 1 ≤ j ≤ n   ⟹   (ι ∘ θ) ms_j
(SUB-tail)  τ = inv,  θ a cell of 𝒦(W, Sub(L; π)) of level > n   ⟹   θ inv
            (also read at a shape input in any gap of a multimap cell with output Sub(L; π), chapter 8 §8.1; S78(a2))
(SUB-uni)   Γ ⊢ h : W → L,
            Γ, α : a generic j-cell of W ⊢ (h ∘ α) ms_j                       (1 ≤ j ≤ n)
            Γ, X : ⋆, α : a generic level-(n+1) cell of 𝒦(X, W) ⊢ (h ∘ α) inv   (if τ = inv)
            (each premise bare, or by evidence, chapter 3 §3.7)
            ⟹  ⟨h⟩ : W → Sub(L; π),  ε_h : ι ∘ ⟨h⟩ ⇒ h,  inv
(SUB-lift)  u, u′ parallel k-cells of 𝒦(W, Sub(L; π)), k ≥ 0 (maps at k = 0),  β : ι·u ⇒ ι·u′
            satisfying SUB-uni's premises at W ⊗ D^{k+1} (they mention only β and its faces)
            ⟹  β̄ : u ⇒ u′,  E_β : ι·β̄ ≅ β  inv
(SUB-cons)  f, g : V → Sub(L; π),  e : ι ∘ f ⇒ ι ∘ g,  e inv (bare or by evidence)
            ⟹  ē : f ⇒ g, marked inv,  with an inv cell ι ▹ ē ≅ e
```
**Derived cells** (ledger S66(c), S83). η_f := the (SUB-cons) lift ē at e = ε_{ι∘f}, `inv`, with triangle the comparison ι ▹ ē ≅ e. Every ε is `inv`, so this needs no component premise. The inverses ε⁻, η⁻ are (DES)'s, with (DES)'s laws. The lift ⟨β⟩ of a k-cell β between maps into L that satisfy the premises is SUB-lift conjugated by ε, as for FULL. A primitive η chosen independently of ε would break surface conservativity, as for FULL (§6.8).

(SUB-cons) is the invertible case of (SUB-lift), at every profile. It is stated because (SUB-lift) reduces to it (`notes/groupoid-core.md` §2.2, Proposition H), and SUB has no uniqueness rule from which it would follow. Its mark is the SUB instance of (LIFT-inv) (chapter 3, §3.3). **Agda, partly:** `Binder/Sub` has the case as `consCase` (⟨β⟩ with the single premise β inv, marked inv, at every k) only where the component form of the premises does not apply. Outside `consCase` (component form, or no premise), ⟨β⟩ of an inv β is formed, and the integrated kernel marks it inv by (LIFT-inv) (`Kernel.agda`'s lamBodies/lamSkip, `KernelLiftExamples`). At some profiles (for example Sub(L; [], [inv]; ∅) at k = 1, which needs the CylTop component premise) β inv does not form ⟨β⟩. Closing this formation gap is owned by T1M (ledger E11).
The tail premise has the pattern of (GRPD-intro): one level, with genericity in X reaching the higher ones through Lemma L. By (GLB) (chapter 3, §3.9), X may be restricted to U ⊗ 𝔻_n with U grpd_1. ι is not full on cells, so (SUB-lift) is SUB-uni at W ⊗ D^{k+1}, with a premise.

(SUB-tail) concludes marks on cells and not `Sub(L; π) grpd_{n+1}`, because `grpd_k` is defined from SUB (chapter 3, §3.2), so SUB's own rule may not conclude it (ledger S78, `notes/grpd-datum.md` §2). (SUB-tail) is (OBJ-k) at the object Sub(L; π) only, a cell clause read off the 0-target, and is sound by the same argument (Sub(L; π) ∈ Cat_n, and Cat_n is an exponential ideal for the lax hom). The mark `Sub(L; π) grpd_{n+1}` is a derived shortcut with datum ⟨1_{Sub}⟩, ε_{1}. SUB-uni's premises may be met by evidence because (GRPD-intro) is SUB-uni at 1_C (chapter 3, §3.9).

*Use rule (term hook).* SUB-mark and the tail are read on whiskers: a whisker α ▹ v of a level-j cell α (j ≥ 1), where v is ι or a composite u ; v′ with v′ such a map, or with v′ an identity and u such a map (FULL-mark's pattern, the same matcher), gets ms_j when j ≤ n and α's domain is ⊤, and `inv` when j > n and τ = inv. A left whisker x ▹ (α ▹ v) gets the marks of (x ▹ α) ▹ v. This is sound because α ▹ (u ; ι) is conjugate to (α ▹ u) ▹ ι by coherence-case associators, and α ▹ u is a cell into Sub(L; π). It is what the Agda integrated kernel decides (`Binder/Sub.subMarksOf`). The native checker decides it at level 1, composites included (vignette 24).

**Instances.** The *core* L^≃ := Sub(L; ; inv). Every map from a `grpd_1` object factors through it, by (OBJ-1) and whiskering, and SUB-tail makes its cells above level 0 invertible. So it is the coreflection of L into `grpd_1` objects. The *k-core* Sub(L; [], …, []; inv), with k − 1 empty levels, is the coreflection into `grpd_k`. Sub(L; [inv]; ∅) is the locally full sub-object on the equivalences. Full(Sub(L; π); x. c ms) ≅ Sub(Full(L; x. c ms); π), so FULL and SUB together give comprehension at every level.

**Semantics and decidability.** In Cat_ω, Sub(L; π) is the sub-ω-category of the cells whose boundary is in it and which carry ms_j at level j (j ≤ n), or which are invertible (j > n, τ = inv). The rules are sound (`notes/groupoid-core.md` Proposition W, proof; it covers any closed reading, so in particular `inv`). In 𝒦 the core is the maximal sub-∞-groupoid, and it exists in every presentable model of the kernel (Proposition N2). The profile check is syntactic. The premises are mark judgments in Γ extended by a generic cell (and X), decided by chapter 3. SUB-mark is a syntactic match with the domain ⊤ checked, as for FULL-mark. The duality D_S sends Sub(L; π) to Sub(L^D; π^D).

**Uses.** The object marks `grpd_k` and `linv_p` are defined as retract data over the k-core and the p-low core (chapter 3, §3.2; `notes/grpd-datum.md`), so the kernel needs SUB's rules, although its objects are definable (above). T-init-grpd (chapter 9, §9.1: μΔ is `grpd_1` when its parameters are) is derivable over SUB, because μΔ is a retract of (μΔ)^≃ (`notes/groupoid-core.md` §3.1, sketch); with the definition, that retract is the datum. The (∞,1) coend in A ↦ A^lax (§9.8, not part of the system) uses L^≃.

**Status.** Agda: `Descent/WideSemantic` covers the universal property for any closed profile in locally posetal 2-categories at levels 0–1, the core as a groupoid that is universal for maps from groupoids, and Proposition N1's test case. Binder syntax: `Binder/Sub` (on the shared `Binder/Comprehension`), kernel instance `Binder/SubOnly` under MarksBG (SUB-grpd as a former mark, SUB-mark and the tail's use rule through the term hook), and `Binder/SubTail` (ledger S78): the same cell judgment with the grpd atom withheld from Sub occurrences, so (SUB-tail) holds and (SUB-grpd) does not (`cellT-same`, `markT-⊆`, `no-atom`; examples `Binder/SubTailExamples`; with MarkVar, MarkSub, MarkRen and substitution, the kernel a restriction of SubOnly's by `Binder/TypingMono`, S78(b′)), examples `Binder/SubOnlyExamples` (core, the locally full Sub(L; [inv]; ∅), intro from a `grpd_1` source and its rejection from an unmarked one, η and ⟨f ; ι⟩, the domain check of SUB-mark). The occurrence's selector is the number n of levels. Reading n by matching L instead would make the side condition unstable under substitution (L := ⊤; **Agda-checked**, `Binder/SubSideUnstable`). With the counted n, SUB's interface satisfies the BinderLaws (`Binder/SubLaws`, `SubScope`), its former marks and the term hook are stable under substitution (`Binder/SubMarkStable`), and CaTT + SUB under MarksBG has MarkSub and MarkRen (`Binder/SubOnly`); the four inverse laws of ε and η are formers marked inv (cells, not equations). The lift between ⟨–⟩'s is encoded with a fixed boundary (introC, εC, εC⁻, ηC, ηC⁻ and their inverse laws, all under the laws above) in the cases whose premises are the left whisker x ▹ β at a generic point (k ≤ n, τ = ∅, no restriction at levels (k, n]) or β inv (k > n, τ = inv; components invertible by Lemma L), or none (k > n, τ = ∅); `notes/groupoid-core.md` §2.1–2.2. η^C has ⟨–⟩'s side condition, except that it is not a former where the level-2 component premise is present (the hook does not discharge it for ⟨θ ▹ ι⟩); for k ≤ n, ⟨θ ▹ ι⟩'s premise x ▹ (θ ▹ ι) is discharged by the term hook's reassociation clause (x ▹ (α ▹ v) has the marks of (x ▹ α) ▹ v). At k = 1 the components of β at 1-cells of W (the lax interchange cells, `Binder/CylTop`) are premises too, so profiles restricting level 2 are covered. At every k, where the component form does not apply, ⟨β⟩ has the single premise β inv ((SUB-cons); Agda-checked, ⟨β⟩ marked inv); by `notes/groupoid-core.md` §2.2 Proposition H (a reduction relative to (SUB-cons), the shape-input reading, including at sphere shapes, and the transport Lemma T, which is argued and independently checked; its boundary step included) every case of the lift reduces to (SUB-cons). Not encoded (ledger S64(c⁗)(ii⁗)(1c)): premises weaker than β inv outside the component form, such as component premises at j ≥ 2. `Binder/Sub` encodes every profile π; if SUB is narrowed or removed (`notes/groupoid-core.md` §§1.29–1.30), it encodes a superset of the kernel's SUB, which is harmless for the results it checks (they are stated for every π).

**k-cores from (EQ-pt) (ledger S64(c⁗)(ix), S90).** With (EQ-pt), each k-core with k ≥ 2 is expected to be derivable as a term, one for each numeral k, with its lifting rule. Its body is written in the entry forms of chapter 9 §9.3 (`notes/groupoid-core.md` §1.31). It is to be exported as an opaque definition (chapter 1, §1.6) once its rule is proved for that body, and no rule may use it until then:
- *The term.* T_1(Y) := Y^≃ (SUB's core). For k ≥ 2, with C := Y^≃: K → C × C is T_{k−1} of (C × C) ×_{Y×Y} [⟦D¹⟧, Y]; A is K ⊗ ⟦D¹⟧ with its ends collapsed onto C; X is the initial algebra over ℕ × Y with A at grade 0, a shift i over the successor, and an `inv` comparison of i π₁ and i π₂ on X ×_{ℕ×Y} X; T_k(Y) := the pseudo coequaliser of 1 and i over Y (`notes/k-core-by-homs.md`; `notes/reviews/k-core-monicity-2026-12-22.md` §3). In the body A is not a separate object: its points and arrows are X's grade-0 constructors j : C → X and the multimap e : (K, ⟦D¹⟧ ▸ X), with `inv` cells collapsing the ends of e onto j.
- *Its rule.* Every h : W → Y sending the cells of W at levels ≥ k to `inv` cells factors through t : T_k(Y) → Y, essentially uniquely.
- **Status, stated plainly.** This rests on four sketches: the lifting step (`notes/k-core-by-homs.md` §2, checked sketch), closure of the k-test under finite pseudo colimits given the (k − 1)-core (`notes/k-test-closure.md`, checked in outline with one repair applied), monicity of t given the (k − 1)-core (`notes/reviews/k-core-monicity-independent-check-2026-12-22.md`), and (D)^k from (EQ-pt) (`notes/reviews/eq-pt-check-2026-12-22.md` §6). None is yet a proof about the written body; one complete proof for it is under way. Once it is proved, the opaque definition needs no canonicity row of its own (C5⁺ is stated for the unfolded term).

## 6.10 Abstraction over the points of a groupoid (G-abs)

The fourth binding former. A construction at a generic point of a groupoid extends over the whole groupoid (ledger E28; `notes/truncation-from-homs.md` §8.4; checked in `notes/reviews/g-abs-check-2026-12-22.md`).

```
(G-abs)   Γ ⊢ G grpd_1,   Γ ⊢ q : Y → G,   Γ ⊢ r : P → Y,      G, Y, P not mentioning g
          R : Sect_Γ(P → Y) → Sect_{Γ, g : ⊤ → G}(P_g → Y_g),   s ↦ s|_{Y_g}
          ⟹  LIFT (chapter 7, §7.1) for R, its codomain judged in Γ, g
```
The raw terms display the type of the section, abs(G, q, r; g. t : A) (chapter 1, §1.1).

LIFT₀ gives, for a section t of P_g → Y_g in Γ, g, a section abs(t) of P → Y in Γ and an `inv` cell β_t : abs(t)|_{Y_g} ⇒ t. LIFT_{k+1} joins any two sections with a common restriction, one level up. A form with only abs and β would have no η-law, which breaks surface conservativity (§6.8, "Why η is not a primitive").

- *Sound in Cat_ω.* G is a space, so it is the colimit of its points. Y = colim_g Y_g, because pullback along Y → G preserves colimits over a groupoid. So the sections of P → Y are the limit over g ∈ G of the sections of the fibres. A term in Γ, g is a family over G, functorial along its paths, and so it is an element of that limit.
- *G grpd_1 is needed.* At G = ⟦D¹⟧, with P = Y = G and fibres ⊤, ⊤, the conclusion fails.
- *Admissible* for finitely presented G. Its content is at abstract G such as Core(C).
- *Uses.* Sections and inverses over groupoid bases. Example: a map over G with an inverse at the generic point has an inverse over G (two uses, the second through the marked cotensor and (INV-pt)). This gives `truncation-from-homs.md` Proposition Q. With descent at both variances (chapter 9, §9.2) it gives the lemma (T-hom-pt) of chapter 9, §9.1.
- **Standing constraint.** (G-abs) fixes the reading of a *term* judgment in Γ, g as a family functorial along the paths of G. A mark premise at a point variable may be read pointwise, because marks are properties. So no rule may produce a term in Γ, g whose soundness rests only on the pointwise reading, for example a path b → g at a generic g of a connected G: over BZ, with (G-abs), that would give a section of the universal cover. No current rule does so (`notes/kernel-soundness.md` §44.3). The criterion: every term a rule produces is, at each instantiation, either built functorially from its term inputs, or unique up to contractible choice given its premises. Every current former passes (`notes/kernel-soundness.md` §44.3; `notes/reviews/g-abs-row-51-check-2026-12-22.md` §3). (T-fill) at n = −1 and (T-ctr) produce paths between points, and pass by the second clause. Any new term rule must be checked against this criterion.
