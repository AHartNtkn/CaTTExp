# The groupoid core by comprehension on cells (ledger S64(c⁗)(ii))

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). The results here are kept for the proofs that cite them.

*Thread "Get the groupoid core by comprehension", 2026-12-16. Follows `full-any-mark.md` §5, which recorded that comprehension on k-cells is a different former from FULL (wide, not full, and needing closure of the mark under composition), and that its `inv` case is the groupoid core Y^≃ that `universe-free-principles.md` §6a (T-init-grpd) and ledger S43(b) (A^lax over (∞,1)-categories) lack. Task: first decide whether the core is derivable from the existing formers; then settle the former's rules and soundness. Kernel: two-tier L. No universe (standard 5).*

*Markers as in the other notes. **[proved here]** a proof written out here. **[sketch]** steps given, not all checked. **[conj]** unproved. **[agda]** machine-checked in `archive/agda/src/`. **[paper]** checked against the cited source this session.*

---

## 0. Results

| Item | Result | Status |
|---|---|---|
| Derivability, lax-functorial fragment | **No.** No construction built from formers that act on lax (or on oplax) transformations of their Y-argument gives a groupoid over Y with a point over every point. Fragment: all limit formers of chapter 6 (lax, marked, weighted, commas, cotensors), FULL with a property preserved by every map, colimits, A ⊗ – and the residual A\– with A not mentioning Y (Proposition N1) | **[proved here]**; the test case **[agda]** (`Descent/WideSemantic`, `Obstruction`) |
| Derivability, whole kernel | **Yes (2026-12-22).** Y^≃ ≃ Y ×_{[I, Y⊗I]} [I, Y⊗I]^♮: the pullback of the marked cotensor of the Gray cylinder along the unit (Theorem P, §1.4). A map lifts iff h ⊗ I inverts the mixed cells (C1′), iff h sends every cell to an invertible one (the cylinder collapses onto the suspension). Valid in (∞,ω) semantics, where (×-out) is sound; false in strict models. Conjecture C is refuted. N1's fragment list wrongly included marked limits; corrected. For k-cores, p-low cores and all internally specified invertibility profiles see §1.5 | **[proved here]**, independent check CORRECT WITH FIXES (applied) |
| Researcher response 2026-12-22 | P_k Y := Y ×_{[I, L_k Y]} L_k Y. Exact test checks; check script runs clean; not a kernel term as stated (point-indexed localisation), but becomes one over the derived core. k = 1 superseded by Theorem P; reflection fails for every k ≥ 2 (§1.5). The suggested invariant is refuted (§1.5) | verified at argument level, except the (∞,1) proof (read only) |
| Second response 2026-12-22 (`wide-invertible-subobjects`) | Every inv profile (k-cores, p-low cores, Y_S for definable S) is the image of a family of globes, an INIT instance over Y (the (−1)-truncation over a base). Reflection for P_k fails at every k ≥ 2 (walking adjunction). SUB kept as the rule: dropping it needs a density rule and mark clauses (§1.8) | verified at argument level, independent check (§1.7); Agda for the image signature: S64(c⁗)(vii) |
| The former SUB | **Adopted.** Sub(L; ms₁, …, ms_n; τ) is the wide sub-object of L on the cells that carry, at level j, the marks ms_j (for j ≤ n), and above level n either nothing (τ = ∅) or `inv` (τ = inv). Each ms_j must be closed under identities, composition and whiskering. `inv` is closed by chapter 3's rules, and any other mark needs a closure certificate. The core is L^≃ := Sub(L; ; inv) (§2) | rules §2.1; soundness **[proved here]** in Cat_ω, any closed reading (Proposition W); invariance **[sketch]** (§2.4); **[agda]** semantics in locally posetal 2-categories (`Descent/WideSemantic`) |
| Core is a groupoid, and maps out of groupoids factor | SUB-grpd gives L^≃ grpd_1. Every h : G → L with G grpd_1 satisfies SUB-uni's premise by (OBJ-1) and whiskering. So L^≃ is the coreflection of L into `grpd_1` objects | **[proved here]** from the rules; **[agda]** (`core-grpd₁`, `core-grpd₂`, `core-from-grpd`) |
| T-init-grpd (`universe-free-principles.md` §6a step 1) | Now derivable over SUB: for groupoid parameters, μΔ is a retract of a model carried by (μΔ)^≃, hence a groupoid (§3.1) | **[sketch]** |
| S43(b) | The core former that A^lax over (∞,1)-categories needed is now in the kernel. The construction of A^lax itself stays open under S43(b) | handed back to S43(b)'s owner (§3.2) |
| Syntax encoding | `Binder/Sub` on the shared `Binder/Comprehension`: SUB's heads (sub, ι, intro, ε, ε⁻, η, η⁻, mk) with the premises as telescope entries typed by the kernel's mark parameter (a generic j-cell of W per level; a generic X and a level-(n+1) cell of 𝒦(X, W) for the tail); SUB-grpd as a former mark; SUB-mark and the tail's use rule as a MarksBG term-hook clause. `Binder/SubOnly(Examples)`: core, Loc, ⟨g⟩ from a grpd_1 source, rejections, η and ⟨f ; ι⟩, domain check | **Agda-checked** (honesty review PASS WITH FIXES, applied). **2026-12-16 (S64(c⁗)(ii″)):** defect found and **Agda-checked** (`Binder/SubSideUnstable`): with n found by matching L, the side condition was not stable under L := ⊤; repaired by making the selector the level count. Then BinderLaws (`Binder/SubLaws`, `SubScope`), stability of the former marks and the term hook (`Binder/SubMarkStable`), MarkSub/MarkRen (`Binder/SubOnly`), and the inverse laws of ε and η as inv-marked formers are **Agda-checked**. **(ii‴):** the higher clause on k-cells with fixed boundary (introC, εC, ηC, inverses and laws) is **Agda-checked** in the cases whose premises are a left whisker at a generic point or β inv (soundness by Lemma L, §2.2); η^C at every k the side condition admits, its well-formedness through a reassociation clause of the term hook (argued for every admitted k; tested at Core(L), Loc(L)); at every k every other case is (SUB-cons) (premise β inv; extended from k = 1 to every k on 2026-12-22), to which every (higher) case reduces (§2.2 Proposition H); not encoded: premises weaker than β inv outside the component form (ledger S64(c⁗)(ii⁗)(1c)) |

## 1. Is the core derivable?

### 1.1 The obstruction: the core does not act on lax transformations

The core is a functor on maps but not on non-invertible cells between maps. A natural transformation α : f ⇒ g : A → B has components α_a that need not be invertible, so they are not cells of B^≃. nLab records the same fact: the core is a functor on Cat_g, with natural isomorphisms only, and not on the 2-category Cat **[paper: nLab "core in a 2-category"]**.

Call an operation Y ↦ C(Y) on objects, with maps ι_Y : C(Y) → Y, **lax-functorial** if it is functorial on maps and comes with comparison maps κ_B : C([⟦D¹⟧, B]) → [⟦D¹⟧, C(B)] such that ev_i ∘ κ_B = C(ev_i) (i = 0, 1) and ι is compatible with them: [⟦D¹⟧, ι_B] ∘ κ_B = ι_{[D¹,B]}. Here [⟦D¹⟧, –] is the lax cotensor of chapter 6. Then a lax transformation σ : f ⇒ g : A → B, which is a map A → [⟦D¹⟧, B] over (f, g), gives C(A) → C([⟦D¹⟧, B]) → [⟦D¹⟧, C(B)], a lax transformation C(f) ⇒ C(g) lying over σ under ι. Oplax-functorial is the same with the oplax cotensor.

**Proposition N1 [proved here].** No lax-functorial (or oplax-functorial) (C, ι) has both of the following properties: C(⊤) has a point, and C(Y) is `grpd_1` for every Y. In particular the core is not such an operation.

*Proof.* Take Y = Wk, the walking 2-cell (objects 0, 1, 1-cells f, g : 0 → 1, a 2-cell f ⇒ g; any object with a non-invertible 1-cell 0 → 1 will do). The points 0, 1 : ⊤ → Wk are related by the lax transformation σ with component f. A transformation out of ⊤ has no naturality data, so σ is also oplax. Let p be a point of C(⊤). Then C(σ)_p is a 1-cell of C(Wk) from C(0)(p) to C(1)(p). Under ι it lies over σ_p = f, so ι(C(σ)_p) = f. Since C(Wk) is `grpd_1`, C(σ)_p is invertible, and functors preserve invertibility. So f would be invertible, which it is not. ∎

For the core, C(⊤) = ⊤^≃ = ⊤ has a point. Agda (`Descent/WideSemantic`, module `Obstruction`): σ is a lax transformation const o0 ⇒ const o1 : One → Wk; Core Wk has no 1-cell between o0 and o1 in either direction; and no lifts of const o0 and const o1 to Core Wk are related by a lax transformation in either direction (`no-lift`, `no-lift-op`).

**The fragment that is lax-functorial [proved here, per former].** The fragment is closed under composition, because the comparison maps compose. Each former has a comparison:
- *Lax limits of chapter 6* (lim_Γ[γ] with Y-covariant diagrams and lax cone cells; lax-weighted limits; commas; lax cotensors [K, –] and [⟦D¹⟧, –]): limits commute with the cotensor, [⟦D¹⟧, lim D] ≅ lim [⟦D¹⟧, D], so κ is an isomorphism. *Corrected 2026-12-22:* marked (pseudo) limits are **not** lax-functorial. The marked cotensor [I, –]^♮ sends a lax transformation to squares whose fillers are naturality cells, which are not pseudo, and the core is a pullback of it (§1.4).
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

**Conjecture C [refuted 2026-12-22, §1.4].** ~~The core is not derivable from the kernel's formers without SUB.~~ Posed in general form (standard 11) in `archive/conjectures/answered/groupoid-core-definability-prompt-2026-12-22.md`: a directed-parametricity invariant of all definable operations that survives mixed variance, or a definition of the core.

The verdict does not wait on C. SUB is sound and is needed now (§3). If C fails, SUB becomes a derived rule, as (T-hom) etc. did under (GRPD-intro).

### 1.4 The core is a pullback (Conjecture C is false) [proved here; independently checked]

*Added 2026-12-22, while verifying the researcher response to the outbox prompt (§1.5).* The core is derivable without SUB, from the Gray cylinder and the marked cotensor.

Write I = ⟦D¹⟧ with generator e, [I, Z] := Z/I for the lax cotensor (maps X → [I, Z] are maps X ⊗ I → Z), and [I, Z]^♮ for the marked (cartesian) cotensor I\ᵐZ, whose maps X → [I, Z]^♮ are the maps X × I → Z (chapter 8's marked residual, read through (×-out)). Let j : [I, Z]^♮ → [I, Z] be precomposition with κ_{X,I} (a kernel term: the (×-out) cut of e^m, with the swap of ×). Let η : Y → [I, Y ⊗ I] be the unit, the transpose of 1_{Y⊗I}. For a cell a : Dⁿ → X (n ≥ 1), the mixed cell a ⊗ e is the image of the top cell of Dⁿ ⊗ I along a ⊗ I.

**Theorem P (core by pullback).** In (∞,ω)-categories (coinductively complete), for every Y,
  Y^≃ ≃ P(Y) := Y ×_{[I, Y⊗I]} [I, Y ⊗ I]^♮   (the pullback of j along η), with ι := pr₁.

*Proof.*
1. *j is mono.* Map(X, [I, Z]^♮) → Map(X, [I, Z]) is Map(X × I, Z) → Map(X ⊗ I, Z), and by C1′ (κ is the localisation of X ⊗ I at the mixed cells a ⊗ e, a ranging over all globe maps into X; the other mixed generators come from degenerate cells of I and are identities) this is the inclusion of the components that invert every a ⊗ e. So P(Y) → Y is mono, and a map h : X → Y lifts, uniquely, iff h ⊗ I inverts every mixed cell, i.e. iff h(a) ⊗ e is invertible in Y ⊗ I for every cell a of X of dimension ≥ 1. (The transpose of η ∘ h is h ⊗ I by the triangle identity, and (h ⊗ I)(a ⊗ e) = h(a) ⊗ e.)
2. *Invertible cells pass.* If b is invertible of dimension n ≥ 1, then by completeness its globe map factors, up to equivalence, through the collapse Dⁿ → Dⁿ⁻¹, and the top cell of Dⁿ⁻¹ ⊗ I has dimension n, so b ⊗ e is the image of an identity.
3. *Only invertible cells pass.* Collapsing Y ⊗ {0} and Y ⊗ {1} to points gives the suspension: φ : Y ⊗ I → ΣY (Gepner–Heine, *Oriented category theory*, arXiv:2510.10504, §1.4–1.5: the suspension is the quotient of the cylinder on the appropriate side, the other side giving a dual; the globe case (Dⁿ ⊗ I)/ends ≃ Dⁿ⁺¹ is all that is used). Equivalently, φ is the transpose of Y ≃ ΣY(s, t) through the fibre of [I, ΣY] → ΣY × ΣY. φ sends b ⊗ e to Σb (possibly of a dual of Y). Σb has dimension ≥ 2, so it is invertible in ΣY iff b is invertible in the hom Y. Dualities preserve invertibility, so orientation does not matter.
4. By 1–3, P(Y) and Y^≃ are monos into Y cut out by the same condition on globes (h(a) invertible for every cell a of dimension ≥ 1). Globes are dense, so P(Y) ≃ Y^≃ over Y. ∎

For ordinary categories step 3 is elementary: the hom (Y ⊗ I)((x, 0), (y, 1)) is the category of factorisations (u : x → z, v : z → y), and f ⊗ e is the morphism f : (1_x, f) → (f, 1_y), whose inverse would be some w with w f = 1 and f w = 1.

**Independent check (2026-12-22): CORRECT WITH FIXES**, both applied above: completeness is used in step 2 and is now named; the suspension citation was corrected (the referee did not find a "Theorem 3.1.9" in arXiv:2510.10504 and cites its §1.4, which quotes the pushout formula from its reference [19, Thm 3.7.2]). The referee also confirmed the 1-categorical description by enumeration (idempotent monoid, truncated ℕ, ℤ/3, the walking retraction) and gave the cleaner form of step 3 through the fibre of the cotensor.

**Scope: weak semantics only.** In strict Cat_ω with the strict cartesian product, κ makes mixed cells identities, not invertible, so P(Y) is the discrete set of objects (Y = the walking isomorphism: P is two points, the core is all of Y). For strict 2-categories with Gray's tensor, P keeps non-invertible 2-cells between identities. So Theorem P holds in every model where (×-out) reads × as the localisation of ⊗ at mixed cells (C1′), which is the kernel's reading of × (spec §9.6), and not in strict models. That is no new restriction: (×-out) itself is sound only there.

**Kernel form.** Every piece is a kernel former: ⊗, the right residual –/I (the lax cotensor), the marked residual I\ᵐ–, κ and the swap (×-out, limits), and a pullback (lim). The term is
  Core(Y) := lim(Y →^{η} (Y ⊗ I)/I ←^{j} I\ᵐ(Y ⊗ I)),
with ι the first projection and ⟨h⟩ for h : G → Y with G `grpd_1` given by the pullback's universal property: h ⊗ I inverts mixed cells because G ⊗ I → G × I is invertible (source clause of the gap mark, spec §9.6), so h ⊗ I = g ∘ κ for the marked multimap g, and (j g, η h) commute by construction. (SUB-tail) for Core(Y), that its cells of level ≥ 1 are invertible, holds semantically because Core(Y) ≃ Y^≃. As a kernel derivation it is the source-clause reading of `grpd_1` for the pullback; writing that derivation in the kernel's mark judgment is open (ledger S64(c⁗)(v)).

**Why N1 does not forbid it.** Y ⊗ I and (–)/I are the oplax-functorial formers that §1.1 lists as escaping N1. The marked cotensor is not lax-functorial at all: a lax transformation σ : f ⇒ g sends a pseudo square u to a square with filler σ_u, which is not pseudo, so no comparison κ_B exists. The fragment bullet of §1.1 that listed "marked" limits as lax-functorial was wrong and is corrected there. N1 itself (a statement about lax-functorial operations) stands.

**Consequences.**
- *The core is definable.* Sub(L; ; inv) ≅ Core(L) in every model where (×-out) is sound, so Conjecture C, which concerns definability, is false. As kernel rules, SUB-form, SUB-uni and SUB-η are derivable over the pullback. SUB-tail needs one new inv clause, (MIX-refl) (§1.6). Semantically, T-init-grpd (§3.1) and S43(b)'s use of L^≃ have the core without SUB.
- *What SUB still provides.* The other profiles: the k-core Sub(L; [], …, []; inv) for k ≥ 2 (behind `grpd_k`), the p-low core behind `linv_p`, and profiles with other marks. The cellwise argument gives the k-core as the pullback of η along the "k-pseudo" cotensor (maps X ⊗ I → Z inverting a ⊗ e for dim a ≥ k), but that cotensor is not a kernel former: the gap mark is all-or-nothing (the referee's item (e) found no construction from limits, cotensors, ⊗, residuals, × and function sets). With initial algebras, the graded cotensor and both kinds of core are definable in the semantics. What dropping SUB would cost as rules is in §1.8.
- *Point-indexed localisation becomes available.* The kernel localises at a family w : W → [I, E]^♮ (spec §9.7, a pushout of E ← W × I → W × J). The family a ↦ a ⊗ e indexed by Core([Dʲ, Y]) lands in the marked cotensor, because its index is a groupoid. So the localisation of Y ⊗ I at {a ⊗ e : dim a < k}, which the researcher response's construction needs, is a kernel term once the core is.

### 1.5 The researcher response (2026-12-22) and what it leaves

The response (`conjectures/answered/groupoid-core-definability-analysis-2026-12-22.md`, with `…-check-2026-12-22.py`) proposes, for each k, P_k Y := Y ×_{[I, L_k Y]} L_k Y, where L_k Y localises Y ⊗ I at S_k = {a ⊗ e : a a cell of dimension < k} and the right leg is the constant-arrow map. Verification:
- *The check script* runs clean (`python3 -I`, assertions on): 390 labelled preorders, and the full category on sets of sizes 0–3 (60 arrows, 10 isomorphisms, 8 with only a right inverse, 11 with only a left inverse, 57 retained by the point labels).
- *Exact test (2)* (h lifts iff q(h(a) ⊗ e) is invertible for every cell a of W) is the same mono argument as Theorem P step 1, with the localisation W ⊗ I → W at all a ⊗ e in place of C1′; it checks.
- *Expressibility in the kernel.* As stated, no: the response localises "at a set of cells", the image on points of [Dʲ, Y] → [Dʲ⁺¹, Y ⊗ I]. The kernel localises only at families indexed by an object through the marked cotensor, and indexing by [Dʲ, Y] itself also inverts the naturality cells at its 1-cells (for k = 1 this gives Y ⊗ J ≃ Y and P = Y). Our outbox prompt's item 6 ("localisation at a set of cells") was looser than the kernel. After Theorem P, the index Core([Dʲ, Y]) repairs this (§1.4), so P_k is a kernel term.
- *For k = 1* the response's theorem (P_1 is the core for (∞,1)-categories, and for some suspensions and products) is superseded by Theorem P, which holds for every Y. Its (∞,1) proof was read, not independently re-checked.
- *For k ≥ 2* the response reduces "P_k Y = c_{k−1}Y for all Y" to a reflection statement: for n ≥ k and a : Dⁿ → Y whose faces of dimension ≥ k are invertible, q(a ⊗ e) invertible in L_k Y implies a invertible. It proves it for (∞,1)-categories at k = 1, at suspensions (Σ B, k) ↔ (B, k − 1) and at products of B^n M, and shows its suspension detector cannot handle split monos. The [counterexample](conjectures/answered/wide-invertible-subobjects-reflection-2026-12-22.md) uses the walking adjunction at k = 2. The triangle gives a split mono between tensor-invertible objects after taking mates, forcing the mixed unit cell to be invertible. Suspension gives the higher cases.
- *The suggested invariant* (prompt Q1's example) is refuted, correctly: P_1(I) is two points, and a FULL construction (labels in the residual of maps Y → I) gives the strongly connected components, both in fragments that have a point over every point but are not lax-functorial. Theorem P refutes it too.

**S64(c⁗)(vi), 2026-12-22.** The [image construction](conjectures/answered/wide-invertible-subobjects-analysis-2026-12-22.md) gives the k-core as the least subobject of Y containing the evaluations of all globes below k. A positive signature over Y supplies this image by comparing the two projections of the kernel pair over Y. Indexing admissible globes by the natural numbers gives the other invertibility profiles and the graded pseudo cotensors. This answers the semantic definability question. Deriving the kernel mark rules is the separate item S64(c⁗)(v); verification in §1.7, the SUB comparison in §1.8.

### 1.6 The core's SUB rules as kernel derivations (ledger S64(c⁗)(v)) [sketch; independent check CORRECT WITH FIXES, applied]

*Added 2026-12-22.* Core(Y) := lim(Y →^{η} (Y ⊗ I)/I ←^{j} I\ᵐ(Y ⊗ I)), the **all-marked** limit over the cospan (the pullback, chapter 6 §6.5; the unmarked lim is the lax pullback, for which Theorem P fails), ι := pr₁. Chapter 8 supplies the pieces used below: the rows (×-out) and marked evaluation, the gap-mark clauses including (MIX-intro), and e^m, κ and the swap of ×. Profile (; inv), so n = 0.

**Auxiliary terms.**
- *j.* e^m : (I, I\ᵐZ ▸ Z) is marked by (GB-evm). The (×-out) cut gives I × I\ᵐZ → Z. Precompose the swap and κ_{I\ᵐZ, I}, then curry on the right: j : I\ᵐZ → Z/I.
- *Marked multimap from a W-side mark.* For t : (W, I ▸ Z) with mix(W|I), let t̂ : W × I → Z be its (×-out) map and t♭ := t̂ ∘ swap ∘ κ_{I,W} : (I, W ▸ Z). It is marked by the (×-out) row itself (r(x) = x ∘ κ lands in the marked multimaps). Then j ∘ λ^m(t♭) ≅ curry(t), an invertible cell, assembled from the marked-evaluation row's ε, (×-out) uniqueness at n = 1 (to move the hat past a cut), naturality of κ (κ ∘ (g, 1) ≅ (g × 1) ∘ κ, from ×'s uni), t̂ ∘ κ_{W,I} ≅ t and swap ∘ swap ≅ 1.

**(SUB-form)** is the term. **(SUB-uni)** at level 0, premise Γ, X, α : a generic level-1 cell of 𝒦(X, W) ⊢ (h ∘ α) inv:
1. Put t := m ∘ (h, 1_I) : (W, I ▸ Y ⊗ I). (MIX-intro) for t asks, for generic a : (X, ⟦D¹⟧ ▸ W) and b : (⟦D¹⟧, X′ ▸ I), for inverse data for the generating square sq(t; a, b), the Gray interchanger of h ∘ a with b. h ∘ a is inv by the premise at α := a. The inverse is the interchanger of (h ∘ a)⁻ˡ with b, pasted with the whiskered λ_{h∘a} and ρ_{h∘a}. The pasting identities are L coherences: the interchanger is functorial in its first argument and is the identity at an identity. Their side conditions are checked on paper only. So t mix(W|I).
2. g := λ^m(t♭) : W → I\ᵐ(Y ⊗ I), with j ∘ g ≅ curry(t) = η ∘ h.
3. ⟨h⟩ := the pullback's tupling of (h, g, that cell). ε_h : ι ∘ ⟨h⟩ ⇒ h is its uni cell, inv. ∎

**(higher)** goes the same way with (MIX-intro) on the block (W, ⟦Dᵏ⟧ | I).

**(SUB-η)** for f : W → Core(Y). The two maps ⟨ι ∘ f⟩ and f agree on pr₁. On pr₂, g and pr₂ ∘ f both satisfy j ∘ – ≅ η ∘ ι ∘ f, so there is an **invertible** cell between j ∘ g and j ∘ pr₂ ∘ f. It comes from an invertible cell g ⇒ pr₂ ∘ f because the (×-out) row is an equivalence. That needs one clause the spec lacks, (MIX-iso): an inv cell between gap-marked multimaps is gap-marked. (MIX-iso) is sound, because the marked multimaps are a union of components of all multimaps (Theorem P step 1). It is restricted to inv cells: the *cells* clause says marked endpoints do not make a cell marked. The pullback's uni then assembles η_f from the two leg cells and the compatibility cell between the cone cells. ∎

**(SUB-tail)**, that every cell θ of level ≥ 1 into Core(Y) is `inv`, does not follow from the present clauses. This is argued, not proved by a countermodel. The source clause, (OBJ-k) and (GRPD-intro) need `grpd_1`, which is defined over the core, so using them is circular: SUB-uni at 1_{Core Y} has SUB-tail as its premise. (a′), C1′ and A1 are forward clauses on comparison maps. The *cells* clause introduces marks and never eliminates them. The argument of Theorem P needs two things the mark judgment lacks: going from a gap mark to the invertibility of the cells it inverts, and transporting the mark along the cone cell η ∘ ι ≅ j ∘ pr₂. The second is (MIX-iso). For the first, the targeted form is a whisker clause in the style of SUB-mark's term hook:
```
(MIX-refl)   Γ ⊢ f : W → Y,   Γ ⊢ m ∘ (f, 1_I) mix(W|I)   ⟹   f ∘ θ inv   for every cell θ of level ≥ 1 into W
```
*Soundness.* By Theorem P step 3 for globes. For a cell c of 𝒦(X, Y) with X general, the component of c ⊗ e at a cell x of X is c_x ⊗ e. So c_x is inv for every x, and c is inv by the converse of Lemma L. The clause is also sound in strict Gray Cat_ω (suspension is still the cylinder modulo its ends) and holds vacuously in cartesian models.
*Decidability.* The premise is a gap mark on a named multimap, decided by chapter 8's clauses. The clause fires only on whiskers f ∘ θ, so it does not regress through (Y ⊗ I) ⊗ I. (An earlier form, "c ⊗ e inv ⟹ c inv", was not syntax-directed for exactly that reason.)
With (MIX-refl) and (MIX-iso), SUB-tail at Core(Y) follows. ι ∘ θ = pr₁ ∘ θ is inv because m ∘ (ι, 1_I) is marked: it is isomorphic, by the cone cell and (MIX-iso), to the κ-cut of the marked uncurrying of pr₂. pr₂ ∘ θ is inv by the η-conjugation of the \ᵐ instance with (LAM-inv) and reflection through κ (C1′). Both are needed at every level k directly; no genericity argument is involved.

**What it would cost.** Two new clauses, (MIX-refl) and (MIX-iso), for one SUB instance. Proposition W makes primitive SUB sound in the strict Cat_ω and locally posetal models. Core(Y) is the core only where (×-out) is sound. §1.8 compares this with keeping SUB.

The Agda check needs gap marks, \ᵐ and (×-out) in the binder kernel. S26j (KERN) has done unary multimaps, cells, presupposition and nullary multimaps. Gap marks exist only over the abstract 1-truncated interfaces `Gray/Biclosed/ProdMarked` and `MixIntro`. The encoding is owned by this thread (assigned 2026-12-22).

### 1.7 The response to `wide-invertible-subobjects` (2026-12-22) [verified at argument level; independent check done]

Files: `conjectures/answered/wide-invertible-subobjects-{prompt,analysis,reflection}-2026-12-22.md` and `…-check-2026-12-22.py`. The script runs clean: prism boundaries, vertical composition and both whiskerings agree. Independent referee, item by item:
- **The image construction (§1): CORRECT WITH FIXES.** Im_B(v) is the initial model, over a fixed base B, of a constructor s : A → X over B (through v) and an invertible cell r : pr₁ ≃ pr₂ in the slice over B on X ×_B X. Its models are exactly the monos into B through which v factors. Pulling r back along (a, b) gives a homotopy between the projections of F × F, F = Map_{/B}(T, X), so F is empty or contractible, for every T. So the initial model is the image. Strong versus lax model morphisms do not matter over B. Statement (1) holds: a mono C → B through which v factors, with every globe of C lifting to A, is Im_B(v), because globes detect equivalences. Fix: the initial model's existence comes from the small object argument for the codiagonals T ⊔ T → T at globes (HTT 5.5.5.7), not from an Adámek chain.
- **Is the image signature a kernel INIT instance?** In the spec, **yes**. It is the (−1)-truncation in the slice over B. The kernel already has the unbased form: ‖A‖₋₁ = μ(X grpd₁, g : A → X, sq : π₁ ⇒ π₂ over X × X), a cell constructor whose source is a finite limit of the sort. That is spec §9.3's cell-variable clause, and Agda `Binder/TruncInit` checks it. Over a base, §9.3 admits sorts X → B with "operations into X taken over B", and X ×_B X is a finite-limit source. The one reading to make explicit: a **cell** operation into a based sort carries a companion cell one level up (p ∘ r ≅ the pullback's cone cell), just as a map operation into a based sort carries its companion. In the **Agda binder kernel, not yet**. `Binder/Init`'s `basedOK` admits only map operations into based sorts, and `Binder/TruncInit`'s limit sources are unbased, with arguments that are sorts, X-free terms or identities, not the structure map p. Extending it is ledger S64(c⁗)(vii).
- **The k-core, formula (2): CORRECT.** c_{k−1}Y = Im_Y(∐_{j<k} M(Dʲ, Y) × Dʲ → Y), with M(A, B) := K(B^A) ≃ Map(A, B) built from Theorem P's core K and the cartesian exponential. Each summand is an (∞, j)-category with j < k. Globes below k lift through (b, id). Globes of dimension ≥ k are invertible, hence degenerate along Dⁿ → D^{k−1}, and lift by precomposition. Using D^{k−1} alone also works.
- **The reflection statement fails for every k ≥ 2: CORRECT.** At the walking adjunction, every map A ⊗ I → Z that inverts the object bridges and the squares at f and u also inverts η ⊗ e and ε ⊗ e. The two endpoint adjunction structures on the same f, u are related by mixed 3-cells t, s. The triangle identities make D tensor-invertible. A split mono between tensor-invertible objects is an iso. Suspension extends this to all k ≥ 2. So the candidate P_k of §1.5 is not the k-core. The in-house test case of §1.5 was the right place to look.
- **§3–§6 (globes over ℕ, variable mapping spaces, point tests, every profile Y_S by (4)–(5), graded cotensors): plausible.** §6's Segal and completeness argument for the graded pseudo cotensor is sketchy. **§7 (S is definable iff Y_S is) holds.** Everything inherits §1's legitimacy point, which the kernel settles as above.

So, in the (∞,ω) reading, **every SUB profile with `inv` marks is definable from the kernel's other formers**: the core, every k-core, every p-low core, and Y_S for every definable S. Profiles with other marks (ps, user schemes) are not covered.

### 1.8 Should SUB be dropped? [density and collapse settled; design in §1.9]

Semantically SUB adds no new objects: each of its inv instances is equivalent to a term without it (§1.4, §1.7). As **rules**, the image terms Y_S := Im_Y(G_S(Y) ×_N U → Y) and the k-core of (2) give:
- *SUB-form:* the term. Derived.
- *SUB-η and (higher):* from monicity. r supplies the invertible cell between two lifts, and INIT's higher clauses carry it up. Derivable.
- *SUB-uni:* the image argument needs (D). The comparison in (C) follows from strong initiality and localisation.
- *SUB-tail / SUB-mark:* no clause concludes that cells into Y_S are inv at the levels in S. For the k-core, BREP-mark's carrier mark would give it: declare X : ⋆^{grpd_k} in the image signature. The image is unchanged, because (∞, k−1)-categories are reflective and closed under limits and filtered colimits. But that is the primitive `grpd_k` carrier atom that S78(a3) plans to replace with SUB data, so it is circular once SUB is gone. Otherwise one needs a T-init-style clause for images: "cells of level in S into Im_Y(v) are inv when v's source has that property". For p-low cores and general S no clause exists.
- *The base case:* every Y_S uses K (through M), so (MIX-refl) and (MIX-iso) of §1.6 come too.

**Why SUB-uni needs (D) and (C).** Given h : W → Y with SUB's premises, the response's argument runs in three steps:
1. W → Im_W(ev_W), where ev_W : ∐ₙ M(Dⁿ, W) × Dⁿ → W is the internal family of all globes of W (indexed over N by the globe family U). This step is (D).
2. Im_W(ev_W) → h*Y_S, by the recursor. Its constructor s needs every globe of W, pushed forward by h, to land in G_S(Y). Pushing a globe forward is M(Dⁿ, h). That the result passes the test (4) is the invertibility of h on cells of dimension in S, which is SUB's premise. But (4) tests invertibility as "the fibre of σ_j^* is inhabited", and for the k-core of (2) a globe of dimension ≥ k must factor through D^{k−1}. Converting an inv judgment into a factorisation through the collapse is (C).
3. Composition with the projection h*Y_S → Y_S.

The two principles:
```
(D)  density     for every W, the structure map Im_W(ev_W) → W is inv
(C)  collapse    an inv n-cell a : Dⁿ → W (n ≥ 1) factors through σ_n : Dⁿ → Dⁿ⁻¹,
                 with an invertible comparison cell, uniquely up to cells
```

**(D) is independent of the six formers** (S64(c⁗)(viii), 2026-12-22, [analysis §§2–6](conjectures/answered/globe-density-derivability-analysis-2026-12-22.md)). It holds in the coinductive ambient by §1.7 with C = W. For a countermodel equip each object with a replete class of distinguished arrows containing equivalences and closed under composition. Maps preserve the class. The tensor distinguishes the class generated by the pure distinguished arrows, while a residual restricts to preserving functors and distinguishes transformations componentwise. All six formers lift. The internal globe family sees all cells, but its image has only equivalences distinguished. In particular the interval with its edge distinguished admits no section of the image map. Even the lift for the k-core image fails for k = 2 at the identity of that interval.

The exact extra rule is detection of monos by the internal family. A mono into W admitting a lift of ev_W is an equivalence. Apply this to the image for (D). Conversely, use the image recursor into the mono and precompose with the inverse from (D). Monicity supplies the other inverse comparison. This requires only the canonical comparison clause on Im_W(ev_W) → W. Full Θ-density is more than the proof uses.

**(C) is derivable with the stated comparison** ([analysis §1](conjectures/answered/globe-density-derivability-analysis-2026-12-22.md)). For a globe a with invertible principal cell u : x → y and source face s, compare (a s)σ_n with a as maps out of the free globe. Their strong generator comparisons are identities below the last pair, 1_x and u at that pair, and the unit square at the principal cell. INIT-J2 gives the invertible comparison of maps. For i : Dⁿ → E_n localising the principal cell, σ_n extends to q : E_n → Dⁿ⁻¹. The face law and the comparison for a = i show that i s is inverse to q by localisation uniqueness. This proves contractibility of the entire factorisation space. Literal equality to an identity in a strict model is a different condition.

**Comparison with worked examples.**

*Example 1: the coreflection into `grpd_2` objects, c_1Y, at h : G → Y with G `grpd_2`.*
- With SUB: c_1Y := Sub(Y; []; inv). ⟨h⟩ by SUB-uni. The tail premise "h ∘ α inv for a generic level-2 cell α of 𝒦(X, G)" is discharged by (OBJ-2) and whiskering. One rule application, Agda-checked syntax (`Binder/Sub`).
- Without SUB: c_1Y := Im_Y(M(D¹, Y) × D¹ → Y), with M(D¹, Y) := K(Y^{D¹}) and K the pullback of §1.4. The steps are:
  - d : G → Im_G(ev_G) by (D);
  - for each n, a map M(Dⁿ, G) × Dⁿ → h*c_1Y over G. For n ≤ 1 this is M(Dⁿ, h). For n ≥ 2 the globe is inv (G `grpd_2`), so it factors through D¹ by (C), and then M(D¹, h);
  - the r constructor of h*c_1Y by pullback of c_1Y's r;
  - the recursor, composition with d, and projection;
  - SUB-tail for c_1Y by the carrier mark or a new image clause, and K's own SUB-tail by (MIX-refl) and (MIX-iso).
  The extra rules for this route are (D), (MIX-refl), (MIX-iso) and an image mark clause.

*Example 2: `linv_p`, the p-low core, at p = 1: Sub(Y; [inv]; ∅).*
- With SUB: one instance, premise a generic 1-cell at a point.
- Without SUB: Y_S with S = {1} needs the full §3–§4 machinery: N, U, the variable mapping space (3), the point test (4) as nested FULL instances over the fibres of σ_1^*, and the image. SUB-uni needs (D) and uses the derived (C) to turn the premise into the point test. SUB-mark has no clause at all. In Agda it would need the marked limit heads and based cell operations of (vii) before anything else.

**Verdict (revised 2026-12-22, §1.9).** "SUB cannot be removed for free" does not settle the design. Narrowing it, or replacing it with a density clause, is compared on its own merits in §1.9.

### 1.9 Narrowing or replacing SUB [design comparison, 2026-12-22; independently checked, CORRECT WITH FIXES, fixes applied]

The facts this rests on, with their status:
- (D) is independent of the six formers; the decorated model refutes it (§1.8; [verified](archive/reviews/globe-density-response-2026-12-22.md), at argument level). Whether DESC and DESC-tr hold in that model is open (S64(c⁗)(ix)(a)). Everything below that says "strengthening" depends on the decorated model being a model of the whole kernel. If it is not, (D) may be derivable from the kernel, and the strengthening disappears.
- (C) is derivable (verified).
- The decorated model satisfies SUB's inv instances, at argument level and for the six formers with SUB: there Sub(L; π) is the underlying wide sub-object with the restricted class of arrows (review §5.1). So SUB does not prove (D).
- The core gets SUB's rules from Theorem P's term without (D), because j is mono (§1.4, §1.6). The derivation needs (MIX-refl) and (MIX-iso).
- Every SUB instance in the notes and spec has an inv profile. A grep for `Sub(` finds only Sub(L; ; ∅), the core, Sub(L; [inv]; ∅), Sub(L; [], [inv]; ∅), the k-cores and the p-low cores. The objects `grpd_k` and `linv_p` are defined over the k-core and the p-low core.

**Lemma (image k-cores force density on (k−1)-categories; semantic).** Let k ≥ 2, and suppose the image term c_{k−1}Y := Im_Y(∐_{j<k} M(Dʲ, Y) × Dʲ → Y) satisfies SUB-uni with the tail premise read semantically: "the cells of level ≥ k of 𝒦(X, W) are invertible". Then (D) holds at every W in Cat_{k−1}.

Proof. Take h = 1_W. The lift s : W → c_{k−1}W has ι s ≅ 1_W. From ι s ι ≅ ι and ι mono, s ι ≅ 1, so ι is an equivalence. The low globes are a summand of ev_W, so the image recursor gives c_{k−1}W → Im_W(ev_W) over W. Both maps are monos into W, so Im_W(ev_W) → W is an equivalence. The decorated interval I^♯ is a 1-category and fails (D).

*Scope.*
- **Semantic only.** Under S78, `(W : ⋆)^{grpd_k}` is the datum s_W : W → W^{≃k}. If the k-core is the image term, that datum already is the section, so the kernel-level instance at h = 1_W is trivial, and I^♯ carries no such datum. A kernel-level strengthening needs a derivable sequent that fails in the decorated model, for instance the tail premise derived at I^♯ without a datum. Whether one exists is open (S64(c⁗)(ix)(d)). Short of that, the Lemma may only show that the datum and Cat_{k−1} come apart in that model (the adequacy claim of `grpd-datum.md` §5).
- **Only for profiles that allow non-invertible 1-cells (1 ∉ S).** If 1 ∈ S (the core and every p-low core, the profiles behind `linv_p`), the image is (V Y_S)^♭. All its arrows are invertible, so it carries the full class, which is SUB's reading there, and lifts preserve the class trivially. The decorated model does not obstruct the image definition of the p-low cores. **Update 2026-12-22:** decorating p-cells instead of arrows does obstruct it. At W = Dᵖ ⊔_{∂Dᵖ} ⊤ with its p-cell distinguished, 1_W does not lift to the image (`reviews/invertibility-cores-prompt-2026-12-22.md` §2, argument level). So the image formula does not give the p-low cores SUB's rules without (D) either (S64(c⁗)(ix)(e)). Other terms are open.
- **Only for the image formula.** Another term might give the k-core with SUB's rule (review §5.2; S64(c⁗)(ix)(b)). For k = 2 it cannot be built from equalisers, [I, –]^♮ → [I, –] and full sub-objects by base change, composition and limits (`reviews/invertibility-cores-prompt-2026-12-22.md` §3).

**Consequence.** A narrowing that keeps every model of SUB must not define the k-cores (k ≥ 2), or any profile with 1 ∉ S, as image terms. Other terms for them are open. The core can become a defined term (Theorem P). The p-low cores cannot as globe images either (update above); other terms are open ((ix)(e)).

**The candidates.**

| | primitive | derived | models kept | new mark clauses |
|---|---|---|---|---|
| **S** (now) | SUB on any closed profile: SUB-form, -mark, -tail, -uni, (higher), -η, with closure certificates (§3.9) for its marks and the term hook | the core's universal property among `grpd_1` sources; `grpd_k`, `linv_p` data | all models of SUB | none |
| **S_inv** | SUB on inv profiles π = (S ⊆ {1..n}; τ): the same six rules. SUB-mark and SUB-tail read as one clause, "a cell at a level in S is inv" (domain ⊤ below n, any domain in the tail) | as S | all models of SUB | none |
| **S_used** | SUB on the two families in use only: the k-cores ([], …, []; inv) and the p-low cores ([inv]^p; ∅). The side condition is one number and a choice of family | as S | all models of SUB (a restriction loses no model) | none |
| **S_inv⁻** | S_inv (or S_used) without the core | the core as K(L) (Theorem P), with its rules derived (§1.6) | all models of SUB, if (MIX-refl) and (MIX-iso) hold there (unchecked) | (MIX-refl), (MIX-iso) |
| **DENS** | (DENS): the structure map Im_W(ev_W) → W is inv. Semantically equivalent to rule (4), "monos are detected by the internal globe family" (the kernel has no mono judgment) | every inv profile as its image term Y_S; SUB-uni from (DENS) and the derived (C); SUB-η and (higher) from monicity; the core from Theorem P | the coinductive ambient (other models unchecked). **Excludes the decorated model**, if that model is one of the whole kernel ((ix)(a)) | (IMG-mark), (MIX-refl), (MIX-iso), plus mark clauses for globes and for products and coproducts (below) |

**(IMG-mark).** "A cell α at a level in S into Im_Y(v) is inv when v ∘ β is inv for a generic β of the source at that level". This is the relative premise, in the shape of SUB-uni's. The absolute premise ("the source's cells at that level are inv") fails for profiles that are not upward closed: for S = {1} the source contains Dⁿ, n ≥ 2, whose 1-cells are not inv. To discharge the premise even for the k-cores one needs clauses saying that Dʲ is in Cat_j, and clauses for products and coproducts.
- *Soundness:* plausible, via the small-object (codiagonal) description of images, which shows the image generated under composition and whiskering, both of which preserve inv. Not shown.
- *Needed:* no derivation from (DENS) is visible; deriving it meets the comprehension it would replace.

**What each proves and loses.**
- *S → S_inv* loses only profiles with marks other than inv, of which none is used and none is known to be definable. It drops SUB's use of closure certificates; they stay in §3.9 for schemes. Standard 4 makes the general version the default, so this narrowing needs the judgment that unused generality costs more than it gives. The evidence is only that the generality is unused, not that it is wrong.
- *S_inv → S_used* further loses inv profiles outside the two families (for example S = {2}, inv at level 2 only), also unused. It makes the side condition a number. The same standard-4 caveat applies, more strongly.
- *→ S_inv⁻* removes the core instance, the most used one, for two gap-mark clauses. These clauses also serve this thread's gap-mark encoding (§1.6), so the trade may cost nothing if they are adopted for that.
- *S → DENS* removes a binding former and its six rules. It adds (DENS) and the mark clauses above. It proves (D), which SUB does not, so it excludes every model of SUB in which arrows carry structure beyond their globes, if such a model satisfies the whole kernel.
  - It costs proof length: each SUB-uni becomes a derivation (§1.8 Example 1), written once per kind of profile as a derived rule.
  - S78(a3)'s Option A puts Sub(X; π) into INIT's target and cone-target conditions. Under DENS those become image terms inside INIT's own target conditions, which is a nesting INIT does not yet support.
  - In Agda it needs the image signature (S64(c⁗)(vii) steps 3–4) first.

**Fit with standard 5.**
- S, S_inv and S_used are a comprehension binder with a universal property witnessed by cells. That is the shape of FULL and of the published CaTT variants with limits.
- (DENS) is an inv clause on a canonical term. Syntactically it is the class of C1′ (× as the localisation of ⊗), which is already in the kernel and also excludes a model (the strict Gray model, §1.4). But its term is far larger: N, U, M, an image, and based cell operations.
- (IMG-mark) is T-init/T-lim-shaped.
- (MIX-refl) and (MIX-iso) are decidable gap-mark clauses (§1.6).
- No candidate needs a universe.

**Worked examples.**
1. *c_1Y at h : G → Y, G `grpd_2`.*
   - S, S_inv and S_used: one SUB-uni application; S_inv⁻ the same.
   - DENS: the §1.8 route, with (DENS) supplying d : G → Im_G(ev_G) and (IMG-mark) the tail. The (IMG-mark) premise v ∘ β inv at level ≥ 2 needs D¹'s cells above level 1 to be identities-up-to-inv (the globe clause).
2. *The core of L, at h : G → L with G `grpd_1`.*
   - S, S_inv and S_used: one rule.
   - S_inv⁻ and DENS: K(L) with ⟨h⟩ from the all-marked pullback (§1.6). This needs (×-out) uniqueness and κ naturality, and (MIX-refl) for the tail.
3. *The decorated interval I^♯, its edge distinguished.*
   - S, S_inv, S_used and S_inv⁻: consistent with it. Its core is its underlying space; its 2-core is I^♯ itself with its class.
   - DENS: refutes it, since (DENS) at W = I^♯ asks for a section of I^♭ → I^♯.
   - Whether that matters depends on whether such models are wanted. They are a form of marked semantics, as in complicial sets, where a marking is structure on cells. (ix)(a) tells whether the kernel already excludes them.
4. *`linv_1`, the p-low core at p = 1.*
   - S, S_inv and S_used: one instance.
   - DENS: Y_{{1}} by the point test over σ_1^*, with (IMG-mark) in the relative form.
   - Its image term is obstructed once p-cells are decorated (§1.9 scope, update 2026-12-22). A defined term with no strengthening would have to be another term.

**Where the evidence points.**
- **S → S_inv, or S_used,** is strictly smaller and keeps every model. The only cost is generality that nothing uses; standard 4 has to be weighed against that.
- **S_inv⁻** (with the p-low cores too, if (ix)(e) succeeds) is worth taking together with the gap-mark encoding, if (MIX-refl) and (MIX-iso) are adopted there.
- **DENS** has the smallest primitive surface, in existing rule classes. Its costs are:
  - the strengthening, whose size waits on (ix)(a) and (ix)(d);
  - more mark clauses than first listed;
  - the INIT nesting in S78(a3).
- For the k-cores (k ≥ 2), the comparison is between keeping them primitive (S_inv, S_used) and DENS, unless (ix)(b) finds another term.

**Decision (2026-12-22): S_inv adopted.** Spec §6.9 and the kernel summary now restrict SUB's profiles to invertibility profiles. The reasons:
- it keeps every model of SUB;
- it drops SUB's use of closure certificates;
- it loses only generality nothing uses (no SUB instance with another mark was found);
- it can be undone.

S_inv was chosen over S_used because it stays general over invertibility profiles (standard 4). The Agda already encoded exactly this: `Binder/Sub.closedMs` accepts only sublists of [inv], and the comments say so. **S_inv⁻** (the core as Theorem P's term) was left open until the core's SUB rules were derived (§1.6); it is decided below.

**Decision (2026-12-22): S_inv⁻ not adopted.** The core stays an instance of SUB, Sub(L; ; inv). Theorem P stays a derived fact: the core is definable. The reasons, from the derivation in §1.6:
- *It removes no former.* SUB stays, because the k-cores (k ≥ 2) and the p-low cores are SUB instances that are not known to be definable as kernel terms (§1.9, Consequence; the cores line, S64(c⁗)(ix), is with external researchers). S_inv⁻ removes one instance of a schema that is uniform in the profile.
- *It adds rules.*
  - It adds two mark clauses, (MIX-refl) and (MIX-iso).
  - It adds an exception to SUB's side condition (every inv profile except (; inv)), which breaks the uniform profile.
  - The rules of the most used instance (the core, through which `grpd_1` is defined) would become a three-step derivation through chapter 8's (×-out), κ and \ᵐ, whose pasting side conditions are checked on paper only (§1.6, SUB-uni step 1). That moves `grpd_1` onto chapter 8, the one judgment form outside the published rule classes (ledger S84(a)(1)).
- *It gains no models.* Core(L) is the core exactly where (×-out) is sound, and the kernel already reads × that way, so the model class is unchanged.

*What would reopen it.* If every inv profile becomes a kernel term with its rules derived (candidate DENS, or a positive answer on the cores line), SUB as a former can go. The core's term is then the base case of that removal, and (MIX-refl) and (MIX-iso) come with it (§1.8). Until then, (MIX-refl) and (MIX-iso) have no consumer outside DENS. They stay open with DENS, owned by this thread (ledger S35).

**Proposed order.**
1. Settle (ix)(a), DESC in the decorated model, and (ix)(d), a kernel-level sequent that fails there.
2. If the decorated model is not a model of the kernel, or no kernel sequent separates it, DENS costs nothing in models. Then try to derive (D) from DESC.
3. Otherwise choose between S_inv/S_used (plus S_inv⁻) and DENS on whether non-globular arrow structure should be modelled. The comparison above is the record.
4. Meanwhile, attempt (ix)(b) and its analogue for the p-low cores: a term other than the globe image, which fails for both families (`reviews/invertibility-cores-prompt-2026-12-22.md`).

### 1.10 Descent in the decorated model [sketch, 2026-12-22, S64(c⁗)(ix)(a); independently checked, CORRECT WITH FIXES, fixes applied]

*The model* (globe-density answer §2): an object is (A, P), with A in Cat_ω and P a replete class of 1-cells of A that contains the equivalences and is closed under composition. Maps preserve the classes. Cells are the underlying cells between allowed maps, and invertibility is computed underneath. An equivalence in the model is an underlying equivalence that also reflects the classes. A limit distinguishes an arrow when every object-leg projection of it is distinguished. A colimit distinguishes the class generated by the images of the legs' classes. A cotensor or exponential distinguishes componentwise.

[**Withdrawn 2026-12-22, §1.17:** the walking triangle shows that the decorated model fails the restriction clause at lax arrows, so the claim fails for DESC₀/DESC_{k+1} read with R_μ; the consequence for (DENS) below falls with it.] **Claim.** DESC₀, DESC_{k+1}, DESC-univ and DESC-tr hold in the decorated model, given that they hold underneath. DESC-tr also needs the assumption stated in Step 5.

**Step 1: what CF-L means there.** Let p : (E, P_E) → (S, P_S).
- *The classes involved.* An arrow of [⟦D¹⟧, E]^♮ is distinguished when its components are. An arrow (u, v) : (e, f) → (e′, f′) of (p ↓ S)^♮ is distinguished when u ∈ P_E and v ∈ P_S; the projection to the cotensor adds only pu, which is already in P_S.
- *What ℓ^♮ must do.* r^♮ preserves classes. So CF-1's new content is that ℓ^♮ does, i.e. that the induced w : f_!e → f′_!e′ is in P_E. Write w = φ_w ∘ (lift of v). Then φ_w ≅ f′_!(φ_u).
- *Three conditions, together equivalent to ℓ^♮ preserving classes:*
  - **(L)** the cocartesian lift of every v ∈ P_S is in P_E;
  - **(F)** for u ∈ P_E, the fibre part φ_u of u = φ_u ∘ (lift of pu) is in P_E;
  - **(T)** transport f_! along *any* arrow f of S keeps distinguished fibre arrows distinguished.
- *The two directions.* (L) and (F) are the instances (1, v) and (u, 1) with f = 1 and f = pu. (T) is the instance (φ, 1) at (e, f) → (e′, f) for a fibre arrow φ. Conversely, w = f′_!(φ_u) ∘ lift is in P_E by (T), (F), (L) and closure.
- *(T) is needed.* Take E = [1] × [1] → [1], P_S = identities, P_E = {identities, φ} with φ the fibre arrow over 0. This satisfies (L) and (F), but ℓ^♮ sends (φ, 1) to (φ, f_!φ) with f_!φ ∉ P_E.
- *CF-hom and CF-wh add nothing.* An arrow of Hom_E(x, y) = T ×_{E×E} [⟦D¹⟧, E] is distinguished exactly when its T-component is, so the dual (L), (F) and (T) for p_{x,y} hold automatically. The CF-wh maps lie over T.
- Unit and counit impose only invertibility underneath.

So **a decorated cocartesian fibration is an underlying one with (L), (F) and (T).** The earlier attempted countermodel to DESC-univ (E = S = [2], with P_E missing the fibre arrow of a distinguished composite) violates (F).

**Step 2: DESC-univ (μ = all).** Let S = colim_Γ S_i, and let p be decorated-CF. The comparison colim (E ×_S S_i) → E is an equivalence underneath, so only the classes need comparing.
- P_S is the class generated by the legs, and every arrow of S is equivalent to a composite of piece arrows. Both follow from the answer's section argument applied to the wide generated sub-object, with repleteness. Equivalences of S that come from no piece (the circle's loop as a pseudo coequaliser) lift to equivalences, so they lie in the generated class.
- The generated class is contained in P_E, since the legs are class-preserving.
- Conversely, let u ∈ P_E lie over w = g_n ∘ … ∘ g_1, each g_m in the image of P_{S_{i_m}}. By (L) the lifts of the g_m are in P_E, and they lie over single pieces, so they are distinguished in E ×_S S_{i_m} (pullback class = both projections). By (F), φ_u ∈ P_E lies over an identity, so it is distinguished in any piece containing its base point.
- For the circle, the pullback class on the fibre F is P_E ∩ F, and the monodromy is a decorated equivalence.

**Step 3: DESC₀.** Glue the pieces underneath and give the total space the class generated by the legs.
- *(L):* a distinguished arrow of S is a composite of piece arrows. Its lift is the composite of the piece lifts, distinguished by (L) in the pieces.
- *(F):* a generated u is a composite of piece arrows u_m = φ_m ∘ lift. Moving the fibre parts past later lifts replaces φ_m by g_!φ_m, which is distinguished by the piece's (T) (and its (L) for the lift). So φ_u is a composite of distinguished arrows.
- *(T):* a fibre arrow of the glued total space is a composite of transported piece fibre arrows, by the same computation. Transport along an arrow of S decomposes into transports along piece arrows, which preserve classes by the pieces' (T). Along collage arrows the transversal maps of Desc^μ are class-preserving maps of the model.
- *Restriction recovers each piece's class:* the distinguished fibre arrows must agree wherever pieces overlap. They do, because Desc^μ's comparison along each marked arrow is marked `inv`, and in the model an equivalence reflects classes. This is where the transversal cocartesian structures and the comparisons enter.
- *Partially lax μ:* the collage arrows of S come from the factor (D¹)^♭ of the cylinder pieces, so they are not in P_S, and (L) says nothing about them.

**Step 4: DESC_{k+1}.** u and u′ are arbitrary objects of Fib(S), not glued ones. Step 2's argument does not use μ = all: P_S is generated by piece arrows, and every u ∈ P_E is φ_u ∘ lifts with each factor distinguished in a piece. So a map over S that is class-preserving on every piece preserves P_E. The glued maps of DESC_{k+1} are therefore class-preserving. Cells impose nothing.

**Step 5: DESC-tr.** Over a groupoid Y, P_Y is all arrows, and (L) and (T) are automatic because lifts are equivalences. P_E is then determined by the fibre classes via (F). *Assumption:* the decorated ‖Y‖_{n+1} (an INIT instance with a cell constructor) has the base's underlying object. The answer's §4 warns that decorated initial algebras need not be computed underneath, so this needs an argument. Given it, descent along Y → ‖Y‖_{n+1} is computed underneath, with the fibre classes carried along.

**Consequence (conditional).** If the claim holds, the decorated model satisfies the six formers and DESC. The review covers INIT, FULL, localisation and SUB's inv instances. Before saying that (D) and (DENS) are independent of the *kernel*, these remain to be checked in the model:
- BREP's cone targets beyond INIT, its higher clauses (C1)–(C4), and BREP-mark;
- C1′ (plausibly the answer's mixed-localisation argument, to be cited), A1 and (a′);
- the gap-mark clauses, and chapter 8's multimap judgment with the admissibility of (GB-cut) and (GB-dcut);
- (T-init) and (O-pd), which are subject to the same question about the underlying μΔ as in Step 5;
- the per-scheme h-level closure certificates: (T-hom), (T-hom⁻), (O-colim), (O-init-g) and the others;
- (COH) and the evidence layer. These are plausibly fine, since cells and invertibility are computed underneath, but this is unstated.

If all of these hold, kernel + SUB cannot derive (DENS), since the model satisfies the first and refutes the second. Then DENS (§1.9) is a genuine strengthening at kernel level, independently of (ix)(d).

### 1.11 Gap marks in the binder kernel [design plan, 2026-12-22, revised the same day; S64(c⁗)(v) and S40(j)'s gap-mark part]

*Revision.* A first version of this plan read gap marks on unary maps only. It was dropped because binary multimaps already exist in the binder kernel as maps out of the list former (`Binder/BrepMM`, the thread "Settle chapter 8's multimap judgment"):
- (A, W ▸ B) is a kernel 1-cell from the list of A and W into B;
- planar substitution at a slot is the former's act;
- A\C and C/A are the residual BREP instances, with legs e^ℓ, e^r (`Binder/BrepGB`);
- cells between multimaps are kernel cells between such maps.

That thread is adding the slot-action coherence and Λ/β/η on cells for the residuals.

**The encoding.**
- **(G1) The mark.** A new `Mark` constructor carrying the gap position g (the number of inputs before the gap). It is read on a map from a list into B. With singleton blocks it is spec §8.1's mix(P|Q) at that gap.
- **(G2) \ᵐ.** The residual BREP instance with its single entry marked at gap |A|. So e^m is rsd's leg with that mark, and maps Φ → A\ᵐC are the multimaps (A, Φ ▸ C) carrying mix(A|Φ), by rsd's universal property at a marked entry.
- **(G3) The clauses** of spec §8.1, each a rule of the mark judgment on such maps:
  - *declared:* a marked context entry, which a substitution must certify;
  - *target:* graded, reading `linv_p`, `linv_q` and `grpd_{p+q}`;
  - *source:* every input of one of the two blocks is `grpd_1`;
  - *closure:* under the act at L, R, P or Q, where a cut into P enlarges the block;
  - *cells:* read on the cell;
  - *(MIX-intro):* with the generic square sq(t; a, b) built from the act and the probe comparison.
- **(G4) (×-out) and C1′.** The row (L, A × W, R ▸ Z) ≃ (L, A, W, R ▸ Z) with mix(A|W) through κ_{A,W}, with C1′ as an inv clause on the comparison.
- **(G5) (MIX-refl) and (MIX-iso)** of §1.6 as clauses.
  - The earlier unary reading suggested that (MIX-iso) is the higher clause of a mono at an inv cell.
  - In the binary reading the same argument applies, through \ᵐ. The marked maps into A\ᵐC are maps into a sub-object of A\C, so an inv cell between marked maps lifts uniquely.
  - Whether this is derivable from rsd's higher clauses at a marked entry is to be checked, not assumed.

**Needs from the binary side,** requested from that thread:
1. the act former at a marked map, for the closure clause;
2. the (×-out) row type, together with κ as a map from the list of A and W into A × W.

**Agda steps.**
1. The `Mark` constructor and its reading on list-sourced maps, with substitution stability.
2. \ᵐ as rsd with a marked entry.
3. The declared, source and closure clauses.
4. (MIX-intro).
5. (×-out) and C1′ as inv former marks.
6. (MIX-refl).
7. The derivation of the core's SUB rules, which decides S_inv⁻ (decided 2026-12-22 in §1.9: not adopted).

### 1.12 The partial answer on cores definability [2026-12-22, S64(c⁗)(ix)]

The partial response is filed as `conjectures/answered/invertibility-cores-definability-{prompt,analysis,descent}-2026-12-22.md`. It was independently checked in `archive/reviews/invertibility-cores-partial-response-2026-12-22.md`: all main claims are correct, the descent parts at sketch level. I re-derived the two claims below that change the design.

**The suspension-hom term Q_S.** Put H(A) := {(s, t)} ×_{ΣA×ΣA} [I, ΣA], the fixed-endpoint lax hom of the suspension. In the ambient, η_A : A ≃ H(A).
- In a fixed-degree decorated model, the residual's class is forced by the pure tensor marking: an r-cell of [I, Z] is distinguished iff its two vertex components are. In the pole fibre those components are identities, so H(A) = (VA)^♯.
- So H *sharpens*. Q_S(Y) := Y ×_{H(Y)} Im_{H(Y)}(H-evaluated admissible globes) is the S-core with the restricted class, in every fixed-degree model and for every S.
- Consequence: the decorated models of §1.8–1.10 refute particular formulas (P_S, §1.9's Lemma), never definability. §1.9's Lemma stands: it is about the image term.

**(R_S).** P_S has its lifting rule iff ℓ_W : W → L_S W factors through P_S(L_S W) for every W, given the globe-level property of the image. In the models, (R_S) is strictly weaker than density. It is a reformulation at one universal map per W, not a minimal principle (review D4).

**Descent.**
- *Degree one:* item 7 holds in the classifier convention. Decorated cocartesian fibrations are characterised by the pseudo comma comparison; the three conditions are §1.10's (L), (F) and (T). So density is independent of items 1–7 there. This confirms §1.10.
- *Degree r ≥ 2:* pseudo base change fails under the recursive comma reading. Take B = (BʳN)^♯ ⊔_⊤ (BʳN)^♯ and p the identity with the diagonal class: the class generated by the two pullbacks misses (1, 1).
- With §1.10's condition (L) in degree r (distinguished r-cells have distinguished lifts), that p is excluded. Whether descent holds for this strengthened definition is open. It is the item "descent with decorated p-cells, p ≥ 2" taken over on 2026-12-22.

**Is Q_S's rule provable? A candidate countermodel (mine, not checked).** Q_S works because a class concentrated in one degree is lost by the hom of a suspension. Consider instead:
- *Multi-degree decorated structures* M_{≥r}: replete, composition-closed classes Pₙ for every n ≥ r.
- The Gray tensor carries the class generated by x ⊗ y with x or y distinguished. This is Verity's stratified rule and Loubaton's marked Gray tensor.

Then:
- In ΣA, σ(c) = c ⊗ (edge), up to the collapse, is distinguished iff c is. Composites and whiskers of σ-cells are σ of composites in A, and invertible σ-cells are σ of invertible cells.
- The r-cell c of H(A) is distinguished iff its transpose sends principal ⊗ 0, ⊗ 1 and ⊗ edge to distinguished cells, that is iff σ(c) is. So **H(A) ≃ A as decorated objects**, and Q_S(Y) ≃ P_S(Y).
- The image of minimally decorated globes carries only invertible cells. So both P_S and Q_S fail at W = (Ḋʳ)^♯ for r ∉ S.
- *Test object (corrected 2026-12-22 by the prompt check):* Ḋʳ = Dʳ ⊔_∂ ⊤, not Dʳ. Its lower cells are identities and its higher cells invertible. Dʳ's own lower faces are not invertible, so it fails the S-test for the p-low cores.
- *Checked in house by the prompt's checker (sketch), for classes in every degree ≥ 1 (M_{≥1}):* items 1–6 look fine, and H(A) ≃ A, so Q_S = P_S fails for both families. Item 7 is open there. The r ≥ 2 base-change counterexample does not transfer, because hom fibrations carry degree-n marks in degree n − 1. If descent holds in M_{≥1}, Q_S's rule is unprovable.
- What is unchecked: that M_{≥1} (or M_{≥r}) interprets items 1–7.
  - The lax cotensor [K, Z] is no longer the underlying one. It keeps only the lax transformations that send x ⊗ k to a distinguished cell for distinguished k. Its universal property then holds by the generated-class argument, but I have not checked the other formers.
  - Descent is open there too.

*Update (§1.13): M_{≥1} interprets items 1–7 [withdrawn, §1.17] and refutes Q_S, but terms T_p, B_k and Im(D_S ⊔ Q_S) have their rules there, so it does not refute definability.*

**Where this leaves SUB.** Whether any term has a provable lifting rule is open. In the ambient, Q_S = P_S. M_{≥r} is a candidate structure in which Q_S fails. So the evidence does not make SUB definable with its rule, and S_inv stays (§1.9).
- If Q_S's rule were provable, the k-cores and p-low cores would be terms, and S_inv could shrink to the core. That would take nesting cost like DENS's (S78(a3)), plus the image's (DES) inverses.
- The question goes out as one general prompt, `archive/conjectures/answered/invertibility-cores-definability-r2-prompt-2026-12-22.md`. It leads with definability for all k and p, and asks about Q_S, M_{≥r}, strengthened descent and the minimal addition.

### 1.13 Round 2 of the cores question, and the detection rule as a primitive [2026-12-22, S64(c⁗)(ix)]

The partial response is filed as `conjectures/answered/invertibility-cores-definability-r2-{prompt,analysis,descent,factorisations,check}-2026-12-22.*`. It was independently checked in `archive/reviews/invertibility-cores-r2-response-2026-12-22.md`: PASS at sketch level, and the script runs. I re-checked the points that bear on the design.

**What is settled.**
- *Q2, negative* [withdrawn 2026-12-22, §1.17: M_{≥1} fails item 7]. M_{≥1} interprets items 1–7 (sketch), descent included under the recursive comma reading. In it H(A) ≃ A, so Q_S and its iterates are P_S = C^♭, and they fail at (BʳN)^♯. I checked the test: every cell at a level in S is an identity, and a lift of 1 through C^♭ would have to mark 1 ∈ N.
- *But no proposed structure refutes definability.* T_p and B_k have their lifting rules throughout M_{≥1}. Im(D_S ⊔ Q_S) works there and in every single-degree structure. So §1.12's candidate countermodel is closed: it refutes formulas, not definability.
- *Q3.* Descent holds in M_{≥1}. In a fixed degree r ≥ 2 the strengthened single-degree definition fails, and the fibre-part convention works.
- *Q4, partly.* (R_S) is not necessary. A sufficient addition is the detection rule (DET_d) of analysis §4, together with (A1) and (A2).

**Is (DET_d) a better primitive than SUB with S_inv? No.** Here is the comparison.
- *Size.* SUB is one comprehension binder with six rules, uniform in the profile. (DET_d) is one inv-clause schema per cut, whose premise is the factorisation of a mono through four test maps. It also needs (A2), a new mark clause (a converse of the whiskering lemma, close to (MIX-refl)'s converse of Lemma L), and (A1), possibly derivable but not shown. And it needs soundness (assumption 3) for each image term used. So it replaces one primitive by one primitive plus at least one new clause. That is not a reduction.
- *Infrastructure.* SUB needs nothing else. (DET_d) and the derived cores need the internal globe family U → N with its evaluation, images over a base (INIT with (DES) inverses, §1.9's (vii)(3)–(4), not encoded), the suspension hom H fibrewise over N, the factorisation objects J_n (cartesian exponentials and full sub-objects over spaces of arrows), and A_d. The core terms are images of four-summand coproducts. Deriving SUB-mark, -tail and the higher clause from them would be long kernel derivations, all through mark clauses.
- *What becomes derivable.* The k-cores and p-low cores as terms, which are the profiles the kernel uses (grpd_k and linv_p). Other S_inv profiles would still need their own detection schemes.
- *What it excludes.* (DET_d) is an extensionality principle of density type. It holds in every model considered, but if it is not derivable it cuts down the models of items 1–7 in an unknown way. SUB asserts only that cores exist, which holds in every model considered, and is local to each object.
- *Rule class (standard 5).* SUB is a comprehension binder like FULL. (DET_d) is an inv rule whose premise is a list of factorisations through a mono. That is a new rule shape with no published CaTT analogue.

So S_inv stays. (DET_d) would be preferable only if it, or some term's lifting rule, were *derivable* from items 1–7. Then SUB would be redundant for the cut profiles and could be dropped, which counts as an improvement on its own (Anthony, 2026-12-22).

**Round 3.** That derivability question is the one answer that would change the kernel. It is general: it covers all cuts and both families, and it is the same main question with the route now fixed by the new results. So it went out as `archive/conjectures/answered/invertibility-cores-definability-r3-prompt-2026-12-22.md` (checked, PR 1465; answered and filed, §1.14). It leads with the general question: is there a term with a provable lifting rule, or a structure in which none has one? Its second question asks whether (DET_d), with (A1) and (A2), is provable. The check also corrected one claim: density and *suspended* density imply (DET_d), but (R_S) does not, since (R_S) fails in M_{≥1}.
- A negative answer leaves the kernel unchanged.
- A positive answer makes SUB derivable for the profiles in use.

(A2) is not a separate open item. It is of the same kind as (MIX-refl), whose soundness is proved (`marks-soundness.md` §4.6), so it would be adopted with the gap-mark clauses if needed.

### 1.14 Round 3: which reading of descent the kernel states, and round 4 [2026-12-22, S64(c⁗)(ix)]

The response is filed as `conjectures/answered/invertibility-cores-definability-r3-{prompt,analysis,detection,gluing,invertibility,weights,check}-2026-12-22.*`. It was independently checked in `archive/reviews/invertibility-cores-r3-response-2026-12-22.md` (PASS WITH FIXES, argument level). The review's table says which claims depend on which reading of item 7. Fixes F1–F4 are carried here and in the round-4 prompt.

**What is settled (argument level).**
- *(A1) and (A2) are derivable* from items 1–6, so item 7 is not used. Both take absolute collapse as an input: the localisation of X ⊗ Dᵐ at its top cells is X ⊗ σ_m (F1). Both read item 4 at groupoid-parametrised generic points (F2). (A1)'s J_f needs no disjunction for invertible f (F2). In the kernel, collapse is §1.8's derivable collapse up to invertible comparison, and item 4 is FULL, whose premises are generic in context. So §1.13's objection that (DET_d) "also needs (A2), a new mark clause" is withdrawn. (A2) is now a theorem of the language, not a clause to be adopted with the gap marks.
- *Gluing lemma.* A monic cocartesian fibration through which the internal globe evaluation factors is an equivalence. This holds under either reading, for maps that are fibrations in that reading. It uses item 4 for (−2)-truncation.
- *Fibre-part reading.* If fibrations must also satisfy the fibre-part condition on decorations, then (DET_d) is neither derivable nor necessary for any d. This is shown by a one-sided-tensor structure, where item 7 is a sketched transfer (F4). Terms for both families still exist there.
- *Bare reading.* In every lattice-weight model, descent for every map passing the bare comma criterion forces (DET_d) and both lifting rules. This restricts a class of models (F3). The class has free per-cell weights, join-preserving degree maps a_n, the stated residual formula, and an ordinary ambient with globe detection. A bare-reading countermodel has to break one of these four features. M_{≥1}, the fixed-degree structures and the one-sided case all lie in the class.
- *Low cuts, bare reading.* Suppose a mono receives the low-admissible evaluation and satisfies the boundary lifting condition. Then it receives every passing map. A finite initial-algebra term meets both hypotheses. Its soundness is open.
- Q1 is open under both readings.

**1. Which reading does our DESC state? The bare one.** Spec §9.2 defines Fib(X) by CF-L alone, with three clauses:
- (CF-1): ℓ^♮ is left adjoint to [⟦D¹⟧, E]^♮ → (p ↓ X)^♮, with invertible unit and `inv` counit;
- (CF-hom): fibred homs over arbitrary generalised elements T are cartesian fibrations, recursively;
- (CF-wh): whiskering preserves the distinguished cells.

DESC₀, DESC_{k+1} and DESC-univ quantify over every object of Fib. No clause asks that a marked cell of a total space have a marked base part and a marked fibre part. Marks enter CF-L only through the ♮ cotensor and comma, and through the counit being `inv`. So the fibre-part convention is a strengthening that the kernel does not state. These consequences follow:
- The one-sided-tensor examples do not bind our kernel. Under the bare reading they show independence of (DET_d) from items 1–6 only. They are not models of the kernel's DESC, because their item 7 holds only for a designated class.
- The weights theorem and the gluing lemma apply to our kernel as stated. The low-cut reduction does too, given the indexed-edge reading of item 6. That reading is LOC with its object-indexed product pushout, spec §9.7. [**Corrected 2026-12-22** (PRs 2000, 2007): LOC gives the pushout but not the pointwise clause. The pointwise clause is the point test (P), which the kernel did not then supply (see §1.16, dependency on (GLT) and (P)). **Since 2026-12-22 it does: (P) is (INV-pt) at k = 1 (spec §3.3; PR 2065), with the premise at a point variable; §1.18.**]
- No structure yet refutes derivability of the cores under the kernel's own DESC. No structure refutes (DET_d) there either.

**2. In-house attempt at a general bare-reading derivation [argument level, not checked].**

*Density cannot be the route* [withdrawn 2026-12-22, §1.17: M_{≥1} fails item 7]. The r2 response sketches M_{≥1} as interpreting items 1–7 under the bare recursive comma criterion. In M_{≥1}, density fails at (BʳN)^♯. A wide sub-object of (BʳN)^♯ with only the invertible cells marked receives every globe. So "a mono receiving all globes is a fibration" is false in general, and the gluing lemma must be fed shapes that are not globes. That is exactly what (DET_d)'s tensor-shaped tests A_d ⊗ D^d and E_j supply.

*Where the general argument stops (low cut d).*
1. Take a passing h : W → Y and a candidate mono C → Y receiving the low-admissible evaluation. Pull back to P = W ×_Y C. Then P → W receives the globe evaluation of W.
2. By the gluing lemma it is enough to show that P → W satisfies CF-L.
3. CF-1, and the hom levels j < d, go through for every candidate. A pseudo family of arrows (T × I → W, T arbitrary) has pointwise-invertible image in Y. LOC's product pushout makes the family constant up to equivalence, so it lifts. [Corrected 2026-12-22: this uses the point test (P), since the family is invertible only pointwise. The kernel did not then supply (P); see §1.16. **Since 2026-12-22 it does, as (INV-pt) at k = 1 (PR 2065): the premise is derived at a point variable, and ps comes from the product, not from (INV⇒PS) on the same cell; §1.18.**]
4. Everything therefore rests on level d. There, P_d → W_d must be an equivalence for lax families T ⊗ D^d over arbitrary T.
5. Take C = P_S(Y) and a groupoidal parameter K. In that case level d holds:
   - the family is K × D^d;
   - each globe passes, since the principal cell is invertible and the faces lie in P_S;
   - the K-family is classified by the groupoidal index of admissible globes;
   - colimits of globes are stable under K × –, by DESC-univ.
6. The tensors Dᵐ ⊗ D^d that occur are finite colimits of globes, by the Gray tensor of contexts (ch. 5). So the globes of W_d lift as well.
7. For non-groupoidal T the level-d comparison is again a mono whose CF-1 involves non-invertible (d+1)-cells. Step 3 does not apply to those, and the argument regresses without a well-founded measure.

The single missing step under the bare reading is therefore *uniform boundary lifting* for lax families. For the finite term of the gluing note §3 this is the soundness question, in another form. The high cuts have no corresponding reduction. The lattice-class theorem is all there is.

**Effect on §1.13.** The judgement stands: S_inv stays, and (DET_d) is not adopted as a primitive. One of the costs listed there, (A2), is gone. The others are unchanged: a density-type extensionality principle, heavy infrastructure, and a new rule shape. What changed is the outlook for derivability. Under the kernel's reading, every known obstruction has gone away, and in the one class where the question has been settled, the answer is positive.

**3. Round 4: yes, one prompt.** The test of standard 11 is whether the line is advancing one example at a time. It is not:
- round 1 gave model classes;
- round 2 gave M_{≥1} and the detection route;
- round 3 gave class-level theorems, a general lemma, and the separation of the two readings.

The one question whose answer changes the kernel is now sharper. Under the bare comma criterion, which is the kernel's DESC, do both families have terms with provable lifting rules? A positive answer makes SUB redundant for the cut profiles. A negative answer needs a countermodel outside the lattice class. Q2 and Q3 of round 3 are folded in: (DET_d) is named as a route, and the relative necessity criterion is listed as known. The fallback is the low-cut soundness step. The prompt states the bare criterion in full (CF-1, CF-hom over arbitrary T, CF-wh), collapse inside item 6, and the groupoid-point reading of item 4 (F1, F2). It is `archive/conjectures/answered/invertibility-cores-definability-r4-prompt-2026-12-22.md` (sent; answered degenerately, §1.15). A second reader ran the collapse test (`archive/reviews/invertibility-cores-r4-prompt-2026-12-22.md`). It found four collapses in the wording, all inherited from round 3, so round 3's text had them too:
- item 5 had no target condition;
- item 6 asserted collapse for non-groupoidal X;
- map gluing at lax colimits lacked the cocartesian restriction;
- "compatible family" was undefined.

It also found that CF-1's counit was misstated. The round-3 answer uses none of these. All fourteen fixes are applied, and the prompt is ready to send.

### 1.15 Round 4: the request had a defect [2026-12-22, S64(c⁗)(ix)]

The response is filed as `conjectures/answered/invertibility-cores-definability-r4-{prompt,analysis,check}-2026-12-22.*`. It was independently checked in `archive/reviews/invertibility-cores-r4-response-2026-12-22.md` (PASS WITH FIXES). The finding agrees with `archive/reviews/desc-lax-index-cell-check-2026-12-22.md`.

**The defect.** Item 7 said, following the spec's descent data: "When v is lax, E_v is any cell over γ(v)." Over the point, at a lax index 2-cell v : f ⇒ g, that is any lax cell a ⇒ b between the fibre maps, a map A ⊗ I → Z. The fibrations over D² with fixed pole fibres A, Z can be computed from two presentations of D²:
- as the all-lax colimit of the point over the walking 2-cell, which gives [A ⊗ I, Z]₀;
- as the suspension pushout of J ⊗ I, a lax colimit of J →1 J, which gives [A × J, Z]₀. This one agrees with the ambient.

Naturality in A and Z turns the bijection into an equivalence u_A : A × I → A ⊗ I. So the product localisation is invertible, and from that:
- all collapses σ_n are invertible;
- I ≃ ⊤, by the same base with v pseudo;
- ∅ ≃ ⊤, by gluing ∅ → ⊤ over I.

The theory degenerates: the one-object structure satisfies items 1–7, so the collapse is a degeneracy, not an inconsistency. The response's "yes, by 1_Y" therefore says nothing about the intended theory. The check notes two readings that the argument uses:
- (R-a): restricting a fibration gives a compatible family;
- (R-b): the map clause applies to any two fibrations over S.

The spec states both.

**The kernel's rule had it too.** DESC₀'s Desc^μ is the Gray cylinder, and spec §9.2 left E_v unrestricted at unmarked variables. So DESC₀ is unsound in Cat_ω at unmarked index cells of dimension ≥ 2 whenever the fibres have non-invertible arrows. PR 1605 repaired only the marked cells. The correct constraint is on E_v's vertical part: its naturality cells at vertical cells of E_x must be invertible, and those at cocartesian lifts are unconstrained. In the constant-point case this reduces to A × I → Z, a cell of the cartesian Fun(A, Z) as in Gepner–Heine's straightening. The same fix is needed in the sufficiency paragraph of §9.2 and in `archive/desc-marked-higher-cells.md` §§3 and 5. The repair belongs to "Settle the kernel mark judgment", and "Verify the repaired inner interchange proof" checks the derivation.

**For this line.**
- Round 3's results do not use the clause. Its item 7 had no data at index 2-cells. So §1.14 stands, and so does the in-house reduction of the low cut to uniform boundary lifting.
- The main question is still open.
- A corrected round 5 waits on the checked repair. It states item 7 in the repaired form. Its collapse test adds this one: compute one colimit from two presentations, here D² as the walking 2-cell and as ΣJ, and compare the descent data. It also checks that the one-object structure is not the only model of the stated rules.

**Round 5 (2026-12-22).** The correction note to r4 went through three test rounds. The last, by "Verify the repaired inner interchange proof", found two more errors:
- (H1) "invertible" was explained at points and arrows only, which makes every 3-cell invertible;
- (H2) the parity of the lift at odd d was wrong. The spec had the same error, fixed in PR 1708.

At the coordinator's request the note was retired unsent and replaced by one clean prompt, `conjectures/answered/invertibility-cores-definability-r5-prompt-2026-12-22.md` (sent; partly answered, §1.16). It states descent only over graphs (objects and arrows, each lax or pseudo). Every partially lax colimit is an iterated colimit of these: Dᵈ is the suspension of Dᵈ⁻¹, and Dᵈ⁻¹ ⊗ I is the lax colimit of the identity over one arrow. So no data over index cells of dimension ≥ 2 have to be stated, which is where every descent defect so far sat. Invertibility of cells between maps is defined once, by factoring through W ⊗ σ_k. The main question is unchanged.

### 1.16 Round 5: partial answer and follow-up, and the two comparisons [2026-12-22, S64(c⁗)(ix)]

**Filing.** The prompt and the response are filed as `conjectures/answered/invertibility-cores-definability-r5-*-2026-12-22.*`:
- the prompt, `-prompt`;
- the first batch: `-analysis`, `-low-cuts`, `-two-core`;
- the follow-up: `-followup`, `-squares`, `-comma`, `-boundary`, `-internal`, `-grid`, `-telescope`;
- the script, `-check.py`.

The script runs clean with `python3 -I` and reproduces its stated counts: 72 split-pair cases, 24 of them moving the section; 203 universal arrows, 336 other arrows and 1,715 hom lifts; and 64 × 64 for the grid.

The first batch was checked independently in `reviews/invertibility-cores-r5-response-2026-12-22.md`. Its verdicts, at argument level:
- detection holds, given two readings of item 7, R1 and R2;
- the conditional low-cut theorem holds;
- the 2-core witness test holds;
- the main question stays open.

The follow-up is being checked by "Check the DJ over L derivation".

**Which of (T), (B), (D), (F) the kernel or its semantics gives.**

| Hypothesis | Intended semantics | Kernel | After the follow-up |
|---|---|---|---|
| (T) transport tests | holds, with Env(a) from the arrow object whose codomain is GH-cocartesian (review §2) | its ingredients are there: DJ_L (spec §9.4) gives the outgoing lax slice as a cocartesian fibration, and FULL gives a replete full restriction; the test implications are not rules | replaced by the hom-at-a-time comma argument (`-comma`), so it is not needed |
| (B) boundary test | holds | not a rule | the tensor-generation clause is removed (`-boundary`): B_j follows from the lifting rule at the cut below. What it uses is fullness on homs with parameters, and the kernel's FULL has that: (FULL-lift) lifts every cell W ⊗ D^{k+1} for arbitrary W, with no premise. So the follow-up's caveat about "full sub-object" is met by the kernel as stated. |
| (D) small dense presentations | holds (presentability) | no: the kernel has no size; density is open (M_{≥1} fails item 7, §1.17) | removed (`-internal`, `-telescope`): the stages are built inside the language from one finite signature over N × Y |
| (F) closure under filtered colimits | holds; it is what fails in a countermodel (review) | no | removed in favour of the two comparisons below |

The finite term uses inputs the kernel has:
- ℕ as an initial model;
- a sort graded over N × Y, with its zero-and-successor signature (INIT);
- pseudo coequalisers (finite colimits) and FULL.

It also uses decidable equality on N, built by recursion into 2^N, and disjointness of coproducts (spec §9.2, derived from DESC).

**The detection principle replaces nothing that the kernel now assumes.** It is a theorem from items 1–7. It strengthens §1.14's gluing lemma by dropping the monic hypothesis. (`-boundary` §1 borrows only its technique, the naturality of chosen lifts, not the proposition: `reviews/truncation-from-homs-bounded-detection-check-2026-12-22.md` §3.) It needs R1 and R2:
- R2 (pulling back along a projection gives the family (K, K, 1)) is the spec's reading (R-a) at the projection;
- R1 (restriction to families is natural along maps of presentations) is not stated explicitly in spec §9.2.

Both hold in the ambient, and a round 6 states them in item 7.

**The two comparisons (`-followup`, "The two maps").** At cut d, T = Q(X, i) is the pseudo coequaliser of 1 and the shift on the graded stages X → N × Y. The two comparisons are:
- (C-ker) Q_k(X ×_{N×Y} X) → T ×_Y T. It is an equivalence exactly when t : T → Y is monic.
- (C-bd) the boundary comparison. It only has to detect one mono.

By `-grid` §4:
- (C-ker) follows at every cut from the base changes c_Z : Q(X ×_Y Z) → T ×_Y Z at Z = X and Z = T;
- at cut one, (C-bd) follows from c_Z at two more objects Z over Y, namely V ×_{Y₁} X and T ×_{Y₀} V;
- at d ≥ 2, (C-bd) needs c_Z along V → [S, Y], and also Q([S, X], [S, i]) → [S, T] an equivalence, where S = ∂Dᵈ.

The response says that item 7 gives c_Z only when the relevant map is a cocartesian fibration, and that passing gives no such data.

**Lemma (base change along any map) [in-house, sketch, 2026-12-22; checked 2026-12-22: the proof fails at step 2, `reviews/base-change-any-map-check-2026-12-22.md`].** Let Q = Q(X, i) be a pseudo coequaliser in the slice over Y, with t : T → Y. Suppose t sends every 1-cell of T to an invertible cell. Then for every x : Z → Y, the comparison c_Z is an equivalence.

*Proof.*
1. Let E := x ↓ t, the comma of x and t. It is (x ↓ Y) ×_Y T. Its projection to T is a cocartesian fibration: x ↓ Y → Y is the free cocartesian fibration on x (DJ_L, spec §9.4, read at the generalised element x : Z → Y in place of a point), and cocartesian fibrations are stable under pullback (DESC-pb).
2. Let U ⊆ E be the full restriction on points (z, τ, f : x z → t τ) with f invertible (FULL with the mark inv; it is replete). Then U ≃ Z ×_Y T, the pseudo pullback.
3. The cocartesian transport of E along a 1-cell g of T is postcomposition with t g. Since t g is invertible, transport preserves U. A full restriction of a cocartesian fibration that is closed under transport is a cocartesian fibration, because its lifts and fibred homs are those of E. So U → T is a cocartesian fibration.
4. DESC-univ along U → T (with μ marking everything, since the coequaliser's arrows are pseudo) gives U ≃ Q(U ×_T X). Here U ×_T X ≃ Z ×_Y X. This is c_Z. ∎

The hypothesis holds at every cut d ≥ 1. Passing L_d includes degree 1, and the response shows that t passes (`-internal` §4–5).

The same lemma applies to Q([S, X], [S, i]) → [S, Y], whose 1-cells map to cells of [S, Y] that come from [S, T]. A 1-cell of [S, T] is a map S ⊗ I → T. Its composite with t inverts every cell of degree ≤ d, and S ⊗ I has dimension d. So it factors through S × I, and is invertible in [S, Y]. That gives the base change along V → [S, Y].

**Consequences, if the lemma checks.**
- (C-ker) holds at every cut. So the finite term t is monic, in every interpretation of items 1–7.
- At cut one, (C-bd) holds too. So the 1-low core (cells of degree 1 invertible) has a finite term with its lifting rule, given the follow-up's other steps.
- At d ≥ 2, exactly one step remains: Q([∂Dᵈ, X], [∂Dᵈ, i]) → [∂Dᵈ, T] must be an equivalence, or at least detect the one mono that (C-bd) needs.
  - This is commutation of the internal sequential colimit with a finite cotensor, not a base change.
  - ∂Dᵈ is a finite colimit of globes. So it would follow from two facts: that Q commutes with [Dʲ, –], j < d, and that Q commutes with pullbacks of such cotensors.
  - Both hold in the ambient, because globes are compact and filtered colimits are exact there.
- The high cuts (the 2-core and above) are unchanged. There is a sufficient witness, and (E) is removed (`-squares`), but there is no term.

The inputs to check in the lemma are three:
- DJ_L at a generalised element, which is Gepner–Heine's Env for families;
- closure of cocartesian fibrations under transport-stable full restrictions, under the bare criterion CF-L (CF-1, CF-hom, CF-wh);
- that U is the pseudo pullback.

**Round 6, only for what is left.** It waits for the two checks, of the follow-up and of the lemma.
- If both pass, the lead question is commutation of internal sequential colimits with globe cotensors, Q([Dʲ, X], [Dʲ, i]) ≃ [Dʲ, Q(X, i)], in every interpretation of items 1–7 (with R1 and R2). The alternative is an interpretation where it fails. The high cuts follow it as the second question.
- If the lemma fails, the coordinator's form applies instead: the two comparisons at every cut.

**Dependency on (GLT) (2026-12-22, from "Verify coherence for homwise Steiner diagrams", `truncation-from-homs.md` §2; by hand, under check).** The detection proposition, and through the boundary test the whole low-cut reduction, uses (GLT): a map W ⊗ D¹ → Z factors through the collapse as soon as its restrictions along every U ⊗ Dᵏ → W (U a groupoid) do. The cores prompts assume it, because there a cell has a groupoidal parameter by definition. The kernel's (MIX-intro), spec §8.1, quantifies over every parameter X instead. So carrying the reduction into the kernel needs (GLT) as an input, or a derivation of it. That derivation is owned by "Verify coherence for homwise Steiner diagrams"; its sketch works for grpd_m targets. Round 6 states (GLT) openly in item 3. **Later the same day (not checked):** `truncation-from-homs.md` §2.1 derives detection from the kernel's form of the test when the fibres are bounded. The gluing lemma concerns a mono, so it is covered, and the boundary test uses naturality of transitions and not detection. So the detection steps of the low-cut reduction do not need (GLT) (checked, `reviews/truncation-from-homs-bounded-detection-check-2026-12-22.md`). **Correction, same day:** they do need the point test (P) of that note: a map X × D¹ → Z whose arrows at groupoidal points are `inv` factors through X. The check and the note took it for a consequence of FULL, and it is not (FULL-mark is at points only). The pointwise reading of item 6 of the cores prompts assumes it. In the kernel the localisation of spec §9.7 asks for inverse data over the generic X, so (P) is an input there. Whether it is derivable is asked in `conjectures/answered/truncation-from-homs-at-points-request.md`.

*Scope, corrected after the check in `reviews/truncation-from-homs-bounded-detection-check-2026-12-22.md` §3.* The **detection steps** of the low-cut reduction do not need (GLT). The gluing lemma is the monic case of the detection proposition, which follows from Lemma A and the monic case of Lemma B (`truncation-from-homs.md` §2.1). The boundary steps use FULL at groupoidal points and the lax detection lemma one cell at a time. (GLT) still enters in two places:
- through the cores' definition of a cell, which has a groupoidal parameter. The lifting rule transfers in the right direction, but (SUB-tail) for a k-core (its cells at levels ≥ k are `inv` at every W) is a (GLT) instance for the core itself. That belongs to the high cuts.
- possibly through a low core's non-tail clause, if the kernel reads it at a generic W. This is unchecked.

**In-house, after the lemma failed (2026-12-22).**
- *What was tried.* Reducing c_Z to groupoidal points with item 4 needs base change along G → T, which is again not a fibration. Factoring Z → T through its free cocartesian fibration Z ↓ T needs base change along the unit Z → Z ↓ T, which is the same problem. Both routes are circular.
- *Decorated structures satisfy (a) and (b)* (sketch; moot, §1.17: M_{≥1} fails item 7). In M_{≥1}-type structures the class on a sequential colimit is the union of the stage classes, and pullbacks and finite cotensors are componentwise. So a countermodel has to make sequential colimits more than unions of their stages. Round 6 records this.

Whether the same commutation also bears on DESC-tr is not yet checked. Its first researcher round reduced it to van Kampen sequential colimits (spec §9.2, Status).

### 1.17 Round 6: partial answer, and the request revised in place [2026-12-22, S64(c⁗)(ix)]

**Filing.** The sent prompt is snapshotted as `conjectures/answered/invertibility-cores-exactness-r6-prompt-2026-12-22.md`. The response is filed as `-{analysis,restriction,model,descent,passing,ambient}-2026-12-22.md` and `-check-2026-12-22.py`. The script runs clean with `python3 -I` and reproduces its stated counts: 35 hom isomorphisms, 8 hom-lifting problems, forced endpoint values f ↦ a and g ↦ b, 5,231 markings, and witnesses through n = 32. The response is being checked independently by "Verify the repaired inner interchange proof".

**What it claims, at argument level (unchecked).**
- *The walking triangle* (`-restriction`). Item 7's restriction clause for lax arrows forces the transition's value at a point k of K to be the endpoint of any preserving section over c_k. A finite strict fibration over the walking 2-cell, with fibres a point and the least-marked interval, then forces a distinguished edge onto an undistinguished one. So the decorated structure with classes in every degree, M_{≥1}, **fails item 7**, and so does the arrow-only version. In the whole freely weighted class of round 3, item 7 forces every weight lattice to be a singleton, so both comparisons hold throughout that class.
- *The countable closure structure* (`-model`, `-descent`). It interprets items 1–6 and all of pseudo descent (gluing, the map clause at pseudo colimits, pseudo base change for every bare fibration), but not the lax restriction clause. (a) fails there for a sequence of posets. So a derivation of (a) must use the lax part of item 7.
- *Passing sequences there* (`-passing`). If t passes L₁, then c_Z holds for every Z, and (b) holds for d ≥ 2. So every comparison the specific term needs holds in that structure. In the same structure, every k-core also has an image term.
- *The ambient* (`-ambient`). Both comparisons hold, by an argument that avoids compactness of coinductively complete globes.
- *Two corrections to the round-6 reductions* (`-analysis` §5).
  - e already lifts through m. What is needed is that m be an equivalence, i.e. that e detects m.
  - L_d(t) uses the lifting rule at the cuts below, so the reduction is an induction on the cut. At d = 1 there is no hypothesis.

**Corrections to these notes.** Every use of M_{≥1} as a model of item 7 is withdrawn:
- §1.12's and §1.13's "M_{≥1} interprets items 1–7 (sketch)", and with it "Q_S fails in a model of items 1–7";
- §1.14's "density cannot be the route" and the (D) row of §1.16's table ("density fails in M_{≥1}");
- §1.16's "decorated structures satisfy (a) and (b)", which is now moot.

**Whether density is provable from items 1–7 is open again.** No witness against it is known. The round-3 class theorem (weights force (DET_d)) is consistent with this, and is now strengthened: that class collapses to the ambient. The judgements of §1.13–§1.14 on (DET_d) and S_inv do not depend on M_{≥1}, so they stand. S_inv stays, because no term has a provable rule.

**The request, revised in place** (`conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`, at Anthony's request: the researchers reread a changed request instead of a new one).
- *Lead* (after the check `reviews/invertibility-cores-exactness-r6-response-check-2026-12-22.md` §7): the comparisons for the term T itself, at every cut, with one-step absorption (§4 of that check) as a suggested route, and (a′) and (b′), exactness for graded sequences whose colimit passes L₁, as a second route. The ambient bullet now uses the response's completion argument (Ozornova–Rovelli–Walde), since the sketch along cores described the inductive theory.
- *Earlier lead, superseded the same hour:* (a′) and (b′). This is exactly what the low cores need: t passes L₁, and [∂Dᵈ, T] → [∂Dᵈ, Y] passes L₁ given L_d(t). It holds in the countable structure, and the obstruction to (a) there does not pass.
- *General form.* How the lax restriction clause gives (a) and (b) in general, or a countermodel that passes the walking-triangle test.
- The k-cores and the cut-one fallback are kept.
- Known, added: the walking triangle and the weight-class collapse; the countable structure; passing there.
- Removed: the decorated-structures bullet and the density bullet.
- Both corrections of `-analysis` §5 are applied.

**In-house (passing case).** The proof of `-passing` §1 is a closure argument: "good" arrows, closed under the countable rule. It rests on the underlying comparison being an equivalence by filtered exactness, which is specific to that structure. The failed §1.16 lemma was a first attempt at the general passing case. Its gap was non-invertible squares in the comma, and the lax restriction clause is the one input it did not use. That is where to try next: restriction along K ⊗ I for K = Z ×_Y T, with transitions forced by the walking-triangle argument.

**In-house: one-step absorption (2026-12-22, sketch, unchecked).** This is the route the check's §4 suggests.
- *What absorption gives.* e : Q(B_N(X), b) → B(t) lifts through the mono m, because the stage-(n+1) constructor fills every stage-n boundary. So m is an equivalence as soon as e is *mono-detecting*: every mono into B(t) through which e factors is an equivalence. That is strictly weaker than e being an equivalence.
- *The same for the cocone.* q : X → T is mono-detecting, because a mono M ↪ T through which q factors receives the coequaliser path by uniqueness of lifts into a mono. So it gets a section from T, and a mono with a section is an equivalence.
- *What is still missing.* Mono-detection for e is mono-detection for [∂Dᵈ, q] pulled back to V. It would follow if mono-detecting maps were stable under the finite limits that build [∂Dᵈ, –] and B(–). Stability of covers under pullback is itself an exactness property, the same kind as (a′). So absorption replaces "equivalence" by "cover" in (b′), but it does not remove the need for exactness.
- (C-ker) has the same shape. The kernel-pair constructor contracts every stage-n pair one stage later. To conclude that t is monic, one needs q ×_Y q to be effectively surjective onto T ×_Y T, which is again a pullback-stability property.
- The request already states the weaker form ("it is enough that e detects m"), so it needs no change for this.

**Gluing lemma from points only (2026-12-22; `reviews/truncation-from-homs-points-only-check-2026-12-22.md` §5, PR 2024, by hand, argument level).** If M → W is monic and a cocartesian fibration, and every groupoid-parametrised point of W factors through M, then M ≃ W. The proof uses descent and the point test (P) of item 6. It does not use item 3's mixed-cell test.

*Consequence, examined the same hour: A_0 cannot be cut down to points.* The positive globes of A_0 do more than feed the gluing lemma.
- At hom levels below d, the passing cells are invertible. A mono contains every invertible cell whose source lies in it, because maps out of I^inv ≃ ⊤ factor as their source does. So no globes are needed there.
- At level d, the boundary constructor supplies the cells.
- At levels above d, P := W ×_Y C → W must still lift non-invertible cells of W of degree > d, in CF-hom. C contains those only because A_0 evaluates *every* passing globe, of every dimension.

So with A_0 := Core(Y), C would miss the high cells, and P → W would fail CF-hom above level d. The points-only gluing lemma simplifies the last step of the reduction, but A_0 and the assumed globe family stay. The request is unchanged.

### 1.18 Revised round 6: cut one settled, and the request revised again [2026-12-22, S64(c⁗)(ix)]

**Filing.** The changed request as sent is snapshotted as `conjectures/answered/invertibility-cores-exactness-r6-revised-prompt-2026-12-22.md`. The answer is filed as `-revised-{summary,outgoing,absorption,remaining,localisation}-2026-12-22.md` and `-revised-check-2026-12-22.py`. The script runs clean with `python3 -I` and reproduces its counts: 2,304 grade cases, 5,832 end-path pairs of which 5,184 need correction, and 8,771 factorisation checks.

**Checks.** Both passed, by hand, at argument level.
- `-outgoing`, `-absorption`: hold, with three wording points W1–W3 (`reviews/invertibility-cores-r6-outgoing-absorption-check-2026-12-22.md`, PR 2063, by "Extend classifiers and fibration colimits").
- `-summary`, `-remaining`, `-localisation`: CORRECT given the companions (`reviews/invertibility-cores-r6-cut-one-check-2026-12-22.md`, PR 2061, by "Verify the repaired inner interchange proof").

**What it gives.** At cut one, all four comparisons hold, given the free property of outgoing commas for a general map and fibrewise localisation. The researchers state these as outside round six's items. Both are in our kernel. So **cut one holds in the kernel**, at sketch level: Sub(Y; {1}) has the finite term T with its lifting rule.

**Kernel rules the cut-one argument uses.**

| Step | Kernel rule | Status |
|---|---|---|
| X, N, iⁿ | INIT (one finite signature over N × Y), ℕ-recursion | in the spec |
| L₁(t) | FULL on ℕ, ℕ-recursion, DESC (closure of L₁ under finite pseudo colimits); no hypothesis at d = 1 | §1.16 |
| h_{XT} | the stage arrow constructor (INIT), DESC₁ to glue the section in the target, DJ-uni_L for the other composite | `-absorption` §§2–4 |
| c_X | grid lemma and split-pair lemma: FULL, ℕ-recursion, coproducts | `-absorption` §6 |
| (E): every groupoid point of T is joined to some q x by an inv arrow | L₁(1_T) (`-absorption` §1); or FULL, SUB-uni, the coequaliser's rule and (INV-pt) (check PR 2087 §2) | argument level |
| c_{T ×_{Y₀} V}, the exchanges in `-remaining` §1 | DESC: pseudo base change along a cocartesian fibration | in the spec |
| lh ≃ 1, and (6) of `-localisation` | DJ_L, DJ-cocart_L read for a general map q : X → T (free outgoing comma) | derived, sketch (`universe-classifiers-higher.md` §2.3) |
| (6) | (LOC-fib), its base-change clause for p : P → T | in the spec |
| collapse, pseudo families | LOC; (INV-pt), which is the point test (P) at k = 1 | (INV-pt) in the spec, independently checked (PR 2065) |
| `-absorption` §5, third paragraph | (GRPD-intro-rel) with (GLB) or (GLB-Σ): t grpd_1 relatively, then the relative (OBJ-k). No (GLT) | E27, checked (PR 2068), going into the spec; term below |
| last step | the points-only gluing lemma (DESC, (INV-pt)) | argument level (PR 2024) |

The term and the proof are finite. One graph colimit and one localisation are used; the bar resolution of the source-variable response is not. No kernel term for the lifting rule is written yet. SUB is still needed for the other profiles, so this removes no rule.

**(INV-pt) replaces "the kernel does not supply (P)".** The two conditions of PR 2065 apply to every use here: the premise is derived at a point variable, and the ps-ness of the family comes from the product or the marked residual, not from (INV⇒PS) on the same cell. The remarks in §1.14 are updated.

**Second reading: points suffice at cut one (PR 2061 §4). Passes.** Take A₀ := Core(Y). Let h₀ : W → Y pass L₁ and put M := T ×_Y W, a mono into W.
- *Homs.* h is an equivalence, so arrows of T between two given points are exactly the arrows of Y between their images that are invertible at points, at every parameter. As W passes L₁, the homs of M are those of W, and so are its higher cells, by iterating on [I, –].
- *Ends.* A pseudo family K × I → W (K arbitrary) that starts in M has image in Y invertible at points. By (INV-pt) it is invertible as a cell between maps K → Y. So its end is equivalent in Y to a map through T, and lies in M, because M is a mono. With the homs, the family lifts.
- So M → W is a cocartesian fibration (CF-1 by the ends, CF-hom trivially). Every groupoid-parametrised point of W factors through Core(Y) → X → T. The gluing lemma gives M ≃ W.

This is consistent with §1.17's "A₀ cannot be cut down to points". That remark is about cuts d ≥ 2, where cells of degree above d have to come from A₀. At d = 1, the equivalence h supplies them.

**Can `-absorption` §5 avoid the globe test? Not by a route I found.** The step is: a lift g : qx ⇒ z over generic W, whose image in Y is collapsed, is invertible.
- A mono reflects invertibility at every parameter. If T → Y is mono, then Map(W ⊗ I, T) → Map(W ⊗ I, Y) is injective on components. An invertible cell is equivalent there to a degenerate one, so g is too.
- So the step follows once X ×_Y T → X is monic. But that is part of (2) of `-absorption`, which §5 proves. The argument is circular.
- E27's relative mark gives the step directly.

> **Checked 2026-12-22 (`reviews/groupoid-core-relative-mark-and-higher-cuts-check-2026-12-22.md` §§2–3).** Typing, coverage and case 2 hold. Case 1 below has a gap: the inverse crossing starts at g, which is not a stage point, so h_{XT}⁻¹ does not apply (T = D¹, X = Y = ⊤, q = 0 meets the listed inputs). The repair is there: every point z of T is joined to some q x by an `inv` arrow, by FULL and (INV-pt).

**Kernel term for t grpd_1 (relatively), uniform in n (E27, case 1 corrected the same day; after `reviews/globe-tests-check-2026-12-22.md` §6; paper derivation, argument level, unchecked).** Use (GRPD-intro-rel) at k = 1 with the (GLB-Σ) parameters. The premise is in telescope form (W2): α a generic 1-cell of 𝒦(X, T) from f to g, β : t f ⇒ t g with β inv, and γ : α ▹ t ⇛ β with γ inv. It asks for inverse data for α. There are two cases, and no ℕ-induction.
1. *X := U, with U grpd_1.* α is a U-family of arrows of T, a level-1 cell at a groupoid parameter. **It is inv by L₁(1_T)**, which `-absorption` §1 proves before (1): q passes L₁, since the kernel-pair constructor makes q send every stage cell with invertible image to an invertible cell; and L₁ is closed under finite pseudo colimits over T (§1.16's closure fact, over T in place of Y), applied to the pseudo presentation of Q(X, i). No premise of α is used.
   *[Corrected 2026-12-22, after the check by "Check the strict inner interchange proof" (PR 2087 §2). That check gives a second repair, (E), from FULL, SUB-uni, the coequaliser's rule and (INV-pt), without L₁(1_T). Both work. Its §6.1 gives a third proof, at every cut, with no case split.* The first version got α's inverse from h_{XT} alone. That does not suffice: for T = D¹, X = Y = ⊤ and q = 0, h_{XT} is an equivalence but 0 → 1 is not invertible. What is needed is that every point of T is joined to some qx by an invertible arrow. The cut-one construction supplies it through L₁(1_T), as above, and not through h_{XT}. The check of PR 2063 did not rely on the flawed step (its addendum §7, PR 2086).*]*
2. *X := U ⊗ ΣA, with A : ⋆ generic.* By case 1, α is inv at the two poles. Transport along those two cells turns α into a 1-cell α̃ between maps U ⊗ A → Hom_T(f_s, g_t), over U. Change the first pole to some q x: since U is grpd_1, SUB-uni puts t f_s through Core(Y), the grade-0 evaluation gives x : U → X with t q x ≅ t f_s, h_{XT}⁻¹ lifts that crossing to an arrow e : q x → f_s, and e is inv by L₁(1_T). By h_{XT}, Hom_T(q x, –) is the full sub-object of Hom_Y(t q x, t –) on the arrows invertible at points. FULL lifts every cell whose boundary lies in it, with its inverse data. So the inverse data of α̃ ▹ t, which γ gives, lift to inverse data for α̃. (LIFT-inv) on the presentation of ΣA by two poles and one cell gives inverse data for α.

The instance A := 𝔻_m is (GLB) at n = m + 1, and case 1 is n = 0. So the same two cases give the (GLB) form, by one case split on N ≃ ⊤ ⊔ N. Inputs: L₁(1_T) (closure of L₁ under finite pseudo colimits), SUB-uni into Core(Y), INIT's grade-0 evaluation, h_{XT}⁻¹, conjugation along inv cells, FULL's cell clause, and (LIFT-inv). The conclusion feeds the relative (OBJ-k). That replaces the third paragraph of `-absorption` §5. (INV-pt) is still used elsewhere: in the second reading above, in the points-only gluing lemma, and inside DJ-cocart_L (the check's §6).

**Answers for E27 (`globe-tests.md`), given before its check; the check (PR 2068) agrees.**
- *(a) Is §5 the only use at cut one?* Of the mixed half, yes. Its only use is `-absorption` §5, third paragraph. Reflection on globes, the first two paragraphs of §5, is used twice more: in `-remaining` §2 (lh ≃ 1), and in the monicity step. Both times it is combined with the point test only. With the relative mark t grpd_1, all three are the relative (OBJ-k). (INV-pt) is used separately, in the second reading above and in the points-only gluing lemma.
- *(b) Is the reflection proof uniform in n?* Yes. It is not a recursion: one step reduces every j. A j-globe of T over a groupoid parameter is a pair of poles and a (j − 1)-globe in the hom. Change the first pole to qx, by §5's first paragraph. The fixed hom of T is the restriction of Y's hom to equivalence arrows, by h_{XT}. That restriction is full on cells, so it reflects collapse. Over 𝔻 → ℕ this is one case split on N ≃ ⊤ ⊔ N, with 𝔻_{s n} ≃ Σ𝔻_n at the successor. At zero there is nothing to prove.
- *(c) Do the other cores uses need the mixed half for maps W ⊗ D¹ → Z themselves?* One does. The detection lemma for arbitrary maps between fibrations (the request's "Known") uses that (W ⊗ I) ⊔_{V ⊗ I} V → W is an equivalence. That is the mixed half for maps into a pushout, with no t to mark relatively. The globe-restricted (GLB) is enough there, since V receives the globes. `-outgoing` §2 uses it too, but in the kernel DJ_L replaces that proof. The points-only gluing lemma does not use the mixed half.

> **Checked 2026-12-22 (`reviews/groupoid-core-relative-mark-and-higher-cuts-check-2026-12-22.md` §§4–6).** F_n below compares homs at different grades. The corrected form, with offsets, is in `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`, and it holds. (iii) is proved there for every graded sequence, and (b) and all comparisons for T at every cut are sketched, given descent and (LOC-fib) for cartesian fibrations too. That part needs a second reading.

**[Withdrawn 2026-12-22: the sketch below is wrong as written** (`reviews/invertibility-cores-r6-cold-reading-2026-12-22.md` item 1). X lies over N, so homs of X between different grades are empty. For y at the grade of x the colimit at iy is empty, so the shift is not an equivalence and the family does not descend to T. The repair indexes by Hom_X(i^{s+n}x, i^{r+n}y), with r, s the grades of x and y. A full sketch along these lines, that the homs of T and every [∂Dᵈ, T] are the colimits over the stages for every graded sequence, is by "Check the strict inner interchange proof" and is being checked independently. It needs items 7 and 8 for cartesian fibrations as well. In the kernel those are: free cartesian fibrations, the incoming commas, which are D-images of outgoing commas and need no new rule; and cartesian fibrewise localisation, which needs DESC^∘ (`kernel-duality.md`, PRs 2084, 2086) and rests on S64(b′), owned by "Extend classifiers and fibration colimits". That check has passed (`reviews/groupoid-core-higher-cuts-second-reading-2026-12-22.md`, with two repairs of wording): given DESC^∘, (b) holds for every graded sequence, and the comparisons for T hold at every cut d ≥ 2, at sketch level.]**

**Higher cuts with (LOC-fib) in hand (in-house, sketch, unchecked).**
- *Homs of T by encode–decode.* For stage points x, y at a common grade, Hom_T(qx, qy) ≃ colim_n Hom_X(iⁿx, iⁿy), with parameters.
  - F_n := (iⁿ)* L_X(iⁿx) is a fibration over X. The maps F_n → F_{n+1} induced by i preserve cocartesian cells.
  - Their colimit C_X is taken in Fib(X) by (LOC-fib)'s colimit lemma. Its fibres are the colimits of the fibres, since localisation commutes with base change to a point.
  - The shift is an equivalence C_X ≃ i*C_X, so DESC glues C over T, with the point id over qx.
  - DJ_L gives L_T(qx) → C. The map clause of DESC gives C → L_T(qx), from the preserving maps F_n → q*L_T(qx). The composite on L_T(qx) is 1 by DJ_L. The composite on C is 1 on each F_n, because transport of id along g is g.
- *What it reduces.* A d-boundary of T, for d ≥ 2, is two points and a (d − 1)-sphere in a hom. Points lift to grade 0 through A₀. So Q([∂Dᵈ, X]) ≃ [∂Dᵈ, T] needs three things:
  - (i) the encode–decode lemma;
  - (ii) colim_n [∂D^{d−1}, H_n] ≃ [∂D^{d−1}, colim_n H_n] for the hom sequences H_n. At d = 2 this is the diagonal of a double sequence, which is the grid lemma, already known. At d ≥ 3 it is the same question one level down;
  - (iii) base change of Q([∂Dᵈ, X]) along pairs of stage points. This is the shape of c_X, which cut one gets only from the single-arrow constructor.
- So the higher cuts are not reached. The route is promising enough to offer in the request.
- *What this cannot do.* An induction "cut d − 1 for every object, hence cut d" through homs would need Hom_T(qx, qy) to be a model of the cut-(d − 1) signature over Hom_Y(ax, ay)^eq. Its cell constructor is (C-bd) at cut d, so the induction is circular as it stands.

**The request, revised in place again** (`conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`, at Anthony's and the coordinator's request).
- *New item 8:* fibrewise localisation, in the truncation request's wording, and free fibrations for a general map, in that request's item 3 form. "Items 1–7" becomes "items 1–8" wherever a structure is quantified.
- *Known:* cut one is settled, with the argument in outline. Points suffice at d = 1. The three obstacles at d ≥ 2. The encode–decode sketch.
- *Lead:* the comparisons for T at every cut d ≥ 2. Routes, in order: the cut-one argument one dimension up via encode–decode, one-step absorption, and (a′)/(b′). The general form is now with item 8. Then the k-cores. The fallback is now d = 2, the 3-low core.
- *Item 3:* the two globe tests, absolute and relative, which are (GLB) and (GRPD-intro-rel) read in the ambient. The cut-one outline uses the relative one, not the mixed-cell test.
- A cold reread is being arranged by the coordinator. Not yet ready to send.
- *On hold (2026-12-22, coordinator, after Anthony's message about rereads).* The cold read (PR 2076) edited the file. It is now **held unchanged** until three things are done: the review by "Check the strict inner interchange proof", the independent check of its higher-cut sketch, and the repair of cut one above. The outline's "at U it is the arrow case of h_{XT}" has the gap repaired in case 1 above; the final revision will say L₁(1_T). The final revision will lead with what stays open, (a) for general sequences and the k-cores, after trying them in-house with the new method. It will be read once, and then not changed until the researchers answer.

### 1.19 In-house tries at the next lead questions, with the new method [2026-12-22, S64(c⁗)(ix); sketch, unchecked]

Before the final revision of the r6 request, I tried its two remaining questions in-house, with the method that settled cut one: free fibrations, (LOC-fib), and the higher-cut sketch by "Check the strict inner interchange proof" (being checked). That sketch says that the homs of Q(X, i) and every [∂Dᵈ, Q(X, i)] are the colimits over the stages, for every graded sequence. Neither question is answered.

**(a) for a general graded sequence: c_Z for every Z → Y.**
- *A reduction.* For groupoids, pullback preserves the sequential colimit: every map between groupoidal objects is a cocartesian fibration, so item 7's pseudo base change applies. So it would be enough to know three things:
  1. the globe objects of Q(X, i) are the colimits of those of the stages: the higher-cut sketch, extended from ∂Dᵈ to Dᵈ the same way;
  2. Core commutes with the sequential colimit, Core Q(A) ≃ Q(Core A). This is needed to pass to groupoids, where descent applies;
  3. a map that is an equivalence on the cores of all globe objects is an equivalence.
- *Where it stops.* (2) is not available. Core is a right adjoint, and the absorption argument that gives it for T used the stage constructors. (3) is density, which is open again (§1.17, ledger S35, DENS). Without the passage to cores, (1) alone returns the same base-change question for the sequence [Dᵈ, X] along [Dᵈ, Z] → [Dᵈ, Y], which is circular.
- *Fibration replacement does not help.* Z → Y factors through its free fibrations, but Z is not a retract of z ↓ Y or of Y ↓ z over Y: the retraction is the other endpoint.
- So (a) in general stays open, and the request's general form stays a real question. A positive answer would also settle the density half.

**The k-cores (k ≥ 2).**
- *A candidate term of the low-core shape.* The k-core test (every cell at a level ≥ k is invertible) has no finite cut. But 𝔻 → ℕ is now a legal INIT signature (`reviews/globe-tests-check-2026-12-22.md` §4). So the stage signature can carry one cell constructor indexed by n : ℕ, at every dimension n ≥ k at once. Over a point of B_N(X) at dimension n, it fills the boundary with a cell over a given invertible n-cell of Y. A₀ evaluates every globe whose cells at levels ≥ k are invertible. This is a finite signature. Its comparisons have the same form as the low cores' at every d, uniformly in n. If the higher-cut sketch holds uniformly over 𝔻, it would give them.
- *Correction (§1.20):* the constructor must be pseudo, B → [Dⁿ, X]^♮; a lax one makes T fail the k-test at mixed cells.
- *Where it stops: passing.* t must send every cell of T at a level ≥ k to an invertible cell. For the low cores, this used closure of L_d under finite pseudo colimits, proved one cut at a time with the lifting rule at the cut below. For the k-core, the test has no bottom cut to start from.
  - Through homs, the k-test of a map is the (k − 1)-test on its homs, down to the 1-test, which is factoring through Core and is closed under colimits.
  - So closure of the k-test would follow from homs of pseudo pushouts being colimits of homs of the pieces. The higher-cut sketch covers sequential colimits, not the pushouts that build each stage. Homs of pushouts are zig-zag colimits.
  - This is the passing witness the request already lists as known for the 2-core (pseudo triangles and groupoidal fibres), without a general proof.
- So the k-cores stay open. The request's second question stands, and the ℕ-indexed constructor is worth offering in it as a route.

**For the final revision.** Lead with (a) for general sequences, with this reduction to (2) and (3) stated as known. Then the k-cores, with the ℕ-indexed term and the passing obstacle. The final revision waits on the review, the check of the higher-cut sketch, and the cut-one repair (§1.18).

### 1.20 The k-core block: closure of the k-test under the stage pushouts [2026-12-22, S64(c⁗)(ix); in-house sketch, unchecked]

> **Checked 2026-12-22 (`reviews/k-core-block-check-2026-12-22.md`, PR 2113): (K2) fails as stated** (the zig-zag stages are not free fibrations and have no maps between them; the family is not one INIT object). The pseudo constructor and (K1) are right. (K3) needs the map to preserve cocartesian cells, and k = 1 needs (SUB-cons). **Repaired in `k-core-closure.md`**: one free word object by INIT, free fibrations on it, and one localisation, which is a pseudo pushout, so the induction closes at k − 1. **That repair fails too (`reviews/k-core-closure-check-2026-12-22.md`)**: the localisation does not merge words, already for S = ⊤. The check proves k = 2 by gluing marked commas (sketch, unchecked), and reduces k ≥ 3 to a lemma (REL). If SUB's tail is available the closure is immediate; it matters only for getting the k-cores without SUB's tail.

Write H_k(h) for "h : W → Y sends every cell of W at a level ≥ k to an invertible cell". This is the test of the k-core. §1.19 left the k-core with a candidate term and one block: closure of H_k under the pseudo pushouts that build each stage. New inputs since then: (G-abs), DESC^∘ (drafted, PR 2095), (GLB) and (GLB-Σ), and the encode–decode and globe results of `reviews/groupoid-core-relative-mark-and-higher-cuts-check-2026-12-22.md` §§4–5 (second reading pending).

**First, a correction to §1.19's candidate term: the cell constructor must be pseudo.**
- With a lax constructor B ⊗ Dⁿ → X over B := B_N(X), the term fails H_k.
  - A j-cell of B (j ≥ 1) and the top cell of Dⁿ give a mixed cell of level j + n ≥ k.
  - Its image in Y is a naturality cell of a lax transformation with invertible components. Such a cell need not be invertible.
  - The low cores never see this, because L_d tests only levels ≤ d < j + d.
- The repair is a pseudo constructor B → [Dⁿ, X]^♮, which item 5 allows (the target is a pseudo cotensor of a sort). Its boundary object becomes B^♮ := [∂Dⁿ, X]^♮ ×_{[∂Dⁿ, N × Y]^♮} (N × V^♮), with the pseudo cotensors.
- Then each attached piece passes H_k, given that the stage below does.
  - A j-cell of [K, X]^♮ is invertible exactly when its components at the points of K are, since the mixed cells of a product are invertible. So B^♮ passes H_k when X_n does.
  - The cells of B^♮ × Dⁿ are generated by those of B^♮, those of Dⁿ, and the inverted mixed cells (item 3: × is ⊗ localised at the mixed cells).
  - The top cell of Dⁿ (n ≥ k) maps into V, so to an invertible cell.

So the block is exactly closure of H_k under a pseudo pushout A ⊔_C B over Y whose three legs pass H_k. For the coequaliser of the kernel pair it is the same question with a pseudo coequaliser.

**Why there is no short proof.** In the ambient this is trivial once the k-core Y_k exists: the three legs factor through the mono Y_k → Y, so the pushout does. Internally that is circular. Limit-type terms cannot give the 2-core (the walking adjunction, §1.13). So the proof has to compute cells of the pushout.

**An inductive route through homs [sketch].** The induction is on k. The base is H_1, which says that h factors through Core(Y). That is closed under every colimit by Core's lifting rule, as just argued for a mono.
- *(K1) The hom-wise test.* For k ≥ 2, h passes H_k exactly when, for every groupoid U and every pair s, s′ : U → S, the map Hom_S(s, s′) → Hom_Y(h s, h s′) over U passes H_{k−1}.
  - (⇐) By (GLB-Σ) on the tail premise of SUB-uni (W3 of the globe-tests check), H_k is tested at the parameters U and U ⊗ ΣA. A cell of level ≥ k at U ⊗ ΣA is, after the collapse q′, a pair of poles and a cell of level ≥ k − 1 in the hom between them, over U.
  - (⇒) is whiskering.
  - (G-abs) lets the test over U be assembled from its values at the points of U.
- *(K2) Homs of a pseudo pushout are a zig-zag colimit.* Let S = A ⊔_C B and s : U → A. Write L_A(u) for the free fibration on a map u. By DJ_L for general maps, form the sequence of free fibrations that alternates between the two sides:
  - F₀ := L_A(s) over A;
  - its restriction to C gives a map u₁ : U₁ → B, where U₁ is the total of F₀ pulled back to C; put F₁ := L_B(u₁);
  - then back to A along C, and so on.
  
  Each step is a preserving map. By (LOC-fib), its colimit lemma and its base change, the colimit in fibrations over each side is computed on totals and fibrewise. DESC glues the two sides into a fibration over S with a point over s. Encode–decode then shows that the result is L_S(s), as in §4 of the check: encode by DJ_L, decode by DESC₁'s map clause, and both composites are 1 by uniqueness out of free fibrations. So Hom_S(s, a′) is the sequential colimit of the fibres of the F_j, each built from homs of A, B and C and from the totals U_j.
- *(K3) Closure of H_{k−1} under the operations in (K2).*
  - *Sequential colimits.* A groupoid-parametrised globe of a sequential colimit lifts to a stage after a cover: the check's Theorem A, and the cover property of a coequaliser (its §6.1). Being invertible is tested on a cover, by FULL.
  - *Pullbacks.* Immediate.
  - *Totals.* Let E → U_j be a cocartesian fibration, and let E → M pass H_{k−1} on fibres, with U_j → M passing H_{k−1} as well, compatibly. Then E → M passes H_{k−1}. A cell of E of level ≥ k − 1 factors as a cocartesian lift of a cell of U_j followed by a vertical cell. This is (CF-1) at level 1, and (CF-hom) one level up at each further level. Both images are invertible, and so is their composite.
  - In (K2), E is F_j with M := Hom_Y(h s, –). The fibres of F_j are homs of A or B composed with the paths stored in U_j. The pieces pass H_{k−1} on homs by (K1) applied to the legs, and U_j does by induction on j.
- *Conclusion, if (K1)–(K3) hold.* S → Y passes H_k. The stage pushouts close under H_k. The induction over N of §1.16 then gives that t passes H_k. The k-core's remaining comparisons have the low-core shape at every dimension at once. For d ≥ 2 they are §6 of the check, uniformly over 𝔻 → ℕ.

**Where to look hardest.**
1. *(K2) with a parameter U.* The alternating sequence must be internal: an ℕ-indexed family whose j-th term is a free fibration on a map built at step j − 1. Over ℕ this is a recursion into fibrations. The kernel has no universe, so it must be presented as one INIT object over ℕ × A ⊔ ℕ × B, as for 𝔻 → ℕ. This is the step most likely to fail.
2. *(K3) totals.* The factorisation "cocartesian lift, then vertical" at every level needs the recursive variance of (CF-hom). Its cartesian levels may need DESC^∘'s base change (derivable, `kernel-duality.md` §5).
3. *(K1) (⇐).* This needs (GLB-Σ) for the tail premise of SUB-uni, which W3 of the globe-tests check asks to be stated there.
4. Whether the zig-zag colimit agrees with the fibrewise localisation that (LOC-fib) inserts. For colimits along preserving maps, no localisation should be needed (source-variable response, formula (2): the forgetful functor preserves these colimits). Yes: `localisation-from-descent.md` Corollary C.

**For the request.** If (K1)–(K3) survive a check, the k-cores reduce to the low-core comparisons uniformly in the dimension. The request's second question would then become a check of this route. Until then, the request should offer the pseudo constructor and this route, and keep the question open.

### 1.21 Every low core has its lifting rule (sketch, given DESC^v) [2026-12-22, S64(c⁗)(ix)]

The higher cuts are proved at sketch level by "Check the strict inner interchange proof" (PR 2087 §§4–6). The second reading (`reviews/groupoid-core-higher-cuts-second-reading-2026-12-22.md`, PR 2104) confirms the proof, given DESC^v at v = − (spec §9.2, PR 2095), with two rewordings, R1 and R2. The full write-up, with R1, R2 and the interleaving written with the slice monoid, is **`low-cores-higher-cuts.md`**. So every p-low core Sub(L; [inv], …, [inv]; ∅) has the finite term T with its lifting rule. The case-1 repair by L₁(1_T) (§1.18) is the one kept.

**Which form of (a) is refuted.** The decorated poset 0 < a₁ < b₁ < ⋯ < ∞ is the countable closure structure of §1.17. It refutes (a) for a general graded sequence, but only in a structure that **fails item 7's lax restriction clause** (the walking triangle). So it is not a model of items 1–8, and it does not refute (a) as the request states it ("in every structure interpreting items 1–8"). (a) holds in the ambient. Theorem A holds in that structure, which is consistent: Theorem A does not imply (a). No model of items 1–8 in which (a) fails is known. So the general statement "(a) for every graded sequence, from items 1–8" is still well posed. It does not need a side condition.

**Does anything in the project need what is left?**
- *(a) for a general sequence and a general Z → Y.* No consumer. The low cores need only the comparisons for T, which §§5.2–5.3 of the write-up give using L₁(t). My reduction in §1.19 runs from density to (a), not the other way. So (a) would not settle DENS.
- *The k-cores.* Their consumer is S64 itself. Spec §6.9 uses three kinds of inv profile: the core, the low cores and the k-cores. With the k-cores, every profile the spec uses would have a finite term with its lifting rule. That is the question of whether SUB is a primitive in the no-universes measure. Their route is §1.20, which "Build one integrated Agda kernel" is checking.
- So, **if §1.20 passes, r6 has nothing left that the project uses, and it should be closed rather than sent.** If §1.20 fails, the request's one question is the k-cores, with the pseudo constructor and the closure step stated. (a) would go in only as a secondary question.

### 1.22 The k-cores go to the researchers; r6 rewritten in place [2026-12-22, S64(c⁗)(ix)]

**Why.** The first closure attempt (§1.20) and its repair (`k-core-closure.md`) both failed their checks (PRs 2113, 2136). By standard 12 the k-cores go out. The low cores are settled (§1.21), and (a) for general sequences has no consumer, so the request is now one question.

**The request** (`conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`, rewritten in place at the coordinator's request, PR 2138; retitled "Does a finite term give the k-core, with its lifting rule?").
- *Lead.* For every k ≥ 2, is the candidate term over 𝔻 → ℕ the k-core, in every structure interpreting items 1–8? Or is there a structure where it fails, and then does any finite term work there? Fallback: k = 2.
- *Two sufficient steps.* Closure of the k-test under pseudo pushouts (and pseudo coequalisers and ℕ-coproducts) whose legs pass, and the comparisons uniformly in n, with a gluing step that does not use L₁(t).
- *Known.* Every low core, as an outline. The candidate term with the pseudo constructor and why it must be pseudo. The parts that transfer: relative reflection, the base change at the poles, (K1), (K3) for totals relative to a map of fibrations, and k = 1. The parts that do not transfer. Why merging arrows by one localisation fails, with the A = B = C = ⊤ counterexample and the loop count. The walking triangle, limit-type terms, and the remark that a k-core primitive makes closure immediate.
- *Item 8* also holds for cartesian fibrations (coop).
- *Dropped.* (a) and (b) for general sequences, the countable structure, and the cut-by-cut history.
- The k = 2 sketch of PR 2136 §3 is **not** listed as known. "Check the strict inner interchange proof" is reading it.

**Attack round (in-house, before calling it final).** I looked for a counterexample at k = 2. None found.
- *The ambient.* Here T is the 2-core.
  - A₀ supplies every arrow. Two stage arrows with the same image are joined, one shift later, by the naturality cells of the kernel-pair comparison, which are invertible.
  - Two arrows whose images differ by an invertible 2-cell θ are joined by the pseudo 2-cell constructor over θ.
  - The same holds one level up at every n ≥ 2. So Hom_T(q x, q y) is the groupoid core of the hom of Y, as the 2-core's is.
  - The candidate is sound in the ambient, so a counterexample needs a non-ambient structure.
- *Decorated structures* fail item 7 (the walking triangle), so they are excluded, as for the low cores.
- *The weak point* is the gluing step. The pullback M → W of t along a passing map must lift pseudo families K × I → W with K arbitrary and non-invertible image arrows. That is the lifting rule for K × I itself, which is circular. The request names this as the step that must not use L₁(t). I found no structure of items 1–8 where it fails.
- *The lax constructor* would fail, by the example in the request. That is why the term uses the pseudo one.

**Status.** Rewritten, attacked once, **not ready to send**. A cold read by a thread that has not seen r6 is requested through the coordinator. After it, the file stays unchanged until the researchers answer.

### 1.23 Where the comparisons stop at k = 2, and density [2026-12-22, S64(c⁗)(ix); in-house]

> **Checked 2026-12-22 (`reviews/density-infinity-one-check-2026-12-22.md` §3): the reduction to (EF) at Δ holds, and (EF) holds for (∞,1)-objects.** So at k = 2 the term with points Core(Y) and one pseudo arrow constructor is the 2-core with its lifting rule, at sketch level.

Asked by the coordinator: try the k-core comparisons at k = 2 with closure in hand (closure: `reviews/tuple-quotient-check-2026-12-22.md`, PR 2145, sketch, given the (k − 1)-core). Compare with `k-core-by-homs.md` (PR 2146), which argues that the k-cores and density are one question.

**The low-core proof at k = 2, step by step** (`low-cores-higher-cuts.md` §5).
- *§5.1, relative reflection.* Transfers. It uses only the kernel-pair constructor and Theorem A.
- *§5.2, homs.* Transfers. At k = 2 the hom sequences H_n → Hom_Y(a x, a y) are sequences for the 1-test, i.e. for Core. Over a groupoid base every map is a fibration, so monicity of Q_n H_n → Core Hom_Y follows from pseudo descent. Hence h : [D¹, T] → D(t, t) is monic, and Δ : T → T ×_Y T is fully faithful, with arbitrary parameters.
- *§5.2, points.* Every groupoid point of T ×_Y T lifts through Δ, by the kernel-pair constructor and the R1 test over T × T. That test uses only invertible arrows, which the 2-test also inverts.
- *§5.2, (CF-1) for Δ.* **This is where it stops.** A pseudo family K × D¹ → T ×_Y T that starts in T must end in T. At cut one, t k was invertible at points by L₁(t), so by (INV-pt) it was an invertible cell, and its end was equivalent to its start. At k = 2, t k is an arbitrary arrow family, so nothing moves its end into T.
- So at k = 2 the comparisons reduce exactly to: **Δ, a fully faithful mono through which every groupoid point lifts, is an equivalence.** That is (EF) of `k-core-by-homs.md` §3 at the mono Δ. (C-bd) is not needed: given (C-ker), Proposition 2 of `k-core-by-homs.md` uses density in place of the boundary comparison.

**Agreement with `k-core-by-homs.md`.** Its §1 shows that a yes for the k-core term at objects with invertible cells at levels ≥ k gives density there. Its §2 shows that density, with t monic and passing, gives the lifting rule. The stop point above is (EF) at Δ, so the comparisons are density in another form, as it says. The low-core proof does not give density: its constructor is lax (`reviews/k-core-density-check-2026-12-22.md` §4). There, the stop point is passed by L₁(t).

**(EF) and the decorated interval.** I → I⁺, the interval with its edge undistinguished and then distinguished, is fully faithful at groupoid points (both homs between its points are points), bijective on points, and monic. It is not an equivalence. So it refutes (EF) and density in decorated structures. Those fail item 7 (the walking triangle), so it is no countermodel to items 1–8. It is the same example as for density, which fits (EF) and density being one question. A proof of (EF) must use item 7's lax clause: the min family I⁺ × D¹ → I⁺ is the (CF-1) failure.

**The candidate's constructor is not legal in our kernel either** (cold read, `reviews/invertibility-cores-exactness-r6-k-core-cold-read-2026-12-22.md` S1(b)). Spec §9.3's target condition allows cotensors and lax cotensors by fixed objects only. A cotensor by 𝔻_n, of varying dimension, is neither. The finite-limit trick [𝔻, S ⊔ ⊤] ×_{[𝔻, ⊤ ⊔ ⊤]} ℕ puts a colimit of the sort into the target, which `lim` forbids. A₀ is also undefined as a term (S1(a)): a finite coproduct over n < k would do. So the request cannot lead with that term as it stands. If density is the lead, the term is needed only as a consequence. The term with points Core(Y) and one arrow constructor over the (k − 1)-cores of the homs uses only the fixed cotensor [D¹, –]. It is legal, and `k-core-by-homs.md` §1 covers it too.

**For the final revision (held until the check of `k-core-by-homs.md`).** Lead with density from items 1–8 in general, (EF) as its equivalent form, and the k-cores as the consequence. Their remaining steps are monicity of t, i.e. (EF) at Δ, and closure, which is reduced one level down. Drop the all-n candidate, or state it with the legal homs-based term.

### 1.24 Plan: how close we are to removing SUB [2026-12-22, S64(c⁗)(ix); asked by Anthony through the coordinator]

> **Checked 2026-12-22 (`reviews/sub-narrowing-plan-check-2026-12-22.md`): does not pass as written.** No circle, and (OBJ-low) and (LINV-intro-rel) are sound. But Core_def needs (MIX-refl) and (MIX-iso), its use for `grpd_1` on INIT sorts violates the target condition, and the rule count goes up. A smaller change is proposed there, unchecked: `linv_p` over FULL, and SUB cut to the k-cores with k ≥ 1.

**Where it stands.** On paper, at sketch level, the groupoid core and every low core are derived terms with their lifting rules (§1.21, `low-cores-higher-cuts.md`). The k-cores (k ≥ 2) are open, and they are now one question with density (`k-core-by-homs.md`, r6). Closure of the k-test is reduced one level down (`k-test-closure.md`). The size of the replacement terms is not counted as a cost: they become opaque definitions (spec §1.1, S76), checked once and used by name. What is checked below is whether everything SUB gives can be *exported* that way.

**1. Dependency check: what uses SUB, and is there a circle?**

| User | How it uses SUB | Needed to build the replacement terms? |
|---|---|---|
| `grpd_k` (spec §3.2) | defined as the retract datum s_C : C → C^{≃k} over SUB's **k-core** | yes, at k = 1: (GLB)'s "U grpd_1", (G-abs)'s "G grpd_1", (OBJ-k) in the relative-mark term |
| (GRPD-intro), (GRPD-intro-rel) | (GRPD-intro) *is* SUB-uni at 1_C | (GRPD-intro-rel) yes, for t grpd_1 relatively (§1.18) |
| `linv_p` (spec §3.2) | the same datum over the **p-low core** | no |
| `linv_p` on a carrier (spec §9.3, S82) | one (OP) pair per level d < p over Sub(B; π_d), the profile with **only level d** marked: neither a low core nor a k-core | no |
| INIT's target condition (spec §9.3) | lists Sub(F; π) of a `lim` F as a target former | only through the carriers above |
| (G-abs) | premise G grpd_1 | yes: assembling tests over U |
| (T-hom-pt) | through (G-abs) or grpd marks | not by the cores line |
| (DESC-tr) | does not mention SUB; reads `grpd_1` only where its parameters are groupoids | no |
| The low-core proof | Core(Y) by SUB-uni for A₀; relative mark via (GRPD-intro-rel); (G-abs); (INV-pt) | yes, at k = 1 only |
| Case 2 of the relative-mark term (§1.18) | SUB-uni into Core(Y) | yes, at k = 1 |

*Is there a circle? Only at k = 1, and it breaks with the definable core.* Every use in the construction is of the groupoid core or of `grpd_1`. Core(Y) := Y ×_{[I, Y⊗I]} [I, Y⊗I]^♮ is a limit term whose lifting rule is proved without SUB (`groupoid-core.md` §1, the request's "Known"). So:
- define `grpd_1` as the retract datum over Core_def (s_C : C → Core_def(C), ε inv);
- restate (GRPD-intro) at k = 1 as Core_def's lifting rule at 1_C;
- restate the relative mark through the pullback t*Core_def.

Nothing in the low-core proof uses `grpd_k` for k ≥ 2, `linv_p`, or a low-core profile of SUB. So the derivation of the low cores does not depend on SUB once k = 1 is moved to Core_def. This has to be checked line by line in the write-ups; I found no other use.

**2. The intermediate step: SUB shrunk to the k-cores (and π_d).**
- *What goes.*
  - Every profile with a finite list of [inv] levels and tail ∅: the low cores, Sub(L; [inv]; ∅) included.
  - The profile Sub(L; ; inv), which becomes Core_def.
  - The empty-level profiles stay only as k-cores.
- *What stays.*
  - SUB with tail-inv profiles Sub(L; [], …, []; inv), k ≥ 2. They define `grpd_k`.
  - **Also the single-level profiles π_d**, unless the `linv_p` carrier datum is restated. That datum needs "a d-cell u with u ▹ p_X inv is inv" level by level. The p-low core states it only for cells whose faces below d are also inverted, so it is weaker. Two ways out: keep π_d in SUB; or replace the carrier datum by a relative mark `p linv_p` with an intro rule of (GRPD-intro-rel)'s form, which is a rule, not a former.
- *Is the kernel simpler?*
  - Rules: no fewer. SUB's rules are schematic in π. Its profile side condition gets narrower: "π a k-core or a π_d" in place of "π a closed inv profile".
  - Marks: `linv_p` becomes a datum over an opaque definition. `grpd_1` becomes a datum over a limit term. `grpd_k` for k ≥ 2 is unchanged.
  - Canonicity rows: SUB's C5⁺ rows cover fewer profiles. The derived terms need no row of their own, since C5⁺ is stated for the unfolded term (spec §1.5).
  - So the gain is a narrower former and two marks off SUB. It is not a shorter rule list.
- *Can the opaque definitions carry everything SUB exports?* Mostly yes, with two real costs.
  - *The lifting rule's premise* is hypothetical: h ∘ α ms_j for a generic j-cell α. An opaque definition takes first-order parameters. The premise can be made first-order. "h passes the low test of cut d" is equivalent to [Dʲ, h] factoring, for each j ≤ d, through FULL's V_j ⊆ [Dʲ, Y], the points whose principal cell is invertible. That is because FULL tests exactly groupoid-parametrised points, and a j-cell of W at a groupoid parameter is such a point of [Dʲ, W]. So ⟨h⟩ is o[h, f_1, …, f_d] with f_j : [Dʲ, W] → V_j over [Dʲ, h]. The user supplies the f_j by FULL-uni, whose premise is the usual binder premise.
  - *ε_h, (SUB-lift), (SUB-cons), (SUB-η)* are cells with parameters. Their `inv` marks are scheme marks on o[σ], which M_o allows.
  - *Cost 1: SUB-mark.* SUB-mark concludes (ι ∘ θ) ms_j for **every** cell θ of 𝒦(⊤, Sub). That is a mark on a composite with a variable θ, not on o[σ]. M_o cannot hold it. It can be exported as an opaque *evidence* family, θ ↦ evidence that ι ∘ θ is inv. But the mark judgment then no longer finds it by syntactic match (§2.3). Every consumer must accept inv evidence in place of the mark. The kernel already admits evidence at gap-mark and mix premises (PR 1587, `reviews/mix-evidence-2026-12-22.md`). Whether every reader of an inv mark does, whisker use rules included, has to be checked rule by rule.
  - *Cost 2: INIT targets.* The target condition allows Sub(F; π) of a sort F because SUB is a limit-type former with a pointwise model (spec §9.3: covariant, preserves limits, accessible). An opaque low core of a sort is built with INIT and a coequaliser, so it is not in the target list. Admitting it needs those three properties as exported lemmas, with proofs for the colimit-built term. No current signature uses a low-core profile in a target, since the carriers use π_d. So this is a loss of generality, not of a current use.
  - *Not a cost:* the term's size, by Anthony's point.

**3. If the k-cores are also had, what replaces the definitions of `grpd_k` and `linv_p`?**
- `grpd_k` := the retract datum over the opaque k-core term, as now, with (GRPD-intro) read as that term's lifting rule at 1_C. Its premise is made first-order by FULL, as above.
- `linv_p` := the retract datum over the opaque p-low core.
- The carrier datum needs π_d or a relative `linv_p` mark (item 2). With π_d gone, the relative mark is the way.
- SUB then disappears as a former. What is added: Core_def as a definition, the opaque low-core and k-core terms, evidence families for SUB-mark, and either relative `linv_p` or a term for π_d.

**Recommendation.** Do the intermediate step now. It needs no open result:
- move `grpd_1` and (GRPD-intro) at k = 1 to Core_def;
- derive the low cores as opaque definitions;
- narrow SUB to the k-cores and π_d.

The k-cores wait on r6. Before the spec changes, two checks are needed:
- that no reader of an inv mark requires the syntactic SUB-mark (Cost 1);
- a line-by-line pass of `low-cores-higher-cuts.md` and §1.18 for uses of SUB beyond Core.

Owner: this thread. Spec text after both checks.

### 1.25 Two refinements of the SUB plan [2026-12-22, follow-up to §1.24, suggested by the coordinator]

**(A) Exporting SUB-mark as a mark, not as evidence.** The fact to export is: for a low core S := LowCore_p(C) with inclusion ι, every j-cell θ of 𝒦(⊤, S) with 1 ≤ j < p has ι ∘ θ `inv`. Two ways to do it.

*Way 1: a scheme mark on ι (the coordinator's idea).* Declare Pres_J(t : S → L) := ∀ θ a j-cell of 𝒦(⊤, S), j ∈ J. (θ ▹ t) [Inv], and put Pres_{[1,p)} in M_ι. (opq-mark) allows scheme marks, and (S-∀) is a generic rule of the judgment. So each ι ∘ θ gets the mark itself, and no reader has to accept evidence. This works as an interface. It fails in two places:
1. *Admission.* The body must satisfy |Δ| ⊢ b_ι Pres_J. ∀-clauses have no intro in general (§3.9, (S-∀)). Only Grpd_k and Trunc_n have a one-level generic intro. So Pres_J needs its own (PRES-intro): from a derivation of (θ ▹ t) inv for generic θ, conclude t Pres_J. Its premise at t := ι is the low test at ι, which `low-cores-higher-cuts.md` proves. Its soundness is substitution of the generic θ. Prop. 8.2's collapse argument for Ps uses y composed before t in a Gray tensor. θ ▹ t is a whisker, so that argument does not apply as it stands, but this is not yet checked. The rule replaces SUB-mark, so the rule count does not change.
2. *Suspension stability.* A scheme must be suspension-stable (§3.9). The clause names the fixed object ⊤, and a suspended copy, whose base is a 2-cell in a hom, has no terminal object to name. The ⊤ cannot be dropped: over a general source W, a j-cell of 𝒦(W, S) has naturality cells one level up, which a low core does not invert.

*Way 2 (recommended): an object mark on S, and a cell reader.* Put `linv_p` in M_S, since (opq-mark) allows object marks. Add the cell reader (OBJ-low): θ a j-cell of 𝒦(⊤, C), C linv_p, 1 ≤ j < p ⟹ θ inv. It is (OBJ-k)'s counterpart and reads the atom as a shortcut. Then ι ∘ θ is a whisker of an inv cell, so it is inv by the closure rules, as a judgment. Object marks are not schemes, so suspension stability does not arise. `linv_p` is already read on C's own cells. Two points remain:
- *The circle in admission, broken by staging.* `linv_p` is the datum over the low core, so o_S cannot carry it directly: M_o may not mention o. So:
  1. o₁ := LowCore_p, with no mark;
  2. `linv_p` := the retract datum over o₁;
  3. o₂ := o₁ with M = {linv_p}. Its body mark is the datum s : o₁(C) → o₁(o₁(C)), from o₁'s lifting rule at the identity. The premise is that the cells of o₁(C) below level p are inv. That follows from the low test at ι, together with the relative mark "ι grpd_1 relatively" from cut one (§1.18), which reflects inv along ι.
- *(OBJ-low) is not admissible from the datum.* The admissibility argument for (OBJ-k) (§3.3) uses (SUB-tail) on θ ▹ s_C. For `linv_p` the same step needs exactly the fact being exported, so (OBJ-low) has to be a primitive reader. It is sound by the reading of `linv_p`: in Cat_ω, C's cells below p are invertible. It adds one reader rule. It does not need SUB-mark.

*For the k-cores, nothing is needed.* SUB's k-core profile marks no low level, so SUB-mark says nothing there. (SUB-tail) is the statement "S grpd_k": an object mark, exported by the same staging, and read by (OBJ-k). So Cost 1 of §1.24 shrinks to one reader rule, and only at the low cores.

**(B) Relative `linv_p` in place of the single-level profiles π_d.** This works. It leaves SUB with only the k-cores.
- *The mark.* "p linv_p (relatively)" on p : S → T reads: a d-cell u of 𝒦(⊤, S) with 1 ≤ d < p is inv as soon as u ▹ p is. That is exactly what the d-th π_d pair of the low-cell datum says (spec §9.3). On an unbased sort it is the absolute mark.
- *Intro.* (LINV-intro-rel) has (GRPD-intro-rel)'s form, at a fixed source ⊤ and with no (GLB), because lax homs raise dimensions:
  Γ, α a generic d-cell of 𝒦(⊤, S), β : (α ▹ p)^{inv} ⊢ inverse data for α, for each 1 ≤ d < p ⟹ p linv_p relatively.
- *Use.* The evidence former rel(p; e) of §3.7, extended to the levels d < p at source ⊤.
- *Generic model.* The premise is the one the spec already proves for μΔ → B ("Generic model": π_{X,Δ} ∘ u is inv by the use rule, so its Λ is inv by (LAM-inv), and u is joined to Λ by an inv cell). It is now met as (LINV-intro-rel)'s premise, not as SUB-uni's at ⟨π₁⟩.
- *Semantics.* Conservativity at level d is right orthogonality to the single map Dᵈ → J_d, which inverts the top cell. That map is an epimorphism, so lifts are unique. The models with relative `linv_p` therefore form a small-orthogonality class, and μΔ exists by the same reflectivity argument as for relative `grpd_k`.
- *A possible gain.* The spec's scope note says that "Sub(X; π) is not a right-strong target, so INIT's directed clause and (INIT-lax) do not cover a `linv_p` carrier with p ≥ 2". With no Sub(X; π_d) entries, that reason is gone. Whether the directed clause then covers these carriers is to be checked.
- *Cost.* One intro rule and one evidence case. This mirrors relative `grpd_k`.

**Outcome.** With (A) Way 2 and (B), SUB keeps only its k-core profiles. The kernel gains:
- the staged opaque low cores;
- (OBJ-low);
- (LINV-intro-rel) and rel at levels below p;
- Core_def in place of the groupoid core.

What still needs checking:
- (OBJ-low)'s soundness reading;
- the staging step's premise, the cells of o₁(C) below p, at proof level;
- whether the directed INIT clause covers relative-`linv_p` carriers.

The checks of §1.24 shrink to the line-by-line pass of the low-core write-ups. With Way 2, no reader needs evidence.

### 1.26 The three checks of §1.25 [2026-12-22, sketch]

**1. (OBJ-low) is sound.** The rule says: θ a j-cell of 𝒦(⊤, C), C linv_p, 1 ≤ j < p ⟹ θ inv. In Cat_ω, `C linv_p` means that every cell of C of dimension d, 1 ≤ d < p, is invertible (spec §3.2). A j-cell of 𝒦(⊤, C) is such a cell. So the conclusion holds at every instantiation, since marks are judged at each instantiation of Γ.
- *Scope.* The rule is stated for 𝒦(⊤, C) only. Over a general source W, a j-cell of 𝒦(W, C) has naturality cells of higher level, which `linv_p` does not invert. For the same reason there is no gap reading at shape inputs, as (OBJ-k) has: a shape input ⟦Dᵏ⟧ raises dimensions.
- *What it does not touch.* `linv_p`'s other reader, the target clause of `mix(P|Q)`, is unchanged.

**2. The staging premise holds, given cut one.** o₂ := o₁ with M = {linv_p} needs |Δ| ⊢ o₁(C) linv_p. As a datum this is s : o₁(C) → o₁(o₁(C)), from o₁'s lifting rule at 1_{o₁(C)}. Its premise is that 1 passes the low test of cut p − 1: every generic j-cell α of o₁(C), 1 ≤ j < p, is inv (at groupoid parameters, by (GLB)).
- ι ∘ α is inv: that is the low test at ι, proved in `low-cores-higher-cuts.md`, the fact the lifting rule's soundness rests on.
- ι reflects inv: "t grpd_1 relatively" for the term's map t = ι (§1.18, via (GRPD-intro-rel) with (GLB)/(GLB-Σ)). So α is inv by rel(ι; e).
- No circle: cut one's relative mark uses Core_def and (GRPD-intro-rel), not `linv_p` (§1.24 item 1).

**3. The directed INIT clause and relative `linv_p` carriers: half the gain.** The directed clause needs right-strong targets, which preserve the lax cotensors –/⟦Dᵏ⟧ (spec §9.3, (PW)). With the π_d entries gone, the question is whether the relative mark transfers to the pointwise model on A/⟦Dᵏ⟧.
- *Pseudo part: yes.* A d-cell of the pseudo cotensor has its components as d-cells of X and invertible naturality cells. So it is inv as soon as its components are, and the relative mark holds componentwise.
- *Lax part: no.* A d-cell of 𝒦(⊤, A/⟦Dᵏ⟧) for the lax cotensor has naturality cells up to level d + k. Relative `linv_p` reflects only below p, so for d + k ≥ p the image being inv does not make the cell inv.
- *So:* the scope note can be narrowed. A relative-`linv_p` carrier is covered by the directed clause's pseudo cases (PW-rs with pseudo limits). It is not covered by (INIT-lax) or the lax cotensor, for this new reason. The old reason was that Sub(X; π) is not right-strong. This is the (PW-mark) exclusion again ("not the entries of linv_p, p ≥ 2, which A/⟦Dᵏ⟧ need not satisfy"), which now reads as a mark rather than as entries.

**Outcome.** All three checks of §1.25 pass at sketch level, with check 3 a partial gain. The intermediate step can go to the spec as a proposal:
- Core_def for `grpd_1`;
- the staged opaque low cores and (OBJ-low);
- relative `linv_p` with (LINV-intro-rel);
- SUB narrowed to the k-cores.

What remains before spec text is the line-by-line pass of `low-cores-higher-cuts.md` and §1.18 for uses of SUB beyond Core (§1.24). Owner: this thread.

> **Checked 2026-12-22 (`reviews/sub-narrowing-plan-check-2026-12-22.md`, PR 2232): §§1.24–1.27 do not pass as a spec plan.** No circle was found, (T-hom-pt) and (DESC-tr) included. (OBJ-low) and (LINV-intro-rel) are sound, the latter with its hypothesis written as a telescope. But: (1) Core_def needs (MIX-refl) and (MIX-iso) (§1.6), which the spec lacks and the plan did not count; (2) Core_def breaks `grpd_1` on INIT sorts, since s_X's target Core_def(X) contains X ⊗ I, which `lim` excludes; (3) the kernel grows (one rule out; four rules, a `rel` case and a primitive relative mark in). **The check proposes a smaller change instead (§4 there, unchecked):** define `linv_p` through FULL, with V_d(C) := Full([⟦Dᵈ⟧, C]; θ. θ inv) and a section of V_d(C) → [⟦Dᵈ⟧, C] for each 1 ≤ d < p (relative to the base); intro FULL-uni, reader (FULL-mark) with (S-conj), one `lim` clause for V_d. Then SUB is cut to the k-cores with k ≥ 1, keeping the core, and SUB-mark goes; no low cores, staging or DESC^v. The intermediate step of §§1.24–1.27 is superseded by that proposal if its reading passes; the spec change is then this thread's. §5 there: the marks do not need the k-cores (cotensor datum, `grpd-datum.md` §7.1.4); only (O-colim) and (O-init-g) at k ≥ 2 still use them.

### 1.27 Line-by-line pass: SUB in the low-core proofs [2026-12-22]

I went through §1.18 and `low-cores-higher-cuts.md` for every use of SUB, of a mark defined through SUB, and of a rule whose premise reads such a mark.

| Place | Use | After the intermediate step |
|---|---|---|
| §1.18 (E), second repair | SUB-uni into Core(Y) | Core_def's lifting rule |
| §1.18 case 2 of the relative mark | "U grpd_1, so SUB-uni puts t f_s through Core(Y)" | grpd_1 over Core_def, then Core_def's lifting rule |
| (GLB), (GLB-Σ) | premise U grpd_1 | grpd_1 over Core_def |
| (G-abs) (spec §6) | premise G grpd_1 | grpd_1 over Core_def |
| (GRPD-intro-rel) | concludes a relative mark read through rel(p; e) | unchanged: no SUB in its statement or use |
| (LIFT-inv) at SUB's β̄, ē | not used by the low-core proofs | n/a |
| `low-cores-higher-cuts.md` | no direct use; it builds on §1.18, (G-abs), (INV-pt), DJ_L, FULL and INIT; line 140 only names the SUB profiles it replaces | unchanged |

No proof uses `grpd_k` for k ≥ 2, `linv_p`, or a SUB profile other than the groupoid core. **So the intermediate step of §§1.24–1.26 is complete at sketch level.** What Core_def has to supply is SUB-uni's interface at the profile `; inv`: the factorisation ⟨h⟩ with ε_h, and the cell clauses (SUB-lift), (SUB-cons) and (SUB-η). §1 gives these from the limit-term definition. Their export as opaque definitions follows §1.24 item 2, with the lifting premise made first-order by FULL at V_1.

*Next.* A spec proposal for the intermediate step (chapters 3, 6 and 9 and the kernel summary), and the matching Agda/Rocq work under standard 9. That work goes to "Move the formalization to Rocq". Owner of the proposal: this thread.

### 1.28 Three kernels compared: (EQ-pt) without SUB, (EQ-pt) with SUB's core, and the FULL-based shrink [2026-12-22; plan, counts honest per the PR 2232 check]

*Inputs.*
- (EQ-pt): `collage-rule.md` §§0, 5 (PR 2248, under check).
- The FULL-based shrink: `reviews/sub-narrowing-plan-check-2026-12-22.md` §4 (PR 2232, reading under way).
- The cotensor datum for `grpd_k`: `grpd-datum.md` §7.1.4, checked relative to Lemma F.

All three kernels share the FULL-based `linv_p`: V_d(C) := Full([⟦Dᵈ⟧, C]; θ. θ inv), with sections s_d and a single `lim` clause for V_d. None of them needs a low core as an object.

**K_C — the present kernel with the FULL-based shrink (no (EQ-pt)).**
- SUB is cut to the k-cores, k ≥ 1, the groupoid core included. SUB-mark goes, and the side condition becomes one number.
- `grpd_k` stays the retract datum over SUB's k-core. `grpd_1` on INIT sorts is unchanged.
- (O-colim) and (O-init-g) work at every k, by SUB.

**K_B — (EQ-pt), with SUB kept only for the groupoid core.**
- SUB has the single profile `; inv`, and SUB-mark goes.
- `grpd_1` stays the SUB datum, so INIT sorts are unchanged.
- `grpd_k` for k ≥ 2 becomes the cotensor datum s : [Dᵏ, X] → [Dᵏ⁻¹, X], d ∘ s ≅ 1. Its target is `lim`. (GRPD-intro) and the last step of (T-hom-pt) meet it directly.
- (O-colim) and (O-init-g) at k ≥ 2 lift into the k-cores T_k. T_k exists with its lifting rule by (D)^k from (EQ-pt), with closure and monicity as checked sketches. The T_k become opaque definitions, one per numeral k.
- (INV-pt) is derived from (EQ-pt). So the clause "(FULL-mark) at maps" goes. This is written for 1-cells; for k ≥ 2 it is expected but not written (`collage-rule.md` §5).

**K_A — (EQ-pt) and no SUB.**
- `grpd_k`, k ≥ 1, are all cotensor data. At k = 1 this is s : [D¹, X] → X with d ∘ s ≅ 1. It repairs `grpd_1` on INIT sorts, because the target X is `lim` (PR 2232 §3(b)).
- The groupoid core becomes the limit term Core_def. Its factorisation needs no new rule. But SUB-η needs (MIX-iso), and SUB-tail ("cells into the core are inv") needs (MIX-refl) and (MIX-iso) (§1.6). **Neither is in the spec.** Possibly (EQ-pt) gives them: SUB-tail at a cell between maps into Core_def is a pointwise question, and (INV-pt) follows from (EQ-pt) for pseudo cells. But tail cells may be lax, and I have no proof. So K_A needs either the two MIX rules or that derivation.
- (O-colim) at k = 1 uses Core_def's rule; at k ≥ 2 it uses T_k as in K_B.

**Counts.** "Now" is the present spec.

| | Now | K_C | K_B | K_A |
|---|---|---|---|---|
| SUB | 6 rules, any inv profile | 5 rules, profiles k-cores k ≥ 1 | 5 rules, one profile (core) | none |
| New primitive rules | – | none | (EQ-pt); the gap reading of (OBJ-k), k ≥ 2, kept as a clause (§1.30) | (EQ-pt); the same clause. (MIX-refl), (MIX-iso) are derived (PR 2275) |
| Rules that go | – | SUB-mark | SUB-mark; "(FULL-mark) at maps" (k = 1 written, k ≥ 2 expected) | all of SUB; "(FULL-mark) at maps" as in K_B |
| `grpd_1` | SUB datum | SUB datum | SUB datum | cotensor datum (k = 1) |
| `grpd_k`, k ≥ 2 | SUB datum | SUB datum | cotensor datum | cotensor datum |
| `linv_p` | SUB low cores | FULL V_d | FULL V_d | FULL V_d |
| Object marks with a primitive use | 1 (relative `grpd_k`) | 1 | 1 | 1 |
| `lim` clauses | Sub(F; π) | Sub(F; k-core), V_d | Sub(F; core), V_d | V_d; INIT sorts with `grpd_1` change their signature to the cotensor datum |
| Canonicity rows | SUB (all profiles), FULL, INIT | SUB (k-cores), FULL, INIT | SUB (core), FULL, INIT, (EQ-pt) (a mark row, sketch) | FULL, INIT, (EQ-pt); Core_def's cell rules need rows if they are new rules |
| Derived terms needing their own proofs | – | – | T_k, k ≥ 2: closure and monicity are checked sketches | T_k as in K_B, plus Core_def's η and tail |

Opaque definitions need no rows of their own: C5⁺ is stated for the unfolded term (spec §1.5).

**What each can do that the others can't.**
- *Only K_A and K_B.*
  - Density (D)^k at every finite k, and (EF) for every object, including those with non-invertible cells at every level, which no form of SUB reaches.
  - (COLL): maps into cones, suspensions and collages by their values on the fibres and the crossing arrows, and profunctors X ⇸ Y equivalent to objects over I.
  - Pointwise detection of invertibility, (INV-pt), as a consequence, so FULL loses its clause at maps.
- *Only K_C (and the present kernel).*
  - The k-cores for all k by one schematic rule, each with SUB's own cell rules (SUB-lift, SUB-cons) and canonicity row. In K_A and K_B, T_k is a separate term for each numeral, whose cell rules are derived from INIT, Q and the lifting rule.
  - There is no new primitive assumption, and none whose soundness is still being checked.
- *K_B over K_A.* It needs no MIX rules and no change to INIT signatures, and it keeps the groupoid core as a former with its tail rule (`grpd_1` everywhere reads it).
- *K_A over K_B.* There is no SUB at all. Every invertibility mark is a datum over limits, FULL and INIT.
- *Shared limits.* None gives a directed J beyond DJ_L (`collage-rule.md` §5). The scope note for (INIT-lax) stays in all three (§1.26 item 3).

**Recommendation.**
1. Take K_C first, if the FULL-based shrink passes its reading. It needs nothing open.
2. Take K_B next, if (EQ-pt) passes its check. It adds one rule and removes two (SUB's k ≥ 2 profiles, as one side condition, and FULL's clause at maps). It also gives density.
3. Take K_A only if (EQ-pt) is shown to give SUB-η and SUB-tail for Core_def, or if (MIX-refl) and (MIX-iso) are wanted for their own sake. Until then K_A trades the core's 5 rules for 2 or 3 new ones plus an INIT signature change.

Owner of the spec side: this thread, once the checks pass. The matching formalization goes to "Move the formalization to Rocq" (standard 9).

### 1.29 After the checks: the FULL-based shrink's gap, K_A's MIX rules derived, and the K_B spec draft [2026-12-22]

*The FULL-based shrink* (`reviews/sub-narrowing-section4-check-2026-12-22.md`, PR 2260). The rules are right. Do not cut SUB's finite profiles yet.
- **G1.** (T-init) for a free sort marked `linv_p` (`truncation-of-initial-models.md` §2(d)) uses the p-low core as a model in a retract argument, and V_d has no such object. Repair candidate: §3's explicit μΔ° with `linv_p` closure lemmas for ×, ∐ and nested μ. Until then the π_d profiles stay. Owner: this thread.
- **P1.** "Sub(–; π) preserves limits" holds only for pseudo limits; lax cotensors are a counterexample. Not a regression. Fixed in spec §9.3's wording by the K_B draft.
- `Binder/Sub` encodes every profile, so after a narrowing it encodes a superset. Noted in spec §6.9's status.

So K_C, as planned in §1.28, waits on G1 too: both K_C and K_B move `linv_p` to V_d.

*K_A's MIX rules* (`collage-rule.md` §8, PR 2264, argued by hand, **unchecked**). (MIX-refl) and (MIX-iso) are derivable, at evidence, from (×-out), DESC₀ and DJ_L, using none of (EQ-pt), (INV-pt), FULL, SUB and `grpd_1`. A gap mark is eliminated by (×-out): a marked map factors through W × I, where the mixed cell of θ and e is degenerate in both projections. SUB-η comes from (SUB-cons) (§8.3 there). The tail is exported by applying it once to the universal arrow of Core(Y), which gives Core(Y) the cotensor datum for `grpd_1`. This answers the question of §1.28: K_A needs no new mark rule besides (EQ-pt). Its remaining costs are the change of `grpd_1` on INIT sorts and Lemma F (`grpd-datum.md` §7.1.4) for the levels above 1; the case of a shape input in another gap is only indicated. §1.28's row "New primitive rules" for K_A becomes "(EQ-pt)", pending the check of §8. Its §5 also confirms that SUB's k-cores are not known to give density.

**Revised order.** K_B and K_A now differ only in the core: K_B keeps SUB's core with its 5 rules; K_A replaces it by Core_def with derived rules, at the cost of the INIT signature change. All three kernels wait on G1 for `linv_p`. The K_B spec text is drafted (below), because it is the one whose every step is checked or a checked sketch; the K_A text follows once §8 is checked.

*The K_B spec draft.* Spec ch. 3 §3.3 gains (EQ-pt) with the four additions of `reviews/eq-pt-check-2026-12-22.md` (tower scope, lax cotensor, canonicity row, no corecursive certificate in the evidence) and a statement that it may make the kernel stronger; (INV-pt) is re-derived from it; "(FULL-mark) at maps" is removed and stated as derived; ch. 6 §6.9 states that the k-cores T_k are expected to be derivable from (EQ-pt), to be exported once their bodies are written, with their status stated plainly (amended after the reading by "Verify coherence for homwise Steiner diagrams": SUB's k-cores are not known to give (D)^k even at finite k; the evidence head carries the cell e, eqpt(v; e₁; w. (j, e, e₂)), in ch. 3's grammar and destructor list), and the planned narrowing of SUB to the core with its three preconditions and owners; ch. 9 says pseudo limits; the kernel sheet follows. SUB's profiles are unchanged until G1 and the cotensor datum land.

*The planned narrowing of SUB to the core (K_B; superseded as the target by K_A, §1.30, but its preconditions 1 and 2 are shared)*, kept out of the spec until it is in force: Once the derived k-cores carry every use of SUB's k-core profiles, SUB keeps only the profile `; inv`. Preconditions, each with its owner:
1. `grpd_k` for k ≥ 2 moves from the retract datum over Sub(C; [], …, []; inv) to the cotensor datum s : [Dᵏ, X] → [Dᵏ⁻¹, X], d ∘ s ≅ 1 (`notes/grpd-datum.md` §7.1.4). Owner: "Derive groupoid marks from the core".
2. `linv_p` moves to the FULL datum over V_d(C) := Full([⟦Dᵈ⟧, C]; θ. θ inv) (`notes/reviews/sub-narrowing-plan-check-2026-12-22.md` §4, checked in `notes/reviews/sub-narrowing-section4-check-2026-12-22.md`). Its gap G1, (T-init) for a free `linv_p` sort, which uses the p-low core as a model, must be closed first; and chapter 9's "preserves limits" for Sub(–; π) and V_d must say *pseudo* limits (P1). Owner: this thread.
3. (O-colim) and (O-init-g) at k ≥ 2 are restated through T_k.

Until all three hold, SUB's rules above stand unchanged.

### 1.30 K_A is the target: no SUB at all [2026-12-22; after `reviews/core-without-sub-check-2026-12-22.md`, PR 2275]

*The check.* `collage-rule.md` §8 holds after four repairs, which the review writes out (§§2–4 there). Core(Y) := Core_def needs no new mark rule: (SUB-cons), (SUB-η) and (SUB-tail), at the last gap and at inner gaps, follow for cells of every level and lax families over any object, from (×-out), marked evaluation, `conj`, the target clause, DESC₀, DESC₁ and (FIB-tr). Nothing used rests on SUB, (EQ-pt), (INV-pt) or FULL, and there is no circularity. (OBJ-1) at all levels and all gaps is derivable from the cotensor datum s : [I, G] → G, by the short route of the review's §5 (no Lemma F at k = 1).

*The one condition, shared by K_A and K_B.* For k ≥ 2, the gap reading of (OBJ-k) (cells of level ≥ k of a `grpd_k` object are `inv` at a shape input in an inner gap) is derived today from (SUB-tail) at every gap through SUB's k-cores (`grpd-datum.md` §3.3). Once those go, it is kept as a primitive clause of the mark judgment. It is sound, because Cat_{k−1} is an exponential ideal for both Gray homs, and it costs no former and no new text in spec §8.1. A derivation by (EQ-pt) is attempted by "Derive groupoid marks from the core".

**K_A against K_B**, with the condition counted in both.

| | K_B: (EQ-pt), SUB for the core | K_A: (EQ-pt), no SUB |
|---|---|---|
| Binding formers | BREP, FULL, SUB | BREP, FULL |
| Primitive rules for the core | SUB-form, -uni, -lift, -cons, -tail (5), plus SUB-mark gone | none: Core_def is a limit term, an opaque definition; its five rules are derived (PR 2264 §8 with PR 2275's repairs) |
| New primitive rules | (EQ-pt); the gap clause | (EQ-pt); the gap clause |
| `grpd_1` | retract datum over Sub(C; ; inv) | cotensor datum s : [D¹, C] → C, d ∘ s ≅ 1 |
| `grpd_k`, k ≥ 2 | cotensor datum | cotensor datum |
| `linv_p` | V_d (needs G1) | V_d (needs G1) |
| INIT sorts marked `grpd_1` | unchanged | signature uses the cotensor datum; its target X is `lim`, which repairs the PR 2232 §3(b) defect rather than adding one |
| `lim` clauses | Sub(F; core), V_d | V_d |
| Canonicity rows | SUB (core), FULL, INIT, (EQ-pt) | FULL, INIT, (EQ-pt) |
| Object marks with a primitive use | 1 (relative `grpd_k`) | 1 |
| Soundness rows to argue | SUB's, (EQ-pt)'s | (EQ-pt)'s; Core_def's rules are derivations, sound with the rules they use |

*What each can do.*
- The same objects and the same marks: Core(Y) has the same universal property in both, and in both `grpd_1` objects have the same cells inverted at every gap.
- *In K_B* "a cell into the core is `inv`" is a judgment by (SUB-tail), found by a syntactic match at each occurrence of Sub.
- *In K_A* it is evidence at first. Applied once to the universal arrow of Core(Y), the tail gives Core(Y) the `grpd_1` datum as an object mark. From then on (OBJ-1) reads every cell into Core(Y) by the judgment, as for any `grpd_1` object. So in practice the two are level.
- *Example.* For θ : f ⇒ g in 𝒦(X, Core(Y)), K_B concludes θ inv by (SUB-tail). K_A concludes Core(Y) grpd_1 once, by the exported datum, and then θ inv by (OBJ-1). Both conclusions are bare judgments.
- *Only K_B:* the core's cell rules are primitive, so they need no proof, but they need a soundness and canonicity row.
- *Only K_A:* one former fewer, five rules fewer, one `lim` clause and one canonicity row fewer, and every invertibility mark is a datum over limits, FULL and INIT.

**Decision.** K_A comes out ahead, so it is the target (the coordinator's criterion: ahead or level, and one former fewer is a gain in itself). K_B is not pursued as a separate spec state. PR 2272, merged, contains only what both share: (EQ-pt), (INV-pt) from it, the removal of FULL's clause at maps, the k-cores from (EQ-pt), and "pseudo limits". G1 is needed by K_A too, since without SUB there is no low core, so its repair goes on (below).

**Preconditions for the K_A spec change, each with its owner.**
1. The repairs of PR 2275 §§2–4 written into `collage-rule.md` §8. Owner: "Verify the repaired inner interchange proof".
2. `grpd_1` as the cotensor datum, with the short proof of PR 2275 §5 recorded in `grpd-datum.md`; `grpd_k`, k ≥ 2, as the cotensor datum; the gap clause kept, and its derivation attempted. Owner: "Derive groupoid marks from the core".
3. (O-colim) and (O-init-g) at every k without SUB-uni. *Update 2026-12-22:* the k = 1 row is in `grpd-k-cotensor.md` §9 (PR 2297): the datum is s_C : [I, C] → C, Option A's Sub entries go, and the gap clause (OBJ-gap) is needed only at k ≥ 3. (O-colim) needs no T_k at any k (§1.31). Item G, the (GLB) form of the premise, now covers every k; its owner is "Derive groupoid marks from the core". At k = 1 they use Core_def's rule. At k ≥ 2 they go through T_k, whose bodies are not yet written as kernel terms, or directly from the cotensor datum if a route is found. T_k's bodies: this thread. A direct route: "Derive groupoid marks from the core", with the clauses of item 2.
4. `linv_p` through V_d, with G1 closed: Lemma V below, by this thread, then an independent check.
5. The spec text: Core(Y) as the opaque definition Core_def with its derived rules in ch. 6 §6.9 (replacing SUB), the datum change in ch. 3 §3.2 and ch. 9 §9.3, the gap clause in ch. 3, and the kernel sheet. Owner: this thread, written once items 1, 2 and 4 are in.
6. Formalization: the Rocq kernel gets no SUB former. Owner: "Move the formalization to Rocq", with "Prove SUB's binder laws", which is told.

**Lemma V (repair of G1)** [in-house, 2026-12-22, argument level; checked: CORRECT WITH PRECISIONS P1–P4, applied (`reviews/lemma-v-check-2026-12-22.md`, PR 2276)]. Let Δ be a signature of `truncation-of-initial-models.md` §1, with a free sort marked `linv_p`, so that every parameter and capped sort it depends on carries `linv_p`. Let Δ° drop the marks on free sorts, X := μΔ°, and 1 ≤ d < p. Then ι : V_d(X) → [⟦Dᵈ⟧, X] has a section g with an `inv` cell ι g ≅ 1. This is the `linv_p` datum for X, with s_d := g. It uses no SUB and no (EQ-pt).

*Proof.* After the reductions (a)–(c) of §4 there (nested μ, capped sorts as the parameter Q₀, `inv` operations through F_k), X is the initial algebra of a polynomial S(Y) = ∐_j A_j × Y^{k_j}, with parameters carrying `linv_p`. F_k is `trunc 0`, so it carries `linv_p` by the entailment from `grpd_1`, and Q₀ carries it by the condition of §1. The datum transports along the equivalences of the reductions, since V_d is functorial and FULL is invariant. Take one sort first. Write L := [⟦Dᵈ⟧, X] and V := V_d(X).
1. *L is a fixed point.* [⟦Dᵈ⟧, –] preserves finite products, being a limit. It also preserves finite coproducts: a cell W ⊗ Dᵈ → A ⊔ B splits along a splitting of W, since Dᵈ is connected (spec §9.0, row T-coprod; the same step as §3 step 1 there). With Lambek, a_L : S_L(L) ≃ L, where S_L(Y) := ∐_j [⟦Dᵈ⟧, A_j] × Y^{k_j}.
2. *A height.* ht : L → ℕ is the 0-source src : L → X followed by the height h of X. Two facts give Lemma F's recursion (P1): src is natural in the coefficient, and src commutes with step 1's product and coproduct comparisons (the coproduct one through the copairing of the [⟦Dᵈ⟧, in]). So ht ∘ a_L ≅ h ∘ a_X ∘ S(src), which is max(1 + ht(l_i)). Only restriction along the 0-point enters, so laxness of the d-cells does not matter.
3. *V is an S_L-algebra over ι.* On each summand [⟦Dᵈ⟧, A_j] × V^{k_j} separately, as in §4(d), apply FULL-uni to a_L ∘ S_L(ι). Its premise is judged at a generic point w. The first component π₀ w is a d-cell of A_j, which is `inv` because A_j carries `linv_p` and d < p (the reader of the V_d datum). The others are ι π_i w, which are `inv` by (FULL-mark) at points. The tuple is `inv` by (LIFT-inv) for the product, and its whisker by the operation a_j is `inv`. Copairing gives b : S_L(V) → V with ε : ι b ≅ a_L S_L(ι).
4. *Recursion into V.* Put Y := V ⊔ ⊤, and extend b to b_⊥ : S_L(Y) → Y, equal to b on V-arguments and ⊥ otherwise, by (U-⊔). Let Φ_V(f) := b_⊥ ∘ S_L(f) ∘ a_L⁻¹ on L\Y, and let r_V : ℕ → L\Y be given by INIT, with r_V(0) ≅ ⊥ and r_V ∘ s ≅ Φ_V ∘ r_V. Do the same with Y′ := L ⊔ ⊤ and a_L, which gives r_L. By Lemma F steps 3–4 at h = 1, r_L(m) ≅ q_1(–, m), which is l where lt(ht(l), m) and ⊥ elsewhere.
5. *Comparison.* ι ⊔ 1 : Y → Y′ intertwines b_⊥ with (a_L)_⊥, up to ε. So postcomposition with it intertwines Φ_V with Φ_L, and by INIT-J2 for ℕ, (ι ⊔ 1) ∘ r_V ≅ r_L ≅ q_1.
6. *Diagonal.* Restrict along (1, s ∘ ht) : L → L × ℕ. This gives g_⊥ : L → Y with (ι ⊔ 1) g_⊥ ≅ in_L, since lt(ht(l), s(ht(l))) is true. By DESC over ⊤ ⊔ ⊤ (coproducts are disjoint and universal, T-coprod, with ∅ strict), the pullback of in_L along ι ⊔ 1 is in_V (P4). So g_⊥ factors as in_V ∘ g, and ι g ≅ 1_L because in_L is full and mono (Prop. U). ∎

For several sorts, use ∏_i L_i\Y_i as in Lemma F. **The recursion runs jointly over the dependence closure D of the marked sort** (P2): all free sorts it depends on, directly or through other sorts, including unmarked ones, which §1 does not require to carry the mark. Example: X `linv_2` with e : Z → X and b : B → Z, Z unmarked; step 3 for X needs V_1(Z). Every parameter and capped sort below D carries `linv_p` by §1's "through other sorts" clause, so the joint run works and gives the datum on every sort of D. Then μΔ° carries `linv_p`, so it is a model of Δ, and the rest of §4(d) is unchanged.

*Why this avoids the obstacle of PR 2260.* The check said initiality only gives X → V_d(X), which sends points to degenerate cells. Lemma V does not use initiality of X against V. It uses Lemma F's bounded recursion on the fixed point L = [⟦Dᵈ⟧, X] itself. L is not known to be initial, but it has a height, and that is all the recursion needs.

*Uses.* INIT for ℕ and the height, (U-⊔), T-coprod, Prop. U, FULL-uni, (FULL-mark) at points, (LIFT-inv), and Lemma F steps 3–4, which are machine-checked in `Descent/TInitDerived`. It does not use SUB, (EQ-pt), or preservation of coproducts by V_d.

*Inputs it uses in K_A* (P3). (i) ℕ `grpd_1` and §9.6's source clause (Lemma F step 3), and F_k `trunc 0`: these are precondition 3 at k = 1. (ii) `grpd_1` ⇒ `linv_p` for F_k: the spec states it through SUB-uni; over FULL it is FULL-uni at 1 on [⟦Dᵈ⟧, C], with its premise given by (OBJ-1). (iii) Q₀'s `linv_p`, the generic-model datum of spec §9.3, stated there over Sub(X; π_d): it needs the same premise fed to FULL-uni. (ii) and (iii) are part of the spec text (precondition 5).

*Out of scope.* Sorts over a base. The relative low-cell datum needs a V_d form with source X ×_B V_d(B), written in the §9.3 rewrite (precondition 5).

**So G1 is closed at argument level, given precondition 3 at k = 1.**

### 1.31 The k-cores T_k as kernel terms [2026-12-22; definitions, for the proof by "Check the strict inner interchange proof"]

These are the bodies of the opaque definitions that spec ch. 6 §6.9 ("k-cores from (EQ-pt)") says are to be written. They are the term of `reviews/k-core-monicity-2026-12-22.md` §3 (r6's T), in the entry forms of spec §9.3 (SORT, OP, CELL) and the colimits of §6.3. There is one definition for each numeral k, in the context (Y : ⋆), defined by recursion on k at the meta level. I = ⟦D¹⟧ throughout.

**k = 1.** T_1(Y) := Core(Y), with t_1 := ι : Core(Y) → Y. In K_A this is Core_def (PR 2264 §8, repaired in PR 2280).

**k ≥ 2.** Put:
1. *Points.* C := T_1(Y) and c := t_1 : C → Y.
2. *Arrows between points.* H := (C × C) ×_{Y × Y} [I, Y], the pseudo pullback of c × c along (s, t) : [I, Y] → Y × Y. It is `lim`. Its projections are h₀, h₁ : H → C and ℓ : H → [I, Y], with the pullback's `inv` cells β₀ : c h₀ ≅ s ℓ and β₁ : c h₁ ≅ t ℓ.
3. *Their (k − 1)-core.* K := T_{k−1}(H), with t_K := t_{k−1} : K → H. It is an absolute core: H lies over the groupoid C × C, and the definition at k − 1 is applied to H as an object.
4. *The graded object.* X := μΔ_k, with Δ_k the following context. It has one sort over B := ℕ × Y and five entries. Write p = (g, y) : X → ℕ × Y.

       (SORT)  X : ⋆ over ℕ × Y
       (OP)    j : C → X                        over (0 ∘ !, c)                                     grade 0, the points
       (OP)    e : (K, I ▸ X)                    over (0 ∘ !, ev ∘ (ℓ t_K, 1_I))                     grade 0, the arrows
       (CELL)  e₀ : e(–, 0) ⇒ j h₀ t_K   inv     over (1, β₀⁻ ▹ t_K)                                 the ends collapsed onto C
       (CELL)  e₁ : e(–, 1) ⇒ j h₁ t_K   inv     over (1, β₁⁻ ▹ t_K)
       (OP)    i : X → X                         over s × 1_Y                                        the shift
       (CELL)  κ : i π₁ ⇒ i π₂   inv,  on X ×_{ℕ×Y} X   over the pullback's cell, whiskered by s × 1   the kernel pair contracted

   - ev : ([I, Y], I ▸ Y) is the evaluation of the lax cotensor. e is a multimap with the shape input I, which an (OP) allows, with S the tensor of its inputs.
   - The sources C, K ⊗ I, X and X ×_{ℕ×Y} X are `acc`. The target is X over a `lim` base. Each `inv` mark has an `inv` base part: β₀⁻, β₁⁻ and the pullback's cell are invertible.
   - The sort X is unmarked. The constructors j, e, e₀, e₁ make A, "K ⊗ I with its ends collapsed onto C", at grade 0, without a separate pushout. This is A of the monicity review, built from its cocone entries.
5. *The core.* T_k(Y) := colim^{ps}(1_X, i), the pseudo coequaliser: one leg q : X → T_k(Y) and an `inv` cell q ⇒ q i, in the cocone form of §6.3. Then t_k : T_k(Y) → Y is couni at the cocone (y, y°), where y = π_Y ∘ p and y° : y ≅ y i comes from i° and π_Y ∘ (s × 1) = π_Y.

**What is claimed, and is to be proved** (by "Check the strict inner interchange proof", in the kernel with (EQ-pt) and without SUB):
- (i) *t_k is monic* (the monicity review §3, Steps 1–5).
- (ii) *t_k passes H_k*: its cells at levels ≥ k are `inv`. This is closure, `k-test-closure.md`.
- (iii) *The lifting rule.* Every h : W → Y whose cells at levels ≥ k are `inv` factors through t_k, essentially uniquely. This is (D)^k from (EQ-pt) (`reviews/eq-pt-check-2026-12-22.md` §6) with Proposition 2 of `k-core-by-homs.md` §2.

*Choices to agree.*
- The pullback in item 2 is the pseudo one. Its cells are `inv`, so H's points are arrows between core points up to invertible cells at the ends.
- K enters through the multimap e, and not through an object K ⊗ I, because ⊗ is not an object former.
- The comparison κ is a (CELL) on the kernel pair over ℕ × Y, with base part the pullback's cell. No cell constructor at higher levels is added: the monicity review says none is needed.
- Grades: j and e at 0, and i adds 1. T_k's homs are computed by Q(H_n) ≃ K_{xy} (monicity review, Step 1).

- (iv) *T_k(Y) is `grpd_k`* (raised by "Derive groupoid marks from the core", 2026-12-22), for the route of (O-init-g) through T_k. As a property this is (ii) read at T_k's own cells. The datum is then (GRPD-intro) at T_k(Y), whose premise is that property at a generic cell.

*(O-colim) needs no T_k.* The closure theorem of `k-test-closure.md`, applied to h := 1_L, is exactly the premise of (GRPD-intro), so (O-colim) holds at every k without T_k (`grpd-k-cotensor.md` §9). Only (O-init-g) at k ≥ 2 may still use T_k.

If the proof needs a different term, the proof's term replaces this one here, and the change is recorded.

**2026-12-22: proved on paper for this term, unchanged** (`k-core-theorem.md`, all four claims, by induction on k; argument level, not yet independently checked).

### 1.32 What the partial r6 answer changes for the kernel without SUB [2026-12-22; answer in `conjectures/outbox/invertibility-cores-exactness-r6-*.md`, overview `-density.md`; under check by "Check kernel derivations and research answers"]

The answer is partial: density at level 3, a derivation of (COLL) from the eight items, and a countermodel are all still open. So **(EQ-pt) is still needed** and K_A is unchanged. Its three results bear on the plan as follows.

1. **(COLL) in the coinductive ambient, in every dimension** (`-collage.md`). This is a second proof of `collage-rule.md` §2. It goes through free bimodules and a free resolution instead of straightening, and it covers preservation in both variables through the whole hom tower. It also addresses the cell case that §2 leaves "not claimed": that triples for k-cells are the same as preserving maps of the crossing objects. So the soundness of (COLL), and of (EQ-pt) by §4 there, in the coinductive model (F1's first half) now has two independent routes. *Effect:* it strengthens the soundness argument and changes no rule. Once checked, cite it in §2 there. Owner of that edit: "Verify the repaired inner interchange proof", which owns `collage-rule.md`.
2. **Pushouts of sources** (`-crossings.md`). With fixed endpoints, a pseudo pushout over I gives a pushout of crossing objects in both categories of fibrations, from the existing rules (representation (A) and descent). So (COLL) for a fixed target is stable under such pushouts of sources. *Effect, a sharper target for a derivation.* A derivation of (COLL) from the other rules, and so of (EQ-pt), needs only the generating sources. The answer shows that the smallest one, two points with crossing Q = I and a non-invertible generating comparison, is exactly where its method stops. This is r6's fallback case (i), now isolated as the one obstruction for finite sources. It does not replace (EQ-pt), because a general source is not a finite pushout of generators. Per standard 1 this is worth an attempt: is (EQ-pt) equivalent to (COLL) at that single source together with a colimit-presentation rule? Owner: "Verify the repaired inner interchange proof" (owner of `collage-rule.md`, assigned 2026-12-22).
3. **Low cores** (`-homs.md`, `-prisms.md`, `-lifting.md`, for the earlier version of the question). These give full proofs of the lifting rule for the low-core term, an alternative to the independent in-house calculation. K_A does not use low cores, since `linv_p` goes through V_d with Lemma V (§1.30). So nothing changes. The proofs give a second route for `linv_p` if Lemma V's inputs ever fail.

*Check* (`reviews/cores-r6-partial-answer-check-2026-12-22.md`, PR 2316). Item 1 is right in outline but **not yet a proof in every dimension**: the induction "the same calculation one hom lower" is never set up. It needs a lemma that the fibred hom of D(K) at two points is again a double comma of hom-level data, with the variance reversed, and that the second free extension restricts to it (C1). The same lemma is needed for H(FK) ≃ D(K) at higher levels (C2). Item 2 is correct, relative to its cited lemmas; (A)'s naturality in K should be stated. Item 3's steps hold. So, for item 1, cite it in `collage-rule.md` §2 only once C1–C2 are done. C1–C2 is an ambient calculation that can be done in house. Owner: this thread, ledger S90. *Written:* `coll-ambient-homs.md` (Lemma H, homs of a general double comma; Proposition P, the induction). Checked: correct with one fix (the legs alternate, D and its mirror), applied; the review's orientation-free Lemma C is the proof kept, read independently here and correct (`coll-ambient-homs.md`). C1–C2 closed; the owner of `collage-rule.md` is told to cite it in §2 with the cell case.

**Also settled since §1.31.** (O-colim) and (O-init-g) at every k use the closure route at h := 1_L, so they do not use T_k (`grpd-k-cotensor.md` §9, checked in PR 2302 with fixes in PR 2305). No rule reads T_k. The k-cores T_k are terms with a theorem (`k-core-theorem.md`, PR 2300, under check by "Build comparison cells for closed binders"), and the kernel needs them for nothing. Kept as rules in K_A: (OBJ-gap) at k ≥ 3 and the (GLB) form of (GRPD-intro), which `k-core-closure.md` §3 (K1) uses at every k ≥ 2. Theorem GT of `reviews/grpd-k-cotensor-check-2026-12-22.md` would derive both. It is unchecked, and its check has been requested from the coordinator.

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
- **(higher), as encoded** (`Binder/Sub`, fixed boundary). Given s, t : B₀ (cells of 𝒦(W, Sub)) and β : s ▹ ι ⇒ t ▹ ι a k-cell of 𝒦(W, L), ⟨β⟩ : s ⇒ t, with ε^C_β : ⟨β⟩ ▹ ι ⇒ β, η^C_θ : ⟨θ ▹ ι⟩ ⇒ θ, their inverses and the four inverse laws, all inv-marked cells. Premises: if k ≤ n, the tail is ∅ and ms_ℓ = [] for ℓ ∈ (k, n], and the premise is mk^{ms_k}(x ▹ β) for a generic point x : ⊤ → W; if k > n and τ = inv, the premise is β inv; if k > n and τ = ∅, none. At k = 1 the components at 1-cells of W (level 2) are premises too (§2.2). At k = 1 every other case is (SUB-cons): ⟨β⟩ with the single premise β inv (§2.2, Proposition H). At k ≥ 2 the cases outside the component form are not yet formers (§2.2). η^C has the component form's side condition (not (SUB-cons)), except that it is not a former where the level-2 component premise is present (the hook does not discharge it for ⟨θ ▹ ι⟩). Its well-formedness for k ≤ n (the premise of ⟨θ ▹ ι⟩ is mk^{ms_k}(x ▹ (θ ▹ ι))) uses a reassociation clause of the term hook: x ▹ (α ▹ v) gets the marks of (x ▹ α) ▹ v, sound because precomposition by x and postcomposition by v commute strictly in Fun_lax.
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
  - *The encoded cases (fixed boundary, `Binder/Sub`).* Let β : W ⊗ Dᵏ → ⟦L⟧ with boundary s ▹ ι, t ▹ ι, where s, t already factor through S. The cells of W ⊗ Dᵏ not on the boundary are α ⊗ top_k for j-cells α of W; their images, the components β_α, sit at level j + k. (a) k > n, τ = inv, premise β inv in 𝒦(W, L): every β_α is at a level > n and is invertible by Lemma L (`grpd-locality.md` §9.3′ Q1, **sketch**, independently checked: an invertible cell of a lax hom has invertible components, naturality cells included). The same holds for the components at cells α : X ⊗ Dʲ → W of any domain X, as the tail's genericity in X needs: precompose β with α and apply Lemma L at Y = X ⊗ Dʲ. (b) k > n, τ = ∅: nothing is asked of β_α. (c) k ≤ n, τ = ∅, ms_ℓ = [] for ℓ ∈ (k, n], premise mk^{ms_k}(x ▹ β) for a generic point x: the j = 0 components carry ms_k, and those with j ≥ 1 sit at levels in (k, n] or above n, where nothing is asked. In each case the premises imply SUB-uni at W ⊗ Dᵏ. The remaining cases (some ms_ℓ ≠ [] for ℓ ∈ (k, n], or k ≤ n with τ = inv) need premises on the naturality components β_α with j ≥ 1, whose syntax is the Gray cylinder generator of `GrayCtx/Natural` (lax, not C1d's pseudo cylinders); in the encoding they are (SUB-cons) at every k (`consCase`, premise β inv; at k ≥ 2 since 2026-12-22), and a weaker premise for them is open (ledger S64(c⁗)(ii⁗)(1c)).
  - *Plan for the rejected cases (ledger S64(c⁗)(ii⁗)(1)).* The premise at a generic j-cell α of 𝒦(T, W) is mk^{ms_{j+k}} of the image of the top generator α ⊗ top_k under β, a lax Gray interchange cell (not invertible in general; MarksBG may judge it inv only through (OP-inv), never (COH-inv)). For j = 1, k = 1 this cell is the coherence coh(D² ∨₀ D², b_c ⇛ a_c) with C1's ends reversed, admitted by `sideG` through `opCaseC` (checked by evaluation by the naturality-filler thread). **Encoded 2026-12-16** (`Binder/Sub`, `compEs`): at k = 1 the premise list adds x₀, x₁ : T → W, α : x₀ ⇒ x₁, a generic v : W → L, and mk^{ms₂} of `Binder.CylTop`'s component of α ▹ v with v moved to β; the kernel types and marks it. *Soundness:* with ms_ℓ = [] for ℓ ∈ (2, n] and τ = ∅, the components at j-cells with j ≥ 2 sit at levels ≥ 3 where nothing is asked, so the j = 0 and j = 1 premises are SUB-uni at W ⊗ D¹ (given that the coherence denotes the interchange cell, the lax kernel's reading of an operation-case coherence; in the Agda encoding profiles carry only `inv`, which is symmetric, so the component's direction does not affect the premise). Checked: into Sub(L; [], [inv]; ∅), ⟨β⟩ from a `grpd_1` source for any β (naturality cells at invertible α are invertible) and from an unmarked source only for β inv (Lemma L). For j ≥ 2 the ends contain the lax components at ∂α, so the cell is the top generator of D^j ⊗ D¹ (`GrayCtx/Natural`, types certified for j ≤ 5) with each lower generator replaced by its own component, recursively. Open: (a) that this recursive coherence is admitted by `sideG` for every j (test by evaluation at j = 2, 3 first); (b) a bridge from `CaTTExp.Pure` (where `GrayCtx` lives) to binder syntax, with substitution and scope lemmas; (c) k ≥ 2 (cylinders of cylinders). **Reduced 2026-12-22 by Proposition H below:** (a)–(c) are not needed to state the general rule, which reduces to its invertible k = 1 case; they remain needed for premises the marks can discharge (see "Consequence").
  - **Proposition H ((higher) reduces to (SUB-cons); reduction, 2026-12-22. The first version was found INCORRECT by an independent check (its boundary step was circular); this corrected form was independently checked 2026-12-22, PASS WITH FIXES, fixes applied).** Let (SUB-cons) be the invertible k = 1 case of (higher):

        f, g : V → Sub(L; π),  e : ι ∘ f ⇒ ι ∘ g,  e inv   ⟹   ē : f ⇒ g inv,  with an inv cell ι ▹ ē ≅ e.

    It is equivalent to (higher) at k ≤ 2 for inv e: (higher) at k = 1 gives ē, and its invertibility lifts the inverse and the inverse-law cells, which is (higher) at k = 2 (ē := η_g ∘ ⟨e⟩ ∘ η_f⁻¹; conversely apply (SUB-cons) to ⟨h⟩, ⟨h′⟩). It is sound in every model of Proposition W: e is invertible in Fun_lax(V, ⟦L⟧), so every component of e is invertible (Lemma L) and e lies in Fun_lax(V, S) at every level of every inv profile; and ι is mono. SUB has no uniqueness rule, and no other rule gives a cell between ⟨h⟩ and ⟨h′⟩ for different h, h′, so (SUB-cons) is not derivable from SUB-uni and SUB-η [argued; no countermodel given] (as for BREP's (C1), spec §9.3).
    *Claim.* With (SUB-cons), (higher) for every k ≥ 1 and every inv profile is admissible from SUB-uni at W ⊗ ⟦Dᵏ⟧, SUB-η, the time-slot reading at levels 0 and 1 (spec §8.1; (a′), §8.0 item 3), including at the sphere shapes ∂Dᵏ, INIT at Δ_{∂Dᵏ}, and transport of a cell along invertible cells of its boundary.
    *Construction.* β is read as a multimap β̂ : (W, ⟦Dᵏ⟧ ▸ L) (spec §8.1: "(B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C"; the level-0 reading through L_k := lim_{(Dᵏ)°} const L and κ_k, `chapter8-brep.md` §7.4), and by the pair row's cut at n = 0 as a map W ⊗ ⟦Dᵏ⟧ → L. β̂ agrees with β up to invertible cells. SUB-uni at the source W ⊗ ⟦Dᵏ⟧ gives ⟨β̂⟩ with ε inv. Read back, ⟨β̂⟩ is a k-cell of 𝒦(W, Sub), and ε is, by the level-1 reading ((a′) and the horn form for L_k at n = 1), an invertible cylinder from its ι-image to β.
    *Boundary.* The faces of ⟨β̂⟩ (restrictions along ⟦s⟧, ⟦t⟧ : ⟦Dᵏ⁻¹⟧ → ⟦Dᵏ⟧) have ι-images joined by invertible cells to the faces of β, the ι-images of the given boundary. This needs κ_k natural in the face maps up to an invertible cell (Lemma K below). These cells must form *one* invertible cylinder on ∂Dᵏ. Applying (SUB-cons) face by face at W ⊗ ⟦Dᵏ⁻¹⟧ gives two face cylinders whose restrictions to ∂Dᵏ⁻¹ need not agree (at k = 2, the two cells at the 0-ends of the source and target faces can differ; found by the second reading of 2026-12-22). **Repair (2026-12-22, argued; independently checked 2026-12-22, PASS WITH FIXES, fixes applied): apply (SUB-cons) once, at the source V := W ⊗ ⟦∂Dᵏ⟧**, where ⟦∂Dᵏ⟧ := μ(Δ_{∂Dᵏ}) by INIT on the sphere context, with i : ⟦∂Dᵏ⟧ → ⟦Dᵏ⟧ its inclusion. Put f := ⟨β̂⟩ ∘ (W ⊗ i) : V → Sub, and let g : V → Sub be the given sphere (s, t) assembled by the sphere-shaped reading (maps W ⊗ ⟦∂Dᵏ⟧ → X correspond to spheres of lax (k−1)-cells between maps W → X, through L_{∂k} := lim_{(∂Dᵏ)°} const X, as in §7.4 of `chapter8-brep.md` with the shape ∂Dᵏ in place of Dᵏ). The ι-images ι ∘ f and ι ∘ g are joined by an invertible cylinder on ∂Dᵏ, given by ε restricted along W ⊗ i together with Lemma K for i (restriction along (∂Dᵏ)° ⊂ (Dᵏ)°, by the same argument as for the face maps), the pair row's cut compatible with W ⊗ i, and ρ natural in ι at the shape ∂Dᵏ. The level-1 reading at the shape ∂Dᵏ turns that cylinder into an invertible 1-cell e : ι ∘ f ⇒ ι ∘ g of 𝒦(V, L). (SUB-cons) gives ē : f ⇒ g invertible with ι ▹ ē ≅ e, and reading ē back gives one invertible cylinder on ∂Dᵏ from the faces of ⟨β̂⟩ to (s, t), compatible with ε. *New dependencies:* the time-slot reading at levels 0 and 1 for the sphere shapes ∂Dᵏ, which are finite globular sets but not pasting contexts (chapter 6's cotensor is stated for every finite shape Γ), and INIT at Δ_{∂Dᵏ}. *Direction:* the level-1 reading produces Gray cylinder cells x̃ ∗ f¹ ⇒ f⁰ ∗ ỹ, opposite to the cylinder types of Benjamin–Markakis–Offord–Sarti–Vicary used by the transport below, and they are invertible, so Proposition H uses their inverses ((DES) inverse data). The readback also uses Lemma L (§9.3′ Q1, sketch). Transporting ⟨β̂⟩ along them gives ⟨β⟩ : s ⇒ t. The transport is the standard lemma that a cell of a weak ω-category moves along a coherent equivalence of its boundary sphere (level by level for k ≥ 2), here in the form that takes the invertible cylinders the level-1 reading produces on the boundary (the lifted cell is ē, a 1-cell of 𝒦(W ⊗ ⟦∂Dᵏ⟧, Sub), read back as one cylinder on ∂Dᵏ). It uses composition in one hom (CaTT), inverse data of `inv` cells (chapter 3, (DES)), and the lemma itself. **Literature status (checked 2026-12-22; this corrects an earlier "[recall] for CaTT"):** at k = 1 it is conjugation by the invertible end cells (a CaTT composite). For k ≥ 2, where the boundary moves at every lower dimension, it is the extension of invertible cylinders from ∂Dᵏ to Dᵏ. The strict case is Lafont–Métayer–Worytkiewicz 2010, Lemma 13 (§4.4, transport along parallel reversible cylinders); it is not stated for weak ω-categories. **Proved for weak ω-categories 2026-12-22 [argued; two second readings, `reviews/reversible-cylinder-extension-2026-12-22.md` (appended, §1) and `…-second-reading-2026-12-22.md` (all sections)]** (`reviews/reversible-cylinder-extension-2026-12-22.md`): the cylinder cell on Dᵏ has type A(u) → B_k(u′), where B_k is an iterated whiskering by the given invertible cylinder cells, so Fujii–Hoshino–Maehara (arXiv:2406.13240v2), Theorem 3.2.12 (whiskering by an invertible 1-cell is essentially ω-surjective), applied k times gives u′ and the invertible cylinder cell together. The extension along any boundary-closed subcontext, its uniqueness and its uniformity follow. *Comparison with CaTT (literature chain, 2026-12-22):* FHM work with algebras for Leinster's monad L. Dean–Finster–Markakis–Reutter–Vicary (arXiv:2208.08719, Corollary 7.36) show that their computad monad fc_w is Leinster's. Benjamin–Markakis–Sarti (arXiv:2405.00398, §7) show that models of CaTT and fc_w-algebras are equivalent, through Benjamin–Finster–Mimram's description of CaTT models as globular-product-preserving copresheaves on PsCtx and an isomorphism PsCtx ≅ Bat^op. That step is sketched there ("one can check"); that the isomorphism sends disks to linear trees follows from their Theorem 5.5 (V Γ ≅ Pos(B Γ)) [inferred here]. So the equivalence preserves underlying globular sets, and hence cells, homs as globular sets, and the boundary of every operation. Invertibility agrees, because it is defined from composites, identities and ∼, and in both settings any two operations of the same arity and boundary are joined by an invertible coherence (FHM Proposition 2.4.6 on the L side; CaTT's coherences on the other). That the hom weak ω-category structures correspond (both come from suspension of operations) is [argued, not checked]. FHM's ∗ is the standard pasting operation, defined by the same contraction recursion as CaTT's whiskering (second reading). Still to trace: that the kernel's rules mark the cylinder cell `inv`. This matters only for deriving (higher)'s ε mark syntactically. Semantic soundness of a former for (higher) whose ε is marked `inv` needs only that ũ is invertible in every model, which FHM give. It is not chapter 6's horn form, which is only used in the readings.
    *Lemma T (transport along an invertible cylinder on ∂Dᵏ, in a weak ω-category; a second derivation of §1 of `reviews/reversible-cylinder-extension-2026-12-22.md`, written separately and reducing to the hom at the 0-ends instead of iterating the whiskering B_k; argued 2026-12-22, independently checked 2026-12-22, PASS WITH FIXES, fixes applied).* Let X be a weak ω-category (Batanin–Leinster, as in FHM; a CaTT model is one by restriction along the map from the initial contractible globular operad with contraction to CaTT's operad, and invertibility does not depend on the chosen composites [recall, not checked]). Let u : s̃ ⇒ t̃ be a k-cell, (s, t) a k−1-sphere, and C₀ an invertible cylinder (cells coinductively invertible) on ∂Dᵏ from ∂u to (s, t). Then there are u′ : s ⇒ t and an invertible cylinder on Dᵏ from u to u′ extending C₀. *Argument,* by induction on k, for all X at once. k = 0: u′ := u with the identity. k ≥ 1: let ã : a → a′ and b̃ : b → b′ be C₀'s cells at the 0-dimensional ends. (i) Read C₀'s remaining cells as an invertible cylinder in the hom X(a, b′) on ∂Dᵏ⁻¹, from (– ∗ b̃)(∂u) to (ã ∗ –)(s, t). This is the definition of the cylinder cells, up to rebracketing by associators. (ii) Apply the induction hypothesis in X(a, b′), a weak ω-category, to u ∗ b̃. This gives w : ã ∗ s ⇒ ã ∗ t and an invertible cylinder from u ∗ b̃ to w. (iii) Whiskering by an invertible 1-cell, ã ∗ – : X(a′, b′) → X(a, b′), is essentially ω-surjective (FHM arXiv:2406.13240v2, Theorem 3.2.12). For k = 1 this is essential 0-surjectivity (w is an object of X(a, b′)). For k ≥ 2, Definition 3.1.1's explicit form at the parallel pair (s, t) of X(a′, b′) gives u′ : s ⇒ t with an invertible cell ã ∗ u′ ≅ w one dimension up. (iv) Composing the cylinder of (ii) with that cell at its 1-end gives a cylinder from u ∗ b̃ to ã ∗ u′. By (i) read backwards, this is the required cylinder from u to u′. *Use in the syntax.* Apply the lemma to ⟨β̂⟩ read back as a k-cell of the hom 𝒦(W, Sub) of the term model of the core (their terms must form a CaTT model), a model of CaTT and so a weak ω-category, where `inv` cells are coinductively invertible by their (DES) inverse data. Then u′ and the cylinder exist as terms, which is what Proposition H's Boundary step needs for ⟨β⟩. *Remaining gaps for (1a):* step (i) as a precise statement about the cylinder types used (bracketing); the CaTT-to-Batanin–Leinster comparison used to apply FHM; whether Proposition H needs the transport stable under substitution in W (outbox Q3), since the lemma gives existence per instance only, which suffices for an admissible rule but not for a former or binder law; and whether the transported cells are **marked** `inv`, not only coinductively invertible. The second gap matters for ε of (higher), and is the question whether the marks capture coinductive invertibility in the term model, the same question as a mark-level Lemma L (1c).
    *Lemma K (κ_k is natural in the face maps; argument level, 2026-12-22, not independently checked).* Let δ ∈ {s, t} : Dᵏ⁻¹ → Dᵏ be a face inclusion, and let r_δ : L_k → L_{k−1} be the map that restricts cones along (δ)° : (Dᵏ⁻¹)° → (Dᵏ)°, given by L_{k−1}'s level-0 clause (existence) applied to the restricted cone of L_k's universal cone. Let ρ_k send a multimap (W, ⟦Dᵏ⟧ ▸ L) to its map W → L_k (time-slot reading at level 0, `chapter8-brep.md` §7.4 step 1). Then for every β̂ : (W, ⟦Dᵏ⟧ ▸ L) there is an invertible cell ρ_{k−1}(β̂ ∘₂ ⟦δ⟧) ≅ r_δ ∘ ρ_k(β̂) in 𝒦(W, L_{k−1}), where ∘₂ cuts ⟦δ⟧ : ⟦Dᵏ⁻¹⟧ → ⟦Dᵏ⟧ into the second slot. *Argument.* Both sides are maps into L_{k−1}, so by L_{k−1}'s uni at level 1 (horn form, chapter 6 §6.2) an invertible cell between them is an invertible modification between their cones over const L of shape (Dᵏ⁻¹)°. The cone of r_δ ∘ ρ_k(β̂) is the restriction of ρ_k(β̂)'s cone, up to the invertible β cells of r_δ. By step 1 of §7.4, that is the cone of the ambient k-cell read from β̂, restricted to the δ-face. The cone of ρ_{k−1}(β̂ ∘₂ ⟦δ⟧) is the cone of the ambient (k−1)-cell read from the cut. The time-slot reading sends the cut by ⟦δ⟧ to the δ-face of the ambient cell, up to unit coherences (the dependency below). So the two cones agree leg by leg up to invertible cells, and these cells are natural in the legs, because each is a whiskered unit coherence. That gives the invertible modification. Naturality of the cells in β̂ comes from the same argument one level up. *Dependency:* naturality of §7.4 step 1 in the slot shape. Spec §8.1 defines a multimap's faces as its cuts along ⟦s⟧, ⟦t⟧, and in chapter 5 §5.4.1 a cell's faces are legs of its cone, so restricting the cone along δ° gives the face's cone up to unit coherences; this step is argued here, not stated in either source. Proposition H also uses ρ natural in the target (postcomposition with ι) and the pair row's cut compatible with W ⊗ ⟦δ⟧. With these, (1b) is closed at argument level; an independent check (2026-12-22) asked for these dependencies to be stated, and a re-check is pending.
    *Conclusions.* ε^C comes from ε's cylinder made globular by the transport, using the ε-compatibility in (SUB-cons). η^C needs ⟨(θ ▹ ι)^⟩ ≅ ⟨ι ∘ θ̂⟩, which is (SUB-cons) again, then SUB-η at W ⊗ ⟦Dᵏ⟧ and transport. The inverse laws come from the map-level laws (the inverse-law formers of `Binder/Sub`), transported through the reading at level 2 ((a′) iterated) and the transport fillers' own inverse laws.
    *What it uses.* SUB-uni at one more source, (SUB-cons), the time-slot reading at levels 0 and 1 (chapter 8, argument level, independently checked), the transport lemma, and the horn form inside the readings. Nothing about the marks, so it holds for every inv profile (spec §6.9 after S_inv; the general closed profiles of §2.1 are not used in the spec).
    *Consequence for the encoding.* The general rule's premises are SUB-uni's at W ⊗ ⟦Dᵏ⟧: mark judgments on generic cells of the tensor, which carry no marks of their own and cannot be decomposed syntactically (INIT gives maps out of the tensor, not cells into it). So these premises are rarely dischargeable: the core from a `grpd_1` source with β inv has no mark derivation of its tail premise at W ⊗ ⟦D¹⟧, because Lemma L is semantic and W ⊗ ⟦D¹⟧ is not `grpd_1`. The component form (`Binder/Sub`'s fixed-boundary formers: the j = 0 whisker, β inv, and the j = 1, k = 1 component) is the form whose premises the marks can discharge, and those formers are sound by Proposition W's cases (a)–(c), not as instances of this route. A mark-level Lemma L (component premises ⊢ generic-cell premises at W ⊗ ⟦Dᵏ⟧) would connect the two.
    *Status for the encoding (2026-12-22).* `Binder/Sub` takes (SUB-cons) as a former at every k, not only k = 1. It has the single premise β inv where the component form does not apply, and ⟨β⟩ and εC are marked `inv`. This is sound by Lemma L and ι mono, so the encoding does not depend on Proposition H, the transport or the sphere-shape readings. Every use of (higher) in the notes has an invertible β. Proposition H therefore matters only for the spec's general-premise rule. Its remaining dependencies (sphere-shape readings, Lemma K for ∂Dᵏ ⊂ Dᵏ, hom-structure correspondence, the marks of the transported cell) are recorded here and in ledger S64, and are not needed by any current consumer.
    *Under S_inv.* The narrowing changes nothing in this argument; it only makes the direction of a component irrelevant, since `inv` is self-dual. What remains is: (SUB-cons) as the primitive part of (higher) (in Agda below), the transport lemma in the lax core, and, for dischargeable premises, the component form at j ≥ 2 and k ≥ 2 or a mark-level Lemma L.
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

`archive/agda/src/CaTTExp/Descent/WideSemantic.agda` (type-checked locally, Agda 2.7.0.1, `--safe`, no postulates), in locally posetal 2-categories, the shape of `FullSemantic`:
- `Profile`, `Wide`: SUB for any closed profile: SUB-mark (`mark₁`, `mark₂`); SUB-uni at level 0 (`intro`, `eps₀`, `eps₁`, `ι-faithful`) and SUB-η on 1-cells (`sub-η`); level 1, lax transformations into Sub are exactly those into L with premise-satisfying components and naturality cells (`lowerTr`, `liftTr`, `lift-lower`, `lower-lift`). Closure is asked only among cells of the sub-object, as in §2.1.
- `CoreOf`: the core (P = invertible 1-cell, Q = invertible 2-cell). It is a groupoid (`core-grpd₁`, `core-grpd₂`), and 2-functors out of groupoids factor through it (`core-from-grpd`). It also has the locally full variant (`Loc`).
- `Obstruction`: Proposition N1's test case in the walking 2-cell.

Independent honesty review (2026-12-16): PASS WITH FIXES, applied (closure fields weakened to P-cells, `lower-lift` and `sub-η` added, comments corrected).

Not encoded here: the ω-dimensional statement and the tail via Lemma L (paper, §2.2); the per-former comparison maps of N1 (paper).

SUB's binder syntax is `Binder/Sub` on the shared `Binder/Comprehension`, with kernel instance `Binder/SubOnly` and examples `Binder/SubOnlyExamples` (§0). Its BinderLaws (`Binder/SubLaws`, `SubScope`), mark stability (`Binder/SubMarkStable`) and MarkSub/MarkRen cover every former, including the (higher) clause's introC, εC, εC⁻, ηC, ηC⁻ and their inverse laws (2026-12-16). Examples: ⟨β⟩ into Core(L) typed iff β is inv, into Loc(L) via the left-whisker premise, into Sub(L; ; ∅) unconditionally, at k = 2 into Sub(L; [], [inv]; ∅) iff β inv; (SUB-cons) at Sub(L; [inv]; inv), k = 1: ⟨β⟩ typed iff β inv, and then marked inv; εC, ηC and their laws typed and inv; ηC and ⟨θ ▹ ι⟩ typed at Core(L) and Loc(L) (the latter through the hook's reassociation clause, whose stability under substitution is part of `SubMarkStable`). At k = 1 the level-2 component premise (`Binder.CylTop`) is encoded, with its laws (the component kept opaque in the proofs) and examples into Sub(L; [], [inv]; ∅). At every k the other cases are (SUB-cons) with the single premise β inv (`consCase`; tested at k = 1 into Sub(L; [inv]; inv) and at k = 2 into Sub(L; [], [inv]; inv)). ⟨β⟩ is marked inv whenever its only premise is β inv ((SUB-cons), and k > n with tail inv), as a former mark read from the telescope's length. Not encoded: premises weaker than β inv outside the component form (ledger S64(c⁗)(ii⁗)(1c)).

### 1.33 (EQ-pt) derived: the spec change and its dependency audit (2026-12-22; merged 2026-12-23 after both checks)

The researchers' response `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md` derives (EQ-pt) for every W from the other rules of K_A. Both independent checks passed (`reviews/eq-pt-derivation-check-first-reader-2026-12-22.md`, A1–A4; `reviews/eq-pt-derivation-check-a-2026-12-22.md`, E1–E7). The derivation is written up with them as `eq-pt-derivation.md`, and the spec change is merged. The list below was the plan of that change.

**Dependency audit: nothing the proof uses is derived from (EQ-pt).** For each input, its status in the spec:

| Input (response §) | Status | Through (EQ-pt)? |
|---|---|---|
| (tr-lift), (tr-cc), (tr-map), (FIB-tr) (§§1.1, 4) | primitive, ch. 9 §9.2 | no |
| DESC₀, DESC₁ at both variances; pseudo pushouts (§§1.3, 2, 4, 5) | primitive, or derived from DESC (ch. 9) | no |
| (MIX-intro) with (GLB-Σ) (§§1.2, 2) | primitive, ch. 8 §8.1; (GLB) is primitive only there | no |
| (G-abs) (§§1.2, 4) | primitive, ch. 6 | no |
| FULL, (FULL-uni), (FULL-lift), (FULL-mark) **at points** (§§1.3, 5) | primitive | no. FULL's invertibility *at maps* is derived from (EQ-pt), and the proof says it does not use it (§5, after (4)); the checks should confirm this at the ρ_c f step |
| lax and marked (pseudo) cotensors, ×, marked residuals (throughout) | limit formers, primitive | no |
| monicity of a fully faithful map (§1.2) | `collage-rule.md` §4, "no use of (EF)" | no |
| marked-residual endpoint test (§4) | `collage-rule.md` §8 Lemma 3; §8 lists "no SUB, FULL, (INV-pt) or (EQ-pt)" | no |
| groupoidal fixed-end pseudo arrow object (§4, §6) | the square test, or Core of the lax hom; Core is derived without (EQ-pt) (§6.9, `collage-rule.md` §8) | no |
| `grpd_1` marks it reads | the cotensor datum; (GRPD-intro) at k = 1 and (OBJ-1) at the last gap from the datum | no. (OBJ-k) in an inner gap at k ≥ 2 goes through GT′, which uses (EQ-pt); the proof says it does not use it (§6), and the checks should confirm |
| point detection (§1.1) | proved there by (tr-cc), not (INV-pt) | no |
| detection direction of `eq-pt-derivability.md` Theorem 1 | reproved in §2 | no |
| free families I↓c (§5; r6's item 8) | directed Yoneda, DJ_L from the limit rules and CF-L (ch. 9 §9.4) | no |
| inv-intro, (DES) (§4 end) | primitive | no |

Two points for the checkers. The proof works at paper level and is not yet a raw kernel term, as with `trhom_C`. F4 (no corecursive certificate inside e₁, e₂) was a condition on the primitive rule. As a lemma, (EQ-pt) takes whatever the rules it uses take, so whether F4 stays is decided by the checks.

**What cites (EQ-pt) as primitive**, and what changes on merge:
- spec ch. 3 §3.3: the (EQ-pt) block and its F1–F4 bullets. F1 and F3 become consequences, and the "may make the kernel stronger" bullet is replaced by the derivation. The evidence head `eqpt` becomes the name of the derived term, with the status of `trhom_C`.
- spec kernel sheet: the (EQ-pt) block, and the table of named lemma terms.
- spec ch. 6 §6.8 (invertibility at maps) and §6.9 (k-cores "from (EQ-pt)"), and ch. 3 (INV-pt): unchanged in substance. They now derive from a lemma.
- `notes/kernel-soundness.md` row 53, `notes/kernel-coverage.md` row (EQ-pt), `notes/theorem-r-proof.md` P12: row 53 and its package are no longer an independent obligation.
- `notes/chosen-cells.md` row: unchanged (marks only).
- `notes/archive/port-scope.md` D1 (Rocq): the evidence form may stay as a clause until the term is built, as with `trhom_C`.
- This note's §1.28/§1.30 counts: K_A's one new primitive was (EQ-pt), so K_A adds no primitive rule; §1.32 "(EQ-pt) is still needed" is superseded.
- `eq-pt-derivability.md`, `eq-pt-independence.md`, README: the question is answered.
- r6 (`conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`): settled for every finite k by this response together with the k-core theorem. The file stays unchanged; the outbox status is for the coordinator.

