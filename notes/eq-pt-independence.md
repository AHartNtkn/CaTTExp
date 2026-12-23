# Is (EQ-pt) independent of the other rules? Where a countermodel cannot be, and where the rule is admissible

*2026-12-22, ledger S90. "Prove the whole kernel sound", at the coordinator's request. In-house, by hand, argument level. **Checked** in `reviews/eq-pt-independence-check-2026-12-22.md` (PR 2387): correct with fixes N1–N3, applied here. That check's new Theorems 1–3 are second-read in §6. It complements `eq-pt-derivability.md` (Theorem 1: (EQ-pt) adds exactly (CF-1) for v) and the r6 density line (`conjectures/outbox/invertibility-cores-exactness-r6*.md`, where (D)_W is defined).*

> **Checked 2026-12-22** (`reviews/eq-pt-independence-check-2026-12-22.md`): correct with fixes N1–N3, not yet applied here. §1 is about closed terms. In §4 only one direction holds in general: a failure of (EQ-pt) is a failure of (D). The list of remaining cases in §2 shrinks, and it has one common reason.

Write K⁻ for the target kernel K_A without (EQ-pt). (EQ-pt) reads: v : J → W, with (i) the first premise, [I, J] → (J × J) ×_{W × W} [I, W] invertible (lax cotensor), and (ii) Γ, w : ⊤ → W ⊢ (j, e), j : ⊤ → J, e : v j ≅ w invertible; conclude v `inv`.

## 0. Outcome

**Not settled; the question is r6's density question, and two of the natural routes to a countermodel are closed.**
1. *The marked gluing cannot be the countermodel* (§1). Gluing over K⁻ satisfies (EQ-pt) at closed maps exactly when (EQ-pt) is admissible in K⁻ *in the empty context* (N1). For v over a context with object variables, which is the deciding case (§6), the gluing says nothing directly. So it gives no evidence in either direction.
2. *(EQ-pt) is admissible in K⁻ at every presented W* (§2), and much further (§6, from the check): products, tensors, all colimits of covered objects, every suspension ΣA, and INIT whose point constructors have sources built by ⊔, × and ⊗. What is left (N3): W a variable (equivalent to the whole rule), lax limits, cotensors and homs (closure under them is equivalent to the whole rule), INIT with point constructors whose sources are cotensors or homs of the sort, and FULL sub-objects (open).
3. *Every model in which groupoid-parametrised globes are dense satisfies (EQ-pt)* (§3). This covers Cat_ω, its diagram categories Cat_ω^J, Cat_ω-valued presheaves and sheaves on any ∞-site, and the gluing. (G-abs) forces the point context to be read internally, so "too few global points" (a sheaf model read at global sections) is not a model of K⁻.
4. *What remains* (§4, corrected by N2): a countermodel to (EQ-pt) is a countermodel to (D), but not conversely. (D) for every W gives (EQ-pt); the converse is known only level by level, (EF)^k ⟺ (D)^k, and at a single W the two differ (a failure of (D) at A gives one at ΣA, where (EQ-pt) is derivable). So "W is not a colimit of its globes" is necessary for a failure at W, not sufficient. The sharpest form of the question is the check's §5 (one term, Im(W) → W), which replaces this note's addendum for r6.

## 1. The gluing over K⁻ does not separate

Let Gl⁻ be the marked gluing over C for the syntax of K⁻ (E_D built from the derivable `inv` cells of K⁻). It models K⁻ (§50 of `kernel-soundness.md`, with row 53 removed).

Suppose v is a map of Gl⁻ satisfying (i) and (ii) in Gl⁻. Its syntactic part v_s is a term, and by canonicity for K⁻ its premises are derivable in K⁻: (i) as the syntactic part of an equivalence in Gl⁻, which is an equivalence in E_D, hence derivably `inv` with its (DES) data; (ii) because the glued premise at the glued generic point is a derivation in the extended context (span translation, `reviews/theorem-r-rev3-and-gluing-47-check-2026-12-22.md` §2.4).

v is an equivalence of Gl⁻ only if v_s is an equivalence of E_D. The maps W → J of E_D are terms up to paths: localising at D inverts cells, and adds no maps between objects. So v_s is an equivalence of E_D iff there is a term u : W → J with D-cells u v_s ≅ 1 and v_s u ≅ 1, i.e. iff v_s is derivably `inv` in K⁻.

So **(EQ-pt) holds in Gl⁻ iff (EQ-pt) is admissible in K⁻**. The gluing can show neither independence nor derivability. The coordinator's first idea ("a marked gluing whose groupoid points are too few") meets this wall: the glued groupoid points are exactly the closed terms (§1 of the §50 check), so they are as many as the syntax provides, and the question becomes the syntactic one.

## 2. Admissibility at presented W

**Proposition.** In K⁻, let W := colim^μ_Γ[γ] where every object vertex of γ is ⊤, ⟦Dⁿ⟧, U or U ⊗ ⟦Dⁿ⟧ with U `grpd_1`. Let v : J → W satisfy (i) and (ii). Then v is `inv`, by a derivation.

*Derivation.*
1. *Lifting points.* Substitute w := any point term into (ii). This gives j and e at that point.
2. *Lifting groupoid families.* For a vertex U, take x : ⊤ → U generic and substitute w := γ(x) into (ii). Abstract over x by (G-abs): U → J with an invertible comparison to γ over U.
3. *Lifting cells.* For a vertex ⟦Dⁿ⟧ or U ⊗ ⟦Dⁿ⟧, induct on n. The boundary lifts by the induction hypothesis. The cell itself is a map into (J × J) ×_{W×W} [I, W] at the lifted ends (by currying the last direction, ⟦Dⁿ⟧ = Σ⟦Dⁿ⁻¹⟧), so (i) lifts it, with an invertible comparison.
4. *Lifting the cocone.* The cells of γ between vertices (μ-marked or not) are cells between maps out of vertices. They lift by (i) at the lifted vertex maps, as in step 3, with the parameter object the vertex.
5. *The inverse.* The lifted cocone gives u : W → J by the colimit's universal property, with v u ≅ 1_W by colim-uni (both are maps out of W whose cocones agree up to `inv` cells).
6. *The other composite.* v (u v) ≅ v. By (i) with parameter J, the cell v u v ⇒ v lifts to u v ⇒ 1_J. v reflects invertible cells (`eq-pt-derivability.md` §1, Lemma, last item; its proof uses only (i) and monicity, `collage-rule.md` §4 Proposition 2), so the lift is `inv`. ∎

*Extensions.* The same steps work for nested colimits and for pushouts of these, and for INIT signatures whose operation sources are cells and groupoids (all generators are lifted as in steps 1–4, and rec replaces step 5). *(Corrected, N3.)* Sources built by ⊔, × and ⊗ of the sort do not fail: the check's Theorem 2 items 5 and 7 lift them. What remains is sources that are cotensors or homs of the sort, which is the hom case of the check's Theorem 3.

*What it says.* In the term model, a failure of (EQ-pt) needs W a variable, a lax limit, a cotensor or hom, a FULL sub-object, or INIT with cotensor or hom sources (N3; the check's table in §4). For W := a variable, no derivation can exist from the presentation, because W has none. So the question is entirely about objects not given as colimits of cells, matching §4.

## 3. Models with dense groupoid-parametrised globes satisfy (EQ-pt)

**Reading of (ii).** In a model of K⁻, the premise in the context w : ⊤ → W must be read as a family over the internal groupoid of points: (G-abs) requires, for a `grpd_1` object U, that a term in x : ⊤ → U be a map out of U. So the reading of a point context of U is U itself, internally, and for general W it is Core(W) (by (CORE-uni), points of W are points of Core(W)). A reading at *global* points (e.g. sections over the terminal object of a sheaf topos) does not validate (G-abs) whenever some groupoid object has no global points but is not initial. So a "few global points" model is not a model of K⁻.

**Proposition.** Let 𝓜 be a model of K⁻ in which the objects U ⊗ Dⁿ (U groupoidal, n ≥ 0) are dense: every object is the colimit of its groupoid-parametrised globes. Then (EQ-pt) holds in 𝓜.

*Proof.* Under the reading above, (ii) gives a lift of the generic point over Core(W) with an invertible comparison, hence of every groupoid-parametrised point. (i) lifts every groupoid-parametrised globe whose boundary lifts, as in §2 step 3. So the canonical cocone of W lifts to J, and density gives u : W → J with v u ≅ 1. Step 6 of §2 gives u v ≅ 1. ∎

**Examples.** Density holds in:
- Cat_ω (globes are dense) and the coinductive model D;
- Cat_ω^J for the cube category shapes of Theorem R (globes over each vertex: U ⊗ Dⁿ with U the representable groupoid at the vertex);
- Cat_ω-valued presheaves and sheaves on any small ∞-site S: U := a representable, which is 0-truncated and so groupoidal, and U ⊗ Dⁿ generate;
- the marked gluing, at the displayed part (closed terms are its points, §1).

So the obvious semantic variations all satisfy (EQ-pt). The two variations found to fail detection, marked arrows (r6) and marked 2-cells (`eq-pt-derivability.md` §2), fail other rules of K⁻.

## 4. What a countermodel must be

*(Corrected, N2.)* A countermodel is a model 𝓜 of K⁻ with a fully faithful mono v : J → W receiving every groupoid point, which is not an equivalence. Then (D)_W fails. The converse does not hold at a single W: (D) can fail at ΣA while (EQ-pt) holds there. So a countermodel to (EQ-pt) is one to (D), and the question is at least as hard as (D) for models of K⁻, the main question of `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`, but not known to be the same.

*What K⁻ adds to r6's eight items.* The kernel has more than r6's axioms: INIT, BREP, (G-abs), FULL with generic-point tests, the `grpd_k` datum with (GRPD-intro) in (GLB) form, and DESC at every level. Of these, the (GLB) form of (GRPD-intro) is a density statement for the property "cells at level ≥ k invertible": invertibility at the globes U ⊗ 𝔻_n implies it everywhere. This is (D) for one specific class of monos, the inclusions of k-cores, and it is why the k-cores T_k come out of (EQ-pt) and the closure theorem. A countermodel must therefore satisfy (GLB)-detection for cell invertibility while failing (D) for general monos. That is a precise shape:

> *Find a model of K⁻ in which invertibility of cells is detected by groupoid-parametrised globes, but some fully faithful mono receiving every groupoid-parametrised globe is not an equivalence.*

This is the addendum for the next sending of r6 (as a remark under its main question, not a new prompt).

*Why the derivation side is hard.* §2's proof needs a presentation of W. Over a variable W, (i) and (ii) give lifts of all globes, but no rule of K⁻ assembles maps out of an arbitrary object from its globes; (G-abs) does so only for groupoids. A derivation would need a rule of that kind, a density rule, which is (EQ-pt) in another form. The only K⁻ rule of that kind is (GLB)-(GRPD-intro), and it concludes a mark, not a map.

## 5. Status

| Item | Status |
|---|---|
| §1, gluing does not separate | argued |
| §2, admissibility at presented W | argued (derivation written) |
| §3, density models satisfy (EQ-pt); (G-abs) forces internal points | argued |
| §4, independence ⟺ (D) in models of K⁻; precise countermodel shape | argued; the question is r6's, in the outbox |
| Independent check | owed |

## 6. Second reading of the check's Theorems 1–3 (PR 2387, §§2–4) [this thread, 2026-12-22, argument level]

The check proves three new results. I read each step against the spec on main.

**Theorem 1 ((EQ-pt) ⟺ (E): W : ⋆ ⊢ p_W : Im(W) → W `inv`). Agree.**
- *Legality of Im(W).* Its sources are Core(W), Q(X) = (X × X) ×_{W×W} [I, W] and [I, X]: finite limits and lax cotensors by a fixed object, all allowed `acc` sources (spec §9.3, F acc). Its targets X and [I, X] are `lim` targets (finite lax limits). The base parts are identities. So it is a legal signature over W.
- *(⇐).* p_W satisfies (i) because a inverts r, with both cells `inv`. It satisfies (ii) because a generic point factors through Core(W) by (CORE-uni), then j.
- *(⇒).* (G-abs) at G := Core(W) applies to the pair (j, e), since an `inv` cell is a point of the marked cotensor, so the pair is a section over G. With (i)'s inverse, J is an algebra over W, and INIT gives Im(W) → J over W. So p_W `inv` gives v a section u. Then v u v ≅ v lifts by (i) at parameter J, and (i) being an equivalence makes the lifts unique, so u v ≅ 1.
- Stability under substitution gives every instance from the variable case. "p_W `inv`" is a mark, so 𝒫 can be used in FULL.

**Theorem 2 (closure of 𝒫). Agree with each item.** Two remarks:
- Item 3 at n ≥ 2 uses K ⊗ ⟦Dⁿ⟧ ≅ (K ⊗ ⟦Dⁿ⁻¹⟧) ⊗ I with the two ends collapsed onto K. This holds because ⊗ preserves colimits in each variable and Dⁿ = ΣDⁿ⁻¹ is that collapse of Dⁿ⁻¹ ⊗ I. Item 4 is the case n = 1, K := A, because ΣA is the collapse of A ⊗ I at both ends (the lax Gray cylinder with collapsed ends is the suspension).
- Item 5 at A × B needs that v ∘ (the lift) ≅ 1 on A × B, from v ∘ ℓ ∘ κ ≅ κ. This is the uniqueness half of (×-out): maps out of A × B are determined up to `inv` cells by their composite with κ.
- Item 7: N′ := Full(ℕ; n. X_n ∈ 𝒫) is FULL at an `inv` mark at a point variable, which is legal. ℕ-recursion into the ℕ-algebra N′ gives the section. The total object over ℕ is item 3 over the object ℕ, with the vertices lifted pointwise by item 1's (G-abs) step. The sequential-colimit presentation needs sources that preserve sequential colimits, as the check says.

**Theorem 3 ((EQ-pt) ⟺ 𝒫 closed under homs). Agree.** The step to check is Hom_{ΣA}(s, t) ≃ A in K⁻.
- DESC₀ glues E → ΣA with fibre ⊤ over s and A over t, with transport along the attached A ⊗ I given by the diagonal.
- A → Hom_{ΣA}(s, t) is the curried generating family A ⊗ I → ΣA. Hom(s, t) → A is transport of the point over s. The composite on A is 1 by transporting the glued cell.
- For the other composite, the free fibration s ↓ ΣA → ΣA (DJ-cocart_L, now a certificate instance) has the universal property of maps of fibrations out of it, determined by the image of the generating point (DJ-uni_L). The composite s ↓ ΣA → E → s ↓ ΣA preserves the generating point, so it is the identity up to `inv` cells, and its fibre over t is Hom(s, t) → A → Hom(s, t).
- None of these steps uses (EQ-pt), (INV-pt) or density. 𝒫 is closed under equivalence (transport of the mark by (S-conj)), so A ∈ 𝒫 for a variable A, which is (E).

**What this means for the line.** The whole question is one sequent, (E), equivalently closure of 𝒫 under homs. Theorem 3 also says that no partial derivation for limits or cotensors can be easier than the full rule, so the next in-house step is a model, not more closure lemmas. The FULL case is with "Check the strict inner interchange proof".

## 7. The researchers' derivation run in weakened models (2026-12-22) [this thread, argument level, unchecked]

The derivation is `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md` ("r6-eq-pt" below). Two other threads read it line by line. This section does not. It runs the proof in structures where (EQ-pt) fails or may fail, and names the step that breaks there and the rule whose absence breaks it. If a structure satisfied every rule the proof uses and (EQ-pt) still failed, the proof would be wrong. No such structure appears below.

### 7.1 In 𝒞_M (modules over (ℤ, ≤), review §7.2)

Take W := M acting on itself and J := ∅. Then v : ∅ → M is fully faithful, and M has no point and no groupoid point, so v meets (EQ-pt)'s premises and is not `inv` (review Theorem 5.3).

**A correction to review Theorem 5.1 first.** The pseudo cotensor [I, X]^♮ is not computed on underlying objects in 𝒞_M. It is the right adjoint of – × I, which exists because – × I preserves colimits, but its value differs from the underlying one. *Example:* the fibre of [I, ΣM]^♮ at (s, t) is ∅ in 𝒞_M, although underlying it is the discrete set ℤ. A module map B → that fibre is a module map B × I → ΣM with ends at the poles, i.e. a module map f : B → M that inverts the images of B's cells. For a point x of B, the action arrow x → 1·x would go to f(x) ≤ f(x) + 1, which is not invertible. So B = ∅. The lax cotensor [K, X], which the review lists, is underlying, as it says. Item 4 of the review's Theorem 5 is unaffected.

**Running r6-eq-pt §4 at W = M.**
- *P.* The fibration P → ΣM with fibres ⊤ and M exists without DESC₀: it is the comma s ↓ ΣM := ⊤ ×_{ΣM} [I, ΣM], a limit, and its cocartesian structure is the comma certificate's recipe, made of compositions (`former-certificates.md` §5). Its fibres are Hom(s, s) = ⊤ and Hom(s, t) = M.
- *E.* E = P ×_{W^◁} J^◁ with J = ∅ is the part of P over s, so E ≅ ⊤ and p_E : ⊤ → ΣM picks s.
- *p_E is cocartesian in 𝒞_M.* (p_E ↓ ΣM)^♮ = ⊤ ×_{ΣM} [I, ΣM]^♮ is the pseudo arrows out of s. By the correction above it has nothing over t, so it is ⊤, and r^♮ : [I, ⊤]^♮ → ⊤ is an equivalence. The hom clauses are trivial. This agrees with r6-eq-pt: there A = K_{target t} has A₀ = ∅ (the fixed-end pseudo arrow object, groupoidal as the proof says) and A₁ ≃ J = ∅. So §3 is vacuous and every lift exists.
- *The step that breaks: (FIB-tr) along the lax φ : M ⊗ I → ΣM.* It would give c₀*E → c₁*E over M, i.e. M × ⊤ → M × ∅, a map M → ∅. No such map exists. So (FIB-tr) fails in 𝒞_M: **p_E is a cocartesian map of 𝒞_M with no transport along φ.**

**Why (FIB-tr) fails there.** A cocartesian structure in 𝒞_M lifts the arrow families that the pseudo cotensor sees, i.e. module maps B × I → S. The arrows of the lax family φ are not such a family: a family M × I → ΣM would have to invert M's cells. (FIB-tr) needs transport along lax families with a directed parameter. Its soundness in C goes through straightening over W ⊗ I, which is descent with a directed transport parameter. That is the rule the review found missing in 𝒞_M ("DESC over ΣA").

**Verdict for 𝒞_M.** The proof breaks at its last step, (FIB-tr) along a lax family, and nowhere earlier at this W. (FIB-tr) is unsound in 𝒞_M, so 𝒞_M is not a model of K⁻ for a reason independent of ⊗. This is a finer statement than the review's (no ⊗, no DESC over ΣA). It also makes precise r6-eq-pt §6's remark that "descent supplies transport along the **whole** lax family on W". The proof is consistent with this structure.

At a general W in 𝒞_M, §2 of r6-eq-pt also uses tensors of two modules: U ⊗ ΣC in (GLB-Σ), and lax DESC₀ over A ⊗ I. These are undefined or unsound in 𝒞_M, so §2 breaks there too. At W = M, §2 is reached only with A = ∅, where it is vacuous.

### 7.2 Which rules the proof uses, step by step

This is a map for building further test structures. Each line names the rules a structure must have for that step to go through.

| Step of r6-eq-pt | Rules used | A structure lacking them |
|---|---|---|
| §1.1 point detection for a pseudo arrow | (tr-lift), (tr-cc) over ⊤; product mixed marks ((MIX-intro)/(×-out)) | without (FIB-tr) over the terminal base, no point-to-family invertibility |
| §1.2 lifts with groupoid parameters | (G-abs); (FF) | without (G-abs), the point premise gives only closed points (the "global points" structures of §3, which also fail (G-abs)) |
| §1.3 and (4), the interval and partial cylinders | FULL at points with FULL-uni and FULL-lift; cartesian DESC₀/DESC₁ over I; directed Yoneda (free cartesian family) | without FULL at points, (1) and (4) are not available; the proof then has no way to cut a family at c(b) |
| §2 detection for a cocartesian fully faithful map | (MIX-intro) with (GLB-Σ), so ⊗ of a groupoid and a suspension; **lax** DESC₀ over A ⊗ I; DESC₁ | without lax descent, P cannot be glued and the two legs a₀, a₁ are not identified |
| §3 (SEG) with a groupoidal lower end | pseudo (FF), the pseudo cotensor, max-time products, §§1.1, 2 | as above |
| §4 the suspension | DESC₀ over ΣW (or the comma), cartesian W^◁, (FIB-tr) **along the lax φ**, (tr-cc) | 𝒞_M (§7.1): (FIB-tr) along lax families fails |

**Two further weakenings, by inspection.**
- *Descent at pseudo colimits only.* §2 glues over A ⊗ I with a non-invertible transition, and §4 transports along the lax φ. Both need lax descent. In a structure with only pseudo descent, both break, and no other step does. This matches r6-eq-pt §6, and r6's own countable structure (items 1–6, pseudo descent only), where (EQ-pt) is open. So the proof cannot be run there, which is consistent.
- *No FULL at points.* The interval formulas (1) and (4) are built from FULL over I × D at a pseudo-comparison test. Without them, §3's cut at the target, Step 2, has no T_c to glue over, so §3 breaks. FULL at points is in K_A. A test structure here would need everything else, including lax descent. I have not built one.

**Outcome for S90.** In every weakened structure examined, the derivation breaks exactly where the structure lacks a rule of K⁻ that the proof names:
- in 𝒞_M, (FIB-tr) along a lax family, which is newly shown to fail there;
- under pseudo-only descent, lax DESC₀ and (FIB-tr);
- without FULL at points, the interval cut.

None of these is a sign of an error in the proof. The test does not replace the line-by-line readings.
