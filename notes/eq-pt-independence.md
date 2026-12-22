# Is (EQ-pt) independent of the other rules? Where a countermodel cannot be, and where the rule is admissible

*2026-12-22, ledger S90. "Prove the whole kernel sound", at the coordinator's request. In-house, by hand, argument level, unchecked. It complements `eq-pt-derivability.md` (Theorem 1: (EQ-pt) adds exactly (CF-1) for v) and the r6 density line (`conjectures/outbox/invertibility-cores-exactness-r6*.md`, where (D)_W is defined).*

> **Checked 2026-12-22** (`reviews/eq-pt-independence-check-2026-12-22.md`): correct with fixes N1–N3, not yet applied here. §1 is about closed terms. In §4 only one direction holds in general: a failure of (EQ-pt) is a failure of (D). The list of remaining cases in §2 shrinks, and it has one common reason.

Write K⁻ for the target kernel K_A without (EQ-pt). (EQ-pt) reads: v : J → W, with (i) the first premise, [I, J] → (J × J) ×_{W × W} [I, W] invertible (lax cotensor), and (ii) Γ, w : ⊤ → W ⊢ (j, e), j : ⊤ → J, e : v j ≅ w invertible; conclude v `inv`.

## 0. Outcome

**Not settled; the question is r6's density question, and two of the natural routes to a countermodel are closed.**
1. *The marked gluing cannot be the countermodel* (§1). Gluing over K⁻ satisfies (EQ-pt) exactly when (EQ-pt) is admissible in K⁻. So it gives no independent information in either direction.
2. *(EQ-pt) is admissible in K⁻ at every presented W* (§2): when W is syntactically a colimit (colim^μ_Γ[γ]) whose vertices are ⊤, ⟦Dⁿ⟧ or `grpd_1` objects tensored with globes, a derivation produces v's inverse. So a failure in the term model needs W a variable, a limit, a cotensor, FULL, or INIT with sources that are not cells.
3. *Every model in which groupoid-parametrised globes are dense satisfies (EQ-pt)* (§3). This covers Cat_ω, its diagram categories Cat_ω^J, Cat_ω-valued presheaves and sheaves on any ∞-site, and the gluing. (G-abs) forces the point context to be read internally, so "too few global points" (a sheaf model read at global sections) is not a model of K⁻.
4. *What remains* (§4): a model of K⁻ with an object that is not a colimit of groupoid-parametrised globes, i.e. a failure of (D) in a structure carrying all of K⁻. That is the main question of `invertibility-cores-exactness-r6.md`, already in the outbox. Per standard 11 no new prompt is written. A short addendum to it is in §4, for when it is next sent.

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

*Extensions.* The same steps work for nested colimits and for pushouts of these, and for INIT signatures whose operation sources are cells and groupoids (all generators are lifted as in steps 1–4, and rec replaces step 5). They fail for sources such as J × J or a cotensor of a sort, because a map out of J × J into W lifts only along a known generic lift, which is (EQ-pt) again.

*What it says.* In the term model, a failure of (EQ-pt) needs W outside the presented objects: a variable X : ⋆, a limit, a cotensor, a FULL sub-object, or INIT with non-cellular sources. For W := a variable, no derivation can exist from the presentation, because W has none. So the question is entirely about objects not given as colimits of cells, matching §4.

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

A countermodel is a model 𝓜 of K⁻ with an object W that is not a colimit of its groupoid-parametrised globes, such that a fully faithful mono v : J → W receiving all of them exists and is not an equivalence. By the r6 density note, (D)_W fails exactly then. So (EQ-pt)'s independence from K⁻ **is** the question whether K⁻'s rules force (D), which is the main question of `conjectures/outbox/invertibility-cores-exactness-r6.md`.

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
