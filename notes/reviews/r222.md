# Check of `r222-full-kernel.md` §4.5, update of 2026-12-22 (PRs 1496, 1499)

2026-12-22, thread "Check the DJ over L derivation". This checks the update by "Settle what the surface may identify". The update replaces the rewriting route of (N1) with semantic labels, and claims the strong form of (H0) for {A, U} and for D₀.

**Verdict: PASS WITH FIXES.** The semantic labels work: they form a substitution-stable congruence containing A, U and D₀, so confluence is not needed. The conclusion of the strong-(H0) argument is right, but two steps of its justification are wrong as written, and both have a short correct replacement (F1, F2). The quotient by action cells collapses nothing it should not (§2). It does, though, add a dependency to (N2) that the "remaining" list omits (F3). D₀ goes through (§3).

> **Corrected 2026-12-22** (`r222-further-steps-check-2026-12-22.md` §1). §4 states R222's premise as "equal image in 𝔉". The premise is p ≈ q. Equal image is weaker, because interchange inside a hom is not in ≈, and strong (H0) fails for it in contexts with a cell α : 1_f ⇒ 1_f. F1 and F2 stand as statements about a cell with identity image.

## 1. The labels

- **They are well defined.** The label is the image in the free Gray-enriched computad whose generators are the variables and the atoms, built by induction on dimension. An atom's boundary is the label of its type, which is defined one dimension lower. Atoms with the same head and equally labelled arguments and bodies are the same generator.
- **They form a congruence.** For heads this holds by the identification of atoms. For pure operations it holds because the image is computed by the operations of the free category. For binders, bodies are labelled in the free computad on the extended context.
- **They are stable under substitution.** The map that sends variables to the labels of τ and atoms (h, labels(σ)) to (h, labels(σ ∘ τ)) respects boundaries. So by freeness it extends to a map of free Gray-enriched computads. The label of p[τ] is the image of the label of p under that map.
- **A and U hold** because composition in the free category is strictly associative and unital.
- **D₀ holds** because Gray-enriched composition Hom(a, b) ⊗ Hom(b, c) → Hom(a, c), restricted to a 1-cell f ⊗ –, is a strict ω-functor on homs. k = 0 is correctly excluded: that is cross-hom interchange, a generator.
- **Agreement with L_G on the strong-Steiner contexts** of Cone and Desc^μ follows from the canonical choices recorded in §4.4.

## 2. The action-cell quotient: safe

The action cell h̃[C] at a cylinder C whose cells all have identity label is sent to the identity on h[ι⁰C].

- **Its source and target already have equal labels.** A cylinder cell x̃ of identity label has type x⁰ (whiskered by lower cylinder cells) → x¹ (whiskered likewise). The lower cells have identity label, so, by induction on dimension, label(x⁰) = label(x¹). So ι⁰C and ι¹C have componentwise equal labels, and h[ι⁰C] and h[ι¹C] are the same atom.
- **So the quotient only deletes a generator g : s → s.** A free polygraph with such a generator set to 1_s is the free polygraph on the remaining generators, with s substituted into their boundaries. Nothing else is identified, and the counts of §3 remain valid.
- **What it costs.** The quotient identifies h̃[C] with an identity, so condition 3 there needs a raw `inv` comparison h̃[C] → 1, of identity label. That is (C2′) **for every former with an action** (DES, BREP, DESC, FULL, SUB), not only for coherences. See F3.

## 3. The counting argument and strong (H0)

**What is true.** The homs of a free Gray-enriched category on a computad are free strict ω-categories on polygraphs: the Gray tensor of polygraphic ω-categories is polygraphic (Ara–Lucas, *The folk model category structure on strict ω-categories is monoidal*, 2020). In a free ω-category on a polygraph:
- every n-cell has a content in ℕ^{n-generators};
- content is additive under every composition and under whiskering by lower cells;
- an n-cell is an identity iff its content is zero.

For a Gray atom x₁ ⊗ … ⊗ x_m, content is multiplicative over the factors of positive hom-dimension. The note uses the first two facts and should cite them.

**F1. "A composite or whisker with identity image has only factors with identity image" is false for whiskers.** In a whisker α ∗_j u, only α has the top dimension. Its content is the content of α, and u is unconstrained. For example, 1_α ∗₀ g = 1_{α ∗₀ g} for any 1-cell g. So the next sentence, "every coherence occurring in k has identity image", fails for coherences in lower whiskering positions. Correct form: every factor *of top dimension* of k has identity image. The lower factors are arbitrary. k is still `inv`, because whiskering preserves `inv` ((OP-inv)).

**F2. "Hence is `inv` by the coherence mark rule" does not follow.** A coherence instance coh_{Γ,A}[γ] can have identity image without being in the coherence case. For example, the interchanger of α and β with β ↦ an identity has identity Gray image, but it is in the operation case, so (COH-inv) does not apply. The correct argument is a short induction on the size of the term: *a raw term whose image is an identity is `inv`*.
- Coherence case: (COH-inv).
- Operation case: the image is a composite of the top generators g[γ] with lower whiskers. By additivity each g[γ] has zero content.
  - g[γ] is a Gray atom of the x_i[γ]. By multiplicativity, some factor x_i[γ] with d_i ≥ 1 has zero content.
  - That factor is `inv` by induction, so (INV-fac) makes g[γ] `inv`, and (OP-inv) makes the coherence `inv`.
- Atoms: generators never have identity image, except action cells collapsed by §2, which are `inv` by (C1).

With F1 and F2, the conclusion "k is `inv`" holds. **The label claim needs no argument**: the label is the image, and the image is the converted identity. The sentence about clause (ii) and U can go.

## 4. The step from labels to R222's premise

- **F3.** R222 (and AU for D₀) is applied "with atoms abstracted as variables". Its premise is that p and q have equal image in 𝔉 of the context with **every atom a generator**. The labels also collapse action cells at identity-label cylinders. So p ~ q does not give R222's premise when p and q differ by such an action cell.
- Repair: first replace each collapsed action cell by an identity, using its (C2′) comparison (§2). Then apply R222. This is exactly the per-former (C2′) dependency of §2. Add "(C2′) for the actions of DES, BREP, DESC, FULL and SUB" to "What remains for condition 3". The list now names (C2′) only for the naturality cells of (N4).
- **D₀.** The wide review's AU construction lifts cell by cell at prescribed faces and preserves the 𝔉-value, which is the Gray image. D₀ holds in 𝔉 (that review, line 22). So the corrected positivity argument applies, at the wide review's sketch level. **Strong (H0) for {A, U, D₀} holds**, with the fixes above.

## 5. Fixes, all for "Settle what the surface may identify"

- **F1.** Restrict the positivity statement to the top-dimensional factors, and note that the lower whisker factors are arbitrary.
- **F2.** Replace "inv by the coherence mark rule" with the induction "identity image ⇒ `inv`" via (COH-inv), (OP-inv), (INV-fac) and (C1).
- **F3.** Add per-former (C2′) to the remaining list, and say that (N2) applies R222 after the collapsed action cells are removed.
- **F4.** Cite freeness of the homs (Ara–Lucas) and "zero content ⇔ identity" for polygraphs. Also say that content is multiplicative on Gray atoms, since F2 uses that.
