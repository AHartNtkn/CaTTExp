# The total duality on the whole kernel (S64(b′))

*SUB is no longer a rule (spec PR 2294, kernel K_A). This note's uses of SUB are a record of the kernel of its time; the replacements are in `groupoid-core.md` §1.30 and `kernel-soundness.md` §50.*

Thread "Extend classifiers and fibration colimits", 2026-12-22. [argued, not checked]

This note settles S64(b′) (`two-tier-redecisions.md` §1.5): does D := D_{2,3,…} extend from the core to chapters 6–9, and in particular to DESC?
- Part (i) of that item is the written check of the level-n horns.
- Part (ii) is DESC's gluing.
- The rules added on 2026-12-22 are included: (FIB-tr), (INV-pt), (GLB) and (GRPD-intro-rel).

The use is Gap 2 of the truncation request (`truncation-from-homs.md` §8.4; `reviews/truncation-request-fourth-revision-read-2026-12-22.md`). There, gluing of cartesian fibrations over one pseudo pushout would follow from the cocartesian case by D.

## Summary

| Rules | D-image | Status |
|---|---|---|
| Core, marks, evidence, (DES), (COH) clauses, (INV-pt), (GRPD-intro-rel), schemes | the same rules | derivable (§1) |
| (GLB) | the same rule, since D𝔻 = 𝔻 up to renaming s ↔ t | derivable (§1.4) |
| BREP at Φ = X_i: initial models, colimits, ⊗, ⟦Γ⟧, ℕ, 𝔻, ‖A‖_n | BREP at the reversed positive context | instance of the same rule (§2.1) |
| BREP at other Φ: limits, homs, commas, with a binder too | limits with every cone cell reversed | derivable, as pseudo limits of lax cotensors, Lemma R (§2.2) |
| Residuals, the marked residual, the marked cotensor, FULL, SUB, h-levels, (T-init), (T-hom-pt) | the same formers | derivable (§2.3) |
| Chapter 8: rows, (SLOT-coh), (SLOT-coh⊗), (A1), (C1′), (a′), gap marks, (MIX-intro) | the same rules | derivable (§2.4) |
| Level-n horns, part (i) | horns of the reversed cone, in the same factor order | written check (§3) |
| (DESC-tr) | (DESC-tr) | derivable, given the groupoid swap (§4.2) |
| DESC-univ and DESC_{≥1} at μ = all | their cartesian forms | derivable from LOC-fib, argued (§4.2) |
| **DESC₀** (effectivity), (FIB-tr) with its clauses, LOC-fib, DESC_{k+1} at partial μ | their cartesian forms | **no derivation**; these are where D stops (§4.3) |

**Result.**
- D extends to everything in chapters 1–9 except the effectivity part of the descent block.
- The exact rule that breaks it is DESC₀. (FIB-tr) and LOC-fib also break it; each is a primitive about Fib(–) whose D-image speaks about cartesian fibrations, and nothing else in the kernel produces such data.
- The direct rule DESC^∘, the D-image of the §9.2 block, is **sound** (§5). With it the kernel is closed under D. Every derivation then dualizes, including Gap 2's coop descent for one pushout.

## 0. What D is, and what "extends" means

**On syntax.** D reverses every cell of 𝒦 of dimension ≥ 2: transformations, modifications and above. It keeps objects and maps.
- On a hom 𝒦(W, X) it acts as the total duality K = all.
- By Proposition D1, K = all commutes with ⊗ in the *same* factor order: (A ⊗ B)^∘ ≅ A^∘ ⊗ B^∘.
- So a lax cell (B, ⟦Dᵏ⟧ ▸ C) goes to a lax cell with its ends exchanged, and an oplax one to an oplax one. ⟦Dᵏ⟧^∘ ≅ ⟦Dᵏ⟧ by the swap of sources and targets in every dimension.

**On semantics.** In Cat_ω, X ↦ X^∘ (reverse every positive cell) is an automorphism with (A ⊗ B)^∘ ≅ A^∘ ⊗ B^∘ (Ara–Maltsiniotis). It induces 𝒦 ≅ 𝒦^{D}. So the D-image of a rule that is sound in Cat_ω is sound in Cat_ω, as `universe-classifiers.md` §2 already notes.

**"Extends"** is a syntactic question. D extends to the kernel when every rule's D-image is derivable, with each former F replaced by a derivable term F^D such that F^D(X) ≅ F(X^∘)^∘ in the model. Then D is a meta-operation on derivations: prove once, get the dual free.

## 1. Chapters 1–4

1.1 **Core.** D_{2,3,…} is a symmetry of two-tier L (Theorem D2, Agda `symmetry-classification`). Coherence terms go to coherence terms, and the directed interchanger goes to the interchanger of the reversed cells, in the same factor order.

1.2 **Marks.**
- `inv`, `grpd_k`, `linv_p`, `trunc n` and `mix(P|Q)` are invariant. A reversed invertible cell is invertible. "All cells of a level are invertible" is invariant. Mixed cells go to mixed cells, since the order is kept.
- `ps` is invariant: D(y ⊗ t) = Dy ⊗ Dt, and "composed before" refers to the factor order, which D keeps.
- The (COH) clauses are decided in F(Δ, μ_γ). D acts on it as a symmetry, and every clause refers only to dimensions dᵢ and the factor order (i < j). So each clause goes to itself.
- (OBJ-k) and (OBJ-seg) are invariant.

1.3 **(DES) and evidence.** D sends (DES)'s λ_t : t⁻ˡ ; t → 1 to a cell 1 → Dt ; D(t⁻ˡ), because reversing 2-cells reverses vertical composition. That is not literally (DES)'s form. The dual rule is still derivable: apply (DES) to Dt, or apply (DES) to λ_t and ρ_t, which are `inv`, and take λ_t⁻ˡ, ρ_t⁻ˡ. Evidence inv(t; s, s′, l, r; e_l, e_r) dualizes the same way, with dinv on D(l) and D(r). can, clock, rel, conj, dλ and dρ are invariant up to this conversion. (LIFT-inv) goes to itself, because the D-image of a lift is a lift composed with `inv` comparisons (§2.2), and (COH-inv)/(OP-inv) compose `inv`.

1.4 **The rules added today.**
- *(INV-pt).* Points ⊤ → W are maps, so D leaves them unchanged. α ps, and w ; α inv for a generic point, go to the same premises on Dα. Its conclusion goes to Dα inv. It is the same rule. The restrictions (no application at W = ⊤, no ps by (INV⇒PS) on the same α) are invariant.
- *(GLB).* 𝔻 → ℕ is the INIT signature (z over 0; s, t over suc; c : s ∘ p ⇒ t ∘ p over suc ∘ p), spec §3.9. D reverses c, giving c : t ∘ p ⇒ s ∘ p. Renaming s ↔ t turns this back into the same signature. So D𝔻 is literally 𝔻 up to entry names, and μ is invariant under renaming entries. (GLB) and (GLB-Σ) go to themselves; for Σ, D(ΣA) = Σ(DA) with the poles exchanged.
- *(GRPD-intro-rel).* A generic level-k cell α of 𝒦(X, S) goes to a generic level-k cell. β and γ are `inv` and stay `inv`. Inverse data dualize by 1.3. Relative `grpd_k` is invariant. It is the same rule.

1.5 **Schemes and opaque definitions.** D acts on signatures as well. A declared scheme goes to its dual declaration, and its certificates go to certificates by 1.2–1.3. An opaque definition o goes to the opaque definition with body D(body). This is a meta-operation on developments, like D itself.

## 2. Chapters 6–9 except DESC

2.1 **BREP at Φ = X_i (initial models).**
- D sends a positive context Δ to DΔ:
  - (SORT) and (OP) entries are unchanged;
  - a (CELL) r : u ⇒ v becomes r : v ⇒ u, still a (CELL), with its base part β♭ reversed;
  - marks on entries are invariant by 1.2.
- The classes `lim` and `acc` are closed under D:
  - finite limits go to the limits of §2.2;
  - Hom_F(x, y) goes to Hom_F(y, x);
  - cotensors are self-dual, with their ends exchanged;
  - Sub, colimits, ⊗, × and μ are covered by this paragraph and §2.3.
- So DΔ is positive, and D(μΔ) = μ(DΔ) is again an instance of the same rule.
- This covers:
  - colim^μ_Γ[γ], since the cocone context is positive and its reversal is too;
  - ⟦Γ⟧, with D⟦Γ⟧ = ⟦Γ^∘⟧, Γ with every positive cell reversed, and D⟦Dⁿ⟧ ≅ ⟦Dⁿ⟧;
  - ℕ and ℤ;
  - ‖A‖_n;
  - ⊗ := μ(X, m : (U, V ▸ X)), whose multimap entry is invariant.
- (PW) and (INIT-lax) are derived, and their derivations dualize.

2.2 **BREP at other Φ (limits).** Φ(W) := Cone(Θ; W)[θ] is the lax cone context of chapter 5. Its cell at an arrow f : a → b goes λ_b ⇒ λ_a ; f. D gives λ_a ; f ⇒ λ_b, which is not Cone(DΘ; W). So the D-image is a new limit former, the "reversed-cone" limit. It is derivable:

**Lemma R.** Let C(W) be a finite context over an apex W, natural in W, whose entries are:
- maps W → T, and
- k-cells between maps W → T, each with its source and target composites of earlier entries and of whiskerings by fixed maps and cells.

Then there is an object R, built from the T's by lax cotensors [⟦Dᵏ⟧, T] = T/⟦Dᵏ⟧ and *pseudo* limits (every generator marked), with an equivalence of contexts C(W) ≃ (maps W → R). The equivalence is natural in W, and it extends to W ⊗ ⟦Dⁿ⟧ with fixed boundary.

*Proof.* By induction on the entries.
- A map entry multiplies R by T.
- A k-cell entry e : s ⇒ t is a map W → [⟦Dᵏ⟧, T] whose boundary restriction to [⟦∂Dᵏ⟧, T] is the pair (s, t). By the induction hypothesis (s, t) is a map R_{<e} → [⟦∂Dᵏ⟧, T]. It is built by BREP-intro from:
  - composition in cotensors, Λ applied to the composite of the generic composable pair;
  - postcomposition by fixed maps;
  - Λ(θ(α)) : θ(a) → [⟦Dᵏ⟧, θ(b)] for a fixed k-cell α.
- So R_{≤e} := R_{<e} ×_{[⟦∂Dᵏ⟧, T]} [⟦Dᵏ⟧, T], a pseudo pullback.
- The bracketing of the entry types, F(w)_g's rebracketing coherences included, is matched up to `inv` coherences by conj.
- Naturality in W holds up to the `inv` cells β of BREP.
- *Marked generators.* An `inv` generator is handled by (DES), as above. A `ps`- or gap-marked generator gets one FULL step, R_{≤e} := Full(R_{≤e}; x. e(x) m), since FULL takes any mark (spec §6.8). Point added by "Prove the whole kernel sound".
- At W ⊗ ⟦Dⁿ⟧ the same induction runs on the cells of the tensor. This is BREP's (higher) clause for R. ∎

Apply Lemma R to D(Cone(Θ; W)[θ]). This is a context of the stated kind, because D sends coherences to coherences (1.1).
- A marked generator of Θ has an `inv` cone cell. Its reverse is replaced by the original direction through (DES), so it stays an ordinary marked entry.
- So the reversed-cone limit is R.
- Its BREP-intro is Λ_R composed with the equivalence, and its β is β_R composed with the equivalence's comparison, which is `inv`.
- Its higher clauses are R's at W ⊗ ⟦Dⁿ⟧, by the last clause of Lemma R and by §3.
- Uniqueness is derived exactly as for BREP.
- With a binder (Δ nonempty) the same holds over DΔ: the objects of Θ̂ are `lim` over DΔ, because cotensors of `lim` objects are `lim`.

This also gives `two-tier-redecisions.md` §1.5 (iii): the general oplax-direction limit over any finite Γ.

2.3 **The other formers.**
- *Residuals.* Maps W → C/A are W ⊗ A → C, so D(C/A) = DC/DA in the same order. Likewise D(A\C) = DA\DC, and A\ᵐC is invariant: its mix mark is invariant by 1.2.
- *Cotensors.* [⟦Dᵏ⟧, C] and the marked cotensor [⟦D¹⟧, E]^♮ are self-dual up to the swap of ends, since D(W × D¹) = DW × D¹. The commas exchange: D((p ↓ X)^♮) = (X ↓ p)^♮.
- *FULL.* Full(L; x. c ms) goes to Full(DL; x. Dc ms), which is FULL again: points are invariant and the marks are invariant. (FULL-mark), (FULL-uni) and (FULL-lift) go to themselves, with α reversed.
- *SUB.* Sub(L; π) goes to Sub(DL; π): profiles are invariant. (SUB-mark), (SUB-tail), (SUB-uni), (SUB-lift) and (SUB-cons) go to themselves.
- *h-levels.* P_m(C) = lim_{(∂Dᵐ)°}(const C) is self-dual with u₀ and v₀ exchanged, by 2.2 at a pseudo diagram. So fill_C : u₀ → v₀ goes to a filler v₀ → u₀, and `trunc n` is invariant. (T-init) is invariant: its side conditions are about sorts, marks and source shapes, all invariant by 2.1. (T-hom-pt) is invariant, because its premise is for every pair x, y and D(Hom_C(x, y)) ≅ Hom_C(y, x).

2.4 **Chapter 8.**
- *Multimaps.* They are invariant, with shape inputs keeping their gap. A lax slot stays lax: this is the difference from the mirror K ∈ {odd, even} of spec §8.7.
- *(SLOT-coh) and (SLOT-coh⊗).* *(SLOT-coh⊗) is removed from the kernel (2026-12-23, S96).*
  - The free planar multicategory's strict device is acted on by K = all, which commutes with the tensor (D1). So the side condition is invariant.
  - 𝒮 is closed under J ↦ J^∘ by induction on its generators: pt and [1] are self-dual, gluing along an object is preserved, and so is filling a path with an arrow and an `inv` 2-cell. Leibniz products are preserved by D1.
  - J^∘ realizes to the opposite poset.
- *(A1) and (C1′).* Invariant.
- *(a′).* κ_n compares C/⟦Dⁿ⟧ with lim_{(Dⁿ)°}(const C). Its D-image compares the swapped cotensor with the reversed-cone limit, which is R of Lemma R. That comparison is κ_n composed with Lemma R's equivalence, which is `inv`.
- *Gap marks.* (declared), (target), (source), (closure), (cells) and (MIX-intro) go to themselves. In (MIX-intro) the generic lax a and oplax b keep their kinds.

## 3. The level-n horns (part (i), written check)

Horn_n(Γ, γ; c) consists of:
- the apex c;
- a sphere ∂w of (n−1)-cells of 𝒦(c, L);
- the variables of Tr_n(Γ; c)[γ] not over ∂w.

Tr_n(Γ; c) is the cone data on c ⊗ ⟦Dⁿ⟧. Its generators are g ⊗ e, for g a generator of Γ of dimension k and e a cell of Dⁿ. The boundary is the Leibniz formula ∂(g ⊗ e) = ∂g ⊗ e + (−1)^k g ⊗ ∂e, and the comparison transfor E has the components g ⊗ e_top.

**Check.**
1. *The sign.* D acts on the Steiner complexes of the objects (D on 𝒦 is the total dual of the objects) by ε ≡ −1 in every positive dimension, so ∂ ↦ −∂. In DΓ ⊗ D(Dⁿ):
   ∂^D(g ⊗ e) = (−∂g) ⊗ e + (−1)^k g ⊗ (−∂e) = −(∂g ⊗ e + (−1)^k g ⊗ ∂e) = D(∂(g ⊗ e)).

   So the generator map g ⊗ e ↦ Dg ⊗ De is an isomorphism D(ν(Γ ⊗ Dⁿ)) ≅ ν(DΓ ⊗ D(Dⁿ)) with sign +1 on bases. This is D1's id condition at K = all, written out on the horn's generators.
2. *The globe.* The swap σ : D(Dⁿ) ≅ Dⁿ exchanges e_j⁻ and e_j⁺ for j < n and fixes e_n. It is a basis isomorphism with sign +1, because D's sign on e_n is absorbed by exchanging its faces. So D(c ⊗ Dⁿ) ≅ Dc ⊗ Dⁿ, and the horn's n-cell w : u ⇒ v goes to an n-cell v ⇒ u. The sphere ∂w goes to D∂w, with the faces at each level exchanged, level 0 included: the two maps c → L bounding w swap as source and target, though D fixes each map.
3. *The comparison cells.*
   - A component g ⊗ e_top over a marked generator g is a marked declaration, and it stays marked, since `inv` is invariant.
   - Over unmarked generators it is unrestricted on both sides.
   - (J2)'s marks go to (J2)'s marks, and (UNI-inv) is invariant.
   - ps and gap marks on generators are invariant too, by §1, so this item covers every mark, not only `inv`.
4. *The images F(w)_g.*
   - At n = 0 they are wedge cells pasted with associators, naturality of associators and distributivity. These are coherence cells, sent to coherence cells of the reversed type by 1.1.
   - At n = 1, arrow: the forward interchanger of (U, λ_f) goes to the forward interchanger of (DU, Dλ_f), in the same factor order (D2: symmetry, lax to lax).
   - In general, F(w)_g is the lift along the n-fold cylinder (rules R0, RW, RP, RC of `specified-cones.md` §4.3). Each rule is stated by coherences and cylinder lifts, which D sends to rules of the same name.
5. *Decorations for non-pasting Γ.* In two-tier L, Tr_n(Γ; c) is a decoration. Its coherences H_{Q,B,l} are chosen once, by prescribed-boundary FULL over pasting Q. D sends a chosen H to a cell of the right type, but not to the chosen H of the dual shape. The two decorations differ by a choice of coherences, so they are equivalent relative to Γ, by the base-fixing equivalence (spec §5.4.3; `conjectures/answered/gray-catt-base-fixing-decorations-analysis-2026-12-22.md`, ledger S37(e′)). So D(Horn_n(Γ, γ; c)) ≃ Horn_n^{rev}(DΓ, Dγ; c) relative to Γ. That is enough for Lemma R's last clause, which needs only an equivalence fixing the base.

So part (i) holds. Items 1–4 were read independently (`reviews/kernel-duality-horns-check-2026-12-22.md`): correct, with the three wording fixes applied here. What Proposition D1 was cited for is items 1 and 2. Items 3–5 are what it did not cover: the marks, the bracketing coherences and the decorations.

## 4. DESC

4.1 **The D-image of the block.** D sends Fib(X) to Fib^∘(X), the context of a cartesian fibration in Gepner–Heine's sense (the coop-dual):
- (CF-1)'s ℓ ⊣ r with `inv` unit becomes r′ ⊣ ρ with `inv` counit, for r′ : [⟦D¹⟧, E]^♮ → (X ↓ p)^♮, using §2.3.
- (CF-hom) and (CF-wh) go to the same tower with every variance reversed.
- Colimits go to colim with reversed cocone cells (§2.1). At a marked variable the reversed `inv` cell is equivalent to the original, so pseudo colimits are invariant. At an unmarked one, D(S) is the colimit lax in the other direction.
- Desc^μ goes to Desc^{μ,∘}: the same shape B_v = γ(x) ⊗ Dᵈ⁻¹, with every κ_v and boundary cell reversed.
- (FIB-tr) along c : c₀ ⇒ c₁ goes to transport of a cartesian fibration against the cell: a map c₀*E → c₁*E for a cell c₁ ⇒ c₀.

So "D extends to DESC" says exactly that DESC^∘ := D(§9.2 block) is derivable.

4.2 **What is derivable.**

> **2026-12-23.** "Universality" and "Maps at μ = all" below go through LOC-fib, which is now itself derived from DESC₀^∘, DESC_{k+1}^∘ and DESC-univ^∘ (`localisation-from-descent.md`). So these are kernel rules at both variances, and the two items below may not be used to remove them.

- **(DESC-tr).** Over a groupoid Y, Fib(Y) and Fib^∘(Y) coincide. For a groupoid base, the swap of [⟦D¹⟧, Y]^♮ is built from inverses: W × D¹ → Y factors through W × J, and J has the swap. Under the swap, (p ↓ Y)^♮ ≅ (Y ↓ p)^♮, and the two (CF-1)'s correspond. So (DESC-tr)^∘ is (DESC-tr). [sketch]
- **Universality at μ = all.** DESC-univ^∘ says that base change along a cartesian fibration preserves pseudo colimits. It follows from the cocartesian rules by the retract argument of `truncation-from-homs.md` §8.4, item 2 [argued there, not checked]:
  - U_j ×_S X is a retract of (u_j ↓ S) ×_S X;
  - the free fibrations u_j ↓ S have colimit S ↓ S;
  - LOC-fib makes – ×_S X preserve that colimit.

  This uses only cocartesian rules.
- **Maps at μ = all.** At μ = all, DESC_{≥1}^∘ follows from DESC-univ^∘ and the universal property of the colimit, as spec §9.2 notes for DESC itself ("at μ = all, DESC_{≥1} for all maps follows from DESC-univ").

**Free fibrations.** The free cartesian fibration on u : U → S is the incoming comma S ↓ u with its source projection. D sends the outgoing comma u ↓ S to it (§2.3), so it is a limit, and its fibration structure is the D-image of the outgoing comma's. That structure is derived from the comma criterion, by rules that dualize (§§1–2). So free cartesian fibrations are available without DESC^∘. LOC-fib^∘, fibrewise localisation of a cartesian fibration, is not: see 4.3.

4.3 **What breaks.** The following have no derivation from the kernel's rules:
- **DESC₀^∘, effectivity:** a compatible family of cartesian fibrations over the pieces comes from a cartesian fibration over S;
- **(FIB-tr)^∘** with its clauses;
- **LOC-fib^∘**;
- **DESC_{k+1}^∘ at a partial μ.**

The three routes one would try all fail:
1. *D on the terms.* glue^μ_Γ, gp^μ_Γ, tr_c, λ_c and the LOC-fib data are operation symbols (spec kernel summary §10), not BREP terms. So D(glue) is not an instance of any former, unlike D(μΔ) in §2.1. The earlier hope that DESC's gluing was "INIT-based" does not match the kernel: spec §9.2 says DESC "is not a universal construction".
2. *Turning a cartesian fibration into a cocartesian one.* That needs the op of the base or of the fibres, or a twisted-arrow construction. The kernel has no internal object duality: spec §8.7 says the dualities are meta-operations, not formers. The dual fibration of Barwick–Glasman–Nardin uses fibrewise op.
3. *The retract method.* As in 4.2, it gives universality, but not effectivity. `truncation-from-homs.md` §8.4 already observes this for the one pushout: "It gives no map Y → X".

The candidate total space colim_Γ[E] exists. What is missing is a proof that it is a cartesian fibration with the given restrictions. Computing [⟦D¹⟧, colim E]^♮ needs descent in that variance. (FIB-tr) has the same status on its own side: spec §9.2 records that it is not derivable from (CF-1), (CF-hom) and (CF-wh), and its dual is not derivable from their duals.

This is not a proof that no derivation exists. A countermodel would have to satisfy every rule of the kernel, so in particular DESC with lax restriction, and fail DESC₀^∘. So it could not be D-symmetric. None is known.

## 5. The direct rule DESC^∘

**Statement.** DESC^∘ is the D-image of spec §9.2, read entry by entry:
- *Fibrations.* Fib^∘(X): (CF-1)^∘, with r′ : [⟦D¹⟧, E]^♮ → (X ↓ p)^♮, a right adjoint ρ^♮, an `inv` counit, a unit whose naturality cells are `inv`, and an `inv` triangle cell; (CF-hom)^∘, the cocartesian dual at the first level, then alternating; (CF-wh) as before.
- *Descent data.* Desc^{μ,∘}(Γ; γ) over D(colim^μ_Γ[γ]), the colimit whose cocone cells at unmarked variables are reversed: E_x : Fib^∘(γ(x)); E_v : B_v ×_{γ(x)} E_x → E_y over γ(v), read through the reversed cell; one `inv` boundary cell; κ_v reversed, with the parity rule of §9.2 exchanged (transport at the target at even d, at the source at odd d); `inv` on κ_v at marked v.
- *The rules.* (FIB-tr)^∘, (tr-mark)^∘, (tr-lift)^∘, (tr-cc)^∘, DESC₀^∘, DESC_{k+1}^∘ (restricted to cartesian θ at partial μ), (DESC-cc)^∘, DESC-univ^∘ and LOC-fib^∘, each as the D-image.
- *Operation symbols.* glue^{μ,∘}_Γ, gp^{μ,∘}_Γ, tr^∘_c, λ^∘_c and the fillers.

**What it needs to be a kernel rule.** Nothing beyond what DESC needs:
- Its premises are type checks of a context generated from Γ, like Desc^μ.
- Its decision procedure is DESC's with the variances exchanged.
- Its marks are `inv`.

Since D is a symmetry of everything else (§§1–3), the checker can implement DESC^∘ by dualizing the input, checking DESC and dualizing back. So it costs no new decision procedure.

**Variance.** The ∘-image of a cocartesian fibration is Gepner–Heine's cartesian one, contravariant in base 1-cells only. By straightening it is classified by x ↦ F(x)^∘, a functor S^∘ → Cat_ω followed by ∘, and ∘ ≅ reversal of dimensions ≥ 2 on Cat_ω, so the composite is a functor S^op → Cat_ω (`reviews/kernel-duality-check-2026-12-22.md` F1).

**Soundness.** Sound in Cat_ω.
- (–)^∘ is an automorphism of Cat_ω.
- It preserves ⊗ in order.
- It sends Gepner–Heine cocartesian fibrations to their cartesian ones, which is their Def. 3.2.3 read through coop.
- It sends a colimit to the colimit with reversed cocone cells.
- So an instance of DESC^∘ is the image under (–)^∘ of an instance of DESC, and DESC is sound (spec §9.2 status, Gepner–Heine arXiv:2608.02592 Thms 1.8.1–1.8.2).
- Gepner–Heine state both variances.
- The restriction to cartesian θ at partial μ is the image of the cocartesian restriction, so the counterexamples of §9.2 (the Gray square, the oriented triangle) are excluded in their dual forms too.
- The pointwise-(tr-cc) collapse of `reviews/semistrict-surface-heads-r7-rigid-reading-2026-12-22.md` §7 does not recur, because (tr-cc)^∘ carries the distinguished-family premise.

**What it gives.**
- With DESC^∘ the kernel is closed under D: every derivation dualizes.
- Gap 2 of the truncation request is the instance of DESC₀^∘ at the pseudo pushout (S × D¹) ⊔_{V × D¹} V. Its index is fully marked, so D(S) = S.
- The coop mirror of cof(E) is DESC^∘ over ⟦D¹⟧ at the lax marking: D⟦D¹⟧ ≅ ⟦D¹⟧ by the swap, with contravariant transition.
- S64(b′)(ii) closes.
- `universe-classifiers-higher.md` §10's DESC^∘-univ is covered.
- The cartesian DJ, the contravariant Yoneda lemma of §1.5 item 5, gets its descent.

**What D does not give.** Cartesian descent over the *same* lax colimit, with transition along the original cocone cell, is a different statement: it would be the image of DESC under a duality with 1 ∈ J, which is not a symmetry. No use asks for it.

**Relation to DESC^op.** `truncation-of-initial-models.md` §3 mentions DESC^op, the op mirror (D_odd, which reverses maps). That is a different rule: it glues cartesian fibrations for the op variance. D_odd is a core symmetry, but it acts on objects as op, which reverses multimaps, so it does not act on chapter 8 (spec §8.7). DESC^∘ is the one that comes with a symmetry of the whole kernel.

## 6. Open items

| Item | Status | Owner |
|---|---|---|
| Adopt DESC^∘ (spec §9.2, kernel summary §7, kernel sheet, C5⁺ soundness row by duality) | recommended here | to be assigned by the coordinator |
| Agda: the D-action on the descent data (a finite check that Desc^μ goes to Desc^{μ,∘}), standard 9 | not started | with the adoption |
| Derivability of DESC₀^∘ from the other rules (if derivable, DESC^∘ is redundant) | open, low value once adopted | this thread |
| An independent check of this note | **done**: DESC^∘ sound, no collapse, repairs F1–F3 applied (`reviews/kernel-duality-check-2026-12-22.md`); Lemma R and §3 item 5 read by "Prove the whole kernel sound" (kernel-soundness §40.3, row 52), with the FULL step for marked generators added | — |
| A reading of §3 items 1–4 (the level-n horn signs, globe swap, marks and images) | not needed for adoption: DESC^∘'s soundness is semantic and the C5⁺ row uses only item 5 | "Check kernel derivations and research answers", to be confirmed |
