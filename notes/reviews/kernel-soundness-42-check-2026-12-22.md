# Independent check of kernel-soundness §42 (opaque heads, Proposition M, FULL/SUB fibre uniqueness)

*Thread "Extend classifiers and fibration colimits", 2026-12-22, ledger E22, E23, S66(c). Subject: `kernel-soundness.md` §42 as merged in PR 1908, with `r222-full-kernel.md` Theorem 2.1, `reviews/r222-two-tier-2026-12-16.md` Lemma 3.3, the r6 follow-up (`conjectures/answered/semistrict-surface-heads-r6-followup-2026-12-22.md`) §§3.3, 5.1–5.3, and spec chapter 6 (FULL, SUB). Argument level. The `.ktt` file was not rerun.*

| Claim | Verdict |
|---|---|
| §42.1: an opaque head blocks Q2 under full congruence | **correct** in the binder kernel (Theorem 2.1 applies verbatim, since (opq-mark) is a mark-judgment parameter). In full 𝒦 it rests on O1, as the note says |
| §42.1: repair (O-i) is "sound outright" and Lemma 3.3 then abstracts opaque heads | **overstated** (§1). (O-i) is the right repair, but it reduces Q2 with opaque heads to Q2 for 𝒦 with *rigid heads inside bodies*, not to the opaque-free kernel, and Lemma 3.3 does not apply as cited |
| Proposition M | **gap at the step "one contractible source contains both p and q"** (§2). It is the step the follow-up itself warns about. The rigid-atom clause is also misstated |
| §42.4, FULL (FU) | **correct for ι ∘ − at fixed parameters** (§3). The row omits FULL-form at a change of L and of the body c, and the premise space must be invariant under `inv` paths, not only under ≈ |
| §42.4, SUB (FU) | **correct at levels 0–1, and at higher levels via Proposition H** (§3). (SUB-cons) is stated between maps only. Premise transfer holds for `inv`, but for other profile marks it needs closure under conjugation by `inv` cells, which "closed" does not include |

## 1. Opaque heads and (O-i)

*The obstruction.* o[a, d, w₀] ≈ o[a, d, w₁] by congruence, and 1 inhabits B in T_≈. In the binder kernel B is empty by Theorem 2.1, item 3: there h is any head whose only rule is (op), and the mark judgment is a parameter, so (opq-mark) is covered. I agree. For full 𝒦 the step is O1. One possible semantic route for O1: use a model of 𝒦 that is strictly stable under substitution and in which (f ; g) ; k and f ; (g ; k) have different values. Interpret o as an arbitrary function of its argument values, for example ⊤ at one value and ∅ at the other. Nothing in 𝒦 constrains a head with only (op), so B is interpreted as a hom ⊤ → ∅, which is empty. That needs such a model, and I have not checked that one is available.

*(O-i) as a repair.* With o[σ] ≈ o[σ′] only for σ = σ′, I found no new identification. The subject-reduction property (t ≈ t′ implies type(t) ≈ type(t′)) survives: a template that applies o to arity variables can occur only in a later opaque head, and that head is rigid too. But the conservativity argument given is too short, for three reasons.
1. *Lemma 3.3 does not apply as cited.* Its second hypothesis asks that no step be a congruence step inside **any** head's arguments or any binder body. Under (O-i) only o is rigid, and BREP, FULL, SUB and DESC stay congruent. What abstraction gives is a reduction: replace each o-application by a fresh variable, and then Q2 for the remaining formers is needed over the larger context. That is the open Q2.
2. *o applied to bound variables cannot be abstracted into the outer context.* Take the body c of Λ_Δ c over Γ, Δ containing o[…, d, …] with d ∈ Δ. The result type of β is c[A/X, σ], so o's arguments are moved by σ. A T_≈ derivation can convert β_σ to π_σ′ ∘ Λc ≅ c[σ] by congruence of the leg in σ, and so produce a cell c[σ′] ≅ c[σ]. T has this cell through the (cone) cells (π_σ ≅ π_σ′ for a strong model morphism), not through any action of o. So this case is covered by BREP's action with a body that contains a rigid head, and the reduction must be to "Q2 for 𝒦 with rigid heads allowed in bodies", not to the opaque-free kernel.
3. *Arguments typed only by conversion.* Lemma 3.3's first hypothesis is that every head's arguments have a derivation without conversion. Under (O-i), o[σ] with σ typed only in T_≈ is still allowed, for example an entry w : a → d₁ used where d₂ ≈ d₁ is expected, with d₁ and d₂ two BREP objects over rebracketed diagrams. Such an o[σ] has no T-counterpart to abstract back to. I found no counterexample, because rigidity keeps o[σ] away from every T-type, but the argument has to say why.

*Cost.* "Refuses exactly the identifications that no kernel cell can witness" is too strong. If B_o is a type whose inhabitants are always connected, such as maps into ⊤, then o[σ₀] and o[σ₁] are joined in T and (O-i) still refuses them. The surface loses nothing that a written cell cannot supply, so the recommendation stands.

## 2. Proposition M

*The step that fails.* The proof says that by (FU) the space K of argument choices is contractible, and that "§3.3's evaluation then gives one contractible source that contains both p and q". In §3.3 an action path is a path in the K factor and a pure change is a path in the hofib factor. So p runs from (k₀, h) to (k₁, h) and q from (k, h₀) to (k, h₁). They have the same ends in M, not in the source. Contractibility of the source joins the source ends by paths γ₀ and γ₁. It gives p ≃ e(γ₀) · q · e(γ₁)⁻¹, where e(γᵢ) are loops at the readouts, and not p ≃ q. The follow-up says exactly this: "With two prescribed end assignments one still needs the comparison from the action. Contractibility with one free end does not imply that all comparisons with two prescribed ends agree" (§3.3). It adds that equality of endpoints does not supply the homotopy (§5.3). The proposition needs one more hypothesis or step: the lifts of the two ends coincide, or a comparison of them is supplied at the index, as in the slice construction of §5.2.

*The induction hypothesis is about pairs, the step needs spaces.* The binder case uses the induction hypothesis to get "the premise comparison up to contractible choice". But the hypothesis as stated is that two given paths are homotopic. The induction should carry the stronger statement: the space of decorated comparisons between the readouts, of the kinds produced by changes and by word conversions, is contractible relative to its ends. Then the pair statement follows once both paths lie in that space with the same lifted ends.

*Rigid atoms are not variables here.* The proof says that under (O-i) opaque heads are rigid, "so they are variables for this argument". An atom o[…] whose arguments contain bound variables is moved by σ ⇝ σ′, so it is not constant along the change. Two cases follow, and the statement should name both.
- If the change moves o's arguments, there is no word conversion q between the readouts (rigidity), so the proposition is vacuous. But p cannot be built either, since o has no action, and §1, item 2 shows that conservativity still needs this case. It is covered by the binder's own cells.
- If the ends agree on o's arguments but the change is not constant on them, p needs o's action and does not exist.

So the proposition should be restricted to changes that are constant on the arguments of rigid atoms, and the assembly has to show that every comparison a T_≈ derivation asks for is of that kind.

*Decorated changes.* With "decorated" in the sense of follow-up §5.1 (the record fixes the image in V, and its space is contractible), the loop ℓ of the r7 test (`semistrict-surface-heads-r7-prompt-test-2026-12-22.md` §3.2) is not a decorated self-change. So that refutation does not apply to Proposition M as worded. The statement should keep "decorated" explicit, since the r7 prompt will rely on it.

## 3. FULL and SUB in §42.4

**FULL.** Fix L and c. Prem is the space of h : W → L meeting c(w ; h) ms, and Out is that of maps W → Full with ε.
- *Essential surjectivity:* ⟨h⟩ with its `inv` ε.
- *Injectivity at each level:* two outputs f, f′ over one h give an `inv` cell ι f ⇒ ι f′ (ε, then ε⁻). (FULL-lift) at k = 1 lifts it, and its mark clause makes the lift `inv`. One level up does the same for cells between lifts.

So ι ∘ − is an equivalence onto the sub-ω-groupoid of maps that meet the premise. This is correct. Two points are missing.
- *Invariance of the premise along paths.* (FU) quantifies over `inv` paths in Prem, not over ≈. For h ⇒ h′ `inv`, getting c(w ; h′) ms from c(w ; h) ms needs c's action along the change of x (which is (MIX-body) for the body c again, so it is the induction of Proposition M). It also needs the mark ms to be closed under conjugation by `inv` cells. For ms = inv, evidence gives this. "A property that ≈ preserves (§4.4)" is the wrong invariance.
- *FULL-form at changes of L and c.* The row has no entry for transport of Full(L; x. c) along L ≃ L′ and c ⇝ c′. It follows from FULL-uni once the premise transfers, which is the previous point. BREP has its own rows for these changes, and FULL needs one too.

**SUB.** Levels 0 and 1 hold as for FULL, with (SUB-cons) in place of (FULL-lift) for the `inv` case. In spec §6, (SUB-cons) is stated for e : ι ∘ f ⇒ ι ∘ g between maps only. For cells of level ≥ 2 the argument goes through Proposition H (`groupoid-core.md` §2.2, checked with fixes), which reduces (higher) to (SUB-cons), and the row should cite it. "Premises transfer by whiskering with `inv` cells" holds for ms = inv, by evidence. For a closed profile with another mark (closure is under identities, composites and whiskering by cells of the sub-object), transfer along a conjugation by `inv` cells of L is an extra condition. Either require marks in profiles to be replete in that sense, or restrict the row to inv profiles.

## 4. Open items

| Item | Owner |
|---|---|
| O1, with the semantic route of §1 as one option | "Prove the whole kernel sound" |
| (O-i)'s reduction restated: Q2 for 𝒦 with rigid heads in bodies; the bound-variable and conversion-typed-argument cases (§1) | same |
| Proposition M: the end-lift hypothesis, an induction on spaces, rigid atoms constant along changes (§2) | same |
| FULL-form at changes of L and c; premise invariance along `inv` paths; SUB levels ≥ 2 via Proposition H; repleteness of profile marks (§3) | same |
| The surface rule for opaque heads, and the wording the r7 prompt takes from §42 | "Settle what the surface may identify" |
