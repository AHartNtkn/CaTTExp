# Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors (round 5)

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, §2 the cylinder contexts and the statement, §3 what is known, §4 the questions.*

**What we are asking for.** Take a CaTT-style theory whose side condition is read in the free strict Gray-enriched category, and which has explicit inverse destructors for cells judged invertible. Every coherence head should be natural along strong morphisms, coherently. We ask for that statement in every dimension, together with the specific relative-fullness theorem on cylinder contexts that it reduces to. Pointwise tracks are known up to dimension 3. The general fullness statement is false for arbitrary marked gluings, so the question is what holds for cylinder contexts specifically.

## 1. The type theory L

**Base: the Gray variant of CaTT.** Contexts, types (`⋆`, `u →_A v`) and coherence terms `coh_{Δ,B}[σ]`, with Δ a globular pasting context, are those of CaTT (Finster–Mimram, LICS 2017, arXiv 1706.02866), with one change. The side condition on `coh` is read in the free strict Gray-enriched category 𝔉(Δ) instead of the free strict ω-category.
- For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, the homs of 𝔉(Δ) are ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), using Steiner's λ, ν and tensor.
- `coh_{Δ, t → u}` is allowed in two cases. In the **coherence case**, ⟦t⟧ = ⟦u⟧ in 𝔉(Δ) and t, u use every variable of Δ. In the **operation case**, ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ for the total cell τ_Δ.
- Interchange is therefore a directed cell, and its reverse is not derivable from `coh` alone. On a single hom this is CaTT's rule.
- There are no definitional equalities other than substitution. Every equation is witnessed by a cell.

Composition, identities, whiskerings, associators, unitors and interchangers are all coherence heads over globular pasting contexts.

**Marks and the invertibility judgment.** A context declaration may carry the mark `inv`. The judgment Γ ⊢ t inv is the least one closed under the rules below. Notation:
- For Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, a *generator* is g = x₁ ⊗ … ⊗ xₙ, with xᵢ a cell of Θᵢ of dimension dᵢ.
- The *Gray cell* g[γ] is the operation-case head over ΣD^{d₁} ∨ … ∨ ΣD^{dₙ}, applied to (x₁[γ], …, xₙ[γ]). It is a whiskering when one dᵢ is positive, and an interchanger when two or more are.

The rules:
- (mark) A variable declared `inv` is inv.
- (COH-inv) Every coherence-case head is inv.
- (OP-inv) An operation-case head coh_{Γ,A}[γ] is inv if g[γ] is inv for every top-dimensional generator g of Γ's Gray unfolding.
- (INV-fac) g[γ] is inv if some xᵢ with dᵢ ≥ 1 has xᵢ[γ] inv.
- (INV-obj) g[γ] is inv if every dᵢ = 0 and every xᵢ[γ] is inv.
- **(DES), the inverse destructors.** From Γ ⊢ t inv and Γ ⊢ t : u → v, there are terms
  ```
  t⁻ˡ : v → u        t⁻ʳ : v → u
  λ_t : t⁻ˡ ; t → id_v        ρ_t : t ; t⁻ʳ → id_u
  ```
  and λ_t, ρ_t are inv.
- **(DES-inv)** t⁻ˡ and t⁻ʳ are inv.

There is no β or η for the destructors. The terms of L are variables, coherence heads, and destructor terms. An L term is **invertible** if it has an L term in the opposite direction and L terms of the two cancellation types, recursively in every dimension (the coinductive notion of weakly invertible cell, built from L terms). By (DES), (DES-inv) and the marks on λ_t, ρ_t, every inv term is invertible in this sense.

**Intended model.** 𝒦 = Cat_(∞,ω), viewed as an oriented category in the sense of Gepner–Heine (*Oriented category theory*, arXiv 2510.10504). Its objects are (∞,ω)-categories, with functors, lax transformations and their higher cells, composed through Campion's Gray tensor (arXiv 2311.00205). The operation case gives the lax interchanger in the Gray orientation. `inv` means invertibility of the cell, and the destructors are interpreted by a chosen inverse. The rules above are sound there.

## 2. Strong cylinders and the reification statement

Let Δ be a globular pasting context. The **generic strong cylinder context** C_str(Δ) consists of:
- two copies Δ⁻ and Δ⁺ of Δ;
- for each 0-dimensional variable x of Δ, a 1-cell variable h_x : x⁻ → x⁺, not marked;
- for each positive-dimensional variable y of Δ, a **track** variable ŷ marked `inv`. Its type is the cylinder type obtained by pasting the tracks of the boundary of y. In low dimensions, for f : x → x′ and α : f ⇒ g:
  ```
  f̂ : h_{x′} ∘ f⁻ ⇒ f⁺ ∘ h_x
  α̂ : ĝ · (h_{x′} α⁻)  ⇛  (α⁺ h_x) · f̂
  ```
  In higher dimensions, the track type of y is defined recursively by pasting the tracks of the globular source and target of y, with one fixed bracketing convention. Any two conventions differ by invertible coherences.

C_str(Δ) is a finite context, but in general not a pasting context. The two inclusions of Δ are substitutions Δ⁻, Δ⁺ : C_str(Δ) → Δ. For an L term t over Δ, the **track type** T(t) over C_str(Δ) is the type of the same shape as ŷ above, with t[Δ⁻] and t[Δ⁺] in place of y⁻ and y⁺, and with the already constructed tracks of the boundary of t in place of the boundary tracks.

**Head-local reification statement (HR).** Let c = coh_{Δ,B} be an admitted head, in either the operation case or the coherence case. Once tracks have been constructed for the proper boundary subterms of c, T(c) is inhabited by an invertible L term over C_str(Δ). These choices commute with substitution. For two composable strong cylinders, the direct track and the pasted track are joined by invertible L terms, coherently in every dimension.

## 3. What is known

The previous round, with proofs, is at <https://github.com/AHartNtkn/CaTTExp/blob/0d391ef6129b6c019c3938c1dc602ec74c58686c/notes/conjectures/answered/diagram-parametricity-r4-2026-12-14.md> (the problem statement, then Researcher Response 1 and its Appendices A–J). Notation: ELidₙ is the statement that parallel n-terms with equal strict image are joined by an inv identity-image (n+1)-term. FULLₙ is the statement that every strict n-cell between prescribed parallel boundaries lifts to an L term.

- **The destructors are necessary.** Without (DES), (HR) fails already at the unary composition head on D¹. Mark erasure preserves derivations, and a finite 2-category has p ⇒ q but no q ⇒ p.
- **Low dimensions** [R4, Appendices A–C, G–H, J]:
  - ELid₁ and FULL₂ hold on arbitrary marked contexts.
  - ELid₂, ELid₃, FULL₃ and FULL₄ hold on contexts with no marked 1-variable.
  - Every head of dimension ≤ 3 has an invertible track, with substitution compatibility at generic instances.
  - Every point-arity head has complete (HR) in every dimension [R4, §4].
  - Path heads with fixed 0-variables have coherent tracks [R4, Appendix F].
- **General relative fullness is false** [R4, §3]. In C = (A, B, f, g : A → B, p, q : f ⇒ g [inv], α, β : p ⇛ q [inv]), two marked 3-globes are glued along both marked 2-faces, and the result is unital and strongly loop-free. Let z = (ρ_p⁻ˡ ; ((α;β⁻ʳ) ▷ p⁻ʳ)) ; ρ_p : 1_f ⇛ 1_f, and let E_z : z;z ⇒ z;z be its Eckmann–Hilton term. Then t = E_z;E_z and w = 1_{z;z} have the same image in the strict localization 𝔉(C)[inv⁻¹], since inverting p, q, α, β adds no inner 3-generators. But they are separated in the doubly degenerate Gray 3-category of the strict braided groupoid on ℤ/3 with braiding label ab (double braiding 2 ≠ 0). So ELid₄ and FULL₅ fail in general, even without marked 1-variables. C is not a retract of any generic strong cylinder [R4, Appendix I], so (HR) is not refuted.
- **Shortcuts that fail.** No choice of representatives depending only on the strict image commutes with substitution [R4, §6]. Coinductive invertibility does not imply the inv judgment [R4, §7], so tracks to be substituted for marked variables need inv derivations. Benjamin–Markakis–Offord–Sarti–Vicary's naturality theorem (arXiv 2501.11620) requires depth ≤ 1, and a head of dimension n ≥ 2 has depth n.
- **Where the induction stalls** [R4, §§8, 11]. For a head c of dimension ≥ 2, transferring a track from an exact-boundary normal form N(c) needs boundary corrections of the same dimension as c, so assuming their tracks is circular. For path arities, sorting a grid of marked squares needs compatible refinements of weak boundaries whose substitutions are composites. For a dimension-3 head, the first composition comparison is a 5-cell at prescribed 4-boundaries, beyond FULL₄.
- **Why (HR) matters.** (HR) is exactly what is needed for every L term to have an admissible translation into spans and finite spines of models with strong transition maps. It is necessary (restrict the translation of Δ ⊢ c : B to one edge) and sufficient (induct on derivations).
- **Semantically the cell exists.** In every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺].

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L, with (DES) and (DES-inv), in every dimension, including the substitution compatibility and the coherence for composable cylinders. Otherwise give a head c and a proof that T(c) has no invertible inhabitant in the generic strong cylinder context.

**Q2 (main, the reduction).** Let 𝒞 be the class of contexts consisting of the generic strong cylinders C_str(Δ), for Δ a globular pasting context, together with the contexts of composites of finitely many such cylinders. Prove that L with (DES) satisfies ELidₙ and FULLₙ for every n on every context of 𝒞, relative to the strict localization at the track variables, with inv derivations for the identity-image connectors. Or find a context of 𝒞 where they fail, together with the braiding or other invariant that separates. If they fail, is there a weak replacement for the strict localization (for example, a target remembering the Eckmann–Hilton data) against which fullness on 𝒞 holds and still yields (HR)?

**Q3 (fallback, only if Q1 and Q2 are out of reach).** A structural characterization of the marked gluings for which ELidₙ holds in every dimension. For example: is it exactly those with no two marked cells of the same dimension glued along more than one common face?

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension. Or a proof of Q2 on 𝒞 in every dimension, together with the derivation of Q1 from it. Otherwise Q3. A result for one further dimension is not a solution.
