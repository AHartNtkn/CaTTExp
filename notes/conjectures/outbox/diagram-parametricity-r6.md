# Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors (round 6)

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, §2 the cylinder contexts and the statement, §3 what is known, §4 the questions.*

**What we are asking for.** Take a CaTT-style theory whose side condition is read in the free strict Gray-enriched category, and which has explicit inverse destructors for cells judged invertible. Every coherence head should be natural along strong morphisms, coherently. We ask for that statement in every dimension. It is now known that any inhabitant of the required track types is automatically invertible, that the strict homs of cylinder contexts collapse onto the original tensor homs by marked elementary collapses, and that ordinary CaTT has prescribed-boundary fullness on every finite strong-Steiner context. What is missing is the construction of the terms at prescribed weak boundaries, and its coherence.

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

Earlier rounds, with proofs: round 4 at <https://github.com/AHartNtkn/CaTTExp/blob/0d391ef6129b6c019c3938c1dc602ec74c58686c/notes/conjectures/answered/diagram-parametricity-r4-2026-12-14.md> [R4]; round 5 at <https://github.com/AHartNtkn/CaTTExp/blob/3b783324befa02352ce34aa49bfe069ae00c96f8/notes/conjectures/answered/diagram-parametricity-r5-2026-12-14.md> [R5] (each file is the problem statement followed by the researcher's response). Notation: ELidₙ is the statement that parallel n-terms with equal strict image are joined by an inv identity-image (n+1)-term. FULLₙ is the statement that every strict n-cell between prescribed parallel boundaries lifts to an L term.

- **The destructors are necessary.** Without (DES), (HR) fails already at the unary composition head on D¹ (mark erasure preserves derivations, and a finite 2-category has p ⇒ q but no q ⇒ p).
- **Low dimensions** [R4]. ELid₁ and FULL₂ hold on arbitrary marked contexts; ELid₂, ELid₃, FULL₃, FULL₄ on contexts with no marked 1-variable. Every head of dimension ≤ 3 has an invertible track, with substitution compatibility at generic instances. Every point-arity head has complete (HR) in every dimension. Path heads with fixed 0-variables have coherent tracks. FULL holds in every dimension on unmarked globular pasting contexts.
- **Marking is automatic on cylinders** [R5, Part I]. Let C be a generic strong cylinder or a finite stack of them over Δ, and r the diagonal substitution into Δ. For every term u of ambient dimension ≥ 2, C ⊢ u inv iff ⟦u[r]⟧ is an identity. Hence the inv judgment, coinductive invertibility and strict invertibility after localization agree on these contexts in positive dimension, and **every inhabitant of a track type T(c), and every connector between parallel inv tracks, is automatically inv.** (HR) reduces to inhabitation.
- **The strict homs collapse** [R5, Part II]. Each strict hom of a finite cylinder stack is the strong Steiner complex of tensor basis elements whose time intervals are ordered along the spatial factors. An explicit signed chain contraction, and an explicit sequence of elementary basis-pair collapses in which every removed upper element is a marked track, reduce it to the original tensor hom. Strict localization at the tracks preserves the hom chain complexes.
- **Ordinary CaTT has prescribed-boundary fullness on strong-Steiner contexts** (<https://github.com/AHartNtkn/CaTTExp/blob/3b783324befa02352ce34aa49bfe069ae00c96f8/notes/conjectures/answered/relative-coherence-all-dimensions-r10-2026-11-21.md>, "What is known", items 55–56; proved in that line's earlier rounds). For a finite ordinary CaTT context Γ, with its actual declared boundary terms, whose free strict ω-category is νK for a finite unital, strongly loop-free Steiner complex K with basis the variables: for all literally parallel CaTT terms u, v over Γ and every strict cell c : ⟦u⟧ → ⟦v⟧, there is a CaTT term w : u → v with ⟦w⟧ = c. More generally this relative coherence holds in all degrees exactly on the homotopical finite contexts.
- **General relative fullness is false** [R4, §3]. In (A, B, f, g : A → B, p, q : f ⇒ g [inv], α, β : p ⇛ q [inv]), two marked 3-globes glued along both marked 2-faces, the Eckmann–Hilton term of z = (ρ_p⁻ˡ ; ((α;β⁻ʳ) ▷ p⁻ʳ)) ; ρ_p squared and the identity have the same image in the strict localization but are separated in the doubly degenerate Gray 3-category of the strict braided groupoid on ℤ/3 (double braiding 2 ≠ 0). So ELid₄ and FULL₅ fail in general. This context is not a retract of a generic strong cylinder. A marked sphere glued from tetrahedra, in which no two marked cells share more than one face, gives the same kind of separation after any number of stellar subdivisions [R5, Part III]; it is not a cylinder context either.
- **Shortcuts that fail.** No choice of representatives depending only on the strict image commutes with substitution [R4, §6]. Benjamin–Markakis–Offord–Sarti–Vicary's naturality theorem (arXiv 2501.11620) requires depth ≤ 1, and a head of dimension n ≥ 2 has depth n. A cartesian trivial-fibration lifting argument fails (path length is preserved) [R5, Part IV]. C_str(D¹) is not a retract of any globular pasting context (x⁺ and y⁻ are incomparable) [R5, Part VI.5]. A support-decreasing induction for strong-Steiner fullness fails at identity-image corrections after substitution [R5, Part VI.3].
- **The exact missing step** [R5, Part V]. *Relative elementary-extension action:* for a context Γ, a term u : A, and E = (Γ, v : A, e : u → v [inv]), with j : Term(Γ) → Term(E) the inclusion and r : Term(E) → Term(Γ) sending v ↦ u and e ↦ identity, every head application H[σ] over E is joined to H[(jr)∘σ] by a term of the exact cylinder type, built from the already chosen comparisons for the proper boundary subterms, chosen generically in H (so that it is substituted, not reselected), with the same requirement for the comparisons between successive choices in every higher dimension. A native cylinder pair is not literally of this form (the track f̂ : f⁻;h_y ⇒ h_x;f⁺ cannot cancel the unmarked leg h_x), so the statement is needed for the composite values the collapses actually contract.
- **Why (HR) matters.** (HR) is exactly what is needed for every L term to have an admissible translation into spans and finite spines of models with strong transition maps.
- **Semantically the cell exists.** In every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺].

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L, with (DES) and (DES-inv), in every dimension, including the substitution compatibility and the coherence for composable cylinders. Otherwise give a head c and a proof that T(c) has no inhabitant in the generic strong cylinder context.

**Q2 (main, the reduction).** Prove FULLₙ for every n on every finite stack of generic strong cylinders, relative to the strict localization at the tracks, with the actual weak attaching terms retained (by the marking criterion, ELid and the inv derivations then follow). A natural route: realize the marked elementary collapses of the strict homs by L terms with prescribed weak faces, using the ordinary CaTT strong-Steiner fullness theorem homwise. Or give a cylinder stack and parallel terms with equal strict image that are not joined, with the separating invariant.

**Q3 (fallback, only if Q1 and Q2 are out of reach).** Prove the relative elementary-extension action statement above in every dimension, for every context Γ (or for every Γ in the cylinder class), or give a head H and a context where no generic comparison exists.

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension. Or a proof of Q2 in every dimension, together with the derivation of Q1 from it. Otherwise Q3 in every dimension. A result for one further dimension, or for one further family of heads, is not a solution.
