# Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, including its inverse rules. §2 states the cylinder contexts and the statement. §3 says what is known. §4 asks the questions.*

**What we are asking for.** Take a CaTT-style theory whose side condition is read in the free strict Gray-enriched category, so interchange is directed, and which has explicit inverse destructors for cells judged invertible. Its coherence heads should be natural along strong morphisms. Suppose two instances of a head's arity are joined by a cylinder whose 1-cell legs are arbitrary and whose higher tracks are invertible. Then the two instances of the head should be joined by an invertible track, built from the theory's own terms. We ask for a proof in every dimension, for every head, compatible with substitution and with composition of cylinders. Failing that, we ask for the first head where it fails.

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

The previous round on this statement had the same rules as §1 except (DES) and (DES-inv). It is available at <https://github.com/AHartNtkn/CaTTExp/blob/1eb309c01f0065eab62ca20b6c637e13c2100858/notes/conjectures/answered/diagram-parametricity-r3-2026-12-14.md> (the problem statement, then Researcher Response 1).

- **The destructors are necessary** (Response 1, §§2–5). Without (DES), deleting marks preserves derivations. A finite strict 2-category with exactly one 2-cell p ⇒ q and none q ⇒ p then shows that the unary composition head on D¹ = (x, y, f : x → y) has a forward track but no reverse track. With (DES) the reverse is the paste c⁺h_x ⇒ f⁺h_x ⇒ h_y f⁻ ⇒ h_y c⁻, through f̂⁻ˡ and the connectors below. So that counterexample does not apply to the L of §1.
- **Dimension 1 holds** (Response 1, Appendix A.1). With (DES), every dimension-1 head has an invertible track, chosen compatibly with substitution. A dimension-1 operation head has a path arity x₀ → … → xₙ. Take an exact-boundary connector κ_n : c_n ⇒ b_n to the left-bracketed composite b_n. Build the track of b_n inductively from associators and the f̂ᵢ, and paste. The only dimension-1 coherence-case head is the identity, handled by unitors. That construction does not give the cylinder-composition coherence.
- **Fullness on pasting contexts.** L is full on pasting contexts: every cell of 𝔉(Δ) between the images of two L terms of the same boundary is the image of an L term of that type. The L terms over Δ with identity Gray image are all invertible (they form a postfixed class).
- **Where a proof by induction on dimension stalls** (Response 1, end of Appendix A). For a head of dimension ≥ 2, fullness transfers a track from an exact-boundary normal form N(c) to c using endpoint connectors. But the track of N(c) needs lower-boundary corrections, and those correcting cells can have the same dimension as c. So assuming their tracks by induction is circular. The missing step is a relative construction of the Gray-prism pastes with already chosen weak boundaries, together with their cylinder-composition comparisons.
- **Interchangers against an invertible track are reversible.** For a lax transformation η and an invertible arrow f with inverse g, η_f has an inverse obtained from η_g by whiskering and the cancellation cells. The same holds for a Gray interchanger with one invertible input. In L this is (INV-fac) followed by (DES).
- **The strict-image shortcut is false.** Relative coherence against images in the free strict ω-category fails in L. On D² ∨₀ D², the two composites (βg)·(pα) and (qα)·(βf) have equal strict images, but the free Gray-enriched category has a cell in only one direction.
- **Semantically the cell exists.** In every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺]. The difficulty is syntactic: the cell must be a finite composite of admitted heads and destructor terms with exactly the boundary T(c).
- **Why (HR) matters.** (HR) is exactly what is needed for every L term to have an admissible translation into spans and finite spines of models with strong transition maps. It is necessary: restrict the translation of Δ ⊢ c : B to one edge. It is sufficient for L: induct on derivations, substituting translated arguments into the chosen head-local tracks.

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L as in §1, with (DES) and (DES-inv), in every dimension, including the substitution compatibility and the coherence for composable cylinders. Otherwise give the least dimension and a head c for which T(c) has no invertible L inhabitant.

**Q2 (main, the general lemma behind Q1).** Let C be a finite context obtained from globular pasting contexts by gluing along `inv`-marked cells; C_str(Δ) is one example. Write 𝔉(C)[inv⁻¹] for the free strict Gray-enriched category on C with the `inv` cells strictly inverted. Is L, with (DES), full relative to 𝔉(C)[inv⁻¹]? That is: for any two L terms over C with the same boundary, is every cell of 𝔉(C)[inv⁻¹] between their images the image of an L term of that type? If not, what is the largest class of such contexts where it holds, and does it include every C_str(Δ)? A positive answer for C_str(Δ), applied in each dimension, would give the track of Q1 and the composite-cylinder comparisons.

**Q3 (fallback, only if Q1 and Q2 stay open).** (HR) for heads of dimension at most 3.

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension. Or a proof of Q2 for every C_str(Δ), together with the derivation of Q1 from it. Otherwise Q3.
