# Reifying strong-cylinder tracks of coherence heads in a Gray-shaped CaTT

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, §2 the cylinder contexts and the statement, §3 what is known, §4 the questions.*

**What we are asking for.** In a CaTT-style theory whose side condition is read in the free strict Gray-enriched category (so interchange is directed), every coherence head should be natural along strong morphisms: given two instances of the head's arity joined by a cylinder whose 1-cell legs are arbitrary and whose higher tracks are invertible, the two instances of the head should be joined by an invertible track, built from the theory's own terms. We ask for a proof in every dimension, for every head, with compatibility with substitution and with composition of cylinders, or for the first head where it fails.

## 1. The type theory L

**Base: the Gray variant L of CaTT.** Contexts, types (`⋆`, `u →_A v`) and terms (variables, `coh_{Δ,B}[σ]` with Δ a globular pasting context) are those of CaTT (Finster–Mimram, LICS 2017, arXiv 1706.02866), with one change: the side condition on `coh` is read in the free strict Gray-enriched category 𝔉(Δ) instead of the free strict ω-category. For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, 𝔉(Δ) has homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) (Steiner's λ, ν and tensor). `coh_{Δ, t → u}` is allowed if either ⟦t⟧ = ⟦u⟧ in 𝔉(Δ) and t, u use every variable of Δ (coherence case), or ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ for the total cell τ_Δ (operation case). Interchange is therefore a directed cell, and its reverse is not derivable. On a single hom this is CaTT's rule. There are no definitional equalities other than substitution; every equation is witnessed by a cell.

**Intended model.** 𝒦 = Cat_(∞,ω), viewed as an oriented category in the sense of Gepner–Heine (*Oriented category theory*, arXiv 2510.10504): objects, functors, lax transformations and their higher cells, composition through Campion's Gray tensor (arXiv 2311.00205). L is sound there: its operation case gives the lax interchanger in the Gray orientation. Some variables carry **marks** (e.g. `inv`), interpreted as invertibility of the cell.

Composition, identities, whiskerings, associators, unitors and interchangers are all coherence heads coh_{Δ,B}[σ] over globular pasting contexts Δ. An L term is **invertible** if it has an L term in the opposite direction and L terms of the two cancellation types, recursively in every dimension (the usual coinductive notion of a weakly invertible cell, formulated with L terms).

## 2. Strong cylinders and the reification statement

Let Δ be a globular pasting context. The **generic strong cylinder context** C_str(Δ) consists of:
- two copies Δ⁻, Δ⁺ of Δ;
- for each 0-dimensional variable x of Δ, a 1-cell variable h_x : x⁻ → x⁺ (arbitrary, not invertible);
- for each positive-dimensional variable y of Δ, a **track** variable ŷ, declared invertible, of the cylinder type obtained by pasting the tracks of the boundary of y. In low dimensions, for f : x → x′ and α : f ⇒ g,
  ```
  f̂ : h_{x′} ∘ f⁻ ⇒ f⁺ ∘ h_x
  α̂ : ĝ · (h_{x′} α⁻)  ⇛  (α⁺ h_x) · f̂
  ```
  and in higher dimensions the track type of y is defined recursively by pasting the tracks of the globular source and target of y, with one fixed bracketing convention (any two conventions differ by invertible coherences).

C_str(Δ) is a finite context but in general not a pasting context. The two inclusions of Δ are substitutions Δ⁻, Δ⁺ : C_str(Δ) → Δ. For an L term t over Δ, the **track type** T(t) over C_str(Δ) is the type of the same shape as ŷ above with t[Δ⁻], t[Δ⁺] in place of y⁻, y⁺ and with the already constructed tracks of the boundary of t in place of the boundary tracks.

**Head-local reification statement (HR).** For every admitted head c = coh_{Δ,B} (in both the operation case and the coherence case), once tracks for the proper boundary subterms of c have been constructed, T(c) is inhabited by an L term over C_str(Δ) that is invertible. These choices commute with substitution, and for two composable strong cylinders the direct track and the pasted track are joined by invertible L terms, coherently in every dimension.

## 3. What is known

Proofs are in the previous round, available at <https://github.com/AHartNtkn/CaTTExp/blob/1d2e6b9964e1b661fc1eb020ddb9899886b4752b/notes/conjectures/answered/diagram-parametricity-r2-2026-12-14.md> (the earlier problem statement followed by Researcher Response 1; Part I and Appendix A.3 treat this statement).
- **(HR) is exactly what is needed** for every L term to have an admissible translation into spans and finite spines of models (strong transition maps): it is necessary (restrict the translation of the judgment Δ ⊢ c : B to one edge) and sufficient for the L fragment (induct on derivations, substituting translated arguments into the chosen head-local witnesses). With it, initial models of positive contexts translate to spans and spines via initial models over bases, and the limit form of initial models is sound.
- **The strict-image shortcut is false.** Relative coherence against images in the free strict ω-category fails in L: on D² ∨₀ D² the two composites (βg)·(pα) and (qα)·(βf) have equal strict images, but the free Gray-enriched category has a cell only in one direction. So (HR) cannot be derived from a strict-image coherence theorem.
- **Interchangers against an invertible track are reversible.** For a lax transformation η and an invertible arrow f with inverse g, η_f has inverse obtained from η_g by whiskering and the unit/counit cells; likewise for a Gray interchanger whose one input is an invertible track. The witnesses have globular pasting arities, so they are L terms.
- **Semantically the cell exists:** in every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺] (the previous round's answer, Appendix A, gives the corresponding weighted-limit construction in 𝒦). The difficulty is purely syntactic: a cell of the free Gray cylinder is not yet a finite composite of admitted heads over globular pasting arities with the exact boundary c[Δ⁻], c[Δ⁺].
- **Related known results for the theory L⁺** (L plus inverses of invertible cells, with every mixed interchanger cell invertible): over every pasting context, parallel L⁺ terms with the same image in the free strict ω-category are joined by an L⁺ term when their dimension is at most 3, and, for terms without inverses, in every dimension when at most two summands of the context have positive dimension. L itself is full on pasting contexts: every cell of the free Gray-enriched category between images of two L terms is the image of an L term of that type.

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L, in every dimension, including the substitution compatibility and the coherence for composable cylinders. Or give the least dimension and a head for which T(c) has no invertible L inhabitant.

**Q2 (main, the route).** Is there a reduction of (HR) to a statement over pasting contexts only, for instance by decomposing C_str(Δ) into globular pastings glued along invertible tracks and applying fullness of L and the reversibility of interchangers against invertible tracks? If so, state exactly what pasting-context coherence property of L (or of L⁺) it needs, in every dimension.

**Q3 (fallback).** (HR) for heads of dimension at most 3, or for Δ with at most two summands of positive dimension, or for operation-case heads only.

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension; or a reduction answering Q2 together with a proof of the reduced statement; otherwise Q3.
