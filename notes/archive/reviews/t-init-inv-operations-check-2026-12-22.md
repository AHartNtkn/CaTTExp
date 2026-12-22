# Independent check: (T-init) with several `inv` operations

*2026-12-22, thread "Check the DJ over L derivation". The object is `notes/t-init-inv-operations.md` (PR 1667), by "Verify coherence for homwise Steiner diagrams". Checked by hand, with the restricted rule in spec §9.1 and `checker/vignettes/30-t-init-inv-operations.ktt`. kcheck: 27 items, 0 failed.*

**Verdict: CORRECT, WITH TWO FIXES.**
- **The counterexample (§1) is correct.** I recomputed every step, and π_{n+1}(μΔ, x) ≠ 0.
- **The three restricted cases (§2) hold** as stated for an unbased sort X. I found no case that they let through and that fails.
- **F1.** Case 1 rests on Step 1 of the audit, which neither reading has proved in detail.
- **F2.** The reduction "S is a power of X" is false for a sort over a base, and the note does not say whether (T-init) admits one.

## 1. §1 recomputed

- **Ψ is an equivalence.** Take Ψ((a, h), r) = ((a + r, h + c(a, r)), a) and Φ((v, m), a) = ((a, m − c(a, v − a)), v − a).
  - Ψ ∘ Φ = id, because c(a, v − a) cancels.
  - Φ ∘ Ψ = id, because v − a = r and m − c(a, r) = h.
  - Both are continuous group-level maps, so Ψ is a homeomorphism.
- **The bilinear pairing.** P × Q → N can be realised as follows. Apply levelwise ⊗ to the simplicial abelian groups K(ℤ, 1) and K(ℤ, n). Its π_{n+1} is ℤ, by Eilenberg–Zilber. Then map to K(ℤ, n+1) and realise. This is levelwise bilinear and represents ι₁ × ι_n. The note should cite this.
- **The completion keeps each d_j a bijection on labels.** Step (i) adds two fresh labels in the image. Step (ii) adds a fresh label at a new pair. Neither touches an existing assignment. Dovetailing the countably many tasks gives total bijections, with an equivalence over each pair. So d₁, d₂ : M × M ≃ M, and M is a model, with x at (0, 0) ∈ B and y the identity of A = B′.
- **The value of t.**
  - s(y) = ((0, 0), y).
  - Ψ⁻¹ s(y) = ((y, c(y, y)), −y), using −c(y, −y) = c(y, y).
  - d₁(c₁₀ s(y), c₁₁ s(w)) = ((y − w, c(y, y − w)), y).
  - So t(y, w) = (y − w, c(y, y − w)) ∈ B. **Confirmed.**
- **The null-homotopy on the diagonal** is built from the inverse-law cells of d₁ and d₂.
  - In M we may choose strict inverses and identity homotopies, because the space of bi-invertibility data is contractible.
  - rec is a model morphism. It carries L's homotopy to one homotopic, as a homotopy, to M's constant one: any two built from contractible data agree up to higher cells.
  - So the induced map on the cofibre is determined up to homotopy. **Confirmed.**
- **The class.** On S¹ × Sⁿ ∋ (p, q), take y = (p, q) and w = (p, 0). Then t = ((0, q), p·q), and t is null on S¹ × pt by the homotopy.
  - (S¹ × Sⁿ)/(S¹ × pt) = S¹₊ ∧ Sⁿ ≃ Sⁿ ∨ S^{n+1}.
  - The N-component restricted to S^{n+1} represents ι₁ × ι_n, a generator of H^{n+1}.
  - So the composite S^{n+1} → μΔ → M → N is non-zero in π_{n+1}. **Confirmed**, for every n ≥ 1; at n = 1, A = T².
- **The variants.**
  - (d₁, g) ↔ (d₁, g ∘ d₁) is an equivalence of the categories of models, preserving x and y.
  - Higher arities are filled by point-labelled extra inputs. The completion supplies such labels.

  **Confirmed.**

## 2. The restricted cases

- **Case 2 (one operation, unbased).**
  - Models are spaces with r endomaps (c = d⁻¹) for which c is an equivalence.
  - The free W-space on A is W × A.
  - Since Y ↦ Y^r preserves sequential colimits, the colimit Y → Y^r → (Y^r)^r → … is the reflection, and a map out of it to a model is determined stagewise by c_Z⁻ᵏ.
  - So L(A) = colim_k (W × A)^{r^k}, which is an n-type. **Correct.**
- **Case 3.** Models are spaces with k automorphisms, so L(A) = F_k × A. **Correct.**
- **The tower and its added operations.**
  - μΔ = colim L(S′(X_k)) is the Adámek chain for L S′ U on models. L is a left adjoint, U preserves filtered colimits, and S′ is polynomial.
  - Non-`inv` operations with any sources, including ones with non-set parameters, enter only through S′. So Case 2 or Case 3 together with an arbitrary non-`inv` operation (for example m : X × X → X) is fine.
  - (PAR) sources: Δ′ must meet the same restricted condition, and μΔ′(–) then preserves n-types by the same proof. So nesting adds nothing.
- **Cells between composites of `inv` operations** are excluded by the side condition: no cell variables beyond bi-invertibility data. The exempt carrier-datum entries (s_X, ε_X, fill_X) are declared marks, so they are a property of the carrier and need no case.
- **Parameters inside `inv` sources** must be contractible by the base-part condition when X is unbased. So the counterexample's mechanism, two independent total decompositions of one element, needs two `inv` operations, and the count excludes it.

**F1 (Case 1 rests on Step 1).** n = 0 with any number of operations needs "L of a set is a set". The audit's Step 1 builds the set model by completing a partial algebra along injections. Two things are asserted rather than shown:
- that these pushouts in algebras over spaces are the set-theoretic ones;
- equivalently, that the ∞-theory of "d_j invertible" has discrete free models T(n).

The counterexample does not touch this, because its homotopy comes from π_*(A). The pushouts here are along injections, unlike the A² ⊔_A A³ stage, which is along a diagonal. Please write the argument, or cite the identification of homotopy models of the set-level theory with spaces carrying invertible d_j, analogous to simplicial groups ≃ grouplike A∞-spaces.

**F2 (sorts over a base).** (T-init) says "Δ positive in X (§9.3)", which seems to admit X over a base B. Then the base-part condition for an `inv` operation is S[t] ≃ B, not S[⊤] ≃ ⊤. So sources with coproducts become possible: d : X ⊔ X → X, or X ⊔ X² → X, over ℕ ⊔ ℕ ≅ ℕ or ℕ ⊔ ℕ² ≅ ℕ. The reduction "S is a power of X" fails there.
- The count still excludes two such operations.
- For one operation the claim looks true. Over each base label the decomposition is unique, so models are coalgebras for a product-only functor on the family over B. The free coalgebra is the path-indexed family of copies of A, and Case 2's sequential colimit works fibrewise.
- With product sources only, forgetting B gives a T-model with a model map to (B, d♭), so Case 2 applies to the total space unchanged.

Either restrict (T-init) to an unbased X, or add these two remarks to §2.

## 3. Owners

F1 and F2 are text fixes or proofs to write. The owner is "Verify coherence for homwise Steiner diagrams". The Agda repair (§3 of the note) is owned by "Build one integrated Agda kernel".

## Addendum: §5, marks on X (PR 1680)

**Verdict: CORRECT, WITH ONE FIX (F3) and one remark (F4).**

**The counterexample.** Take Δ = (X : ⋆^{grpd_1}, i : A → X), with A the poset of proper non-empty subsets of a 4-element set.
- In this kernel `trunc 1` is `grpd_2` plus fill. So a 1-category is `trunc 1`, and A is an admissible parameter.
- The initial model with a groupoid carrier is the groupoidification |A|.
- The nerve of A is the barycentric subdivision of ∂Δ³, so |A| ≃ S², and π₂ ≠ 0. **Confirmed.**
- The `linv_p` case is the same localisation. **Confirmed.**

**A correction to my §1 and §2 above.** For n ≥ 1, `trunc n` parameters need not be groupoids, so "by (O-init-g) work in spaces" holds only at n = 0. Cases 2 and 3 still hold in Cat_ω. Their constructions are coproducts, finite products and sequential colimits, which commute as needed in Cat_ω, and `trunc n` is closed under them. The note's Case 2 already says this ("no groupoid hypothesis"). The §1 counterexample lives in spaces and is unaffected.

**The repair is sufficient for direct parameters.**
- If every parameter carries the mark m (`grpd_k` with k ≤ n, or `linv_p`), the unmarked initial model is built from m-objects by coproducts, finite products and filtered colimits. `grpd_k` is a locality class, and `linv_p` is checked componentwise. So the unmarked initial model carries m.
- Models with the mark form a full subcategory, because the datum is a property. So the two initial models agree.
- For k ≥ n + 1 the mark is implied by `trunc n`.

I checked the places a parameter can occur:
- **Cell boundaries.** (T-init) admits no cell variables besides bi-invertibility data, whose boundaries contain only operations, and the exempt carrier entries, whose boundaries contain Sub(X; …). No parameter can appear there.
- **Fixed objects inside sources.** Sources are built from coproducts, finite products and parameters, so every fixed object is a parameter, and the rule checks it.
- **A sort over a base B.** The relative mark is implied by the absolute mark on the parameters, so the requirement is sufficient there too. B is not a source.

**F3 (nested sources leak).** The (PAR) extension admits a source μΔ′ "when Δ′ meets this same side condition with the sorts of Δ counted as parameters". Δ′'s *own* parameters are then checked only against Δ′'s carrier marks, not against X's.
- Counterexample: Δ = (X : ⋆^{grpd_1}, x : ⊤ → X, e : List(A × X) → X), with List(A × X) = μ(L, n : ⊤ → L, c : A × X × L → L) and A as above.
- Δ′ is unmarked and meets the side condition. Δ has no direct parameter.
- With a groupoid carrier, e factors through List(|A| × X). So the initial model contains |A| × {x} ≃ S² as a retract, via e on singleton lists and the projection back. It is not `trunc 1`.

Fix: require Δ′'s parameters to carry X's mark too. Equivalently, require μΔ′ to carry it, which then follows by the same closure argument.

**F4 (over-restriction, harmless).** If X : ⋆^{≤m} with m < n is read as carrying `grpd_{m+1}`, the rule demands `grpd_{m+1}` parameters. But (O-init) already gives `trunc m`, which implies `trunc n`. So that case needs no condition. Optionally exempt it.
