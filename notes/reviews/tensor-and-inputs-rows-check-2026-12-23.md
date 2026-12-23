# Check: two rows of `kernel-soundness.md` S.2 after PR 3499, (tensor) for pasting contexts and inputs beside the carrier (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. Argument level.*

## Verdict

Both rows hold. Each needs one or two sentences (T-a to T-d, I-a, I-b). None of these changes a conclusion.

## (1) (tensor) for pasting contexts and n factors

The row extends `shape-form-metatheory.md` (read, for pairs of disks) to Inv([a₁ ⊗ … ⊗ aₙ] : ⟦Ξ⟧ → ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₙ⟧), with the citation "a pasting context is a Steiner shape", and with n ≥ 3 by associativity.

- **Theorem S for pasting contexts.** A globular pasting context has a strongly loop-free unital basis (Steiner). Tensor products of such complexes have strongly loop-free bases again (Steiner 2004, the product theorem). ν of such a complex is free on its atoms, and the atoms of the tensor are the tuples of atoms. In C the free object ⟦Θ⟧ on a pasting context is ν of its complex. Campion's tensor agrees with the strict one on Steiner shapes (F1). So the map is invertible in C. ✓
- **n ≥ 3.** Steiner's theorem is stated for binary products and iterates. Campion's tensor is associative up to coherent equivalence, and strictly on Steiner shapes. ✓ **T-a:** the row should name that the n-fold atom basis is the iterated binary one. This is the only place "associativity" is used.
- **T-b, Ξ is displayed.** The sheet lets the user display Ξ, and the one condition is that the cells [a₁ ⊗ … ⊗ aₙ] form a structure of Ξ, which SC checks. For soundness, Ξ must be Steiner's polygraph up to ≡. This follows from the condition. SC compares values in 𝔉, whose homs are Gray tensors of the shapes, so each entry's boundary in Ξ has the value of the Steiner boundary of a⃗. Since Ξ has exactly one entry for each tuple, ⟦Ξ⟧ is equivalent to the free object on the Steiner polygraph, because the boundaries agree up to ≡. The row should say that this is why a displayed Ξ is harmless.
- **T-c, which pasting contexts.** "Diagrams as inputs" needs Θ to be a finite list of points and cells. A planar tree is not one: its edges are objects and its vertices are multimaps. So the Θᵢ of (tensor) are **globular** pasting contexts. The sheet says "pasting contexts", and §1 allows both kinds. Say "globular" in the rule.
- **Theorem R.** The package is the one for a closed Inv constant, invertible at each vertex by the above. ✓
- **Canonicity.** The argument of canonicity §17.3 carries over:
  - the glued free shape of Ξ is (Ξ_C, ⟦Ξ⟧, e_Ξ) with e_Ξ right;
  - the glued n-fold tensor has the right factor of m_n ∘ (s₁ ⊗ … ⊗ sₙ);
  - the C-part is the iso of Theorem S.

  **T-d:** this uses Lemma L's lax comparison for n factors, m_n : G X₁ ⊗ … ⊗ G Xₙ → G(X₁ ⊗ … ⊗ Xₙ), with the formula (x₁ ⊗ … ⊗ xₙ) ∘ c_{P⃗} on labelled tuples. It is the iterate of the binary one, and the formula follows by associativity of c. Say so. The algorithm's condition (a) of `canonicity-algorithm.md` §7.6, that canonical values of the tensor are m-words, is then needed for the n-ary universal multimap.

## (2) Inputs beside the carrier, two cases

**Case 1.** [α] : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A) for a k-cell α between multimaps (X⃗, Y⃗ ▸ A) in the gap after X⃗.
- *In C.* Gray-biclosure curries X⃗ and Y⃗ away. A k-cell in that gap is a lax k-cell between maps ⊗X⃗ → A/⊗Y⃗. That is a map ⊗X⃗ ⊗ ⟦Dᵏ⟧ → A/⊗Y⃗, which is (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A). ✓
- *In 𝒱^J.* ⟦Dᵏ⟧ is a constant diagram, so – ⊗ ⟦Dᵏ⟧ and the cotensor by it are pointwise. A k-cell of 𝒱^J between maps is a map into that cotensor. The residuals are P2 values (§4.11). So the currying holds in 𝒱^J, naturally in J, and the package is P4 for the first structure ⟦Dᵏ⟧, as (shape). ✓
- **I-a.** At k = 0, ⟦D⁰⟧ is the unit μ(X, x : ( ▸ X)), and inserting it is the unit law of multimaps. The row should say that (A1) is not used there: the unit law for the free point holds without (A1).

**Case 2.** A cone Δ of operations with linear source X, and σ a structure on W₁, …, Wₙ, give [σ] : (W⃗ ▸ ∀Δ).
- Each operation is d : (L⃗, X, R⃗ ▸ T) with X itself as source. σ_d : (L⃗, W⃗, R⃗ ▸ T) is a multimap out of (L⃗, ⊗W⃗, R⃗), by the universal multimap of ⊗ (P2 in 𝒱^J, vertexwise). So σ is a structure on ⊗W⃗, and [σ] is its lift followed by the universal multimap. ✓ (unit) is the same. ✓
- **I-b.** The case asks for the linear source X itself. A cone with a source N ×_P X has no list form, since N ×_P – of a list is not defined. The sheet's wording "linear source X" should say "the source X itself", because "linear" on the sheet includes N ×_P X.

## Items

| Item | Owner |
|---|---|
| T-a, T-b, T-d, I-a into the S.2 rows | "Prove the whole kernel sound" |
| T-c ("globular" in (tensor)), I-b ("the source X itself") | the sheet's wording, "Rewrite the kernel summary sheet" |
