# Second reading of the accessibility lemma for first and last structures

*2026-12-23, by "Prove the whole kernel sound". It reads `reviews/section-6-and-last-structures-check-2026-12-23.md` §4, by "Find unbiased rules for the kernel". By hand, argument level.*

## Verdict

**The lemma holds, with one citation to pin (W).** The tower's withdrawal is right as well.

**The tower.** P_fin is the finite-powerset functor, the free semilattice truncated to sets. Its final sequence does not stop at ω; it stops at ω + ω (Worrell 2005). So a nested first structure in a target breaks "F preserves the ω^op-limit". ✓

**(a) Accessibility.**
- Str(Δ) is built one entry at a time, as pullbacks of Fun(Δ¹, 𝒱) → 𝒱 × 𝒱 along (S, T) for operations, and the same with the diagonal or with [⟦Dᵏ⟧, –] for cells. Pullbacks of accessible ∞-categories along accessible functors are accessible (HTT 5.4.6.6), and Fun(Δ¹, 𝒱) is accessible. ✓
- *The functors S and T are accessible.*
  - Gray tensors and products with a constant are left adjoints between presentable categories. Cotensors and limits of `lim` expressions are right adjoints, or finite limits. ✓
  - *Nested μΔ′(P).* The outer carriers occur in Δ′ only in sources, so a Δ′-structure at P′ restricts along P → P′, and the projection Str′ → 𝓔 has a left adjoint P ↦ (P, μΔ′(P)). The fibre over P has an initial object by the lemma for Δ′. Maps (P, μΔ′P) → (Q, σ) over f are Δ′-morphisms μΔ′P → f*σ, so they form a contractible space. The left adjoint is accessible, so its carrier is. ✓
  - *Nested ∀Δ′(P).* Dually: structures push forward, there is a right adjoint, and right adjoints between accessible categories are accessible (HTT 5.4.7.7). ✓
  - *Covariance* is what makes the restriction or the push-forward go the right way. That is the sheet's condition that carriers occur covariantly. ✓

**(b) Colimits for last, limits for first.**
- *Last.* The sheet asks that in each entry exactly one Sᵢ is linear and the others are over Γ (`spec/kernel-summary.md` §6, "Δ is last"). So S preserves colimits in the carriers.
  - For N ×_P –, P is the value of an earlier entry, and the colimit in 𝓔 is computed on carriers with that entry. Pullback along an exponentiable N → P preserves colimits in 𝒱/P. ✓
  - A cocone of structures then has exactly one structure on the colimit of the carriers, and the morphism cells at components determine those at the colimit, because maps and cells out of S(colim) are limits of those out of the S(Xᵢ). This is the coalgebra argument with S in place of the identity.
  - Only the functoriality of T is used. ✓
- *First.* Dually, with T `lim`, over the base model t. The empty limit is t itself, which is why first signatures carry a base model. ✓

**Presentability.** Accessible and cocomplete is presentable (HTT 5.5.0.1, by definition), so the last case is settled.

**W.** The first case uses "accessible with all small limits is presentable". That is Adámek–Rosický 2.47 for 1-categories. The ∞-version should be pinned as a citation, or avoided: the initial object of an accessible ∞-category with small limits also follows from the adjoint functor theorem applied to Str(Δ) → ⊤, in a form that needs only accessibility and limits. *[Done 2026-12-28: `accessible-with-limits.md`.]*

**Models.**
- D is the localisation of C at a small set (ORW Lemma 5.23), so it is presentable, and its ⊗ preserves colimits in each variable by Q0′ as repaired in PR 3145. ✓
- The gluing Gl: the same argument in the slice C/G(U_syn), as in canonicity §§10.4 and 10.6, which I read before (`canonicity-first-last-structures-check-2026-12-23.md` §2). ✓
