# Check: the two lines "argued here" of `descent-forms-translation.md` §1, and its §3 (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. The two lines give, in K₁ (the rules (DESC), (DESC-maps)), terms for the symbol (effective) of K₂.*

## Verdict

Both lines are right. Each needs one step written out, given below as W-1 and W-2. §3 (canonicity) is right too. It has one remark, R-1, which is about wording and opens no gap. The translation therefore holds rule by rule, and Theorem R and canonicity for descent may rest on it.

## Line 1: the fibration structure and the ends of (effective)

The claim: F := glue(E₀, E₁, h). By (universal), which is derived in K₁ and comes before (effective), L(tr_c) ≃ F over S. Then L(h) ≃ L(tr_c) by ζ, and the fibration structure and the ends move along the equivalence.

- **W-1 (the step L(h) ≃ L(tr_c)).** L is a first structure whose parameters are (E₀, E₁, h). The data (γ₀, γ₁, ζ) are equivalences of the ends over A, with ζ : γ₁ ∘ tr_c ≡ h ∘ γ₀ at v = +, the cylinder form of (DESC)'s ζ with B = C = A and j = k = 1. Together they give an equivalence of the signatures, so an equivalence of the first structures, L(tr_c) ≃ L(h), over S. This is the first step of Lemma 1 of `descent-comparison-form.md` §2 ("the data give L(t) ≃ L(t′) over S"), which uses neither (universal) nor (DESC-maps). It should be cited. Otherwise "by ζ" reads as if ζ alone were enough.
- *The fibration structure* is a property of the map to S (`fibrations-by-lifts.md` §2), so it moves along an equivalence over S, and the structure on L(h) is the moved one. ✓
- *The ends.* The equivalence L(h) ≃ F sends i₁ to the inclusion of the end 1 after γ₁⁻¹, and m|₀ to the inclusion of the end 0 after γ₀⁻¹. So the maps E_k → ι_k*L(h) of (effective) are the composites of γ_k⁻¹ with an invertible map, so they are invertible. ✓

## Line 2: tr_c ⇒ h is invertible

The claim: under L(h) ≃ F, the arrows m(e, –) go to the lifts e → tr_c(e) followed by ζ, and the comparison of a lift with itself is invertible.

- **W-2 (what the comparison is).** By W-1, m_h(e, c) corresponds to m_{tr}(e, c) followed by the vertical invertible arrow ζ_e : tr_c(e) → h(e), read through γ. In F, m_{tr}(e, c) is the lift. So the canonical vertical comparison of (effective), the factorisation of m_h(e, c) through the lift, is ζ_e. That is invertible. "The comparison of a lift with itself" is the case ζ = 1. The general case should be stated.
- *Invariance of the comparison.* The comparison is a term built from the fibration structure. Since an equivalence over S is a map of fibrations (`descent-finite-colimits.md` Lemma E), it carries the comparison of F to that of L(h). ✓
- *v = −* is the dual line by the total dual, which exchanges the ends and reverses ζ. ✓

*Not circular.* In K₁, (universal) is derived through the collage lemma or `universal-from-descent.md`, and neither uses (effective). ✓

## §3, canonicity

The steps are right:
- Gl₂ is a model of K₁ because the descent rows ask of the syntactic part only (DESC) and (DESC-maps).
- It is then a model of K₂ by Theorem′.
- c° ≡ c holds because each output of (universal) and (effective) is a property given the earlier ones.
- The values are moved in the order of the symbols.

Two points that the note uses without saying, both of which hold:
- *The ≡ between c° and c is a term of K₂.* For Inv this is (eqv). For the fibration structure it is `fibrations-by-lifts.md` §2, which is a derivation in the kernel. So the move is along a cell of U₂, as step 3 needs. ✓
- *The move is strict.* Gl₂ = C ↓ G → U₂ moves a value (X, x) along an invertible ϑ to (X, G(ϑ) ∘ x). Its projection is c on the nose, and substitution commutes with it because ϑ is a term over Δ_c. ✓

**R-1.** Where a morphism's components mention c (the morphism program), they must move along ϑ too. That is the move of Theorem′ (`opaque-definitions.md` §4.5), and it is the same cell. Step 3 should say "with the components of morphisms moved along the same cells".
