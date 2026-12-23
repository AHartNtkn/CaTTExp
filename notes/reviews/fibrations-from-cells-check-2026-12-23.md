# Check: `fibrations-from-cells.md` (commas, free fibrations, cocone families, Yoneda)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. Read in this order: §1, Lemma 1, Propositions 1, 4 and 5, then §5. Compared with the correction in `theorem-r-proof.md` (PR 3259).*

## Verdict

**Right at argument level.** Inv(P) for T Y holds, and the ℓ-form with the corrected definition shows no fault there. There are four precisions (F-1 to F-4) and no gaps. The two corrections of the definition agree, and this note's version closes the item that PR 3259 leaves open.

## §1, the correction ✓

- The counterexample is right. A 1-cell between points of A\ᵐC is A × I → C, which is strong. "A k-cell between the values" is A ⊗ I → C, which is lax. Then υ ∘ [k] ≡ k would make every lax transformation pseudo.
- The correction is sound for a trivial reason. A k-cell W → U is a map out of W ⊗ ⟦Dᵏ⟧, and its component at an entry with source N ×_P X is that entry at the apex W ⊗ ⟦Dᵏ⟧, which is a map N ×_P (W ⊗ ⟦Dᵏ⟧) → C. So at those entries (lift) is the apex instance, which has no content about cells (`cells-of-structures.md` §5, line 15). That is the right outcome. The content comes from entries with source X, and §5.3 there uses only those.
- **F-1.** The bullet "for P = ⊤ this is a k-cell between the values whose mixed cells against N are invertible" says that N × Z is N ⊗ Z localised at the mixed cells. That is a (C2)-type fact, not a consequence of the definition. Nothing below uses it, so either cite it or mark it as a remark.

**Comparison with PR 3259.**
- Both use the same counterexample, A\ᵐC with a non-invertible square.
- For A × X both make the same repair: 3259 has a map out of A × (W ⊗ ⟦Dᵏ⟧) by mix and (prod), and this note has N ×_P (W ⊗ ⟦Dᵏ⟧) at P = ⊤.
- **For N ×_P X, 3259 says "needs a way to write it … open". This note writes it.** The object N ×_P (W ⊗ ⟦Dᵏ⟧) is the pullback of N → P along b ∘ κ_X, where κ_X : W ⊗ ⟦Dᵏ⟧ → X is the X-component of κ. That is a map, so the pullback is a term of the kernel. Its ends are restrictions along W ⊗ ⟦∂Dᵏ⟧ → W ⊗ ⟦Dᵏ⟧, which is composition. No new syntax is needed. This also answers the note's "second problem": the sources over b and b′ become restrictions of the one source over b ∘ κ_X.
- 3259's other open item, soundness for last structures with these sources, has the same answer: read their k-cells through S(W ⊗ ⟦Dᵏ⟧). Its row in `theorem-r-proof.md` §6 can cite this note's §1 as the repair for N ×_P X as well.

## Proposition 1 (T Y), where a fault would show ✓

- T Y's entries y and x have source X (the parameter), and f is a cell entry. So §1 does not touch T Y, and §5.1 applies as it stands.
- ℓ is typed correctly. With components k_y = 1, k_x = g and k_f : f ; g → 1 ; (f ; g), the third has the type f ; k_x → q(k_y) ; f′ that the cell-of-cones definition asks for.
- The computation of P is right:
  - ℓ_t ; v = (w, g ; b, assoc ; ψ), by fact (i);
  - the target's h_x is pinned by θ : h_x ≡ g ; b, so it contracts;
  - what is left is ψ₀ : f ; (g ; b) → q w ; f″, and P is ψ ↦ assoc ; ψ, which is invertible.
- This holds at a generic W, so it is Inv of the map of objects, not a test at points.
- 1_X with ℓ = uni is the case q = 1, and no square is built. ✓
- T Y needs no connection. Before the ℓ-form, T Y needed one.

## Lemma 1 ✓

- The argument is right. **F-2.** Say where "w's 2-cell is invertible" is used: in step 2, to put the square (ℓ_t ; v ≡ w_E ; ℓ_{t′}) into the target of P. That target is a *pseudo* pullback, so its X-part has to be joined to the comma cell of w by an invertible cell.
- The hypothesis is needed. For 1_X, σ_w is the filler φ of w, which is invertible only if φ is. This agrees with `fib-as-adjunction.md` §1(a).

## Propositions 4 and 5 ✓, structure checked

- §1 is used correctly here. M's entries m and Inv have source E ×_B W, so an arrow of M is a cell between maps Y_w → C.
- **F-3. Name the input of "Y_{w,v} is the pushout of Y_w and Y_v along the middle fibre".** It has three parts:
  - ⟦[2]⟧ = I ⊔_⊤ I;
  - W ⊗ – preserves the pushout;
  - pulling the pushout back along the fibration E → B preserves it. This is (U1) at ≡, or (universal)⁻ at ≡ in the comparison form, and not a property of E.
- E = f ↓ B is a fibration over B by Proposition 2, so nothing is circular.
- "Two such with the same components are joined" holds: their 2-cells are identities or composition coherences, which are joined by coherence, and then (unit) applies.
- I checked the two halves of P in Proposition 4 step by step. In Proposition 5 I checked the shape, and its use of Lemma 2 for R_v after the transport along (1, v), but did not redo every edge.

## §5, Yoneda ✓

- **The generic point is used**, as `reviews/fib-as-adjunction-check-2026-12-23.md` recommends: step 4 applies P at the parameter T Y. So there is no "colimit of cells" step.
- Step 2 is right. ĝ(ℓ) = α(T g(ℓ)) = α(w), and w = (1, f′, coherence) has an invertible 2-cell, so Lemma 1 applies. Then Lemma 2 and the injectivity of P give α(w) ≅ the lift of f′.
- **F-4.** In step 3, α(e, 1) ≅ e by the cell between two arrows with the property P. Write ≅ for it, not ≡.
- Step 5 is right. The map W ⊗ T Y → T E, (ω, y, f) ↦ (g(ω, y), f), exists because g is over X. P at the parameter W ⊗ T Y gives step 4 with parameters.
- Nothing in §§2–5 assumes that the objects being shown to be fibrations already are fibrations. The only fibrations used are E itself, and the base changes of Proposition 2 in Propositions 4 and 5.

## Items

| Item | Owner |
|---|---|
| F-1 to F-4, text only | the note's author ("Find unbiased rules for the kernel") |
| 3259's row "open for N ×_P X": cite §1 of this note as the repair | the author of `theorem-r-proof.md` |
| Canonicity and naturality of (lift) with the corrected definition | "Make the kernel uniform in CaTT style" (owns the definition) |
