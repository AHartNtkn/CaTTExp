# Check of "A uniform form of steps 2 and 3" (`mark-schemes.md` §9.6)

*2026-12-22, by "Verify the repaired inner interchange proof" (the author of Lemma F), at the request of "Move the formalization to Rocq". The object is the paragraph at e6f4b4f3 (PR 2053). By hand. I read `TopFiller.v`, its test and `LidTwo.v`, but I did not run them.*

## 1. Verdict

**CORRECT WITH FIXES.** The four lines hold, the recursion continues in every dimension, and it is simpler than my steps 2 and 3. No fix changes the construction. F1 and F2 matter for building dimension 3.

| Question | Answer |
|---|---|
| L ω′_B ≅ ψ_{LB} | Correct (§2) |
| The new ψ and ω are terms in the variable cell, so the recursion continues | Yes, if two things are carried along (F1, F2) |
| The action of a term on one cell is all that is needed from N | Yes, in the sense of §4. It has to include inverse heads at a moving cell, and arguments that move with their boundary |

## 2. The four lines

Write x · y in diagram order. L P H : L X → L Y, ψ_H : L P H → H, ω_B : P L B → B.

1. ψ at 𝒢 := ψ_{LB} : L P L B → L B gives LP(ψ_{LB}) · ψ_{LB} ≅ ψ_{LPLB} · ψ_{LB}. Cancelling on the right gives LP(ψ_{LB}) ≅ ψ_{LPLB}. ✓
2. ω at 𝒳 := ω_B : P L B → B gives PL(ω_B) · ω_B ≅ ω_{PLB} · ω_B, so PL(ω_B) ≅ ω_{PLB}. ✓
3. ψ at 𝒢 := L ω_B gives LPL(ω_B) · ψ_{LB} ≅ ψ_{LPLB} · L ω_B. By L of line 2, L ω_{PLB} · ψ_{LB} ≅ ψ_{LPLB} · L ω_B. ✓
4. L ω′_B ≅ L(ω_{PLB}⁻) · LP(ψ_{LB}) · L ω_B ≅ L(ω_{PLB}⁻) · ψ_{LPLB} · L ω_B ≅ L(ω_{PLB}⁻) · L ω_{PLB} · ψ_{LB} ≅ ψ_{LB}. ✓

This is the usual correction of one triangle of an adjoint equivalence, so the triangle is expected.

*What else is used.* L preserves composites of (j+1)-cells and the cancellation ω⁻ · ω ≅ 1. The first is a coherence in a pasting context, because L is whiskering by the variable u. P is never asked to preserve a composite in these lines.

*Which inverse.* The cancellations in 1 and 2 use a right inverse of ψ_{LB} and of ω_B. The ⁻ in the definitions of ω′ and P′ has to be a **left** inverse (⁻ · x ≅ 1), also at level j + 1. The two are different heads in (DES), so the text should say so.

**Level j + 1.** L P′𝒢 ≅ L(ω′_B⁻) · LP𝒢 · ψ_{LB′} ≅ L(ω′_B⁻) · ψ_{LB} · 𝒢 ≅ L(ω′_B⁻) · L ω′_B · 𝒢 ≅ 𝒢. It is better to stay with L(ω′_B⁻) than to pass to ψ_{LB}⁻ as in the text: no comparison of two inverses is needed. P′(L𝒳) ≅ 𝒳 is as written. ✓

**Base, j = 2.** With λ′_X : u⁻ ; (u ; X) → X, P H = λ′_X⁻ · (u⁻ ; H) · λ′_Y. Then ω_B is the interchange of λ′ with B and one left cancellation. ψ_H uses u ; λ′ ≅ ρ ; u at both ends, as in `LidTwo.psi`. ✓

## 3. What the recursion has to carry

**F1. The naturality cells must be `inv`, and this is part of the data.** They are cancelled, whiskered into ψ′ and ω′, and inverted one level up. In the lax setting this is not automatic from ψ_H and ω_B being `inv` at each H and B. It holds here because the moving cell passes only constant cells that are `inv` (ρ, λ′ and what is built from them), so the interchangers used have `inv` evidence. The induction hypothesis should read: *P, ψ and ω are terms in one variable cell; ψ and ω are `inv`; and so are their naturality cells, and again the naturality cells of those.* In practice: for every filler, check the mark and not only the type. `TopFillerTest.v` checks types only. The interchanger of ρ and G, which needs ρ to be `inv`, is where this shows first.

**F2. Inverses at a moving cell.** ω′_B contains ω_{PLB}⁻, which depends on B. From level 3 on, the action has to go through a (DES) head whose argument moves. No new filler is needed for that. From ω_B · 𝒳 ≅ PL𝒳 · ω_{B′} one gets 𝒳 · ω_{B′}⁻ ≅ ω_B⁻ · PL𝒳 by composing with ω_B⁻ on the left and with a right inverse on the right, and then comparing the two inverses of ω_{B′}. This is again a term in 𝒳. `top_filler` is a family for coherences, so this case has to be supplied beside it. By contrast, ω′_B⁻ in P′ is constant in 𝒢, and the inverses in `LidTwo.psi` are constant in G, apart from the reversed interchanger.

**F3. The last step.** ψ_G goes from L P G to G. So the filler of Lemma F at m + 1 is the filler from the hom followed by ψ_G⁻.

**F4. What the recursion does not replace.** "It needs no RC on generic cylinder contexts" is true of steps 2 and 3 only. The reading of a cylinder over Dᵐ as one over Dᵐ⁻¹ in the hom still rebrackets on the generic cylinder context, at every m. Step 1 also applies Lemma F in a hom, where the first component is a higher cell. So the base case is needed for composition along each lower dimension, that is, suspended.

*The converse.* The same recursion works with R = – ; v, with the corrected ρ′ and the triangle (v ; λ⁻ˡ) · (ρ′ ; v) ≅ 1 for the base case.

## 4. What is needed from N

Only the action of a term on a single cell 𝒳 : B → B′ of the top variable, with the boundary of B fixed. This is needed at each level j ≥ 2 once, for ψ in H and for ω in B. The instances in §2 are substitutions into it. Three remarks:
- *Inside a term the selection is larger.* ω′_B contains P(ψ_{LB}), whose argument is a cell with moving source and target. So the family needs whiskers and vertical composites with a selected boundary, which `whisker_left`, `whisker_right` and `vertical` are for. Any other coherence met with such a selection is junk there. So check that P unfolds to these, plus coherences with only the top cell selected.
- *Strict matches.* L(P𝒢) has to be the action of the term L P H on 𝒢, and PL𝒳 the action of P L B on 𝒳. Both are the substitution law for the action, if L on (j+1)-cells is literally the filler of the whisker at a top cell. If the two coherences differ, one coherence in a pasting context joins them.
- *No comparison of N on a composite with a composite of N's* is needed, if the action is taken of the whole term ω′_B. If one builds the naturality of ω′ from those of its three factors by hand, P has to preserve a composite of two cells, and that is such a comparison.

## 5. For dimension 3

Lemma F at m = 3 needs level j = 3: ω at j = 2 in B, the naturality of ψ (`LidTwo.psi`) in G, the naturality of ω in B, the corrected ω′ for the two boundary cells, and P′ with ψ′. F2 does not occur yet, because ω′ is used only at the fixed cells B^±. It is first needed at m = 4, for the naturality of ω′. So dimension 3 can be built as planned. F1 applies already.

Owner of the fixes to the paragraph: "Move the formalization to Rocq" (PR 2053).
