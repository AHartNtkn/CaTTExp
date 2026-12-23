# Check of F1⁻ (`marks-soundness.md` §2, PR 2426), and of its use for (MIX-intro) and (GRPD-intro) in C

*2026-12-23, by "Check kernel derivations and research answers", at the coordinator's request. This is the half of `kernel-soundness.md` §51 A9 that `reviews/e-full-c-diagrams-check-2026-12-22.md` §4 left out. I read F1⁻ as stated, `no-go-reexamined.md` §1.6 (the soundness of (MIX-intro)), and the uses in `marks-soundness.md` §§4.6 and 10.3. I did not have ORW or Gepner–Haugseng, so the cited remarks are taken as quoted.*

**Verdict: CORRECT, with precisions F1⁻-a to F1⁻-c.** F1⁻ holds. The inductive halves of (MIX-intro) and (GRPD-intro) use only F1⁻, F3 and adjunctions, so A9's first sentence is right.

## 1. F1⁻

**n = 1.** C is complete, so the inclusion of identities Map(D⁰, C) → Map(D¹, C) is an equivalence onto the union of the components of the invertible arrows. That gives both "invertible iff it factors through σ₁" and "the factorisation is unique", meaning restriction along σ₁ is a mono. This is the content of the quoted Remark 2.19 and Gepner–Haugseng Cor. 5.2.10.

**n ≥ 2.** Map(ΣA, C) is fibred over pairs of objects, with fibre Map(A, C(x, y)), and σ_n = Σσ_{n−1}. So the statement for C at level n is the statement for the homs C(x, y) at level n − 1. Invertibility of an n-cell is by definition invertibility in its hom. The homs of a complete object are complete. So the induction runs.

**F1⁻-a (which model).** F1⁻ is stated for Campion's complete objects, "equally" ORW's lim_R Cat_d. In the limit model it can be read at a finite level. D^{n−1} and Dⁿ are n-categories, so Map(Dⁿ, C) = Map_{Cat_n}(Dⁿ, τ_n C) by the adjunction between inclusion and truncation. There the finite-n statement of Remark 2.19 applies directly. This makes F1⁻ independent of the identification of the two models, which is the same point A9 makes for (E_FULL).

## 2. Its uses

**(MIX-intro), inductive half** (`no-go-reexamined.md` §1.6, soundness).
- Step 3 is the only completeness step. An invertible 2-cell of X\(Z/Y) factors through σ₂. This is F1⁻ applied to the residual hom object, which is an object of C. The top cell of X ⊗ σ₂ ⊗ Y is degenerate, which is F3, cited for the inductive Cat_ω.
- Steps 1, 2 and 4 are the collapses q_{1,k} and q_{k,1}, which are strict Steiner maps, followed by chasing the top cell.
- So F1⁻ is all the completeness the inductive half needs.
- **F1⁻-b.** Step 3 also needs X ⊗ – ⊗ Y to preserve equivalences. That holds because it is a functor, and the source says so, citing Q1.

**(GRPD-intro), inductive half.** This half uses the only-if half of F4, Lemma L: an invertible cell of a lax functor object has an invertible top component. Its proof is the same pattern: invertible implies it factors through the collapse (F1⁻), and the top cell of the collapsed tensor is degenerate (F3). The "if" half of F4 is not used by (GRPD-intro). It is used by SUB-uni's tail, and SUB is no longer a rule.

**F1⁻-c (scope).** Nothing above gives the "if" half of F4 in C. Any future use of that half in C would need its own citation. At present none of the kernel's rules in C uses it. This is the scope of `ms` §10.6's SUB-tail, which belongs to the withdrawn SUB.
