# Check of the homotopy-canonicity response, §§1–3 and §6

2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger E11 and C5. The response is `conjectures/answered/homotopy-canonicity-free-objects-analysis-2026-12-22.md` as of dd507c47. §§4, 5, 7 and the companion are checked by other threads. Paper level.

## 0. Verdict

**Not accepted for finite marks as written.** One step of §3 is false: the displayed Full object is not well defined, because the test "c(x) is invertible" can change when the point x is replaced by an equivalent one. §2 below gives a counterexample to the step. It is a counterexample to the *proof*. It is not a counterexample to C5⁺.

| Part | Result |
|---|---|
| §1, criterion and retract | Correct |
| §2, free objects, pairing, residuals | Correct, given coherent biclosed structure as an input |
| §3, limits, colimits, wide subobjects | Correct, relative to the syntactic value |
| **§3, full subobjects with finite marks** | **False in general.** Correct when no object inside c depends on x (§3 below) |
| §6.1, strict pullback, substitution under binders | Substitution commutes strictly. That is weaker than invariance, which is what fails |
| §6.2, marks and towers | Correct except where it relies on FULL |
| §6.3, finite against saturated | Two-out-of-three is right, but its finite half depends on the false step |
| Saturated or homotopical version | No objection from these sections |

**For the kernel there is a second limit, which the response states itself.** It excludes abstraction over arbitrary terms in a context of models, i.e. BREP with its β cells. So even a repaired proof covers INIT's recursion and uniqueness, and not BREP-β (§4).

## 1. What holds

**§1.** The hom formula (1) gives H((1, ⊤), (P, ⟦P⟧, e_P)) ≃ P, and projection to the base is e_P. An interpretation over the base gives a section of e_P, and freeness of P gives the other identity. So e_P is an equivalence on the whole hom, with ends fixed. The bare constant k is refused, since the fibre over it is empty.

**§2.** The pairing GX ⊗ GY → G(X ⊗ Y) from ordered probes uses density and cocontinuity of ⊗ only. The residual formulas (2) have the slots in the right order. The response assumes a coherent monoidal structure. For the kernel that is input (i), chapter 8's slot laws, which it does not supply.

**§3, limits.** Formula (3) keeps the factor GL, and the universal property is asked only over a given syntactic h : W → L. The base cone at each input is syntactic with its marks. So a tower is never used to introduce a map into L. This avoids the third reading's gap (`c5plus-gluing-third-reading-2026-12-22.md` §1).

**§3, colimits.** Mapping out of (4) over a fixed base map is the universal property in 𝒱 with one compatible family of identifications.

**§3, wide subobjects.** I tried the example of §2 here and it does not apply. The displayed test is invertibility of a cell of S. It has no body, so it does not depend on which term represents the cell.

**§6.1.** Interpret t at (γ, lift) by (t[γ], chosen lift), one choice for each tuple of inputs. A body is a function on extensions of the tuple. Then ⟦c[σ]⟧(δ, x) = ⟦c⟧(σδ, x) by induction, so formers commute with substitution on the nose, under binders too. C is computad-cofibrant because there are no conversion equations. The strict lifting uses the cited r5 results.

**§6.2.** The interpretation of an evidence tower is a contractible package with the bi-inverse convention.

## 2. The false step

§3 says of the full subobject: "Changing representatives transports the displayed test in V." The scope section makes the same assumption: a cell depending on a point "is a family over points, so transport of the point transports the cell and its boundary". For finite marks this is false. A syntactic former that reads marks does not respect equivalences known only by a tower. The third reading's example shows this inside a body.

**Data.**
- Z closed, g : p → q a cell of Z that is invertible by a tower and has no derivable mark (third reading §1.1, w₀g).
- A := [⟦D¹⟧, Z], with points x₁ := ⌜g⌝ and x₀ := ⌜1_p⌝. They are equivalent in GA, by a tower e : x₁ ≅ x₀.
- For y : ⊤ → A let θ(y) be the arrow of Z that y names, and D(y) := Full(⊤; _. θ(y) inv).
- D(x₀) has a point. D(x₁) has none: FULL-mark at a point would mark θ(x₁), and so give evidence for g. So GD(x₀) ≃ 1 and GD(x₁) = ∅. D already fails to respect e.

**The body.** In the context Γ = (K : ⋆, a, b : ⊤ → K, v : a ⇒ b), with v *unmarked*, put

    c(y) := (D(y) → ⊤) ; v        and        F := Full(A; y. c(y) inv).

**The glued input.** Interpret K by (D¹, ⊤). Interpret a and b by 1_⊤ with displayed parts 0 and 1, and v by the identity coherence on 1_⊤ with displayed part the arrow 0 → 1. This is a legitimate glued substitution, since v is unmarked.

**The test.** Downstairs, c(x₀) and c(x₁) are whiskers of a coherence, so both are derivably inv, and the syntactic F has points ⟨x₀⟩ and ⟨x₁⟩. They are equivalent in GF, by lifting e and its tower through ι. Upstairs:
- at x₁ the displayed part of D(x₁) is ∅, because it is a pullback over GD(x₁). So c(x₁) is a cell between maps out of ∅, and it is **invertible**;
- at x₀ the displayed part of D(x₀) is 1, so c(x₀) is the arrow 0 → 1, and it is **not invertible**.

**Conclusion.** Suppose there is a glued F over the syntactic one satisfying the rules.
1. The map x₁ : ⊤ → A satisfies FULL-uni's premise at every glued point of ⊤. So there is a glued ⟨x₁⟩, with displayed point t over ⟨x₁⟩.
2. The equivalence ⟨x₁⟩ ≃ ⟨x₀⟩ in GF makes t, with that path, a glued point over the term ⟨x₀⟩. Its image under ι is equivalent to the glued x₀.
3. FULL-mark at that point says that the displayed part of c(x₀) is invertible, which is false. ∎

So "solutions over the specified solution", which is §1's criterion, fails for FULL at this input. No choice of the displayed category helps, and neither does testing at all representatives: that saves FULL-mark and loses FULL-uni.

**What this does not show.** The step fails for an arbitrary glued substitution, which is how §3 states it. If contexts bind only points of closed objects, as in the prompt's theory, a glued v like this one should not arise, because C5⁺-type canonicity at every closed object would exclude it. But that is the statement being proved, so it cannot be used without a new induction. I do not have one: points of a closed L can use formers of any complexity, so there is no evident order.

**The same step is in our own route (B).** `kernel-soundness.md` §33.1 takes the displayed Full to be Full(S_L) ×_{GL} G(Full_𝓕), with c tested in the displayed part. The example applies at J = pt. **My earlier check (`c5plus-span-translation-check-2026-12-22.md` §3) accepted that formula, and was wrong to.** The clauses (FULL-inv) and (DESC-inv) do not repair it, since e has no mark.

## 3. What is needed instead

**The missing statement.** (INV) *For glued points x, x′ of L that are equivalent over a path in GL, the displayed part of c(x) has the marks iff that of c(x′) does.* With (INV), the rest of §3 for FULL is correct.

**Where (INV) holds.** Suppose no *object* subterm of c(y), and no type annotation in it, mentions y. Then y occurs only in cells and maps between fixed objects. If moreover it occurs only under core operations, equivalent points give conjugate cells, and (INV) holds. This covers Inv(Y), Ps(Y) and (LIM-pt). If y also occurs in introductions into fixed objects, I expect (INV), because the (higher) clauses lift both e and its inverse [not written]. Map^{cc}'s mate κ_i should be of that kind [not checked].

**Three ways on.**
1. *Restrict the claim* (or FULL's body) to bodies whose object subterms do not mention y. The condition is decidable and stable under substitution. It excludes Full(B; b. E_b trunc n), whose body is an object that depends on b. That one may be recoverable, since base change along a fibration respects towers (third reading §1.2, item 3).
2. *Do not identify tower-equivalent points.* Glue over a version of G in which only marked cells count as equivalences, i.e. non-saturated marked (∞,ω)-categories. Then x₁ and x₀ are different points and the example disappears. This needs the formers of 𝒱 in that setting, and that open terms respect *marked* equivalences, which is what route (B)'s translation proves. It would also give a stronger C5⁺, with a marked connecting cell. **[idea, unproved; the one I would try first, since it keeps FULL general]**
3. *Prove canonicity at all closed objects simultaneously.* This applies to the prompt's theory only, and needs an order for the induction.

## 4. BREP-β

BREP forms Λc for any body c over a context of models, and β_σ(c) compares Λc at the generic model with c[σ]. In the strict pullback a body is a function on glued models, with one choice per tuple. Nothing makes this function natural along rec_σ, and β_σ(c) needs exactly that. The response says so in its scope: it does not verify "an extra abstraction operator on **arbitrary terms in a context of models**".

So for the kernel the spans of Theorem R are still needed, with the relational lemma (`c5plus-gluing-check-2026-12-22.md` §4) and hence (FULL-inv), (DESC-inv) and the rest of route (B). For a theory with INIT and no general Λ, the response is a real simplification: no spans, and none of those clauses.

## 5. What is left for C5⁺

This adds the first row to the list in `kernel-soundness.md` §34.4. INIT below is read with the repaired grammar of §34.5. The object Z of §2 is unaffected by that repair, since its signature marks only cells and no operation.

| Item | Owner |
|---|---|
| (INV) for FULL's bodies, or one of the three ways in §3 | "Prove the whole kernel sound" |
| BREP-β over the syntactic value: route (B) stays | same |
| (FULL-inv), (DESC-inv), evidence at premises | same, with "Settle the kernel mark judgment" |
| Slot-law coherence, input (i) | S40 thread |
| §§4, 5, 7 of the response | the threads checking them |

**What can be claimed from §§1–3 and §6 now**, given the other checks: C5⁺ for the *saturated* theory without general Λ, and C5⁺ with finite marks for formers 1–3 and for SUB, or with FULL restricted to bodies in which y occurs only under core operations. The transfer from saturated to finite for the full list is open.
