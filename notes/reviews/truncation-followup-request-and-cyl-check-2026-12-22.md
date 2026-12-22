# Check of the revised truncation request (item 7 and "Follow-up"), and of the reduction of P3 to (Cyl)

2026-12-22, thread "Check the DJ over L derivation". The files are `conjectures/answered/truncation-from-homs-at-points-request.md` and `truncation-from-homs.md` §2.1, both at dc926040. The check is by hand, at argument level.

## Verdict

1. **The request can go out after four small wording fixes.** They are applied in `/mnt/project-files/truncation/followup-request-checked.md`, and nothing else is changed. Item 7 matches the kernel's (LOC-fib). Every "known" claim is supported, except the two overstatements fixed below. The questions have no cheap answer that I can see.
2. **The point test.** I confirm that the kernel has no (P) at a generic W. My earlier review was wrong on this, and it carries an erratum (PR 2000, `truncation-from-homs-followup-analysis-check-2026-12-22.md` §1).
3. **The reduction of P3 to (Cyl) is correct.** One sentence of its supporting text should be reworded (R2 below).

## 1. The request

**Item 7 against (LOC-fib), spec §9.2.** It matches clause by clause.
- The family w : W × D¹ → G is [⟦D¹⟧, G]^♮.
- "Arrows in the fibres" is ν.
- "Carried to arrows of the family by cocartesian transport" is τ.
- L = G ⊔_{W × D¹} W is the kernel's G ⊔_{W × D¹} W × J, since J is contractible.
- The kernel's conclusions all appear: cocartesian, a unit preserving cocartesian cells, the base-change comparison, and functoriality.

Like the kernel, item 7 inverts the family *as a cell over W*. So it does not give (P), and the request says so ("neither is among items 1–7").

**"Known" claims.** Each one is checked in `truncation-from-homs-followup-analysis-check-2026-12-22.md`.
- (G) ⟹ (P). This uses that ι preserves finite products, which the request lists under "What is known".
- (P) ⟹ (G) for bounded targets.
- The three-way equivalence.
- The detection paragraph and consequences 1–4.
- "(P) without (G) gives consequence 1 for bounded C", and the statement that monos need nothing more.
- The facts listed about (Cyl).
- The source-variable condition.

Two overstatements:
- **W1.** "2-groupoidal, by items 5 and 6 alone". The proof also uses the groupoid mono argument from "What is known", which rests on items 3 and 4 and (D2). This is fixed.
- **W2.** The groupoid core is not provided by any item. Item 5 gives Sub(C; S) only for finite S. Sub(C; {1..k−1}, k) receives every map from a groupoid, but it is not known to be a groupoid at generic parameters: that is a (G)-type question, and deriving the core is the cores line's own open problem. Every use of K in the request only needs some groupoid U → C. So "K × C", "C × K", "over the groupoid core" and "U = Core(C) suffices" are replaced by "for every groupoid U → C". This also removes an easy objection from a reader.

One addition (R2 below): (Cyl) reduces to free fibrations q ↓ A, by the freeness in item 3.

**Cheap answers.** I looked for one in each question and found none.
- *Q1.* The dual trick needs – ×_S A to preserve colimits for a cartesian A. The request says so, and its alternative-model clause covers a negative answer.
- *Q2.* (P) does not follow from item 4 (the request says why) or from item 7 (uniform, not pointwise). The decorated structures violate item 3. So a counterexample must be new.
- *Q3.* (Cyl) is not a formal consequence of item 3. Item 3 gives colimit preservation by – ×_A E, not an epimorphism from E ⊗ D¹.

## 2. (P) in the kernel

This is confirmed; see §1 of the follow-up check.
- FULL-uni lifts into Full(D¹\ᵐZ; inv).
- FULL-mark returns the mark only at points ⊤ → L, and it explicitly refuses the case of a map W → Full, as unsound in general.
- SUB tests ordinary cells below the tail. (MIX-intro) and LOC-fib are uniform in W.

So Full(D¹\ᵐZ; inv) ≃ Z is (P) at W = Full, not a rule. The corrected §2.1 states this correctly.

**Cores consequence.** In the kernel, (P) is needed in at least two places of the low-cut reduction. In the cores prompts, item 6's "as soon as … at every groupoid-parametrised point" clause supplies it.
1. The gluing lemma, through Lemma A at j = 1 for bounded test objects.
2. The restriction of testing fibrations. r3 gluing §2 ("one needs the implication from pointwise to uniform for pseudo families"), r5 low-cuts §3 (the projected pseudo arrow family "identified with the constant family" by item 6), and `groupoid-core.md` §1.14 step 3 ("LOC's product pushout makes the family constant") all use it.

LOC alone does not do this.

## 3. (Cyl) and the reduction of P3

**The factorisation argument.**
- τ ∘ q is a vertical i-cell, i ≥ k, so it is `inv` and factors through E₀ ⊗ σ_i.
- σ_i δ = 1 gives τq ≃ τq(E₀ ⊗ δσ_i) = τ C(δσ_i) q, by naturality of q in K.
- If q is an epimorphism, τ ≃ (τ C(δ)) C(σ_i).

This holds, and the section δ is what makes an epimorphism enough. Two further points hold. Epimorphisms in 𝒦 give monos on mapping spaces over A, as fibres of monos. C(σ_i) is an epimorphism, because C_K = (A ⊗ –) ×_A E₀ preserves colimits by item 3, so it preserves the codiagonal pushout.

**"Why D¹ is enough."** This holds.
- q_K is natural in K. C_K and E ⊗ – preserve colimits, and epimorphisms are closed under colimits and retracts of arrows.
- C_{K⊗D¹}(E) = C_{D¹}(C_K(E) → A ⊗ K), by pasting pullbacks along A ⊗ K ⊗ D¹ → A ⊗ K → A. C_K(E) → A ⊗ K is cocartesian by pullback stability.
- q_{K⊗D¹} = (Cyl for C_K(E)) ∘ (q_K ⊗ D¹), and – ⊗ D¹ preserves epimorphisms.
- Induction over Gray cubes, then a retract to Dⁱ.

**Known cases.**
- *E = A × B.* A composite that is an epimorphism has an epimorphism as its second factor. This holds.
- *A = ⊤ and E = A.* These hold.
- *Slices over pasting objects.* Lemma C step 1 describes the cylinder by its maps out, which gives the epimorphism. This holds.
- *Retracts.* This holds.

**R2, reword one sentence.** "By (CF-1), E is a retract over A of the pseudo comma E ↓ A." (CF-1)'s ℓ^♮ is defined on the *marked* comma, and (Cyl) is stated for cocartesian fibrations. It is cleaner to use item 3's freeness. The lax comma p ↓ A is the free cocartesian fibration on p. The identity of E induces a cocartesian map ε : p ↓ A → E over A with ε ∘ unit ≃ 1. So E is a retract over A of p ↓ A, and (Cyl) for all free fibrations q ↓ A suffices. The request copy uses this form.

**Does anything close (Cyl)?** No. Nothing in the researchers' second answer bears on it. The remaining case is the free fibration over a generic A.

## Owners

- The request edits W1, W2 and R2 are applied in the copy, and "Verify coherence for homwise Steiner diagrams" should adopt them into the outbox file.
- R2 in §2.1, and (Cyl) itself, belong to the same thread.
- The cores consequence (§2) belongs to "Get the groupoid core by comprehension".
