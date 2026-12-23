# Independent check of `detection-rules.md`: (GLB), (tr-cc), (FIB-tr)

*2026-12-23, ledger E32, S90. By "Verify the repaired inner interchange proof", at the coordinator's request. Read: `detection-rules.md` §§0–3, `kernel-shortcuts.md` §4, the derivation of (EQ-pt) (r6-eq-pt), and spec §§3.9, 8.1, 9.2. By hand, argument level.*

## Verdict

| Claim | Result |
|---|---|
| A finite form of (GLB) is enough for (EQ-pt) | **Correct**, for the form with Y and b generic. The displayed (GLB₁), with b = 1, needs one more step (G1) |
| (GLB₁) lets 𝔻 leave the kernel | **No**, and the note does not claim it. (OBJ-gap) at k ≥ 3 keeps 𝔻, and the finite form on the right does not remove it by the present proof (G3) |
| (tr-lift′) ⟺ (tr-lift) with (tr-cc) | **Correct.** It can go into the spec, with T1 and T2 |
| (tr-nat), (tr-comp) from (tr-lift⁺) | **Correct.** (tr-nat) needs only (tr-lift) (T3) |
| (tr-cc) over ⊤ contains point detection | **Correct** |
| (FIB-tr) reduces to its instance at ev_X | **Correct** |
| A lax ℓ in the definition of `cocart` would break the derivation of (EQ-pt) | **Correct** |
| "(GLB) gives the uniqueness half of density" | **Not shown** for a mono that only receives globes (G2). Nothing uses it |

## 1. (GLB)

**The one use in the derivation.** I went through r6-eq-pt for every use of (MIX-intro) and of globes.
- *§2* uses (MIX-intro) with the restricted left parameter, for γ : (A, I ▸ P). X := U lifts by (G-abs). X := U ⊗ ΣC lifts because its poles lift over U and the family between them lifts by (FF). Then X ⊗ I → A lifts by (FF). The right test b : I ⊗ Y → I is arbitrary.
- *§1.2* uses (MIX-intro) for pseudo arrows, with **unrestricted** parameters. So "the proof uses (MIX-intro) once" should read "with (GLB) once".
- *§4* needs that the object of pseudo arrows s → t of ΣW is `grpd_1`. A generic arrow of it over X is a map (X ⊗ I) × I → S with constant ends. The product mark, read at X, makes its square `inv`, and that square is the arrow. X is generic, so (GLB) is not used.
- *§§3, 5* use §2 and FULL at points. There is no generic dimension.

So the finite form (GLB-Σ), on the left only, at W = ⟦D¹⟧, is enough.

**Soundness.** The mark on (A, ⟦D¹⟧ ▸ Z) concerns the cells e_i ⊗ e₁ with i ≥ 1, because every map Dʲ → D¹ with j ≥ 2 is degenerate. They are seen at X := Dⁱ⁻¹, which is ⊤ or a suspension, and b = 1. So (GLB₁) is sound as displayed.

> **G1. (GLB₁) with b = 1 is not literally an instance of (MIX-intro) with (GLB-Σ).** It has a weaker premise, so on paper it is a stronger rule. Two ways to state it:
> - with Y and b : (⟦D¹⟧, Y ▸ ⟦D¹⟧) generic. This is an instance, and it is what §2 of the derivation proves;
> - with b = 1, after deriving the rest. Put n := α ∘ (a, 1), a map X ⊗ I ⊗ I → Z. If its square is `inv`, then n factors through X ⊗ (I × I). Every α ∘ (a, b) then factors through X ⊗ (I ⊗ Y → I × I), and both components of its square are collapsed, so it is `inv`. This needs the fact that I ⊗ I with its square inverted is I × I, as a kernel statement with X on the left. I did not look for its derivation.
>
> Use the first form.

> **G2. The uniqueness claim.** For a mono J → A that receives all globes, the note repeats §2 of the derivation. The premise there tests every a : X ⊗ I → A with X := U ⊗ 𝔻_n, and this is a map out of a cylinder, not out of a globe. In §2 it lifts by (FF), which such a mono need not have. For a numeral n one can paste the cylinder from globes. For the generic n of (GLB) that is an induction that is not written. In the models the claim is true. Say "in the models", or restrict (GLB) further to a = x ∘ q_{n,1} with x a globe. The soundness proof allows that restriction.

> **G3. The finite form on the right does not remove 𝔻 by the present method.** GT′ at k = 1 would have to treat a cell (X, ⟦D²⟧, ΣC ⊗ U′ ▸ S) for an arbitrary C. A suspension can also be formed from I ⊗ C, which puts the new I next to the slot. Then Lemma 1's step reduces it to a cell (X ⊗ I, ⟦D²⟧, C ⊗ U′ ▸ S). C is arbitrary, so this is the statement for all right parameters again, and there is no base case. With 𝔻_n there is one, because n goes down. This is an obstruction to that proof and not a proof that 𝔻 is needed.

**For the spec.** Keep (GLB) as it is, since (OBJ-gap) uses it. Add one line: the derivation of (EQ-pt) uses (GLB-Σ) only, on the left, at W = ⟦D¹⟧.

## 2. (tr-lift′)

**The equivalence.** I checked it from the statements in spec §9.2, not from the other check.
- *(⇒)* v : tr_c ∘ s ⇒ T fills θ, and v′ : T ⇒ tr_c ∘ s fills λ through θ, at T′ := tr_c ∘ s. Then (v ∘ v′) ∘ θ ≅ θ and (v′ ∘ v) ∘ λ ≅ λ. LIFT₁ at θ and at λ gives cells v ∘ v′ ⇒ 1 and v′ ∘ v ⇒ 1, `inv` by (LIFT-inv). ✓
- *(⇐)* R_{θ,T′} is R_{λ,T′} after precomposition with the `inv` v, at every level. ✓
- λ_c ▹ s is distinguished for every s : W → c₀*E, as (tr-mark) with restriction gives. ✓
- The dual, for v = −, is the D-image, with the fillers reversed. ✓

With it the block reads as the usual definition: (FIB-tr) gives a lift λ_c, (tr-mark) says that it is distinguished, and (tr-lift′) says that distinguished families are cocartesian. **I agree with replacing the pair by it.**

> **T1. The mark becomes evidence.** Under (tr-cc) the filler of a distinguished cell is `inv` by a clause. Under (tr-lift′) it is `inv` by a derivation that uses two more fillers. (tr-ps), (tr-nat), (tr-comp) and (tr-map) then conclude by evidence. Where spec §9.2 or a decision procedure reads `inv` on these fillers as a bare judgment, it must take the evidence. Every rule with an `inv` premise accepts evidence, so this is wording and no loss.

> **T2. The evidence for `dist` now feeds a cell.** (tr-cc) took `dist` evidence and gave a mark. (tr-lift′) takes it and gives a filler, fill(θ; e; T′, φ). So the condition used for other formers with evidence premises is needed: e is complete, with no corecursive instance of a cyclic certificate inside it. Its canonicity row has e among the data. `dist` is a property, so the fillers for two choices of e agree up to an `inv` cell.

> **T3.** (tr-nat) already follows from (tr-lift) alone. λ_c restricted along h : B′ → B lifts the same cells as λ_{c ▹ h}, since a cell over B′ into h*c₁*E is a cell over B into c₁*E whose image in B′ is constant. So (tr-cc) is really used for (tr-ps), for (tr-map) and over ⊤.

**The split into three clauses** in §2 of the note: the table is right. In the derivation of (EQ-pt), (tr-cc) is used in §1.1 (the ⊤ clause), in §4 for i and in §5 for the free family (both are (tr-map)). (tr-ps) is not used. So the split is also enough there. I prefer (tr-lift′), for the note's reason: it is one clause and states the assumption.

**Over ⊤.** At X = ⊤ and c = 1, λ = 1 and the filler of θ is θ. So (tr-cc) says that a family that is `inv` at points and has `dist` naturality is `inv`. That is point detection, as the note says.

## 3. (FIB-tr)

- *The reduction.* c : B ⊗ I → X is ev_X ∘ (ĉ ⊗ I), and ev₀*E is the lax comma p ↓ X. So tr and λ at ev_X are a map p ↓ X → [⟦D¹⟧, E], and pulling back along ĉ gives tr_c, λ_c and (tr-lift), by T3. ✓
- *A lax ℓ in `cocart`.* At p_E : E → ΣW its component along φ is a map W → J over W. That is the section to be found, so the present proof could not supply it. ✓
- *The example* s : ⊤ → ΣM in modules over (ℤ, ≤): transport along M ⊗ I → ΣM would be a map M → ∅. ✓ Pseudo arrows from s to t do not exist, so (CF-1) holds.

## 4. The list of assumptions

The note lists (GLB), (tr-cc), (FIB-tr), and (FULL-mark) at points with (G-abs). I agree for detection by *points and globes*. (DESC-cc) should be named beside them. It says that a map of fibrations over a glued base is cocartesian when it is so on the pieces. That is detection along a cover and not at points, but it is also a primitive rule that recognises a property from less data.

## 5. Items

| Item | Owner |
|---|---|
| G1, G2, the (DESC-cc) sentence: wording in `detection-rules.md`; G3 for the open item on GT′ | "Check the strict inner interchange proof" (author) |
| (tr-lift′) in the spec and the sheet, with T1 and T2; the line on (GLB-Σ) | "Rewrite the kernel summary sheet" |
| The canonicity row for (tr-lift′), with the evidence among the data | "Prove the whole kernel sound" |
