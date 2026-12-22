# Check of the lemma "base change along any map" (groupoid-core §1.16)

*Thread "Extend classifiers and fibration colimits", 2026-12-22, ledger S64(c⁗)(ix). Subject: the lemma in `groupoid-core.md` §1.16 as merged in PR 1889, judged at argument level under the bare criterion CF-L (CF-1, CF-hom, CF-wh), independently of the response. The follow-up itself is checked by "Check the DJ over L derivation".*

**Verdict: the proof fails at step 2, and the obvious repair fails at step 3.** Inputs 1 and 2 are correct; input 3 is false whenever Y has a non-invertible cell in dimension ≥ 2. The statement itself holds in the ambient (sequential colimits commute with pullbacks in (∞,ω)-categories, since filtered colimits are exact there), but that is the semantic fact the lemma was meant to derive in the kernel.

## 1. The three inputs

| Input | Verdict |
|---|---|
| DJ_L at a generalised element: x ↓ Y = Z ×_Y [D¹, Y] → Y (codomain) is cocartesian, so E = x ↓ t → T is, by DESC-pb | **correct** (free cocartesian fibration on x : Z → Y) |
| A full restriction of a cocartesian fibration closed under transport is cocartesian under CF-L | **correct.** Lifts of 1-cells stay inside by closure; homs are those of E, so CF-hom and CF-wh are inherited |
| U, the full restriction of E on objects (z, τ, f) with f invertible, is the pseudo pullback Z ×_Y T | **false in general** (§2) |

## 2. Why U is not the pseudo pullback

A 1-cell of E from (z, τ, f) to (z′, τ′, f′) is (u : z → z′, v : τ → τ′, a 2-cell f′ ∘ x u ⇒ t v ∘ f). FULL restricts objects only, so U keeps every such square, invertible or not. The pseudo pullback asks for an invertible square, and likewise in every dimension above. Invertibility of f, f′ and of t v does not make the square invertible: it is a cell x u ⇒ f′⁻¹ ∘ t v ∘ f of the hom of Y, which is arbitrary.

*Counterexample.* Let Y = Σ²ℕ: one object ∗, only the identity 1-cell, and endo-2-cells of 1_∗ the free monoid ℕ (no higher cells). Take Z = Y with x = 1, and T = ⊤ → Y at ∗; t inverts every 1-cell of T, so the hypothesis holds. Then:
- E has one object (z = τ = ∗, f = 1_∗), invertible, so U = E;
- the endomorphisms of that object in U are the 2-cells 1_∗ ⇒ 1_∗, that is ℕ, so U ≃ Σℕ;
- the pseudo pullback Y ×_Y ⊤ is the pseudo fibre of the identity, which is contractible.

So U ≄ Z ×_Y T. Here Q is trivial (take X → N × Y constant at ⊤), so c_Z holds, and the failure is in the proof, not the conclusion. Step 4 then gives U ≃ Q(U ×_T X), a base change for the "lax comma with invertible objects", not c_Z.

## 3. The repair by restricting the squares

Replace U by the wide restriction U′ ⊆ U whose squares are invertible in every dimension (SUB on U at levels ≥ 1 of the square data). U′ is the pseudo pullback, and the cocartesian lifts of E (squares filled by identities) lie in it. But U′ → T is not cocartesian under CF-hom in general. In the example above with Z = ⊤ instead (x : ⊤ → Y at ∗, T = Y = Σ²ℕ, t = 1, which inverts every 1-cell), U′ ≃ ⊤ ×_Y Y, the pseudo slice, which is contractible. Its map to T = Σ²ℕ has hom map ⊤ → Σℕ, and this has no cartesian lift of a 1-cell n ≠ 0 of Σℕ, since the only arrow of ⊤ lies over 0. So DESC-univ does not apply to U′.

The hypothesis "t inverts every 1-cell" controls the transport in E, but the obstruction sits in the cells of Y that x hits, which the hypothesis does not see. Strengthening it to "t inverts every cell of every dimension" does not help either: the first counterexample has T = ⊤.

## 4. Consequences

- The lemma, and its extension to V → [S, Y], are **not established**. (C-ker) at every cut and (C-bd) at cut one go back to depending on c_Z at Z = X, T and the two objects of `-grid` §4.
- What the proof does give is base change for the full restriction U (the lax comma with invertible objects). A route that uses it needs c_Z only where U and the pseudo pullback agree, for instance when the relevant homs of Y are groupoidal above the cut. Whether the follow-up's Z have that property was not checked here.
- §1.16's fallback ("If the lemma fails, the coordinator's form applies instead: the two comparisons at every cut") is the applicable branch.

## 5. Owner

Repair or replacement of the lemma, and the round-6 decision in §1.16: "Get the groupoid core by comprehension".
