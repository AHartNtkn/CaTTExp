# The fibred homs of a double comma, for the ambient (COLL)

*2026-12-22, ledger S90. Owner "Get the groupoid core by comprehension". In-house, argument level.

> **Checked 2026-12-22 (`reviews/cores-r6-partial-answer-check-2026-12-22.md` §1A, PR 2342): correct with one fix, applied below.** The legs **alternate**, they do not recur unchanged. With the response's orientation (comparison b p ⇒ p′ a), the hom of a double comma D is the *mirror* double comma D^∨, and the hom of D^∨ is D, so the period is 2. The orientation first written here (θ : a′∘σ ⇒ τ∘a) gave the wrong variance: D → L is cartesian, so by item 7's (CF-hom) its fibred homs over Hom_L must be cocartesian. So Lemma H is stated for D and D^∨, and Proposition P runs over both, with the level-1 check for D^∨ the same whiskering with the cells reversed. Precisions: (i) ν′ is ν on homs whiskered by a and b′, so that it lies over p′; (ii) E restricted to homs is E′ by a bimodule coherence, stated and not argued here. The review also gives a second, orientation-free proof (Lemma C there: a map of lax commas induced by a cospan morphism preserves the universal cells over a leg at every level when its comparison on that leg is invertible), which is the one to cite; this note is the computation specific to D.

*Original text, with the corrections marked:* This closes C1–C2 of `reviews/cores-r6-partial-answer-check-2026-12-22.md` (the higher-level preservation in §2 of `conjectures/outbox/invertibility-cores-exactness-r6-collage.md`). Ambient: the coinductive ω-categories with the Gray tensor, lax cotensor [I, –], I = ⟦D¹⟧.*

## 0. Result

C1 asks for an induction that the response asserts ("the same calculation one hom lower"). The induction runs once the statement is put in a form that is closed under taking fibred homs. The form is a **general double comma**, with arbitrary functors on the two sides, not only identities.
- Lemma H: the hom of a general double comma between two of its points is again a general double comma, of hom-level data, with the same pattern of legs.
- Proposition P: the "second free extension" map preserves the source lifts at every level. Its level-1 case is the response's own check, which only whiskers. Lemma H gives the step from level j to level j + 1.
- C2 is the same induction for D(K) → H(FK).

The freeness statement (3) of the response is used only at the top level, where the side functors are identities. The induction does not need freeness at hom level. It needs only preservation, and preservation is the statement that iterates.

## 1. General double commas

Fix functors φ : L → A, ψ : R → B and p = (p₀, p₁) : K → A × B. Define
```
D(φ, p, ψ) := L ×_A [I, A] ×_A K ×_B [I, B] ×_B R
```
The pullbacks are pseudo, along φ, the source and target of [I, A], p₀, p₁, the source and target of [I, B], and ψ. A point is (l, k, r, a : φl → p₀k, b : p₁k → ψr). The response's D(K) is the case A = L, B = R, φ = ψ = 1, with p = (x, y) through O.

**The hom of [I, A].** Between points a : s → t and a′ : s′ → t′ of the lax cotensor, Hom_{[I, A]}(a, a′) is the object of triples (σ : s → s′, τ : t → t′, θ : a′ ∘ σ ⇒ τ ∘ a). This is the lax square, and it is item 7's (CF-hom) for [I, A] → A × A. It is the same as the lax comma
```
Hom_A(s, s′) ×_{Hom_A(s, t′)} [I, Hom_A(s, t′)] ×_{Hom_A(s, t′)} Hom_A(t, t′)
```
along a′ ∘ – and – ∘ a. The orientation of θ is fixed by the lax cotensor. **[Corrected: the response's orientation is the opposite, θ : τ ∘ a ⇒ a′ ∘ σ, and under it the hom is the mirror double comma D^∨, below. Reversing θ does change the variance.]**

## 2. Lemma H (homs of a double comma)

**Lemma H.** Let d = (l, k, r, a, b) and d′ = (l′, k′, r′, a′, b′) be points of D := D(φ, p, ψ). Then
```
Hom_D(d, d′) ≃ D(φ′, p′, ψ′)
```
where
- L′ := Hom_L(l, l′), A′ := Hom_A(φl, p₀k′), φ′(u) := a′ ∘ φu;
- K′ := Hom_K(k, k′), p′₀(κ) := p₀κ ∘ a ∈ A′, and p′₁(κ) := b′ ∘ p₁κ ∈ B′ := Hom_B(p₁k, ψr′);
- R′ := Hom_R(r, r′), ψ′(w) := ψw ∘ b.

The first comma of D′ consists of cells φ′u ⇒ p′₀κ, that is a′ ∘ φu ⇒ p₀κ ∘ a. The second consists of cells p′₁κ ⇒ ψ′w, that is b′ ∘ p₁κ ⇒ ψw ∘ b. **[Corrected: with the response's orientation the cells are p′₀κ ⇒ φ′u and ψ′w ⇒ p′₁κ, so Hom_D(d, d′) is the mirror double comma D^∨(φ′, p′, ψ′), whose cells go the other way. The hom of D^∨ is again D, so the pattern alternates with period 2.]**

*Proof.* Homs of a pseudo pullback are the pseudo pullback of the homs, since Hom(–, –) is a limit and preserves limits in each variable. The homs of L, K, R are as given. The homs of the two cotensors are §1's lax squares. Pull them back:
- In the first factor, σ = φu and τ = p₀κ, and θ₁ : a′ ∘ φu ⇒ p₀κ ∘ a, which is a point of [I, A′] from φ′u to p′₀κ.
- In the second factor, σ = p₁κ and τ = ψw, and θ₂ : b′ ∘ p₁κ ⇒ ψw ∘ b, which is a point of [I, B′] from p′₁κ to ψ′w.

The pullback over the homs of A and B is the pullback over A′ and B′ in the definition of D′. The pseudo pullback's cells are the comparison cells, which are invertible, so they do not change the pattern. ∎

*Remark.* Even when K lies over a groupoid O, as in the response, K′ need not lie over a groupoid. That is why the statement has to allow an arbitrary p. Lemma H is the first place where the general form is needed.

## 3. Lifts and the extension map

**The two lift structures on D.** The source projection D → L is cartesian, by precomposition on a. The target projection D → R is cocartesian, by postcomposition on b. These are the response's lift classes.
- A **source lift** at level 1 is an arrow of D whose components on K and R are invertible and whose θ₂ is invertible.
- At level j + 1, a source lift is a cell of D whose image in the fibred hom Hom_D(d, d′) is a source lift at level j, for D′ of Lemma H.

This is how the response defines preservation "through the entire hom tower", and Lemma H makes the definition recursive.

**The extension map.** Let N be a bimodule into A × B, with crossing object H(N) and its lift structures, and fix ν : K → H(N) over p. The second free extension is
```
E : D(φ, p, ψ) → H(N)|_{φ, ψ},    (l, k, r, a, b) ↦ ψ(b)_! a^* ν(k)
```
that is, ν(k) acted on by a and b.

**Proposition P.** E preserves source lifts at every level j ≥ 1. Dually, it preserves target lifts at every level.

*Proof,* by induction on j, for all data (φ, p, ψ, N, ν) at once and **for both D and D^∨** (corrected).
- *j = 1.* This is the response's check (§2 there); for D^∨ it is the same whiskering with the cells reversed. Its argument whiskers comparisons by the actions and uses the interchange of the two actions. It uses no property of φ and ψ, so it holds for the general form. If a source lift has invertible components on K and R and invertible θ₂, its image has an invertible change on the right action and an invertible principal filler.
- *j → j + 1.* By Lemma H, the fibred hom of D between d and d′ is D′ = D^∨(φ′, p′, ψ′), and that of D^∨ is a D. The fibred hom of H(N) between E d and E d′ is again a crossing object H(N′), for the hom-level bimodule N′. These are the homs of the bimodule N between the actions, which is the response's "relative hom calculation for commas". On these homs, E restricts to the extension map E′ for (φ′, p′, ψ′, N′, ν′), where ν′ is ν on homs whiskered by a and b′, so that it lies over p′. By definition, a source lift at level j + 1 is a level-j source lift of D′. E′ preserves it, by the hypothesis at j for the data (φ′, …). ∎

**What has to be checked in the step.** The restriction of E to homs is E′. Both send (u, κ, w, θ₁, θ₂) to the action of θ₁ and θ₂ on ν(κ). The left action of N′ is by whiskering with a′ ∘ φ(–), and the right action by whiskering with ψ(–) ∘ b, which are φ′ and ψ′. This is functoriality of the two actions on homs, which is a coherence of the bimodule.

## 4. C2: D(K) → H(FK)

The comparison D(K) → H(FK) is E at N := FK and ν the unit. So Proposition P gives preservation at every level. Equivalence on fibres at fixed poles is the response's homotopy-sum computation. Two applications of detection give the equivalence. This is the response's argument, with the levels now covered.

## 5. Status and what is cited

- *Argued here:* Lemma H, and the induction of Proposition P.
- *Taken from the response, checked in outline:* the level-1 check, the free mapping property (3) at the top level, and the resolution of §3 there.
- *Taken from the ambient:* homs of pseudo pullbacks, the lax square as the hom of [I, A], and the homs of a bimodule's crossing object as crossing objects of hom-level bimodules. The last is Haugseng's Δ^op_{/[1]} bimodules, applied to the enriched homs, as the review suggests.
- *Checked* (PR 2342), with the fix above. §2 of the collage answer is then a proof in every dimension, and can be cited in `collage-rule.md` §2 as a second soundness route, preferably through the review's Lemma C.
