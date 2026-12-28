# Check of Corollary 13a (V-functors) of `last-literature-rows.md` §5

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 3844). By hand, argument level, against Proposition 13 there, Theorems C and E of `segal-families-by-modules.md`, and the definition E18 of `remaining-literature-rows.md` §7 (V a monoidal (∞,1)-category, Gepner–Haugseng). Follows P13-4 of `last-literature-rows-s5-check-2026-12-23.md`.*

## 0. Verdict

**Corollary 13a holds.** It answers P13-4. Proposition 13 was about the groupoid of V-categories, and the V-functors were cells over Δᵒᵖ, which Theorem E did not cover. The corollary takes them in without Theorem E at vertices S × {0, 1}. It replaces V by V^I, so a V-functor becomes an object of the groupoid of V^I-categories. Two points should be written in (C13-1, C13-2). Neither changes the statement.

## 1. The proof, step by step

- *The object of arrows.* The object over Δᵒᵖ with fibres Fun(I, V^⊗_{[n]}) is the vertical cotensor Δᵒᵖ ×_{[I, Δᵒᵖ]} [I, V^⊗], a finite limit of the kernel (the same form as in `archive/rocq-desc-plan.md`, D2). Maps into it over Δᵒᵖ are cells over Δᵒᵖ, by the property of the cotensor. V is (∞,1), so the lax cotensor is the ordinary one. Its transports are taken at each end, and an arrow of it is a lift iff it is one at both ends. This is the usual fact for the arrows of a cocartesian family (Lurie, HTT 3.1.2.1). The fibre over [n] is Fun(I, V)ⁿ, since [I, –] keeps products. So it is (V^I)^⊗ with the tensor at each end. This holds.
- *Which maps are V^I-categories.* A map Δᵒᵖ_S → (V^I)^⊗ keeps lifts of inert arrows iff both ends do, by the fact above. So the groupoid of V^I-categories with objects S is the groupoid of triples (C, D, a V-functor C → D that is the identity on S). This is the groupoid of arrows of the category of V-categories with objects S, which is what P13-4 asked for.
- *Prop 13 at V^I.* This needs only that V^I is a monoidal (∞,1)-category, as a covariant Segal family over Δᵒᵖ. That was shown in the first point. The ends: ev₀, ev₁ : V^I → V are monoidal, so they give 𝕍^I → 𝕍. The identification of Proposition 13 commutes with them, because its step 4 is F ↦ F · L and restriction to Env, and both commute with composition on the side of V^⊗. So "with ends F_C and F_D" is right. (C13-2: this line is not in the note.)
- *Over s : S → S′.* Δᵒᵖ_s keeps lifts and the active/inert factorisation, so it gives E_S → E_{S′} and Env_S → Env_{S′}. It commutes with the reflection L, since s commutes with ι_!, so the units go to units. So it keeps the transports of Env, which are L of those of E. By Theorem E, with target L_{S′} and with N(L_{S′}) over S′ being Env_{S′} (Theorem C), this is a functor L_s. I checked that restriction along s is composition with L_s on G, before Env: (G_{C′} ∘ E_s)(w, α) = α_! C′(s w) = α_!(s\*C′)(w) = G_{s\*C′}(w, α). Restricting to Env then gives F_{s\*C′} = F_{C′} ∘ L_s, because Theorem E is natural in the source. (C13-2: say so.)
- *Chains, and composites.* For [n] the proof is the same. "So also their composites" needs one more step (C13-1). (V^{[2]})^⊗ is (V^I)^⊗ ×_{V^⊗} (V^I)^⊗, because Fun([2], V) = Fun(I, V) ×_V Fun(I, V). V^{[2]}-categories with objects S are then pairs of V^I-categories that agree at the middle end, since maps into a pullback form a pullback and the inert condition is checked at each end. So a composable pair has a chain of length 2 that is unique up to a contractible choice, and the composite is its restriction along d₁ : I → [2]. Over s and t, compose C → s\*C′ with s\*(C′ → t\*C″), which is restriction along Δᵒᵖ_s on (V^I)^⊗. This holds, but the pullback should be stated.

## 2. Items

| Item | Owner |
|---|---|
| C13-1: state (V^{[2]})^⊗ = (V^I)^⊗ ×_{V^⊗} (V^I)^⊗ and that V-categories keep this pullback, which gives composites | "List wanted results from the literature" (author) |
| C13-2: the two naturality lines (Proposition 13 in V, and Theorem E in the source) | the author |
