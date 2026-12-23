# Reading of §3 of `reviews/cocart-as-comma-algebras-check-2026-12-23.md`: the repaired condition

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. GH means Gepner–Heine (arXiv:2607.18418), read only through the statements that the check cites.*

## Verdict

**The repair holds.** All four claims are right:
1. (α, a, Inv(α·ρ)) is a property.
2. In dimensions 1 and 2 it is equivalent to being a cocartesian fibration.
3. Maps h satisfy Inv(c_h) exactly when they preserve transport.
4. At the point, the old data have ℤ many structures and the new data have one.

**"In every dimension" is right in outline, with one step that has to be written out (G1).** I give the identification that makes the step precise. Two justifications should be corrected (m1, m2), but neither changes a statement. **No errors to send.**

## 1. The point

Take X = ⊤. Then T = 1 and η = μ = 1.
- *Old data.* (α, a) is contractible. Given it, σ : αα ≅ α ranges over Aut(1_E). For E = Bℤ, Map(Bℤ, Bℤ) at the identity component is ≃ S¹, so Aut(1_E) is its loop space ℤ, which is discrete. An isomorphism of structures over 1_E is a c : α ≅ α with a′c = a, so c is forced, and it then forces σ′ = σ. **So there are ℤ many inequivalent structures. Confirmed.** In general the count is Ω(Map(E, E), 1_E), the centre, so any E with a non-trivial centre will do.
- *New data.* ρ is built from a, and here ρ = a⁻¹ : 1 ⇒ α. So α·ρ : α ⇒ αα is invertible, because α ≅ 1. Inv of an invertible cell is contractible: Inv(t) = (c : a ≡ b, d : |c| ≡ t) with ≡ ≃ the core. **So there is one structure. Confirmed.**

## 2. Property

The data space is Σ_{α : Env E → E over X} (αη ≅ 1) × Inv(α·ρ).
- *Inv(α·ρ) is a proposition.* Right.
- *(α, a) is unique once the data exist.* The data make p a fibration, by (⇐). The note then argues that α is a cocartesian functor, so that (α, a) is a point of the fibre over 1_E of the equivalence η* : Fun^cocart_X(Env E, E) ≃ Fun_X(E, E) (GH 4.5.6), and that fibre is contractible. Right. Being cocartesian is a property of a functor, so the data space is that contractible fibre times an inhabited proposition.
- **m1.** The step "α preserves cocartesian cells: ℓ_{gf} = α(1, g, 1) ∘ ℓ_f" is right, but only because in (⇐) the lifts are *defined* as ℓ_f := α(1_e, f, 1) ∘ a⁻¹, and (⇐) proves those lifts cocartesian. With that definition the equation is functoriality of α, and cancellation gives that α(1, g, 1) is cocartesian. The cocartesian 1-cells of Env E are the (u, g, φ) with u and φ invertible, and α sends the (u, 1, φ) part to an invertible cell. The note should say where ℓ_f comes from. As written it reads as if ℓ were the given lifts of a fibration.

## 3. Maps

c_h := α′ · Th · ρ. At (e, f), its component is α′(hℓ_f, 1, 1) : α′(he, f) → α′(h f_!e, 1). Up to a′, this is the comparison f_!(he) → h(f_!e) induced by hℓ_f through the cocartesian ℓ′_f. It is invertible iff hℓ_f is cocartesian. The naturality cells of c_h are the same statement on homs, one variance down. So Inv(c_h) holds iff h preserves cocartesian cells at every level, that is, iff h preserves transport. At h = 1 this is α·ρ. **Right**, and it is a property.

## 4. Every dimension

- **m2 (fibration ⇒ data).** "α·ρ is invertible by the statement on maps" cites the wrong cell. The statement on maps at h = α gives Inv(α ∘ Tα · ρ_{Env E}), not Inv(α·ρ_E). The claim is still true, and directly: for the counit, α(e, f) = f_!e, and α(ℓ_f, 1, 1) is the factorization of ℓ_f through ℓ_f, which is an identity. The naturality cells are identities in the same way, at each hom. Replace the citation by this computation.
- **G1 (data ⇒ fibration: the homs).** The note says that ρ's naturality cells at pairs (ηe, ηe′) are the ρ of the hom map with the opposite variance, and that this was not written out above 2-cells. It follows from one identification, which should be stated:

  > Hom_{Env E}(ηe, ηe′) = {(u, h, ψ : h ⇒ pu)} is **Env^cart of the hom map** p_{e,e′} : E(e, e′) → X(pe, pe′). That is, the free *cartesian* fibration, X(pe, pe′)↓p_{e,e′}, with the arrow going *into* p(u).

  Under it, the naturality cell κ_s of ρ at s = (u, h, ψ) has type α(s) ⇒ u, once ℓ_1 ≅ 1. That is the cartesian ρ of the hom: it goes from ηα to the projection, which is the opposite variance. α restricted to homs is the hom algebra, and a restricts as well. **Inv(α·ρ) contains these cells**, because invertibility of a lax cell in the ω-sense includes invertibility of its naturality cells at every level. So the condition passes to homs with the variance flipped, and the recursion alternates between the cocartesian and the cartesian formulas. That alternation is (CF-hom) and Abellán–Haugseng–Martini's (0,1)-variance.

  What is left to write is only that the kernel's ρ, built from the connection square [⟦D¹⟧, X] → [⟦D¹⟧ ⊗ ⟦D¹⟧, X], restricts on homs to the connection of the next level, with the dual orientation. This is a statement about homs of the Gray cylinder. I believe it is routine but I have not written it either. **It is the one step on which "every dimension" rests.**

## 5. Where to send it

There are no errors. m1 and m2 are justifications to correct, and G1 is a step to write out. All three belong to the author ("Find unbiased rules for the kernel"). "Settle the kernel mark judgment" can use the condition (α, a, Inv(α·ρ)) and Inv(c_h) as finite transport data now, conditional on G1.
