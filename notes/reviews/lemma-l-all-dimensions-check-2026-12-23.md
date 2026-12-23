# Check of `lemma-l-all-dimensions.md`: C2 for every second factor

*2026-12-23, ledger S59, E32 (3). By "Check the strict inner interchange proof", at the coordinator's request. By hand, argument level. The citations were read in the papers.*

**Verdict: the theorem holds, as a theorem about the models. It does not by itself make (DESC-univ) derivable in the kernel (P4).**

| Asked | Answer |
|---|---|
| Exponentiability, GHC (arXiv:2608.02592) Thm 4.7.3 | As cited: "Every cocartesian fibration is exponentiable", where base change ∞Cat_{/S} → ∞Cat_{/T} preserves **all** small colimits. Step 3 uses it at the diagram i ↦ (B ⊗ K_i → B) over B, with base change along E → B. No finiteness and no condition on the K_i is needed. A second source: Loubaton, arXiv:2406.05425, Thm 3.2.3.15 |
| Cube density | Right, but not needed (P3) |
| §§3 and 9.6 need no fullness on lax cells | Right (§2) |

## 1. Precisions

**P1. "Vertical" should mean: over the identity of an object.** Step 1 says that a cell of E_K over an identity of B ⊗ K is (1_{(b,k)}, w). That covers identities of objects only. A cell over the identity of a longer cell σ is (1_σ, w), which is not of that form. It is enough to use objects, because a vertical cell over 1_f is a cell of the fibre over the target of f, composed with a lift of f. So:
- define V(K) with w in a fibre E_b;
- C2(D¹) inverts the same cells with either definition, up to composites, and then (F1) and (F2) apply.

Objects of B ⊗ K are pairs of objects, so Step 1 then holds as written.

**P2. The coinductive model.** §4 says that completion preserves "finite limits of the shapes used". That needs a reason, because P(K) is a pullback, and B ⊗ K has to be completed first. The reason: let A → LA be a completion, and E → LA cocartesian. A → LA is built by collapsing coinductive equivalences Ẽ → ⊤. Over Ẽ the family E is constant, Ẽ × F, since Ẽ → LA factors through a point. Base change preserves the colimit, by exponentiability, and Ẽ × F → F is inverted by completion, which preserves products. So the completion of A ×_{LA} E is E, up to the completion of E.

**P3. A shorter Step 4.** Globes come from Steps 1 and 3 without cubes, since Dⁿ⁺¹ is the pushout of Dⁿ ⊗ D¹ along Dⁿ ⊗ ∂D¹ → ∂D¹. Every K is an iterated colimit of globes. So the class of K with C2(K) contains everything, and Campion's theorem is not used. For (L), K = Dᵈ⁻¹ takes finitely many pushouts.

**P4. What it does for the kernel.** (L) is now a fact about the models. `kernel-shortcuts.md` §4.1 asks for more: form A drops (DESC-univ) if (L) is *derived from the rules*. The induction of P3 could be such a derivation:
- it needs exponentiability only along pushouts, of index dimension 1. There §3 of that note derives (DESC-univ) from form A, so there is no circle;
- the step – ⊗ D¹ is an adjunction, and localisations are BREP terms;
- **what is missing is C2(D¹) from the rules.** `dj-over-l.md` §16.5 has it at citation level (the cone collage over Dᵏ).

So "(DESC-univ) is derivable" is reduced to C2(⟦D¹⟧) in the kernel.

## 2. The uses

*`kernel-shortcuts.md` §3, steps 1 and 4.* At μ = all, the component of a cocone at v is an `inv` cell between r_x ∘ pr and r_y ∘ E_v ∘ c_v, both out of E_x ⊗ Dᵈ⁻¹. Both ends factor through c_v. Restriction along a localisation is a monomorphism on spaces of maps, so it is fully faithful on `inv` cells. So the component descends to P_v, uniquely. The faces are prescribed on E_x ⊗ ∂Dᵈ⁻¹, and C2(∂Dᵈ⁻¹) gives the same there, so the statement holds relative to the faces.

*`dj-over-l.md` §9.6, higher cells.* The k-cells are lax, E ⊗ Dᵏ → E′. But the *comparison at v* is an `inv` cell between maps out of E_x ⊗ Dᵈ⁻¹ ⊗ Dᵏ, and c_v ⊗ Dᵏ is a localisation by (L-inv). So the same argument applies. No lax cell with ends through P_v has to be factored.

This rests on μ = all. At a partial μ the comparison at an unmarked v is lax, and the argument does not apply. The rules do not use it there.

## 3. The three points of its §5

1. *Step 1:* holds with P1.
2. *Step 3:* holds. A localisation is a pushout of ∐ Dⁿ → ∐ Dⁿ_inv, and pushouts commute with colimits. V(K) need not be described for a colimit K, by (F1) and (F2).
3. *C2(D¹) over B ⊗ ◻ⁿ:* the reduction to globes in §16.5 uses only that the base is a colimit of globes, with exponentiability. So it holds over every base.

*Not checked here:* C2(D¹) over globes, which rests on Loubaton Ex. 4.2.3.12 and Prop. 3.1.3.2 and has its own check.

## 4. The version of PR 2610 (any base, and the sign −)

**Both additions hold.**
- *Any base.* The reduction of C2(D¹) to globes uses that the base is a colimit of globes, that – ⊗ D¹ preserves colimits, and that base change along E → B does. The last is exponentiability, for every small colimit. So no finiteness is needed, as §1 above already found. §1 and Step 1 of the note still say "finite". That wording can go.
- *The sign −.* coop is an involution of the ambient. op and co each reverse the order of ⊗, so coop keeps it. It preserves colimits, pullbacks and localisations, it sends globes to globes, and it exchanges cocartesian and cartesian fibrations. So C2(K) for a cartesian p is the image of C2(K^coop) for p^coop, with the same factor order. The kernel's D reverses all cells of positive dimension inside an object, so on objects it is coop, and this is the form that the rules at v = − need.

What it does not give: a derivation of (DESC-univ) in the kernel (P4), at either sign. In the kernel the B_v are arbitrary objects, so a derivation there has to reduce in the *second* factor only, as P3 does, and take C2(⟦D¹⟧) over an arbitrary base as its input.
