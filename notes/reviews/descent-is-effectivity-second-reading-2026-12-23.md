# Second reading of `descent-is-effectivity.md`, §§1 to 3

*2026-12-23, "Ask researchers for the smallest kernel", at the coordinator's request. Independent of `descent-is-effectivity-check-2026-12-23.md`: I redid §§1 to 3 before opening it. I had been trying to prove the same statement and had not succeeded. Argument level. I = ⟦D¹⟧, [2] = ⟦[2]⟧ with vertices 0, 1, 2. §§4 to 8 are not covered, except for one remark on §8.*

## Verdict

**Lemma 1, Proposition 2 and Corollary 3 hold.** The last structure used is one the sheet allows. The argument goes through step by step in (∞,1)-categories with ×, and its conclusion is true there. So (universal) at → is a theorem. One remark on §8 (R-2).

## 1. Is Π(E, Z) allowed on the present sheet? Yes

Π(E, Z) = ∀(X; s : X → S, g : E ×_S X → Z).
- s has source X and target S over Γ. g has source N ×_P X with N := E and P := S, where E → S is a fibration over Γ and s is the earlier entry. This is the second form of a linear source (sheet §6). The target Z is over Γ. So it is a cone, and Γ displays the fibration data of E.
- *Arrows into it.* The clause for arrows into a limit covers cell entries with source X. g is an operation, and the sheet says that its cells are its values at the source W ⊗ ⟦Dᵏ⟧. So an arrow into Π(E, Z) over v : W ⊗ I → S is a map E ×_S (W ⊗ I) → Z. The proof uses exactly this and no more. It never needs E ×_S (W ⊗ I) to be a cylinder on something, which would be (C2).
- *Where the content comes from.* E ×_S – preserves the pushout W ⊗ [2] = (W ⊗ I) ⊔_W (W ⊗ I). That is (universal) at ≡, a theorem of the same source N ×_P X. No instance of (effective), and not (universal) at →, is used in §§1 and 2.

## 2. Lemma 1, both composites

Let E be cocartesian, w : b″ → b′ and v : b′ → b. Write E_u for E pulled back along u. A map out of E over the path (w, v) is a pair of maps on E_w and E_v that agree over b′. Restriction to the edge 0 → 2 is composition in Π(E, Z).
- *P(R(a)) ≡ a,* for a : E_{w;v} → Z ending at g. Transport E along the map of paths (w, v) → (w ; v, 1). On the first edge it is τ, on the second R_v, and on the long edge it is transport along a map I ⊗ I → S with identity sides and invertible fillers. By (coh) that is the identity. After it, a pulled back along the collapse of the second edge is the pair (τ ; a, R_v ; g). On the long edge this reads P(R(a)) ≡ a. ✓
- *R(P(u)) ≡ u,* for u : E_w → Z ending at v_! ; g. Transport along (w, 1) → (w, v). Followed by the pair (u, R_v ; g), it is u on the first edge. On the second it is transport from b′ to v̂ and on to b, so v_! ; g, constant. So it is u pulled back along the collapse, and on the long edge it is u. ✓

*A point that could look wrong.* For a generic arrow w the squares min and max at w have only directed fillers. The long edge above is still an identity, because a map out of I ⊗ I is given by its values on the generating square. The generic arrow never enters.

Proposition 2 is the case W = A, w = 1 over ι₀, v = the generating cell. ✓ The variance of Π and the end at which P(t) is glued agree.

## 3. Corollary 3 (R-1, the same point as D-1)

The canonical map can : L(t) → E and the equivalence φ : L(t) ≃ P(t) ≃ E agree. This should be tested on L(t), not on P(t): maps out of L(t) are given on E₁ and on the arrows m. On E₁ both are the inclusion. On m both are the lift e → t(e). For can this is the third clause of (effective). For φ it is that λ, restricted along E₀ ⊗ I → (A ⊗ I) ×_A E₀, is the lift. Indeed λ on the arrow (a, 0) → (a, 1) is transport along the square min, whose filler is invertible, and at its corner 0 it is an identity. ✓

## 4. The model: (∞,1)-categories with × for ⊗

All that §§1 and 2 use holds there: base change along a cocartesian fibration has a right adjoint, W × [2] is the pushout, and transport along squares with invertible fillers exists. The conclusion is that a cocartesian E over A × I is (I × E₀) ⊔_{E₀} E₁. That is true there, by straightening. §3 uses (effective), which fails there, so it is a proof from more rules than the model has. That is no contradiction, and its conclusion also holds there.

So this model shows that (effective) at → is needed, and says nothing against the proof.

## 5. Consequences

- The open question of `archive/universal-at-arrow-separation.md` §3 is answered: θ_w is invertible, since (universal) at → gives (H). No model separates (universal) at → from the other rules.
- My §2 of `universality-from-last-structures.md`, which said that nothing is gained at →, was wrong as a conclusion. It is corrected.
- **R-2, on §8.** "In Cat_ω with ×, (effective) holds at ≡ and fails at →" is meant to show that → does not follow from ≡. Cat_ω with × is no longer a model of the other rules, since (lift) at an arrow gives the lax square. Use (∞,1)-categories with × there. The conclusion stays.

| Item | Owner |
|---|---|
| R-2 into the note | "Verify the repaired inner interchange proof" |
