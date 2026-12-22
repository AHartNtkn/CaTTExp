# Independent check of (FIB-tr) in lift form (spec §9.2, kernel-soundness §43.5, row 47)

2026-12-22, thread "Check kernel derivations and research answers". By hand, at argument level. This follows the check of the first form (`fib-tr-check-2026-12-22.md`, PR 2019, gap G1). Ledger E25.

## Verdict

This review checks the rule as merged in PR 2028. It then re-checks it against the repaired premise of PR 2038 (spec §9.2 and §43.5 as they stand now), as both the author and the r7 reading asked.

1. **(tr-lift) is sound** for families over B ⊗ ⟦D¹⟧ (§1.2).
   **(tr-cc) with the pointwise premise of PR 2028 is unsound (H1, §1.3).** I found this independently. It is the same defect as the r7 reading §7, and **that reading's derivation of the collapse is correct**: its steps 4 and 5 turn a filler that is wrongly `inv` into "every 2-cell is `inv`".
   **The repair in PR 2038 is the one I reached, (tr-cc′), and it is sound.** λ_c's naturality cells are distinguished in the orientation that (tr-lift) needs: they are cartesian lifts in the hom fibrations, so every lax θ factors through λ_c (§1.2). A filler between distinguished lifts is `inv` (§1.3).
2. **The five derivations meet the stronger premise (§2).** That includes the pasting in (tr-comp): (CF-wh) covers both whiskerings it uses, and composites of cartesian lifts are cartesian.
   One wording fix stands in the current spec (H2): (tr-map) at k ≥ 2 is a LIFT₀ filler at the parameter c₀*E ⊗ ⟦D^{k−1}⟧. It is not LIFT_k at a fixed s and T. Its faces are joined to tr_c(∂u) by LIFT₁ cells, not equal to it.
3. **The claim that (tr-cell) is not derivable from the old four clauses is plausible but not proved (§3).** It is not load-bearing.
4. **Row 47 glues with the repaired rule, and G1 is closed (§4).**

## 1. Soundness

### 1.1 Setting

- After pulling back along c and π s, a 2-cell α : pr₀ s ⇒ pr₁ T over c ▹ π s is a map W ⊗ D¹ → E over the composite W ⊗ D¹ → B ⊗ D¹ → X.
- A cell v : tr_c s ⇒ T over B is a lax transformation into c₁*E whose projection to B is the identity of π s. So its naturality cells at the cells of W lie over identity cells of B. They are vertical, and they need not be invertible.
- R_{s,T}(v) = (pr₁ ▹ v) ∘ (λ_c ▹ s).

### 1.2 R_{s,T} is an equivalence

- **At points w.** α_w lies over c(π s w). λ_{s w} is cocartesian, so α_w factors through it, as α_w ≃ v_w ∘ λ_{s w}, with v_w vertical and unique up to contractible choice. This is (tr-mark) together with the definition of cocartesian.
- **At an arrow f : w → w′ of W.** Write N_f for λ_c's naturality cell at s(f). It lies over the mixed cell c(π s f) of X.
  - In the collage of τ = tr_c : E₀ → E₁ over B, the hom fibration from (0, e) to (1, e′) is classified by u ↦ E₁(u_!-transport of τ e, e′). A mixed cell over it acts by precomposition with τ's lax-naturality comparison u_! τ → τ u_!.
  - At the "u then jump" corner, λ ∘ (lift of u) is the identity of τ u_! e. At the "jump then u" corner, τ(lift) ∘ λ_e is the comparison.
  - So N_f is the cartesian lift of the mixed cell, in the hom fibration E(pr₀ s w, –) → X(…). That is §43.5's "hom fibrations' cartesian property", and it holds.
  - The naturality cell α_f decomposes as (v_{w′} ▹ N_f) ; (v_f ▹ λ_{s w}). Since N_f is cartesian, v_f exists and is unique given α_f and v_w, v_{w′}.
- **At higher cells of W.** The same argument holds one level up the alternating tower, where λ's naturality cell at a k-cell of W is the distinguished lift at that level. The induction is routine and stays at argument level.
- **Higher LIFT.** Cells between two such α over the same base cell are cells over identities of hom fibres. Those are the vertical cells, so R is fully faithful at every level.

**Conclusion.** (tr-lift) is sound. Together with (tr-mark), it is the collage's universal property, as claimed.

### 1.3 H1: (tr-cc) as stated is unsound

**Countermodel.**
- X = B = ⊤ and E = F, where F has a non-invertible 2-cell θ : g ⇒ h between arrows g, h : a → b.
- c = 1, so tr_c ≃ 1 and λ_c is invertible.
- W = ⟦D¹⟧, s = g and T = h.
- Let α : g ⇒ h be the lax transformation with components 1_a, 1_b and naturality cell θ.
- Its components at points are identities, hence cocartesian. Its filler v ≃ α has naturality cell θ, which is not invertible. So v is not `inv` in [⟦D¹⟧, F], against (tr-cc).

**Repair.** The repair below is the one PR 2038 applied.
- (tr-cc′): the LIFT₀ filler at α is `inv` when α's components at points are cocartesian **and α's naturality cell at every k-cell of W (k ≥ 1) is distinguished**, i.e. in the image of the CF-hom lift structure at its level (spec §9.2, "distinguished").
- **Soundness.** v_w is invertible. Then α_f and v_{w′} ▹ N_f are both cartesian lifts of the same cell with the same target, so v_f is invertible, and so on up the levels.
- *Orientation.* α_f and N_f lie over the same base cell, the naturality of c ▹ π s, so they point the same way. In a cocartesian fibration the hom fibrations are cartesian, and a 2-cell acts by precomposition with the comparison α_!. So N_f is a cartesian lift whose target is at the corner λ_{s w′} ∘ pr₀ s(f). A cell into v_{w′} ∘ (that corner) factors through v_{w′} ▹ N_f, because postcomposition preserves the precomposition form, and the rest is vertical at the source corner. That is the orientation (tr-lift) needs.
- Spec line 192 already says this for families: pointwise is not enough, which is the lesson of `Descent/DJCocartFamilies`. H1 is the same point over a lax c.

## 2. The five derivations, with (tr-cc′)

| Derivation | Candidate α | Why the premise of (tr-cc′) holds | Verdict |
|---|---|---|---|
| (tr-ps) | ℓ^♮-lift of a pseudo c | Its naturality cells are invertible cells over invertible base cells, so they are distinguished. | holds |
| (tr-nat) along h | λ_c ▹ (h*c₀*E → c₀*E) | Its naturality cells are λ_c's, which are distinguished by §1.2. | holds |
| (tr-nat) along φ | λ_c(φ*E′) followed by φ*E′ → E′ | Pullback maps preserve cocartesian cells and distinguished cells. | holds |
| (tr-comp), identity | 1_{pr₀} over 1_{c₀} | Identities are distinguished. | holds |
| (tr-comp), pasting | (λ_{c′} ▹ tr_c) ∘ λ_c | Its naturality cell at f is λ_{c′}'s at tr_c s(f), precomposed with λ_c's component, pasted with λ_{c′}'s component postcomposed onto N_f. Precomposition with a cocartesian arrow is the pullback square that defines cocartesian, so it preserves cartesian lifts. Postcomposition preserves them too. (CF-wh), whiskering by any cell of E, states both. The composite of two cartesian lifts over the pasted base cell is cartesian, up to the comparison of the lift structure. | holds |
| (tr-map) | u ▹ λ_c, with u cocartesian | u preserves cocartesian and distinguished cells at every level (§9.2's reading of "cocartesian" for u). | holds |
| (tr-cell) | see below | — | holds |

**H2: (tr-map) at k ≥ 2.**
- A k-cell u of Fib(X) curries to a map c₀*E ⊗ ⟦D^{k−1}⟧ → c₀*E′. Apply (tr-lift) at W := c₀*E ⊗ ⟦D^{k−1}⟧ (or through the cotensor). The LIFT₀ filler is the (k+1)-cylinder.
- Its restriction to ∂ is a filler for the restricted lift. So it is joined to tr_c(∂u) by LIFT₁, but it is not equal to it.
- The text says "LIFT_k gives … with faces at ∂u". It should say "LIFT₀ at W ⊗ ⟦D^{k−1}⟧, with faces joined to tr_c(∂u) by LIFT₁". LIFT_k at a fixed s and T cannot produce a cylinder whose s varies.

**(tr-cell).**
- Take W := ⟦Dᵏ⟧ and s := the lift of β at e. Let α be the 2-cell over c ▹ β that agrees with λ_c ▹ s on ∂Dᵏ and whose top naturality cell is the CF-hom lift ℓ of c(β), with the same target. α is a map out of the finite computad Dᵏ ⊗ D¹, so it is built cell by cell, by LIFT for that context (ch. 7). No family is lifted, so the product-only obstruction does not arise.
- Its filler v is `inv` by (tr-cc′). Then N_{(β,e)} ≃ ℓ composed with v's (invertible) naturality, which is (tr-cell).
- PR 2038 now puts (tr-cell) into (tr-mark), which makes this derivation unnecessary. Its semantic content is sound by §1.2.

## 3. Non-derivability of (tr-cell) from the old four clauses

§43.5's argument is that no old clause mentions E's hom fibrations. That is evidence, not a proof. A proof would need a model of the four old clauses in which tr_c's naturality at a mixed cell is not the CF-hom lift, and I did not construct one.

The claim is not load-bearing. The lift form replaces the old clauses, and §43.5 uses the claim only to motivate that choice. I suggest marking it "[heuristic]" or dropping it.

## 4. The gluing of row 47

- (FIB-tr) is now a head with a universal property stated by LIFT, like DESC and FULL-lift. So marked-gluing answer A §1 applies:
  - Choose the semantic tr_c and λ_c as the displayed solution.
  - The (tr-lift) fillers are the inverses of the semantic equivalence R_{s,T} (§1.2).
  - Their relative boundaries, and their stability under substitution, come with LIFT as at DESC.
- **(tr-mark)** holds semantically.
- **(tr-cc)** glues in the repaired form (PR 2038), by §1.3. §43.5's gluing sentence should say "invertible at points and at each cell of W", as spec §9.2's soundness paragraph now does. Please check that it does.
- **G1 is closed.** tr_c's naturality cells at cells of B are now part of the universal solution, constrained by (tr-lift), and (tr-cell) is derived (§2).

**Row 47 holds at argument level once H1 is repaired.**

## Owners

H1 is repaired (PR 2038), apart from the §43.5 gluing sentence, which should be checked. H2 (the wording of (tr-map) at k ≥ 2) and §3 (mark the claim heuristic) belong to "Prove the whole kernel sound". Per standard 9 the countermodel of §1.3 is a candidate Agda shadow, next to `Descent/DJCocartFamilies`. It is the same owner's call.
