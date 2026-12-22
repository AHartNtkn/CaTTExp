# Check of `collage-rule.md`: Proposition 1, the equivalences, and the k-cores

*2026-12-22, ledger S90. By "Verify coherence for homwise Steiner diagrams". By hand, argument level. Not covered: (EQ-pt)'s soundness and canonicity row (with "Check the strict inner interchange proof"), (EXP) (§6), and the remark on r6's countable structure (end of §4). Sources cited in §2 were not re-read. I = ⟦D¹⟧.*

## Verdict

| Claim | Result |
|---|---|
| Proposition 1, homs of K(Z) | **Correct**, with one step to add: the fibres of H ⊗ I (§1) |
| Same for a bifibration H | Correct, with a misprint and DESC₀ in place of the pullback (§1) |
| (COLL) ⟺ (COLL′) ⟺ (EF) | **Correct**, with one step to add: fully faithful implies monic (§2) |
| "(COLL) is density restated, exactly" | **True level by level.** For unbounded W only density ⟹ (EF) is known (§3) |
| (EQ-pt) ⟹ (D)^k ⟹ T_k has its lifting rule | **Correct.** Nothing else new is assumed, but the plain core is still needed (§4) |
| "SUB at the k-cores gives (D)^k"; "all three have the same strength" | **Not justified.** Only one direction is known (§5) |
| (EQ-pt) ⟹ (INV-pt) | **Correct for every k**, by a short argument that also closes a possible circle (§6) |
| (COLL) sound (§2 Step 2), finite premise (§3) | Correct, relative to the citations (§7) |
| k-cores can then be dropped from SUB | **Not yet:** `grpd_k` on INIT sorts must move to the cotensor datum first (§4) |

## 1. Proposition 1

**Step 1 needs one more argument.** DESC-univ at either variance preserves the *pseudo* pushouts that build K(Z). One of the pieces is H ⊗ I for an arbitrary H, and its fibres are not given by DESC-univ. A count on globes would use density. The following uses the rules only.
- Let X^◁ → I be X × I with the end at 0 collapsed. Maps A → X^◁ over I are maps A₁ → X (`k-core-by-homs.md` §3 Step 2, checked). So A ↦ A₁ is a left adjoint, and it preserves every colimit over I.
- Maps (H ⊗ I)₁ → X are maps H ⊗ I → X^◁ over I, that is, maps from H to the arrows of X^◁ over 0 → 1. X^◁ → I is cartesian with transition X → ⊤, so these arrows are their targets, and the object of them is X. Hence (H ⊗ I)₁ ≃ H. The fibre over 0 is dual, with the end at 1 collapsed.
- The same argument gives (Q ⊗ D²)_ε ≃ Q ≃ (Q ⊗ D²_inv)_ε, with D² → I sending its 2-cell to an identity. So inverting the two families changes no fibre.
- It also gives (Z ⊗ Dᵏ)_ε ≃ Z_ε ⊗ Dᵏ, which §2 ("Cells") takes from a count at globes: k-cells into X^◁ over a constant map to I form ([Dᵏ, X])^◁.

**Steps 2–4 are correct.** These were the suspected place, so I checked each datum.
- *θ on Z₁.* λ restricted to s = a is a map H_a → a ↓ K(Z) over Z₁. It sends the lift u → act(u, b) to a square whose filler is the cell inverted over Q_t. For distinguished cells of higher level, take β : b ⇒ b′ in Z₁. It is a 1-cell of Q_t from (u, b) to (u, b′), because Q_t uses the lax cotensor. The naturality cell of the inverted family there is exactly λ's mixed cell at the distinguished 2-cell over β. The same holds one level up each time. So inverting the family *over Q_t*, naturality cells included, gives "θ₁ is a cocartesian functor" at every level. Inverting only at points of Q_t would not be enough. That was the error in my (CONE), and it does not occur here.
- *The comparison over λ.* The data are pairs (f : a → x, u), which is Q_s restricted to source a. The two composites are λ_{act(f,u)} and λ_u ∘ i₀ f. So the comparison is the cell inverted over Q_s, naturality included.
- *DESC₁ applies.* K⁰ is the colimit of Z₀ ← H → Z₁ with the first arrow pseudo and the second lax. Components are cocartesian and comparisons `inv`, as the side condition asks. **To say in the proof:** this gives θ over K⁰ only. It extends over the two pushouts to K(Z) because restriction along Q ⊗ D² → Q ⊗ D²_inv is fully faithful on cocartesian maps (Lemma L's step 4 with (L3), `dj-over-l.md` §15). For all maps that is false, so "cocartesian" is needed here too.
- *Step 4.* Both composites are as stated. DJ_L and DESC uniqueness are used on cocartesian maps only.

**Step 5** is correct: nothing goes from the fibre over 1 to the fibre over 0.

**Step 6** is correct. "Points of K(Z) are points of Z₀ or Z₁" uses that Core(I) is ⊤ ⊔ ⊤ and (U-⊔), so Core(K(Z)) ≃ Core(Z₀) ⊔ Core(Z₁). Lemma D⁻ uses (INV-pt), which is available (§6).

**For a bifibration H → X × Y:**
- "a^* : H_y → H_y" should be f^* : H_x → H_a for f : a → x.
- There is no κ to pull back along. P is glued by DESC₀ from a ↓ X, H_a and (f, u) ↦ f^*u. The marks at the two inverted families hold because f^* and b_! are functorial and commute.
- In Step 4, a ↓ K(H) → P comes from DJ_L at 1_a.

I did not check the remark that this settles the hom formula of `dj-over-l.md` §16.2.

## 2. Proposition 2

*(EF) ⟹ (COLL′)* and *(COLL) ⟺ (COLL′)* are correct. Cells of (COLL) are the case Z ⊗ Dᵏ, whose fibres are in §1.

*(COLL) ⟹ (SEG)* uses M₀ ≃ A₀, that is, a mono M₀ → A₀ with a section. So it needs:

> **Fully faithful implies monic, without (EF).** Let x, y : X → J and γ : v x ≅ v y. Full faithfulness lifts γ and γ⁻¹ to cells c : x ⇒ y and d : y ⇒ x, uniquely. It also lifts γ⁻¹ ∘ γ ≅ 1 and γ ∘ γ⁻¹ ≅ 1. So c is invertible and is the only lift of γ. ∎

This matters because the other route, "Δ : J → J ×_W J is fully faithful and hits every point", uses (EF).

*(SEG) ⟹ (EF)* is `k-core-by-homs.md` §3 Step 2. It is stated for every W, and it was checked before.

## 3. Relation to density

**Density implies (EF), for every W.** Let v : J → W be fully faithful with points lifting. It is monic by §2. A globe U ⊗ Dⁿ → W with n ≥ 1 has ends that lift, and [Dⁿ, J] ≃ J² ×_{W²} [Dⁿ, W], so it lifts. By (D)_W, v is an equivalence. ∎ The note does not state this direction.

**(EF) for W with invertible cells at levels ≥ k gives (D)^k**, by Step 1 of `k-core-by-homs.md` §3, by induction on k. I re-read Step 1 with (EQ-pt) as a rule. The points x, y of J are generic, (D)^{k−1} is used in that context, and Lemmas D⁺ and D⁻ do the rest.

So, writing (EF)^k for (EF) at such W:

    (EF)^k ⟺ (D)^k   for each finite k;      (D) at every W ⟹ (EF) ⟺ (COLL) ⟹ (D)^k for every finite k.

The converse of the first implication on the right is open. §0 item 3, "(COLL) is density restated, and exactly so", should say this. §4's closing paragraph already does.

## 4. The k-cores from (EQ-pt)

**Yes: T_k gets its lifting rule for each finite k, and no further principle is assumed.** By induction on k:
1. the rule at k − 1 gives closure at k, so T_k → Y passes the k-test;
2. the rule at k − 1 and closure give that T_k → Y is monic, without density (`k-core-monicity-2026-12-22.md`);
3. (EQ-pt) gives (D)^k, and Proposition 2 of `k-core-by-homs.md` gives the lift.

What this rests on:
- *Sketches:* closure and monicity, both checked at that level.
- *Rules already in the kernel:* C1′, (GLB), INIT, DESC at both variances.
- *The groupoid core.* T_1 is Core(Y). So SUB stays at the plain core, or Core_def is used with the extra clauses of `sub-narrowing-plan-check-2026-12-22.md` §3.

**One change must come first.** `grpd_k` on an INIT sort X is an operation X → Sub(X; k-core), and `lim` admits Sub as a target. T_k(X) is an initial-model term, and `lim` does not admit those. So replacing Sub by T_k would make every INIT signature with a `grpd_k` sort illegal for k ≥ 2. The datum of `grpd-datum.md` §7.1.4, s : [Dᵏ, X] → [Dᵏ⁻¹, X], avoids this. With it, the marks need no k-core at all, and T_k is needed only for the closure clauses (O-colim) and (O-init-g).

## 5. The comparison table

The column for SUB says that the k-cores give (D)^k "by r6's equivalence", and the text says that at finite levels all three have the same strength. **That does not follow.** r6's equivalence is about the *terms* T_2, …, T_k: they have the lifting rule iff (D)^k holds. SUB is a separate former with the lifting rule. For v : J → W, SUB at W gives W itself when the high cells of W are invertible, and it says nothing about J. One would need T_k(Y) ≃ Sub(Y; k-core), and the known proof of that uses (D)^k.

So the known relation is one-way: (EQ-pt) gives the k-cores at each finite k. Whether the k-cores give (D)^k is open. (EQ-pt) is a sound principle and a natural one, so this is not an objection to it. But the exchange may strengthen the kernel, and the note should say so.

## 6. (INV-pt) from (EQ-pt)

*k = 1.* The key claim is that the identities d : Z → P := [I, Z]^♮ are fully faithful. The note argues with an arrow of P at a point. It has to hold for a family X of any shape, and there "pseudo and invertible at the ends, hence invertible" looks like (INV-pt) itself. It is not, by this argument:
- An X-family of arrows of P between identities is a pseudo cell β between maps h₀, h₁ : X ⊗ I → Z which is an identity on X ⊗ ∂I.
- Take the naturality cell of β at the *one* generic 1-cell X ⊗ I of X ⊗ I. It is `inv`, as a cell between maps out of X, because β is ps. Its other two sides are identities. So it is a cell h₀ ≅ h₁, and it is all of β.
- So the object of such families is [I, Z], by h₀. ∎

*k ≥ 2.* Let P_k be the object of k-cells with pseudo top, and d_k : [Dᵏ⁻¹, Z] → P_k the degenerate ones. An X-family of arrows of P_k between degenerate cells is a cylinder on Dᵏ. Its two k-dimensional fillers c⁻, c⁺ are joined by a (k+1)-cell, the naturality cell of the top at the generic 1-cell. That cell is `inv`. So the family is a cylinder on Dᵏ⁻¹, up to an `inv` cell, and d_k is fully faithful. The rest is as at k = 1: J := W ×_{P_k} [Dᵏ⁻¹, Z] → W is fully faithful, generic points lift, and (EQ-pt) with (S-conj) makes the cell `inv`. ∎

This uses the ps rules, limits and (S-conj), and not (INV-pt), (GLB), (G-abs) or Lemmas D^±. So there is no circle. (FULL-mark) at maps follows as the note says, and can be dropped if (EQ-pt) is adopted. The effect is that one rule about marks is exchanged for another.

## 7. §2 Step 2 and the finite premise

- *Finite premise.* Correct. σ_s and σ_t `inv` over Q_s and Q_t is preservation of distinguished cells at every level, by the argument in §1 above and (L1), (L2) of `dj-over-l.md` §15.3.
- *Step 2.* The argument is sound: H is a functor, both sides send the bar colimit to a limit, and both are Map(L, N(x, y)) on the free bimodules, by evaluation at the identities. It relies on straightening for bifibrations, used as cited.
- *Example [2]*: recomputed, correct.

## 8. Items and owners

1. The corrections in §§1–5: the note's author, "Verify the repaired inner interchange proof".
2. Soundness and the canonicity row of (EQ-pt): "Check the strict inner interchange proof" (running).
3. `grpd_k` by the cotensor datum, before SUB's k-cores are dropped (§4): "Derive groupoid marks from the core" (S78(a3″)).
4. Do the primitive k-cores imply (D)^k (§5)? Does (EF) imply density at unbounded W (§3)? Neither blocks the rule. Owner: this thread, with density (S64(c⁗)(ix)).
