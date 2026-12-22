# Check of `primitive-audit.md` §4.1: (a′) against gap transport (GT)

*Thread "Check the strict inner interchange proof", 2026-12-22, at the coordinator's request. Subject: the paragraph "Reduction: (a′) is gap transport for `inv` cells" (PRs 1794, 1801). By hand, argument level. Nothing was run. The Agda and spec statements quoted in §1 were read in the sources.*

Notation: R := T/⟦Dⁿ⟧, L := L_n T. For multimaps m, m′ : (W, ⟦Dⁿ⟧ ▸ T), write m ≅₁ m′ for an `inv` cell at gap 1 (before ⟦Dⁿ⟧) and m ≅₂ m′ for one at gap 2 (after it). (GT) is the passage from ≅₂ to ≅₁.

## 0. Verdict

| Question | Answer |
|---|---|
| Is (GT) sound? | **Yes, for all W and T**, also when the cell is given at gap 2 only. It is sound for any object A in place of ⟦Dⁿ⟧. It holds for cells between *multimaps*, not for higher cells (§2) |
| Steps 1–3 | The conclusion stands, with two corrections (§3) |
| (GT) ⟹ (a′) | **Yes, if the right row's β is available at gap 2** |
| (a′) ⟹ (GT) | **Yes, if β is available at both gaps** |
| Is it? | **The project has two different β's.** The spec's templates put it at gap 1, the Agda kernel puts it at gap 2 (§1). This is the main finding |
| Should (GT) replace (a′)? | **No.** (a′) is a mark on a map that is already there. (GT) is a new operation on cells and needs its own coherence (§5) |

## 1. The gap of the right row's β

The β of a right residual is an `inv` cell e^r ∘ (Λt, 1) ⇒ t between multimaps (Φ, A ▸ C). It can sit before A or after it.
- **Before A:** spec §8.3 with `Gray/Biclosed/Rows.agda`. At n = 0 the template is "the invertible one at the rightmost gap" of H = (Φ ▸ C/A), and `rgap (evRR …) g = g`. So ε lands at gap |Φ| of (Φ, A ▸ C). The abstract form (E1) agrees: a cell of cones has the slot right after the apex.
- **After A:** `Binder/BrepMM.agda`. `betaTy` is a cell of type `arr A lhs c` with A the type of maps ⟪Φ, A⟫ → C. That is an ambient 2-cell, so its slot is last.

For a left residual the two agree, because A is on the other side. For the right residual they are different cells, and passing from one to the other is gap transport.

**Both are used.**
- *Before A:* η for a right residual is c_{r,1} at a constant ball, and its boundary comparison is β at gap |Φ|. With β after A only, η does not follow, and Agda has it as a separate former.
- *After A:* the pair row with R = (W) is derived through Z/W (Lemma R). Its ε is required at the last gap, and it is pasted from ambient (SLOT-coh) cells and the β of Z/W. With β before W only, that ε does not follow.
- §4.1's claim that κ ∘ λ ≅ 1 is derivable also uses it. It needs π ∘ κ ∘ λ ≅ ρ(e^r ∘ (λ, 1)) ≅ ρ(u) ≅ π, where u is the multimap that λ curries. The middle step is ρ applied to β. The reading ρ goes through the left row and INIT, so it takes cells at gap 2. For a cell at gap 1, its component at the n-cell of Dⁿ would be a (D¹ ⊗ Dⁿ)-cell, which is the mixed cell the kernel has no rule for.

**Recommended repair.** State β for right residuals at both gaps, or derive one from the other. I found no derivation from gap 1 to gap 2 in the current rules: ⟪α, A⟫ for an `inv` α : Λt ⇒ Λt′ gives e^r ∘ (Λt, 1) ≅₂ e^r ∘ (Λt′, 1), and not the comparison with t. If two β's are stated, they need a condition that ties them, by the rule of `chosen-cells.md`.

## 2. Soundness of (GT)

An `inv` cell at gap 2 is a map W ⊗ Dⁿ ⊗ D¹ → T whose currying D¹ → (W ⊗ Dⁿ)\T is invertible. So it extends to W ⊗ Dⁿ ⊗ E¹, with E¹ the walking equivalence, and is a path from m to m′ in the space Map(W ⊗ Dⁿ, T). A path at gap 1 is a path in the same space, because W ⊗ E¹ ⊗ Dⁿ → W ⊗ Dⁿ is an equivalence too. Nothing is used about W, T or Dⁿ.
- *"`inv` only at gap 2".* The conclusion is not that the given cell is `inv` somewhere else. It is that another cell exists at gap 1. It is unique up to contractible choice among those that correspond to the same path.
- *Not for higher cells.* A k-cell at a slot ⟦Dᵏ⟧, k ≥ 2, can be `inv` with a directed boundary. Moving it would move the boundary, and that is the unsound directed transport (spec §8.3's bijection at B = C = D¹). So (GT) has to be stated for cells between multimaps, and for higher cells whose whole boundary is `inv`.

## 3. Steps 1–3

- **Step 1, a shorter route.** §4.1 uses κλ ≅ 1. It is enough to have less. Let u be the uncurried universal cell of L, so λ = Λu. Then ρ(u ∘ (κ, 1)) ≅ π ∘ κ ≅ ρ(e^r) by the left row, INIT and lim's β only. Hence u ∘ (κ, 1) ≅₂ e^r by steps 2–3, and (GT) gives ≅₁. With β at gap 1, e^r ∘ (λκ, 1) ≅₁ u ∘ (κ, 1) ≅₁ e^r. So λκ ≅ 1 follows from (GT) and β at gap 1 alone.
- **Step 2, correction.** θ is not a globular (n+1)-cell, and its components on the boundary are not identities. The two n-cells have different boundaries: the source face of e^r ∘ (λκ, 1) is the source face of e^r composed with λκ. So θ is an `inv` *cylinder*, with an `inv` component at every cell of Dⁿ. INIT's higher clause takes exactly such cylinders, and a model cell is `inv` when its components are. The step stands.
- **Step 3 holds.** The left row keeps the slot after ⟦Dⁿ⟧, and planar substitution of an `inv` cell in the last slot is an instance of (SLOT-coh).
- **The cut.** (GB-cut_{r,1}) at gap 1 is an admitted template, and Λ of an `inv` cell is `inv`. So b gives λκ ≅ 1_R.
- **"Gap 0 works too, with the oplax form": not shown.** A cell at gap 0 curries to (⟦D¹⟧, R ▸ R), an oplax cell. Turning it into an ambient cell (R, ⟦D¹⟧ ▸ R) is gap transport across R, which is a data object.

## 4. The equivalence

**(GT) ⟹ (a′).** λκ ≅ 1 by §3. κλ ≅ 1 needs β at gap 2 (§1). With both, κ has a two-sided inverse and is `inv`.

*(GT) with β at gap 1 only does not give κλ ≅ 1 from the facts used here.* Read the facts on sets of classes: R represents the classes of ≅₁, L those of ≅₂, κ is given by e^r and λ by u. If ≅₂ is strictly finer than ≅₁, all of them hold, λκ = 1, and κλ is a non-trivial idempotent. So one needs β at gap 2, or transport in both directions.

**(a′) ⟹ (GT).** Let m ≅₂ m′, and write f := Λm, f′ := Λm′ : W → R.
1. ρ(m) ≅ ρ(m′), by currying W with the left row and evaluating at the generic cell.
2. ρ(m) ≅ ρ(e^r ∘ (f, 1)) ≅ π ∘ κ ∘ f. *The first cell is ρ of β, so this uses β at gap 2.*
3. So κf ≅ κf′ by L's `uni`, and f ≅ f′ by (a′).
4. Substituting that cell in the first slot of e^r gives e^r ∘ (f, 1) ≅₁ e^r ∘ (f′, 1). This is plain substitution of (W, ⟦D¹⟧ ▸ R), so the slot is before ⟦Dⁿ⟧.
5. m ≅₁ e^r ∘ (f, 1) and the same for m′. *This is β at gap 1.*

So the converse needs both β's. The note does not mention either use.

**From gap 1 to gap 2**, by contrast, needs no (a′): for any object A, m ≅₁ m′ gives Λm ≅ Λm′ by c_{r,1}, then ⟪–, A⟫ of that cell, and β at gap 2. So with both β's, the whole content of (a′) is the direction from gap 2 to gap 1.

## 5. Which one belongs in the kernel

| | (a′) | (GT) at ⟦Dⁿ⟧ | (GT) at every A |
|---|---|---|---|
| Kind | a mark on a derived map | an operation on `inv` cells | the same |
| New cells | none beyond (DES)'s inverse | gt(θ) for every θ | the same |
| Coherence to add | none, since being `inv` is a property | gt(1) ≅ 1, inverses, composites, substitution, and each in every dimension | the same |
| Index | n | n | none |
| Mentions | residual, lax cotensor, κ_n | the multimap judgment only | the multimap judgment only |
| Reach | shape inputs | shape inputs | all inputs |

**Recommendation: keep (a′).** (GT) reads better, because it says in one line what the bridge is. But it is a chosen cell for every θ. If nothing ties gt(θ) to θ, the value gt(1_m) is an unspecified loop on m, and one is back at the problem of `chosen-cells.md`. Stating the ties means a coherence tower that (a′) gives for nothing. Given (a′) and both β's, a coherent gt is a derived operation, by the five steps above. So (GT) is better as the *explanation* of (a′), and as a derived tactic.

**When this would change.** (GT) at every A is stronger than (a′): it moves an `inv` cell across a data input. I know no use of it. The templates never ask for it, since the right row's goals keep the slot at gap ≤ |Φ|. If a use turns up, the general rule is needed anyway, (a′) becomes a theorem, and then (GT) should replace it.

**For the underivability question (S78(e)).** The simplification is real: a separating model needs a mark class in which ≅₂ does not imply ≅₁ at (W, ⟦Dⁿ⟧ ▸ T). It must have β at both gaps, so ≅₁ always implies ≅₂.

## 6. Owners

- **The gap of β for right residuals** (§1): "Settle chapter 8's multimap judgment", ledger S40(e), since it is the translation from the templates to the BREP terms. It also concerns the encoding of residuals in the new formalization.
- The corrections of §3 and the two β's in §4: "Derive groupoid marks from the core", ledger S78(e). A note is in §4.1.
