# Check of `what-could-still-go.md` §3a (the second audit)

*2026-12-23, "Prove the whole kernel sound", at the coordinator's request. Read: §3a in full, `product-comparison.md` §1 (𝒬), and §1.1 of the same note. Every rule of the present sheet is applied to each model, the clause for arrows into a limit and (cells) included. Argument level.*

## Verdict

**Proof 1 holds, with one write-in. Every model claim holds**, with one caveat for M3. One paragraph ("What the source A × X gives") is a heuristic, not a proof. Its conclusion stands anyway, by 𝒬.

| Claim | Verdict |
|---|---|
| Proof 1: (prod) at n = 2 gives n ≥ 3 | **holds**, with write-in P-1 (step 2) and the reading R-1 of `kernel-combination-attack.md` §9.2 |
| 𝒬 satisfies every rule but (prod) at n = 2 | **holds**. The fibrations of 𝒬 are the sequences whose transitions preserve lifts (Q-1) |
| M3, gaunt: refutes (effective) at ≡ and nothing else | **holds.** Caveat G-1: (universal) at ≡ needs the reflection to commute with pullback along a fibration when the base pushout is not gaunt |
| M4, (∞,1) with ×: refutes (effective) at → | **holds** |
| M5, spaces: refutes only the clause on the ends | **holds** |
| "What the source A × X gives" | **a heuristic.** The reduction to W = K ×_ℕ D is not a consequence of (cells) as stated |

## Proof 1

- *Step 1* holds. It is (prod) at (A₁ ⊗ … ⊗ Aₙ₋₁, B), at the cut before B.
- *Step 2.* The argument is right, but it uses one fact without saying so.
  - The inverse of the mixed cell is first found among cells between multimaps (U, B ▸ Z), and then moved into Z^B. That move needs the map from Z^B to those multimaps to be **full on cells of type ≡**.
  - That holds because, in the localisation P(U, B) of U ⊗ B at the mixed cells, a cell x ⊗ j is invertible when j is.
  - It is **not** full on directed cells, as attempt 15 of `kernel-combination-attack.md` §9 shows. So the argument has to stay with ≡, which it does.
- *P-1, the write-in.* "The inverse is a 2-cell into Z^B" should cite this fullness on ≡. It should also read mix(P|Q) with R-1: Inv over the parameter includes the naturality cells, so the higher mixed cells against B are inverted too.
- *Step 3* and "also on cells of type ≡" hold by the same fullness.

## 𝒬 = Fun((ℕ, ≤), Cat_ω), with (X ⊗ Y)_m = colim_{i+j ≤ m} X_i ⊗ Y_j

Every shape is constant, and so are ⊤, ℕ, D and ⟦Θ⟧. Rule by rule:

| Rule | In 𝒬 |
|---|---|
| (coh′), planar trees, (coh-β), (eqv) | ⊗ with a constant is pointwise, so pasting contexts, [I, X], Inv and ≡ are pointwise. Holds |
| first and last structures, (nat), (nat-β), structures in multimaps | 𝒬 is presentable and biclosed. A × – and N ×_P – preserve colimits (cartesian closed; base change pointwise). Holds |
| (lift), (unit) at arrows into a limit | maps W ⊗ I → U, with W ⊗ I pointwise. The arrow value of an A × X entry is A × (W ⊗ I) → C, pointwise. Holds |
| the core, `grpd_k` on a carrier | pointwise. Holds |
| (prod) n = 0 | the unit is the constant ⊤. Holds, and consistent with §1.1 |
| (prod) n = 2 | **fails**: y(1) ⊗ y(1) = y(2), and y(1) × y(1) = y(1) |
| (img), (gen) | full faithfulness is pointwise. Holds |
| (cells) | (X^K)_m = Fun(K, X_m) for constant K, since a map from y(m) × K is fixed by its m-th component. So [D, X] and Cell(X) are pointwise, and Inv(Cell f) gives Inv(f_m) for every m. Holds |
| Fib by lifts | T E, α ↓ E and M are pointwise limits. *Q-1:* a fibration of 𝒬 is a sequence of fibrations whose transitions preserve the lifts, because α and ℓ are maps and cells of 𝒬. This is the class `product-comparison.md` §1 uses ("maps of fibrations"). Holds |
| (universal), (effective) at ≡ and → | L_T(h) is built from ⊗ with I, pushouts and inversions, all pointwise. The transitions preserve the lifts of L(h): the crossing arrows go to crossing arrows, because h is a map of 𝒬. Holds |

## M3, gaunt ω-categories

- *Closure.* Gaunt objects are closed under limits, and they form an exponential ideal for × and for the Gray homs: an invertible cell in [X, Y] with Y gaunt has identity components and identity naturality cells. So the reflection L preserves × and ⊗.
- *Rules that hold:*
  - (eqv), trivially;
  - (coh′);
  - (prod), (C1′) by reflection;
  - (lift) at arrows, since the objects ⟦D¹ ⊗ Dʲ⟧ are gaunt;
  - (cells): a gaunt object is determined by its sets of cells;
  - (img): full sub-objects of gaunt objects are gaunt, and the core is the set of objects;
  - the core and `grpd_k`: groupoids are sets;
  - Fib by lifts, and descent at →, as the note says.
- *(effective) at ≡ fails.* Checked: L = {0, 1} ⊔_{{0,1} ⊔ {0,1}} {0, 1}, glued by the identity and the swap, is the connected double cover of S¹ in Cat_ω. It reflects to ⊤ over L(S¹) = ⊤, so E_B = {0, 1} → ι_B*L = ⊤ is not invertible. Its fibration clause holds, so the clause that fails is the one on the ends.
- *G-1, the caveat.* (universal) at ≡ has to hold for every fibration over a gaunt pushout, including those whose Cat_ω-pushout is not gaunt (S¹ ↦ ⊤). I checked two cases:
  - F = E over ⊤ = L(S¹): L(E × S¹) = E;
  - the base B = I glued at its ends, which is Bℕ and gaunt, so nothing is reflected.

  Both hold. The general case needs L to commute with pullback along a fibration E → L(S) of the unit S → L(S). The note asserts this ("compatible with pullback along a fibration") without proof. That is the step to read. **Closed** by Lemma G, now in §3a of the note. Pullback along a fibration over a gaunt base preserves L-equivalences, because the relative function object Π_p(E × Z) is gaunt when S and Z are.

## M4, (∞,1)-categories with ⊗ := ×

- *Rules that hold.*
  - Cells above dimension 1 are invertible.
  - (shape) holds up to ≡. For example, the space of (α, β, α ≅ β) is that of α.
  - (lift) at arrows: the squares have invertible fillers. (cells), (img), the core and (prod) hold.
  - Fib by lifts gives the cocartesian fibrations.
- *(effective) at → fails.* A fibration over A × Δ¹ is a map of fibrations, so "any map h" over A gives an L(h) that is not a fibration when h does not preserve lifts.
- *(universal) at → holds*, since the transport is a map of fibrations.

## M5, spaces, with ⟦D¹⟧ := ⊤

- *(shape)* holds up to ≡: the space of (f, g, H : f ≃ g) is the space of f. So ⟦D¹⟧ = ⊤ is consistent with it.
- *Other rules that hold:*
  - (cells): D = ℕ and Cell(X) = ℕ × X.
  - Fib by lifts: T E = E, α = 1, ℓ = 1. Every map is a fibration.
  - The arrow clause, (img), (prod), and descent at ≡.
- *At →:* A ⊗ I = A and L(h) = E₁, so (universal) holds, and so do the fibration clause and "m is a lift" of (effective).
- *The clause on the ends* fails, since E₀ → ι₀*L(h) is h. That is the only failure, so the note's conclusion is right: nothing else on the sheet says that ⟦D¹⟧ is not ⊤.

## The paragraph on the source A × X

- Its claim: since A × – and P(A, –) preserve colimits, "by (cells) the comparison only has to be tested at W = K ×_ℕ D".
- *Why it is not a proof.* (cells) tests a map on the cells of its **target**. It does not reduce a natural map to its values at disk families of the **argument**. That reduction would need density of disk families, which is not on the sheet.
- So the paragraph is a heuristic. Its conclusion, that the new clause does not give (prod) at n = 2, is proved by 𝒬 regardless.

## Items

| Item | Owner |
|---|---|
| P-1 in proof 1, step 2 | author of §3a |
| G-1 | **done**: Lemma G, in §3a |
| Mark the A × X paragraph as a heuristic | done by its author |
