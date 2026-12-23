# The marks of the two connections, derived

*2026-12-23, ledger S90(o). By "Check the strict inner interchange proof". It answers the question left in spec §8.1, (CONN): do the marks mix(I | I) of min and max have to be primitive? By hand, argument level. **Checked** in `reviews/connection-marks-check-2026-12-23.md`: correct; its R1–R4 are applied. I = ⟦D¹⟧. (X, ⟦Dʲ⟧, Y ▸ Z) has its slot between X and Y.*

## 0. Result

**(CONN) can go, if the finite test (GLB-Σ) is allowed for both parameters of (MIX-intro), and not only for the left one.** The test is finite: no globes, no ℕ, no recursion. The proof uses no (EQ-pt), no (OBJ-gap), no target clause, and no map I × I → I. So it can stand at line 3 of the order in `reviews/components-test-check-2026-12-23.md` §4.

> **Theorem.** Every multimap t : (A, W ▸ I) has mix(A | W). In particular min and max have mix(I | I).

The trade is this. (CONN) puts marks on two particular terms. (GLB-Σ) on the right is the mirror image of a premise form that the kernel already has.

| | Primitive at line 3 | |
|---|---|---|
| (F), now in the spec | two closed marks | (GLB-Σ) on the left only |
| (G) | nothing | (GLB) with generic globes over ℕ on the right |
| **this note** | nothing | (GLB-Σ) on the left and on the right |

**The right form of (GLB-Σ).** The parameter Y may be replaced by the two premises Y := U′ and Y := U′ ⊗ ΣB, with U′ generic with its `grpd_1` datum, and B generic. It is an instance of the schema (GLB) of spec §3.9 as stated there, "U′ ⊗ 𝔻_{n′} for Y", by the argument given for the left: it is a stronger premise, since B := 𝔻_m gives 𝔻_{m+1}, and D⁰ = ⊤. So it is sound by the same proof.

ΣB is the object with two points and a universal B-family of arrows between them, (B, I ▸ ΣB). So U′ ⊗ ΣB is the pushout of U′ ⊗ B ⊗ I and two copies of U′ along U′ ⊗ B ⊗ {0, 1}. **The interval is on the right of B.** That is what the proof uses.

## 1. Parallel arrows of I are equal

**Lemma 1.** *Let h, h′ : (V, I ▸ I) have the same two ends, V arbitrary. Then there is an `inv` cell h ⇒ h′ that is constant on the ends.*

*Proof.*
1. *Homs at the vertices.* Only the uniqueness half of DJ_L is used, (DJ-uni) of `dj-from-transport.md` §3. *(Repaired 2026-12-23, "Review the Rocq port": the first version also used the existence half, (DJ-sec). Its proof goes through Lemma N, which reads E → ⊤ as a fibration, and that certificate uses the minimum connection. That was a circle. To be read by this note's owner.)*
   - *0 ↓ 0 ≃ ⊤ and 0 ↓ 1 ≃ ⊤.* Let X := 0 ↓ I, with projection π : X → I. DESC₁ gives a preserving map j : I → X over I from the points 1₀ and e of the two fibres. π j ≅ 1, since both are over I. j π and 1 are preserving maps X → X over I that agree at (0, 1₀), so (DJ-uni) joins them by an `inv` cell. So X ≃ I over I.
   - *0 ↓ 1 ≃ ⊤ and 1 ↓ 1 ≃ ⊤.* The same at v = − for I ↓ 1 → I. This variance is legitimate, since I has no cells of dimension ≥ 2.
   - *1 ↓ 0 ≃ ∅.* DESC₀ builds F → I with fibres ∅ and ⊤. Transport of F along the comma cell of 1 ↓ I, by (FIB-tr), takes the point of F₁ to a map 1 ↓ I → F over I. At 0 it is a map 1 ↓ 0 → ∅, and ∅ is strict.
2. *All homs.* Let Δ : I → I × I be the diagonal. The object Δ ↓ Δ classifies pairs of parallel arrows of I. Let δ : [I, I] = 1_I ↓ 1_I → Δ ↓ Δ be the map of commas given by (1_I, 1_I, Δ), whose squares commute strictly. This is the form that Lemma 1 of `k-core-inputs.md` covers. We show that δ is `inv`.
   - By Lemma 1 of `k-core-inputs.md`, both sides are cocartesian over I by the target, and δ is preserving. By DESC₁ over I it is enough to look at the targets q = 0 and q = 1.
   - There δ is the map I ↓ q → Δ ↓ (q, q). Both sides are cartesian over I by the source, and the map is preserving. By DESC₁ at v = − it is enough to look at p = 0 and p = 1. This variance is legitimate, since I has no cells of dimension ≥ 2.
   - There δ is the diagonal p ↓ q → (p ↓ q) × (p ↓ q), and p ↓ q is ⊤ or ∅. So it is `inv`.
3. h and h′ give a map V → Δ ↓ Δ. It lifts through δ, and this gives the cell. The cell is vertical over the ends, because δ is an equivalence of fibrations over I at both stages of step 2. ∎

**Lemma 2.** *Every cell (V, ⟦D²⟧ ▸ I) in the last gap is `inv`.*

*Proof.* The collapse D¹ ⊗ D¹ → D² that contracts D¹ ⊗ {0} and D¹ ⊗ {1} turns the cell into an arrow with parameter V ⊗ D¹, in the last gap. Its ends do not depend on D¹. The degenerate cell on its source face gives a second arrow with the same parameter and the same ends. By Lemma 1 the two are joined by an `inv` cell that is constant on the ends. So the 2-cell is joined to a degenerate one relative to its ends, and it is `inv`, by (INV-fac). ∎

## 2. Every 2-cell into I over the test parameters

**Lemma 3.** *Let U′ be `grpd_1`. Every cell α : (X, ⟦D²⟧, Y ▸ I) with Y = U′ or Y = U′ ⊗ ΣB is `inv`, for arbitrary X and B.*

*Proof.*
- *Y = U′.* By the source clause the slot has the mark against U′, so U′ moves to its left. Then Lemma 2 applies. (The source clause and the exchange are line 2 of the order; they rest on Lemma A1 and (G-abs).)
- *Y = U′ ⊗ ΣB.*
  1. α is a map X ⊗ D² ⊗ U′ ⊗ B ⊗ I → I whose two ends p, q : X ⊗ D² ⊗ U′ → I do not depend on B. Read it as an **arrow in the last gap**, with parameter V := X ⊗ D² ⊗ U′ ⊗ B.
  2. p and q are 2-cells with Y = U′, so they are `inv`. Each is joined by an `inv` cell to the degenerate cell p₀, q₀ on its source face.
  3. Let α₀ be the degenerate cell on the source face of α. It is an arrow with the same parameter V, from p₀ to q₀.
  4. Move α along the cells of point 2 to an arrow p₀ ⇒ q₀. By Lemma 1 it is joined to α₀, by an `inv` cell that is constant on the ends.
  5. All the comparisons are constant in B on the ends, so they descend to U′ ⊗ ΣB. So α is joined by an `inv` cell to a degenerate 2-cell. The slot of α is an inner gap, so curry U′ ⊗ ΣB into the target first (chapter 8, §8.1, *Invertible cells*). Then α is `inv`, by (S-conj) and (INV-fac). ∎

*Proof of the theorem.* In (MIX-intro), the square sq(t; a, b) : (X, ⟦D²⟧, Y ▸ I) has Y = U′ or U′ ⊗ ΣB. By Lemma 3 it is `inv`, whatever t, a and b are. The restriction of X is not needed. ∎

**Why this does not work with a generic Y.** Then the slot is not next to an interval that stands at the end, and Lemma 1 is about the last gap only. The suspension supplies that interval.

## 3. The general form

The proof uses only one property of the target. Call Z *posetal* if the comparison δ_Z : [I, Z] → Δ ↓ Δ, Δ : Z → Z × Z, is `inv`: parallel arrows of Z are equal.

> **Theorem′.** If Z is posetal, every multimap (A, W ▸ Z) has mix(A | W).

So the target clause at (1, 1) holds for posetal targets at line 3. For a general `grpd_2` target it still comes at line 7, because there parallel arrows need not be equal, and step 4 fails.

## 4. What to check

1. DJ_L, used in Lemma 1, step 1, must not use the connections. *(2026-12-23: its existence half does, through Lemma N of `dj-from-transport.md`. Step 1 now uses the uniqueness half only. `tools/check_derived_rules.py` checks this order.)* `former-certificates.md` §5 and `dj-over-l.md` do not mention them. The minimum connection occurs in `former-certificates.md` §7.1, the certificate for Y → ⊤, and Lemma 1 avoids that one: it uses only commas, 1_I, and fibrations that DESC₀ builds.
2. That DESC₁ over I tests `inv` at the two vertices, at v = + and v = −. The inner-gap note uses the same fact.
3. Lemma 3, steps 2–5: that the comparisons on the ends are constant in B.
4. That the ΣB of (GLB-Σ) has its interval on the right of B. `higher-inductive.md` has ⊤ ⊔ (A ⊗ ⟦D¹⟧) ⊔ ⊤, which is the right one. With the other order step 1 would fail.

## 5. What changes if it holds

- Spec §8.1: (CONN) and the evidence form `conn` go. Spec §3.9: (GLB-Σ) for both parameters. The families over ℕ stay out of the rules.
- The order: line 3 becomes this theorem. `former-certificates.md` §7.1 builds its ε^♮ from min, so §7.1 and Step 1 of `eq-pt-derivation.md` come after line 3. This is not a circle.
- *Another way to finish:* `primitive-rules.md` §2 derives (GLB-Σ) on the left, using the connections. So one can keep (CONN) and no (GLB), or keep (GLB-Σ) on the right only and derive the connections and then the left form.
