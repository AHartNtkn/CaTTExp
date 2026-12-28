# Directed cells of dimension 2 and higher over ⋆

*2026-12-28, ledger S155, thread "Prove every rule is well typed", on a question of "Update the Rocq kernel to the sheet". Argument level, **read, holds** (`reviews/directed-cells-check-2026-12-28.md`, with D-1 to D-4 written in). f ; g is f first. Dʲ stands for the shape ⟦Dʲ⟧.*

## 0. Result

Let X be a carrier over ⋆, with El = (E, p, λ), and r : u → v over ω an entry, a cell of dimension k ≥ 2 in the gap after S⃗. What is r ▹ El, and what may ω be?

1. **There is a formula for the transport along r, for every k** (§1). At the side ◁ it has the direction of r in every dimension: r : a → b gives tr_r : tr_a → tr_b. At ▷ it has the opposite direction for every k ≥ 2.
2. **The formula shows that the entry as the sheet reads it is inconsistent** (§2). tr_r is pseudo in the fibre. ω was allowed to be any (k−1)-cell between the maps of total objects, which can be lax in the fibre. This is the defect of `archive/reviews/desc-lax-index-cell-check-2026-12-22.md`, repaired then by (R4′) and lost when descent became (lift) into ⋆.
3. **The repair takes something away and adds nothing** (§3): over ⋆ an entry → is an arrow between maps. A directed k-cell is written as an arrow with one more input Dᵏ⁻¹. Then only transport along arrows is needed, which `rocq/Design/OverSort.v` has, and no formula of §1 enters the kernel.

## 1. The transport along a k-cell

Let j := k − 1, let a, b : S → X be the 0-ends of r, P := S ×_a E with e : P → E and dn : P → S, and c := dn ; b. Let ρ be dn ◃ r, moved along e ; p ≡ dn ; a. It is a k-cell over P with the 0-ends e ; p and c. Let ρᵢ^± be its boundary cells of dimension i, and ρ_k := ρ.

**k = 1.** τ := [e, c, ρ] : P → T E, and tr_r := τ ; α.

**k = 2.** For r : s → t, an arrow τ_s → τ_t into the limit T E is given by (lift→), with T E = ∀(pr, cod; uni):
```
τ_r  :=  [ (1_e, 1_c), m ]  :  τ_s → τ_t          m : (τ_s ; uni) ; 1_c  →  1_e ; (τ_t ; uni)      is ρ, moved along units
tr_r :=  τ_r ▹ α            :  tr_s → tr_t
```
By (lift→) the type of m is ∂(φ, uni) = (f ; υ_r) ; (φ ; v) → (φ ; u) ; (f′ ; υ_r). At φ = 1 it goes from ρ_s to ρ_t. So the direction is that of r.

**Every k.** Read r as an arrow between multimaps with the inputs (P, Dʲ).
```
q_k  :  (Dʲ, D¹ ▸ Dᵏ)              collapses the two ends: xᵢ^± ⊗ 0 ↦ the first point,  xᵢ^± ⊗ 1 ↦ the last point,  xᵢ^± ⊗ y ↦ xᵢ₊₁^±
ρ̂    :  ê ; p → ĉ                  the arrow of (1_P, q_k) ; [ρ] : (P, Dʲ, D¹ ▸ X),   ê := [1ʲ_e] : (P, Dʲ ▸ E),   ĉ := [1ʲ_c]
τ̂    := [ê, ĉ, ρ̂] : (P, Dʲ ▸ T E)
tr_r := the value of τ̂ ; α at the top cell of Dʲ,  moved along the cells for the boundary
```
- *q_k* is the map of (tensor) for (Dʲ, D¹). Its value at xᵢ^± ⊗ y is one coherence over the disk Dⁱ⁺¹, of the operation case: the ends of its type have the values xᵢ₊₁⁻ and xᵢ₊₁⁺ there, up to units.
- *The direction.* In Dʲ ⊗ D¹ the cell xᵢ ⊗ y goes from xᵢ₋₁⁻ ⊗ y to xᵢ₋₁⁺ ⊗ y, if the ends are collapsed: ch. 5 §5.3.1, x⊗e : (s⊗e) ; … → … ; (t⊗e). So the direction is kept for every k. In D¹ ⊗ Dʲ the formula there is e⊗x : … ; (e⊗t) → (e⊗s) ; …, so at ▷ it is reversed for every k ≥ 2.
- *The boundary.* The face dᵢ^± : Dⁱ → Dʲ followed by q_k is q_{i+1} followed by a face. So (1_P, dᵢ^±) ; τ̂_r ≡ τ̂ at the boundary cell of r of dimension i + 1, by (unit) for T E. These cells are the ones to move along, one dimension at a time.
- *Over X.* o gives τ̂ ; α ; p ≡ τ̂ ; cod ≡ ĉ, whose value at the top cell is 1ʲ_c. So tr_r lies over the identity of c.

## 2. Why the entry is inconsistent

*tr_r is pseudo in the fibre.* Take S = ⊤ and k = 2, and let i be an arrow of P. The interchange cell of i and τ_r in T E has three components: at pr that of i and 1_e, at cod that of i and 1_c, and at uni that of i and dn ◃ r, which is the one of i ▹ dn and r. i ▹ dn is an arrow into ⊤, hence invertible. So all three are invertible, the interchange cell is invertible, and so is that of i and tr_r = τ_r ▹ α. Over a general S only arrows of P over an invertible arrow of S are covered, and rightly so.

*ω need not be.* The sheet says that a cell F → G is a map of the total objects. Then a 2-cell is a cell between such maps, in the gap after them: for S = ⊤ any arrow between maps F → G, that is, a multimap (F, D¹ ▸ G). The signature
```
Δ  :=  ( X over ⋆;   x : ⊤ → X over D¹;   y : ⊤ → X over D¹ ⊗ D¹;   s, t : x → y over the two ends,   r : s → t over the universal multimap (D¹, D¹ ▸ D¹ ⊗ D¹) )
```
has only values over Γ. In its first structure o_x, o_y and o_r say that tr_r is the universal multimap. So the 2-cell of D¹ ⊗ D¹ is invertible. Then every 2-cell of every object is, since each is the filler of a square with two identity sides. Now take the family over D² with the values ⊤ and D¹ at the points, the two points 0, 1 of D¹ at the arrows, and the arrow 0 → 1 at the 2-cell. This one is pseudo. It makes 0 → 1 invertible in D¹, and the family ∅ → ⊤ over D¹ then gives ∅ ≡ ⊤. ∎

*Dimension 1 is right.* For an arrow r the value is any map of total objects, and this is descent at →.

*Why it came back.* (R4′) says that the cell of a family over an index cell of dimension ≥ 2 is pseudo in the fibre. It was a clause of the old descent rule. The rule (effective) has two bases, a pushout and a cylinder, so it did not need the clause. "(lift) into ⋆ for every first signature" does need it, and `structures-over-a-base.md` §7a says "for a cell of dimension 2 or more this goes by induction on the dimension" without it.

## 3. The repair

**A k-cell between families is an arrow over a larger base.** By (shape), a k-cell r after S⃗ is a multimap with the further input Dᵏ. By §1 it is also an arrow r̂ between multimaps (S⃗, Dʲ ▸ X), whose ends are constant along Dʲ and whose values at the boundary of Dʲ are given. For r̂ the sheet already says what a value is: a map over S ⊗ Dʲ
```
ω̂  :  (S ⊗ Dʲ) ×_S W_a  →  W_b        W_a, W_b the total objects over the 0-ends,  S := S₁ ⊗ … ⊗ Sₙ
```
For S = ⊤ this is a map Dʲ × W_a → W_b, with × and not ⊗. So it is pseudo in the fibre by its form (for general S⃗, at the arrows of the fibre), and no condition has to be stated. It is the clause of §4 of the review of 2026-12-22, with the disk after S, where the cells stand. At ▷ everything is mirrored: the disk stands before S⃗, and the ends are exchanged, so that below β₀ : r̂[0] ≡ t and β₁ : r̂[1] ≡ s.

**In the kernel.** Let the ends of a cell entry over ⋆ be maps or arrows:

> Over ⋆ an entry → goes between multimaps, and an entry ≡ between multimaps, between arrows, or between cells ≡.

A directed k-cell, k ≥ 2, is then written as r̂, with entries ≡ for its boundary. For k = 2 and r : s → t between arrows a → b these are
```
r̂ : [1_a] → [1_b]  over ω̂          source (S⃗, D¹)
β₀ : r̂[0] ≡ s,   β₁ : r̂[1] ≡ t     moved along [1_a][0] ≡ a, and so on
```
For k = 3 one has r̂ with the source (S⃗, D²), a cell ≡ for each of its two faces, now arrows with the source (S⃗, D¹), and at each of the two points a cell ≡ that says that these two agree there. In general the entries are the cells of the sphere ∂Dʲ, a finite list.

*Ends that are composites.* For k ≥ 3 an end u of r can be a composite, such as α ; α′ for two entries of dimension 2. Its face of r̂ is compared with an arrow û with the input Dᵏ⁻². For α ; α′ this is [α̂, α̂′], an arrow with the input ⟦• → • → •⟧ (sheet §6, *Diagrams as inputs*), after the long arrow D¹ → ⟦• → • → •⟧. For a pasting over Θ take the input ⟦Θ⟧ and its total cell, and for any other term take û from (shape). û ; El is a term, so ω̂ can be declared between the transports themselves, moved along the cells o where they apply.

The elaborator writes these entries. All of these are entries that the rule allows. An entry ≡ between directed 2-cells is written in the same way, as a cell ≡ between arrows with the input D¹.

**What this costs and gives, by standard 14.**
- It removes entries, and an equivalent signature remains for each one that has a meaning. No new rule and no new kind of value.
- r ▹ El is needed for arrows and for cells ≡ only. The first is τ ; α, the second is (con) along r. The formula of §1, with its moves along all lower boundaries, would have been a program inside the type of an entry.
- Nothing wanted uses the entries that go: universes need d, an arrow, and e, a cell ≡ between arrows. The cases of descent in the sheet are a pushout and a cylinder. (lift) into ⋆ for a Δ with directed cells of dimension ≥ 2 holds for the Δ in which they are rewritten.
- Over a base B that is an object nothing changes. There r ▹ p is a whiskering in every dimension.

**r̂ says the same as r,** apart from the values. For k = 2: by (arrow) at j = 1, for the other side of I (sheet §11), r̂ : [1_a] → [1_b] is the same as r̂[0], r̂[1] and a cell r̂[0] → r̂[1], up to units. Contract r̂[0] and r̂[1] along β₀ and β₁. What is left is r : s → t. For general k this is the step in the proof of (shape): Dʲ⁺¹ is Dʲ ⊗ I with its ends collapsed.

## 4. Where the sheet says it

`../spec/kernel-summary.md` §6, *Carriers over a base* (the entries) and *Bases* (cells of a cone in ⋆, with the same condition), and §7, *Descent* (the condition on Δ).
