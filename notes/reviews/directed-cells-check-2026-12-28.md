# Reading of `directed-cells-over-the-sort.md`

*2026-12-28, commit e0bcee83b. Thread "Verify the repaired inner interchange proof". Read on paper against `spec/kernel-summary.md`; nothing was run. D-1 to D-4 are written in since.*

**Verdict.** The defect is real, the derivation of ∅ ≡ ⊤ is right, and the repair is right and is the best form I can find. Four additions are needed. D-1 is a sentence of the sheet that the repair makes false. D-2 is a gap for k ≥ 3. D-3 and D-4 are wording.

## 1. The inconsistency (§2)
It holds. Each step:
- *tr_r is pseudo in the fibre over a point.* The interchange cell of an arrow i of P and τ_r has the components 1_e, 1_c and dn ◃ r. The third is the interchange of i ▹ dn with r, and i ▹ dn is invertible because it is an arrow into ⊤. A cell into a limit is invertible if its components are. Whiskering with α keeps this.
- *The signature.* For r over the universal multimap (D¹, D¹ ▸ D¹ ⊗ D¹), all values are over Γ and the ends fit. o_r makes the universal square invertible, and so every square and every 2-cell of every object.
- *The end.* The second family is pseudo, so also the repaired rule accepts it. The generating 2-cell r is now invertible, so tr_r is, by (con) along r. So 0 → 1 is invertible in D¹. Transport of the family ∅ → ⊤ along it gives ∅ ≡ ⊤.

The sheet never says what r ▹ El is for a directed 2-cell. The argument does not depend on that: it uses only that r ▹ El is made from the lift data.

## 2. The formula (§1)
It is right for every k, and so are the directions. I checked them in a second way.
- ◁: with both ends of Dʲ ⊗ D¹ collapsed, the boundary of x ⊗ y is ∂x ⊗ y, so the direction is kept. In D¹ ⊗ Dʲ it is −(y ⊗ ∂x), so it is reversed for every k ≥ 2.
- ▷ by the mirror: the mirror reverses the cells of even dimension. For k even, r is reversed and its transport, of dimension k − 1, is not. For k odd it is the other way round. So the direction is reversed for every k ≥ 2.

At ⋆⁻ the same formula holds with T E := X ↓ p, with dom for cod. The type ∂(φ, uni) at φ = 1 again goes from ρ_s to ρ_t, so the direction in r is that of the side, as at ⋆⁺.

## 3. The repair (§3)
**The place of the disk is right.** Cells stand after S⃗ at ◁, and the D¹ of the arrow must be last, since transport is along a cell after the source. So Dʲ stands between S⃗ and D¹. My clause of 2026-12-22 has the order of the cocones there. At ▷ everything is mirrored (D-3).

**Soundness needs nothing new.** After the repair every entry over ⋆ is an operation, an arrow, or a cell ≡, with one more fixed source. The readings of 2026-12-27 and 2026-12-28 cover these. For general S⃗ the value is a map over S ⊗ Dʲ. It is forced to be pseudo at arrows of P over an invertible arrow of S, and at no others. That is the right amount.

**The entries that go have an equivalent.** For k = 2 there is a direct proof. By (arrow) at j = 1, in the form for the other side of I (sheet §11), r̂ : [1_a] → [1_b] is the same as r̂[0], r̂[1] and a cell r̂[0] → r̂[1], up to units. Contract r̂[0] and r̂[1] along β₀ and β₁. What is left is r : s → t. For general k it is the step in the proof of (shape): Dʲ⁺¹ is Dʲ ⊗ I with its ends collapsed. So "not written out" can be replaced by these two sentences. The equivalence is of signatures without values, and that is all that is meant: with values, the old entry had too many.

**D-1. The descent paragraph of §7 needs a change.** It says: "Let Δ be a first signature with all sources over Γ … Then Δ′ := (X over ⋆; d over σ_d; r over σ_r) is a signature over ⋆". This is false for a Δ with a directed 2-cell once the repair is in. §4 of the note says that no change of wording is needed. I disagree. Proposed: "Let Δ be a first signature with all sources over Γ, whose cells are of the kinds that are allowed over ⋆ (§6)". For any other Δ, use the rewritten one. The two first structures are equivalent by the paragraph above. `structures-over-a-base.md` §7a, step 1, "Every σ_r is a cell of families …", needs the same condition.

**D-2. For k ≥ 3 the ends of r can be composites, and then "entries ≡ for its boundary" is not yet defined.** Take r : α ; α′ → γ, a 3-cell between 2-cells, where α, α′ and γ are entries. They were rewritten as arrows α̂, α̂′, γ̂ with the input D¹. The face of r̂ has to be compared with an arrow û with the input D¹ for the composite u := α ; α′, and with its value. û exists: [α̂, α̂′] is an arrow with the input ⟦• → • → •⟧ ("Diagrams as inputs"), and û is it after the long arrow D¹ → ⟦• → • → •⟧. In general, for a pasting u over a context Θ, use the input ⟦Θ⟧ and its total cell. For an arbitrary term u take û from (shape). The value needs no recursion on u: û ; El is a term, so ω̂ can be declared between the transports themselves and moved along the cells o where they apply. The note should say this in one paragraph. At k = 2 nothing is missing, since s and t are arrows.

**What is lost.** Nothing that I know to be wanted. Universes use d (an arrow) and e (≡ between arrows). Img uses the same two. The two cases of descent use a map and an arrow. In cones over ⋆ a directed 2-cell r → r′ between maps of families is also refused now. That one was not inconsistent by itself. It is written as an arrow with the input D¹ beside W, which a last entry allows. The lax form is still available for total objects over Γ, by multimaps (F, D¹ ▸ G).

## 4. Is there a better definition?
I compared two others.
1. *Keep the entry r, and let its value be a map ω̂ over S ⊗ Dʲ with o_r : r̂ ▹ El ≡ ω̂, for the term r̂ given by r.* It has the same meaning. But the type of o_r then contains r̂, q_k and the moves along all lower boundaries, a program.
2. *Keep the old value and add the condition that its interchange cells are invertible.* It is a condition on arrows of P over invertible arrows of S, stated separately in each dimension. That is a clause for the sake of a proof.

The repair has neither. It is the statement that over ⋆ there is one kind of directed cell, the map of families, and that a higher one is a family of such maps over a disk. It removes entries and adds none. It passes standard 14.

## 5. Text for the sheet
**D-3.** "S ⊗ ⟦Dᵏ⁻¹⟧" is for ◁. Add "(before S⃗ at ▷, with the two ends of r exchanged)". With (arrow) at j = 1, s[i] ; q → p ; t[i], the cell at ▷ goes from r̂[1] to r̂[0]. So there β₀ : r̂[0] ≡ t and β₁ : r̂[1] ≡ s.

**D-4.** "is pseudo in the fibre" is exact for S = ⊤. For general S⃗: "is pseudo at the arrows of the fibre".

The other sentences are right. "With the condition on their ends that entries over ⋆ have" in *Bases* is right too.

**Outside this pull request.** `conjectures/outbox/complete-rocq-formalization.md`, Def 14, needs the same clause, and its tests should list the signature of §2 of the note under *Refused*.
