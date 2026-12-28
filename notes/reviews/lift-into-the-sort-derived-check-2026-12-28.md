# Reading of `structures-over-a-base.md` §7a: (lift) into ⋆ from carriers over ⋆

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories". The claim: (lift) with A := ⋆ follows from first structures with a carrier over ⋆. Given σ on ⋆, take Δ′ := (X over ⋆; d over σ_d; r over σ_r), map μΔ → U′ by (lift) at an object, and pull El′ back.*

## Verdict

**It holds for (lift),** with no use of descent as a rule. **For (unit) at ⋆ it gives the uniqueness of the lift.** The general (unit) at ⋆, with any C, also follows, but only with one further step that the note does not have (U-1). The side ▷ is the mirror (U-2).

## 1. Forming Δ′ does not use descent

- *The values are leaves.* σ_d is a family over Γ on sources over Γ, so it is the leaf t ; G with t := 1 and G := σ_d, and N and G are over Γ. So no term of the second form, and no Core, occurs. The cells σ_r are cells of families in the gap of the side, which is what a structure on ⋆ is.
- *(form) for Δ′* needs only the grammar of carriers over a base. Its soundness is `structures-over-the-sort.md` §4, and its canonicity is `structures-over-the-sort-canonicity.md` §4, rows (form), (lift) and (unit). Neither row cites the row of descent there (line "Descent, (lift) at the test ⋆ itself"). That row is now derived from them, as the note says: the strength has moved into the model's first structures over ⋆.
- *The order of the sheet* stays acyclic. (effective) is derived from (lift) into ⋆ and (universal), and (core-grpd) from (effective). None of them is used to form Δ′.

## 2. The steps, in every dimension

- *Steps 2 and 3* hold: U′ without El′ and the o′ is a structure of Δ, (lift) at the object U′ gives u, and υ_d ; u ; El′ ≡ d′ ; El′ ≡ σ_d.
- *Step 4, at a cell r of any dimension k.* *[2026-12-28: for directed cells of dimension ≥ 2 this did not hold on the sheet as it stood, whose values there made it inconsistent. It holds for the repaired rule of PR 4263, under which such a cell is an arrow with a further disk input (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]* The cell (υ_r ▹ u) ▹ El′ ≡ υ_r ▹ (u ; El′) is a coherence of whiskering. υ_r ▹ u is r′, moved along the cells of lower dimension of the lift. Those are of type ≡, and ▹ El′ carries them to cells of type ≡ between families. Then o′_r gives σ_r, moved along the o′ of lower dimension. The induction on k is the one for the w_u of a structure on ⋆, so nothing new happens at k ≥ 2. *Write in:* "moved along" in step 4 is along the images under ▹ El′ of the lift cells of lower dimension.

## 3. What cites (lift) into ⋆, and (unit) at ⋆

- **Uniqueness, (unit) at C := (h ≡ [σ]).** Let h : μΔ → σ be a morphism into the structure on ⋆: a family F := h_X over μΔ with cells of type ≡ at the entries. Then (μΔ, F) with these cells is a structure of Δ′. (lift) for Δ′ gives v : U′ → μΔ with v ; F ≡ El′. Then u ; v is an endomorphism of μΔ, so it is ≡ 1 by (unit) at an object. So F ≡ u ; v ; F ≡ u ; El′ = [σ], at every entry. **This is what (effective) uses** ("t is h up to the cells at the pieces"), and what §11 calls uniqueness.
- **U-1, (unit) and (unit-β) at ⋆ for any C.** These follow from the uniqueness above by (CYL-ind) along the join of h with [σ], which is a cylinder over the telescope of h. (unit-β) needs that the join at h := [σ] is ≡ to refl. The join there is a composite of (unit) cells at the object μΔ. That it is ≡ refl is (unit) at μΔ once more, at the motive "this composite ≡ refl", which (unit) at an object allows for any C. *This is not in the note.* Either write it as a lemma, or check that nothing on the sheet uses (unit) at ⋆ beyond uniqueness. A grep finds no explicit use of "(unit) at ⋆". So the lemma is needed only so that (con) at (lift) keeps one uniform statement, with B allowed to be ⋆.
- **(effective), (DESC), (DESC-maps), and the rows of §11** use (lift) into ⋆ and the uniqueness. Both are given.

## 4. The side ▷

▷ needs ⋆ read with families at ▷ and their cells before the source. That is the mirror of the base clause. It holds as a reading because every rule of the sheet is stated for both sides, and the model's duality that swaps the sides carries first structures over ⋆ at ◁ to those at ▷. *U-2, to write in:* the sentence on bases should say that ⋆ may be read at either side, with cells in the gap of that side, as the note says. Then (effective) at ▷ is the mirror of (effective) at ◁. Nothing beyond this reading is needed.

## Open items

| Item | Owner |
|---|---|
| U-1: (unit) at ⋆ for any C, by (CYL-ind) and a second use of (unit) at μΔ, or the check that only uniqueness is used | "Design a universe of ω-categories" |
| U-2 and the sentence for step 4: write in | same |
