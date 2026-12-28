# Where the soundness and canonicity of structures over ⋆ missed the higher cells, and the recheck against the repair

*2026-12-28. Thread "Prove the whole kernel sound", at the coordinator's request. The defect: an entry r : u → v over ω of dimension k ≥ 2 over ⋆ could take as value ω any cell between maps of total objects, and that makes the kernel inconsistent. The repair writes such an entry as an arrow with the further input ⟦Dᵏ⁻¹⟧, with entries ≡ for its boundary. The defect and the repair are in the note directed-cells-over-the-sort on the branch of PR 4263 ("Prove every rule is well typed"), where the ledger item is now S155.*

## 1. The step that was wrong

**Soundness, `structures-over-the-sort.md` §4, step 1:** "Read ⋆ as V in the signature. Since V is an object, this is a signature of the present §6, with base V and middle V." The step checks that every **fixed family** w is a map to V (size lemma). It does not check that every **cell value** ω is a cell of V of the same dimension. It is silently assumed. For arrows it is true: a map of total objects over S that need not preserve lifts is an arrow of V over S, in the gap after S. For k ≥ 2 it is false. The k-cells of V over S are the families over S ⊗ Dᵏ, and transport along them is pseudo in the fibre (directed-cells-over-the-sort, §2, on the branch of PR 4263). The sheet's ω could be lax in the fibre. So "the signature over V" was not a signature of §6 when Δ had such an entry with a lax ω, and step 1 had no first structure to take. The counterexample of that note is exactly such a Δ.

**Canonicity, `structures-over-the-sort-canonicity.md` Proposition 2, bullet "Cells over ω":** "An arrow of M is an arrow k → k′ with a map over it. Take G of the syntactic cell, and ω_c." This treats every cell entry as an arrow. For k ≥ 2 the k-cells of M = triples (k, L, v) are, in their L-part, cells of V, so they are pseudo in the fibre, and ω_c need not be one. The same silent restriction, at the same place.

**Why the readings passed it.** Each reading checked the proofs against the entries that its examples used. Those were maps d, arrows, and cells ≡ (universes, descent, Img). Only one reading asked what a 2-cell value over ⋆ is: `reviews/lift-into-the-sort-derived-check-2026-12-28.md` §2, which said that nothing new happens at k ≥ 2. That was wrong on the sheet as it stood (C-5 of the second reading). The others did not ask:
- `reviews/structures-over-the-sort-check-2026-12-27.md` checked step 2 (closure of Y′), not step 1's reading of cells.
- `reviews/structures-over-the-sort-canonicity-check-2026-12-27.md` checked Proposition 2 for entries and fullness, and read "cells over ω" through T's fullness, again at arrows.
- My own reading of the duality (`reviews/duality-over-the-sort-reading-2026-12-28.md`, B-4 and the B-5 addendum) took the proof of S139 as given and only changed the variance.

## 2. The same step elsewhere

I looked for every place that reads ⋆ as V, or M, at cells of dimension ≥ 2.

| Place | Relies on the step? | After the repair |
|---|---|---|
| Soundness of first structures over ⋆, `structures-over-the-sort.md` §4 | yes, step 1 | holds (§3) |
| Canonicity, `structures-over-the-sort-canonicity.md` Proposition 2 | yes | holds (§3) |
| Diagrams, the same note §3 (V_J(j) = Fun(j/J, V)) | yes, inherits Proposition 2 | holds: V_J's cells over S ⊗ Dʲ are, vertex by vertex, families over S ⊗ Dʲ |
| Canonicity check, `reviews/structures-over-the-sort-canonicity-check-2026-12-27.md` §5 step 3 ("the cells over ω exist because T is full"), on which the open instances rest | yes, arrows only (C-1) | holds |
| `first-structures-restrict-over-groupoids.md`, "Cells over ω" | yes (C-2) | holds: the source is (P(Y), Dʲ), and over a groupoid k*(P ⊗ Dʲ) ≡ (k*P) ⊗ Dʲ |
| Canonicity §4, "Descent, (lift) at the test ⋆ itself" | yes (C-3) | holds with the repaired condition on Δ |
| (lift) into ⋆, `structures-over-a-base.md` §7a step 4 ("by induction on the dimension") | yes | repaired on the branch, for cells ≡ only |
| Last structures with middle ⋆, and cells of cones in ⋆ (`kernel-soundness.md` S.2, the *last* row) | partly. The middle cell r of X.N is an arrow, so it was always covered. Cone cells of dimension ≥ 2 in ⋆ with lax values were not inconsistent, but "read ⋆ as V" did not cover them (C-4 of the second reading) | the branch restricts their ends; then the row holds |
| Descent, (effective) and (universal) | no: the bases are a pushout and a cylinder A ⊗ I, whose only directed cell is an arrow | unchanged |
| Universes (`structures-over-the-sort.md` §3) | no: d is an arrow-level map, e is a cell ≡ between arrows | unchanged |
| The signed places, ⋆⁻ and mixed signs (`duality-over-the-sort.md` §§3, 4) | through the proof of S139 | holds (§3), at both signs |
| Full over B, B = ⋆ (`structures-over-a-base.md` §2) | no: it is about arrows, [⟦D¹⟧, X] → X ↓ X | unchanged |
| Over a base B that is an object | no: r ▹ p is a whiskering in every dimension, a cell of B | unchanged |

## 3. The recheck against the repaired rule

After the repair, the values over ⋆ are of three kinds: families w (maps S → V), arrows ω̂ between families over S ⊗ Dʲ (maps of total objects over S ⊗ Dʲ, that is arrows of V over S ⊗ Dʲ in the gap after), and cells ≡ between such (paths in V).
- **Soundness, step 1.** Each kind is a map, an arrow or a path of V over some base. So "read ⋆ as V" now gives a signature of §6, and step 1 holds. Steps 2 and 3 do not see cells and are unchanged. The first structure exists, and (lift), (unit), (nat) follow as before.
- **At ⋆⁻.** The same with V⁻, the classifier of the cartesian families, whose arrows over S ⊗ Dʲ are maps of total objects G → F. Directly, by the proof of S139 at that variance, or by transport along X ↦ X°, which sends the repaired entries to repaired entries: an arrow with input Dʲ goes to an arrow with input Dʲ°, which is Dʲ up to the boundary entries. Mixed signs: per carrier, as in B-4.
- **Canonicity.** Proposition 2's bullet now covers every directed entry, since every directed entry is an arrow over a base: an arrow of M over S ⊗ Dʲ is an arrow of G X_s with a map over it, and one takes G of the syntactic arrow and ω̂_c. Cells ≡ are paths in M, with both parts of type ≡. The diagram case §3 and the four-variance addendum B-5 go through unchanged, because they reduce to Proposition 2 per entry.
- **The other direction** of §3 of that note (an old entry with a pseudo value is one of the new ones) is now read, in the branch's directed-cells check, §3.

## 4. Corrections made, and one for the ledger

- Brackets added at `structures-over-the-sort.md` §4 step 1, at `structures-over-the-sort-canonicity.md` Proposition 2, at the S139 row of `kernel-soundness.md` S.2, and at the verdicts of the two readings named in §1 and of my duality reading. Each says that the higher cells were not covered and that the argument holds for the repaired rule of PR 4263.
- **Second reading:** `reviews/cells-over-the-sort-recheck-reading-2026-12-28.md` (thread "Verify the repaired inner interchange proof") agrees, with C-1 to C-5. All five are written in above and at the places they name. Brackets were also added to the last row of `kernel-soundness.md` S.2 and to the rows over ⋆ in `theorem-r-proof.md` S.3 and in `kernel-coverage.md`.
