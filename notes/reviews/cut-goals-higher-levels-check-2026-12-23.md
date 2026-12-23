# Check of `cut-goals-higher-levels-2026-12-23.md`

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. This reads the note (PR 3416) against `spec/kernel-summary.md` §6 on main: *The rule*, *Arrows into a limit*, *Structures in multimaps* and *Diagrams as inputs*.*

## Verdict

**The note is right, with one gap made precise (G-1) and one step filled in (G-2).** Neither needs a new rule. Steps 1, 2 (case 1, and case 2 without cell entries), 3 and 4 hold as written. The reduction is not circular. The level-n goal is a level-0 goal at a longer list, and the rule for structures in multimaps takes any list.

## Where ⟦Dⁿ⟧ goes, by kind of entry

| Entry of the row | Gap of the goal | Where ⟦Dⁿ⟧ lands | Rule | Holds |
|---|---|---|---|---|
| Case 1, μΔ: operations, and cells with ends built from earlier entries | any gap of L or R, including next to U | inside L′ or R′, a list of objects over Γ, since ⟦Dⁿ⟧ is over Γ | (lift), (unit) in the multimaps (L′, –, R′ ▸ Z) | ✓ |
| Case 2, operation entry e : (…, X, … ▸ C), e.g. A\C, C/A | after or before the apex W | the list (W, ⟦Dⁿ⟧) or (⟦Dⁿ⟧, W) replaces X. For C/A the entry becomes (W, ⟦Dⁿ⟧, A ▸ C): the shape sits between W and A, not at the end. That is the correct transpose | structure on a list | ✓ |
| Case 2, cell entry r : u → v with source X, its shape in the gap after X | **after** W | ⟦D¹⟧ after W, next to r's ⟦Dʲ⟧. "Their shapes stand together", as the clause asks | (lift), (unit) at an arrow into a limit, then §5 of `cells-of-structures.md` for n > 1 | ✓ |
| The same, with the goal's gap **before** W | before W | (⟦D¹⟧, W, ⟦Dʲ⟧): the shapes are on opposite sides | not the clause as written | **G-1** |
| Case 2, cell entry of type ≡ | either | either | the clause, after G-1 | ✓ |
| Gaps inside U's block | n/a | not a cut goal; it is a question for (cut)'s gap condition and (MIX-intro) | §11 | out of scope, as the note says |

## G-1. A goal gap before the apex, with a cell entry whose shape is after its source

The clause for arrows into a limit needs φ and r on the same side ("φ in the gap after W and r in the gap after X, or both before"). The note's Step 2 treats only "the shape in the gap after the apex". A level-n goal in the gap before W, at a cone whose cell entry r has its shape after X, is not an instance as written.

**Repair, inside the present rules.** The clause itself says what to do with a cell entry "in another gap": write the signature with an operation X → [⟦Dʲ⟧, T] in place of r, plus entries of type ≡ for its ends. The new limit is equivalent to U, by the universal property of the cotensor. So the goal transfers along the equivalence.
- The operation entry is covered in any gap ("an operation needs no such clause").
- The two end entries are cells of type ≡. The shape J of a cell of type ≡ satisfies X ⊗ J ≃ X ≃ J ⊗ X, since ⊗ preserves J ≃ ⊤ (`reviews/universality-from-last-structures-check-2026-12-23.md`, S-1). So such an entry can be written with its shape before X. Then φ and it stand together before W.

The note should say this in Step 2, or restrict that step to the gap after the apex and cite the clause's rewriting for the other gap.

## G-2. Step 3 at n ≥ 2

Moving d₀ along "that sphere of ≡-cells" needs the cells [σ^±] ≡ u^± to agree on their common boundary, so that together they form a sphere. They do. Their restrictions to the (n−2)-faces are both the (unit) cells at level n − 2, since (unit) is a single term family and is stable under taking faces (by (nat) at the face maps). So induction on n gives a sphere. This is the "moves along spheres of ≡-cells" of A1–A3 in `reviews/cells-of-structures-check-2026-12-23.md` §5. One sentence in Step 3 would cover it.

## Other points

- *Step 1's assumption* that a cut goal's gap is outside U's block is what the sheet says (§11, "a cut never moves it past the bound object"). ✓
- *Step 4* uses (unit) twice and the congruence of [–]. The cell between two solutions is again a multimap with one more input, so the argument iterates. ✓
- *The cross-references* in the note's table (`chapter8-brep.md`, `residuals-unary.md`, `reviews/cen-check-2026-12-22.md`) should cite the note once G-1 is in it. That belongs to the owner of S40(e1).
