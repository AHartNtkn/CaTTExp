# Reading: `shape-form-metatheory.md`, the rows for (pairs)

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. Read: the whole note, §1 of `arrows-into-limits-as-shapes.md`, and the statements cited from Campion arXiv:2311.00205 (§§2, 3, in the source of the paper) and arXiv:2311.00200 (the statement of Theorem B, not its proof). By hand, argument level.*

## Verdict

**(pairs) is sound in Cat_ω for every k and j, and the rows for Theorem R, T5 and canonicity are right.** One citation did not cover what it was used for (P-1). A published theorem does, and with it the proof is shorter. The corrections are in the note.

| Part | Verdict |
|---|---|
| Theorem S | true. Step 2 cited a lemma that covers k = 1 only. Repaired, **P-1** |
| Theorem R, the package | right. The entries of Inv were misnamed, **P-2** |
| T5 (conservativity), the row in Gl^J | right |
| Canonicity | right, with one dependence to state, **P-3** |

## P-1. The top cell in C

The first version argued by induction on k + j: the boundary is a colimit of smaller pairs, then the top cell is attached, strictly by Steiner, and "strictly or weakly" by Lemma 3.6 of arXiv:2311.00205.
- *The boundary step holds.* Both sides are the colimit over the pairs of faces other than the top one. ⊗ preserves colimits in each variable, and each generator (a, b) lies in a smallest Q_{a,b}.
- *The top step was not covered.* Lemma 3.6 decomposes □¹ ⊗ ΣC. So it speaks of k = 1, for which `reviews/canonicity-cells-of-cones-check-2026-12-23.md` §4 used it. For k, j ≥ 2 it says nothing about ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧, and j = 1 needs a duality.
- *What does cover it.* Theorem B of Campion's pasting theorem (arXiv:2311.00200): for a torsion-free complex P, the pushouts that attach the d-cells to the (d − 1)-skeleton are preserved by the inclusion of strict into weak ω-categories. Loop-free Steiner complexes are torsion-free (Forest, cited there), and λDᵏ ⊗ λDʲ is strongly loop-free. So Dᵏ ⊗ Dʲ is free in C on its atoms, directly. No induction on k + j is needed.
- *Published or not.* Lemma 3.6's own proof, and Proposition 2.5 of the same paper, rest on that theorem. So the repair adds no new source of trust. It names the one that was used.

*Flagged or complete.* Campion's Theorem B lands in ω-categories without completeness. Completion is a left adjoint, so it keeps the pushouts, and the disks and their tensors have no non-identity invertible cells, so they are complete already. In a further monoidal localisation of C, such as the coinductive one, (pairs) holds too, since an equivalence is preserved.

## P-2. Theorem R

The package is that of (A1) and (prod): no data, and as solutions the inverse data of one map. This space is contractible when the map is invertible, and empty otherwise. At each vertex the interpreted shapes are the constant ones, so Theorem S decides it. For each pair (k, j) one solution is chosen once, so substitution keeps it strictly. The term is closed, so (nat) and (nat-β) reduce to unit coherences. *Corrected:* the entries of Inv are two one-sided inverses with their two cells. There is no further coherence.

## The T5 row

- *Source.* ⟦Q_{k,j}⟧ is a cell complex with constant sources, so it is componentwise by the row for colimits. *Target.* ⊗ is componentwise with (G2).
- *The map.* c_{k,j} is a term, so its interpretation in Gl is a map of Gl over c_syn. Its C-part sends each generator to the tensor of the two C-parts, so it is the map of Theorem S. The comparison on generators in the row is a check of this and not a further condition.
- *Inv* is detected on the two parts. The syntactic part is the rule. ✓
- The claim that the earlier objection, that most cones are not componentwise, falls away is right: the row speaks of no cone.

## P-3. Canonicity

§17.3 of `canonicity-new-kernel-assembled.md` goes through with ⟦Dᵏ⟧ in place of I: the comparison is fixed by its value at the pair of identities, m(1, 1) = c_{k,j}. Two remarks.
- "§17.3 alone" is right for the row, but the gluing itself uses the shape equivalences of the *term model*, in the free comparison at arrows. (pairs) supplies them, as the clause did.
- I did not run the script. The note gives this to the author of §17.4, once the sheet changes.

## Items

| Item | Owner |
|---|---|
| P-1 to P-3 | done, in the note |
| `canonicity-new-kernel-assembled.md` §17.3, "The input": may cite Theorem S when the sheet changes. As it stands it is right, for k = 1 | the owner of that note |
| The clash run without the clause's rules, once the sheet changes | "Settle what the surface may identify", as the note says |
