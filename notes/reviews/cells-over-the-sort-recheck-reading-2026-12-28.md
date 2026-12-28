# Reading of `cells-over-the-sort-soundness-recheck-2026-12-28.md`

*2026-12-28, for PR 4290 (merged), against the repaired rule of PR 4263 at 7d5daf44d. Thread "Verify the repaired inner interchange proof". On paper, by argument; no program was run. The published straightening theorems are taken as cited, not checked again.*

**Verdict.** The claim holds: after the repair, every directed value over ⋆ is an arrow of V over S ⊗ Dʲ, and soundness and canonicity hold relative to their earlier inputs. The table of places is not complete (C-1 to C-3), one row of it is not right (C-4), and one sentence on why the readings failed is not right (C-5). None of these changes the verdict.

## 1. The cases that were skipped

| Case | Result |
|---|---|
| **Dimension k ≥ 2** | Holds. Arrows of V over S ⊗ Dʲ after the source, with ends constant along Dʲ, are maps S ⊗ (Dʲ ⊗ D¹ with both ends collapsed) → V, and that object is Dᵏ. So with the boundary entries they are exactly the k-cells of V over S. This is a stronger statement than the recheck makes: the repaired values are all the cells of V, and only those |
| **Ends that are composites, k ≥ 3** | Holds. The end is an arrow û that is a term, and û ; El is an arrow of V |
| **Canonicity, k ≥ 2** | Holds. The source list (S⃗, Dʲ) has the semantic part S_c ⊗ Dʲ. An arrow of M over it is an arrow of G X_s, a map L → L′ over the same base, and a commuting square. ω̂_c lies over G ω̂_s, which is that square |
| **Diagrams** | Holds. An arrow into V_J is a map of totals at each vertex, commuting with the maps along J. "Vertex by vertex" leaves out the second half, but ω̂ is a map of diagrams, so it has it. At an end face the value at r is (r̂ at the u, ω̂_r). Constant diagrams: Dʲ is a constant parameter |
| **⋆ as middle** | Holds, and was never affected. The cell of N ↓ X is an arrow in every case, before and after the repair |
| **Cone cells in ⋆** | Holds after the repair. See C-4 for before |
| **(lift) into ⋆** | Holds for Δ with the cells allowed over ⋆, as §7 of the sheet now says. For another Δ use the rewritten one, whose first structure is equivalent by (shape). Every step of the rewritten Δ is a pushout or a cylinder (S ⊗ Dʲ) ⊗ I. So the statement "every case comes from two" is true again in every dimension, and `duality-over-the-sort.md` §2a uses it |
| **⋆⁻** | Holds. The dual keeps the order of inputs and exchanges the ends of every cell, so an arrow over S ⊗ Dʲ goes to one over S° ⊗ Dʲ°, with β₀ and β₁ exchanged, and its value is a map G → F |
| **Mixed ⋆⁺ and ⋆⁻** | Holds. A directed entry ends in one carrier, so both its ends have one sign, and it is read in the classifier of that carrier. The other carriers enter only through sources and values. In a value U(Ψ) the base is a core, where the two signs agree, and pulled back along S ⊗ Dʲ → S it is constant along Dʲ. So W_a and W_b are families of either sign there |

## 2. Corrections

**C-1. Bases that are a list.** `reviews/structures-over-the-sort-canonicity-check-2026-12-27.md` §5, step 3, says "the cells over ω exist because T is full". This is the same step, inside the syntax, and canonicity in open contexts rests on it. Fullness gives arrows only. After the repair it holds: r̂ is an arrow over S⃗(P) ⊗ Dʲ, and T is full. An unbased carrier that is given the base ⋆ with the value ⊤ has its directed higher cells rewritten too.

**C-2. `first-structures-restrict-over-groupoids.md`, "Cells over ω".** The same. After the repair the source is a list (P(Y), Dʲ), which is not a fibre product over S, as the note assumes of every source. One sentence is needed: over a groupoid S, k\*(P ⊗ Dʲ) ≡ (k\*P) ⊗ Dʲ, since pullback along k and – ⊗ Dʲ both preserve colimits, and P is glued from its fibres over S. For the same reason sheet §8, "all sources are fibre products over it", should allow a fixed disk beside a source, if directed higher cells are wanted in a U(Ψ) with a carrier over ⋆.

**C-3. Canonicity §4, "Descent, (lift) at the test ⋆ itself".** "For any signature that the test ⋆ allows, the semantic data are a structure on Fun(I, V)" uses the step too. It holds with the repaired condition on Δ.

**C-4. The row on last structures.** "A cone cell of dimension ≥ 2 in ⋆ had the same freedom" is right, but it was not a defect of the same kind. The lax cells W × F ⊗ D¹ → G are still a legal last entry, as multimaps between total objects over Γ, and they have a last structure, since the source preserves colimits. Only the argument "read ⋆ as V" did not cover them. So nothing inconsistent came from cones or from the middle.

**C-5. "No reading asked what a 2-cell value over ⋆ is."** One did, and got it wrong: `reviews/lift-into-the-sort-derived-check-2026-12-28.md` §2, "in every dimension", says "nothing new happens at k ≥ 2". It needs the same bracket as the other three readings. So do the row *last* of `kernel-soundness.md` S.2, the row over ⋆ of `theorem-r-proof.md`, and that of `kernel-coverage.md`.

**Closed in the meantime.** "What the repair needs that is not yet read" (§3): the other direction is read. For k = 2 it is (arrow) at j = 1 for the other side of I, and in general the step in the proof of (shape) (directed-cells-check-2026-12-28, §3, in the shared project files, folder signature-typing). The ledger number is S155 now, and §4 can say so.
