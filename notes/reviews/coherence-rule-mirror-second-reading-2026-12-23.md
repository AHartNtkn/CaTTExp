# Second reading: the coherence rule under the mirror

*2026-12-23, "Find unbiased rules for the kernel", at the coordinator's request. Read: `coherence-rule-mirror-check-2026-12-23.md` (all of it), and the wording of sheet §§2 and 5 and chapters 2 and 8 that came with it. §2 below was computed by hand and then run in the checker.*

## Verdict

**The proof holds, and so does the new wording.** Every instance of (coh′) goes to an instance under the mirror, and gap g goes to gap n − g. In the first gap the interchanger points the other way.

**The checker did not agree at first, and now does.** It refused the interchanger of two maps with one input in the first gap, in both directions. It never accepted a wrong direction. This is repaired, and each case of §2 is now in vignette 56.

**Rocq agrees where it has the case.** `rocq/Core` has cells in the last gap only for maps with one input, and shapes at the leaves of one vertex. It has no general input word yet (§3).

## 1. The proof, step by step

| Step | Result |
|---|---|
| §1, the table of the mirror | right. The k-cells of an object are the (k+1)-cells of the kernel, so ends are exchanged for k even and kept for k odd |
| §2, the word is reversed and g goes to n − g | right |
| §3, the sign computation | recomputed: both sides are (−1)^{p+q} b ⊗ ∂a + (−1)^q ∂b ⊗ a, for a of dimension p and b of dimension q |
| §3, the cases of SC | right. The operation case goes to the operation case, and the two other cases do not mention a direction |
| §4, the interchangers | right, see §2 below |
| §5, contraction and (coh-β) | right. The order of the list is kept, and contraction commutes with the mirror |

## 2. The interchanger in each gap

For two arrows a, b that stand in this order in the word, the boundary of a ⊗ b is

∂(a ⊗ b) = 1⊗b − 0⊗b − a⊗1 + a⊗0.

So the source is 0⊗b followed by a⊗1. In words: **the source does the later shape of the word first.** This one sentence gives every case. In the table, u ⇒ v means that the interchanger goes from "u first" to "v first".

| Case | Word | Interchanger |
|---|---|---|
| one input, α on f and β on g in f ; g, both in the last gap | x, ⟦α⟧, ⟦β⟧ | β ⇒ α |
| the same, both in the first gap | ⟦β⟧, ⟦α⟧, x | α ⇒ β |
| the same, one in each gap | ⟦β⟧, x, ⟦α⟧ or ⟦α⟧, x, ⟦β⟧ | none, in either direction |
| h : (A, B ▸ Z), α on X → A in its last gap, β on Y → B in its first gap | X, ⟦α⟧, ⟦β⟧, Y | β ⇒ α |
| α on X → A in its last gap, ω on h in the middle gap | X, ⟦α⟧, ⟦ω⟧, B | ω ⇒ α |
| ω on h in the middle gap, β on Y → B in its first gap | A, ⟦ω⟧, ⟦β⟧, Y | β ⇒ ω |
| ω on h : (D, C ▸ Z) and α on (A, B ▸ D), both in the first gap | ⟦ω⟧, ⟦α⟧, A, B, C | α ⇒ ω |

The mirror exchanges the first two rows. It takes the fourth row to itself with α and β exchanged, and it exchanges the fifth and the sixth. This agrees with the theorem.

The third row is not in the note that was read. It is the reason why a lax and an oplax cell have no interchanger: the input x stands between them.

The other rules of the sheet with a fixed direction follow the same sentence: (arrow) with the cell on either side of the interval, and (lift→).

## 3. The programs

**Checker.** Before this reading it accepted each case with a multimap in the direction of the table, and refused the reverse. For two maps X → Y in the first gap it refused both directions, with a typing error. The reason: it lists the maps of the first gap in the order of the word, last map first, but read `whiskR` and `whiskL` in the old order. They are now read from the maps that stand around the cell, as `mcomp` was already. All other vignettes give the same results as before. Two remarks.
- In the first gap, a coherence other than `whiskR`, `whiskL` and `mcomp` that whiskers a cell by maps is still refused inside such a type. This refuses too much, never too little. It is written in `checker/README.md`.
- `->[1]` between two cells was silently read as `->`. It is now an error, because a gap is named only at a cell between maps.

**Rocq.** `interchange_directed` (`Core/ContractExamples.v`) is the first row: β ⇒ α is accepted and the reverse is refused. `total_cell_D1_D1` and `square_back_refused` (`Core/PlanarTreeExamples.v`) are two shapes at the leaves of one vertex, with word ⟦a⟧, ⟦b⟧: b ⇒ a is accepted and the reverse is refused. Two cells at two different vertices are refused (`two_vertices_refused`), so the other rows cannot be tested there. When the input word is added to Rocq, the table above gives the tests.

## Items

- **M-1.** The table of §2 as tests, when `rocq/Core` gets the input word. The step is listed in ledger row S40, with "Settle chapter 8's multimap judgment".
