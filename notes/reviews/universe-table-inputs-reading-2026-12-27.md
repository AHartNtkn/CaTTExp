# Reading of the older inputs of the table proof

*2026-12-27, ledger S139 (P-2). By "Design a universe of ω-categories". By hand, argument level. It reads the inputs that `universe-split-and-table-reading-2026-12-27.md` cites and does not judge: the matching construction (`conjectures/outbox/directed-universe-family-matching.md`, all of it), and the comma for ordinary structures with the size lemma (`directed-universe-gluing.md`, the inputs and the size lemma; `directed-universe-canonicity-review.md` §1; `directed-universe-family-gluing.md` §§3–4; `directed-universe-family-contexts.md` §2).*

## Verdict

**Both hold, given the older results they name.** I found no gap to repair. What remains assumed is listed in §3, and one item there, the interpretation of terms over a varying diagram, is a real open proof (P-1).

## 1. Matching

| Step | Check |
|---|---|
| Object variables can be moved to the front | ✓ Their type ⋆ has no free variables |
| Maps T → S₀ are families of objects that occur in the completions | ✓ The completion theorem, for each variable separately. T is a space of names, not a general category |
| One more variable: maps T → L are maps u : T → S with a choice of the field over u | ✓ This is the property that §5 supplies |
| Matches are K ×_H K | ✓ A path in a total space is a path in the base with a path in the fibre |
| A longer list of diagrams changes H only by a monic map | ✓ Both completions are univalent, so C → C′ is monic. Each L represents the same choices, so H is the pullback of H′ |
| Descent to the image R of K → H | ✓ R → H is monic, so K ×_R K = K ×_H K, and the diagram on R is the restriction of the generic one. No term is descended along a quotient |
| Display of a map field | ✓ A map W ×_S T_S(X) → Y over S, with W restricted to its core. The fibre at s consists of the multimaps from the X_i(s) to Y(s) |
| Display of a directed cell | ✓ One restriction to the whole boundary. Separate paths for a shared face would give a different space, as the note says |
| Display of an identification | ✓ Pullback of L → L ×_S L along the two ends. Directly above ⋆ it is the display of equivalences |
| Every variable has type ⋆, then directed steps, then identifications | ✓ By `rocq/Core/Typing.v`: `has_arrows` is false on an identification, and `gap_ok` at a positive gap is false there |
| The example with four points | ✓ The 24 matches of A restrict to the 4 permutations that commute with (12), then to the 2 that fix the point 3 |

## 2. The comma and the size lemma

- **Ordinary structures in the comma.** The projection to the syntax has a left adjoint, which puts ∅ beside the syntactic part, and a right adjoint, which puts the points of the syntactic part. So first and last structures of the comma lie over those of the syntax, and the semantic part solves the problem *relative* to that. The notes use this relative problem and not the plain semantic one, which would be wrong.
- **The supply of triples (k, L, w).** ✓ For a small family X with a syntactic name, the triangle fixes w, and semantic univalence contracts L with its equivalence. This needs k in the triple. Without it the family of all L would forget the name.
- **A structure is the union of its small parts.** ✓ Each operation has a source of size below κ, by the condition on slots, so a small part can be closed in λ steps below κ.
- **First and last structures survive a larger universe.** ✓ Maps from the union to a last structure are a limit of contractible spaces. Maps from a small first structure to the union are a filtered colimit of contractible spaces, since the source is κ-compact.
- **Nested structures.** ✓ This is the step with content. An outer carrier occurs in the sources of an inner first signature. So a structure at b restricts along a → b, and the section of first structures is left adjoint to the projection. For last structures it is right adjoint, dually. Adjoints between accessible categories are accessible, so one rank serves all parameters. It depends on the variance condition of the kernel's grammar.
- **The comma entry.** ✓ With C = E ×_B Arr(B), the pullback of C along the identity section of Arr(B) is E. So E is small if B and all a ↓ b are small, and the converse uses the usual closure.

## 3. What is still assumed

| Input | Where it stands |
|---|---|
| Interpretation of terms over a varying diagram, with its substitution comparisons (`directed-universe-dependent.md`) | P-1, "Check canonicity of the closure rule" |
| The size lemma, read a second time | P-1, the same thread |
| The relative first and last rows of the old gluing theorem, and its readout at free shapes and numerals | `kernel-soundness.md` §62 and `canonicity-new-kernel-assembled.md`, which have their own ledger rows |

So the canonicity of the general rule and of mere closure rest on the same open proof, P-1.
