# Check of the critical-branching proof for planar operads (Q2 and Q3 of planar-operad-squier)

*2026-12-22, thread "Check the strict inner interchange proof", at the coordinator's request. Object: `conjectures/answered/planar-operad-squier-branchings-2026-12-22.md` (as sent, commit 4698d77c), against the prompt `conjectures/answered/planar-operad-squier-prompt-2026-12-22.md`. The reviewer wrote neither. Argument level, by hand, plus a finite check by script. The companion `-comparison` (Q1) was checked by another thread and passed (`reviews/planar-operad-squier-comparison-check-2026-12-22.md`). Below only its §1 is used, except where stated.*

## 0. Verdict

**The proof is correct. I found no gap in §§1–3 or §5.**
- *Q3* (orthogonal, terminating, linear) holds: the operation spaces are discrete, with the normal forms as components. It needs only the cell description of the free operad (`-comparison` §1), not Q1. So Claim D of `slot-coherence.md` §2.6 (T2) holds at argument level for the systems (R1)–(R3) of §2.5.
- *Q2* holds for the **full** family: one cell for each finite set of distinct moves with connected overlaps that covers its tree. Nullary operations and identity right sides need no special treatment.
- §4 passes from cubes to formal globular generators through Q1. Section 3 below gives a direct argument, so Q2 does not need Q1 either.

## 1. The general proof

| Step | Check |
|---|---|
| Supports are nonempty | yes. A left side that is an identity could be applied again at an edge of the same colour, against termination |
| Cells of the free operad are the pairs (T, S) | yes. Supports are connected sets of vertices, so a component of S has a connected union. Different unions are disjoint, and contracting them gives a tree of generators. Expanding it recovers (T, S), also when one factor sits directly under another |
| Zero faces | deleting s from S, even when this splits a component. The resulting product is the cell already assigned to (T, S∖{s}) |
| Faces at one land over proper reducts of T | yes. Reduction is stable under contexts, and linear rules keep each hole once. When a factor becomes an identity, its neighbours become adjacent. Their move sets stay disjoint, so the product is again a pair (U, S′), and any new move at U simply does not occur in S′ |
| The induction is well founded | order by (rank, number of vertices, size of S). A factor of T has rank at most that of T, because its reductions lift to T. Ordinal rank covers infinitely many rules |
| The return ball exists | the reducts of T other than T form a down-closed set with one normal form, so by §3 at that stage its complex is contractible. On the rim some coordinate is one, so the rim already maps there. The extension can be made cellular |
| §3, pushout | the points of K_R outside B_R are the cells with source T, once each. The attaching maps agree on common zero faces. No injectivity on B_R is needed |
| §3, retraction | recomputed. The point (−1; 0, …) and the factor λ give a path that stays in the cube on supp(t) ∪ {r}, stops when some coordinate is one, and fixes B_R. λ is finite, since its denominator is at least 1/2. It is continuous for infinite R in the weak topology |
| Limit stages, conclusion | compactness, and Whitehead. The map to normal forms is operadic, because convertibility is a congruence |

**No circularity.** §2 uses §3 for the down-closed set below T, and §3 uses only the face instructions for cells whose sources lie in that set.

**The caution in §1 is right.** With rules a → b, a → c, b → e, c → e the pair filler must bound the confluence diamond. Attached along a constant loop it leaves π₁ = ℤ. So "one filler per critical branching" is a true statement only with the prescribed boundaries.

**Scope.** "Critical branching" means a set of moves, not only the consecutive chains of an Anick resolution. For aaa → 1, the word aaaaa has the set {0, 1, 2} and also {0, 2}. A presentation that uses a smaller family is not covered here; the note says so.

## 2. The orthogonal case (Q3)

- With no critical pairs, two distinct moves at one tree have disjoint supports. Nested moves count as disjoint, as the prompt requires.
- Then every cell is a product of rule intervals. Its zero faces omit a move and its one faces perform it, and the other moves have exactly one residual each. This is literally the cube complex of the prompt, which settles (a).
- For (b), any chosen move r at T works. The innermost-leftmost choice is one option, and nothing depends on it. For finite R, the cell S without r is a free face of S ∪ {r} once larger sets are removed: its only other cofaces at T are larger, and cells over trees that reduce to T are not present yet at that stage.
- A largest reducible tree need not exist, and is not used.

## 3. A direct replacement for §4

§4 shows that a formal presentation with these boundaries is acyclic in the strict sense and then applies Q1. For Q2 alone this can be avoided.
- Let Π be a formal presentation in which the filler of a critical S has, as its two sides, a formal pasting of the zero faces and a formal pasting of cells over proper reducts, with a common rim.
- Suppose the formal operad and the cubical operad X agree up to equivalence below the current dimension. The formal pastings have realizations that are unique up to contractible choice. The first is homotopic, relative to the rim, to the union of zero faces. The second lies over the proper reducts, so it is a legitimate return ball for X.
- Attaching discs along homotopic spheres, into equivalent cofibrant operads, gives equivalent operads. So the agreement continues, and Π presents the operad X of §3, for that choice of return balls.

This uses only that the realization of formal composites is coherent, which the prompt grants. §4's own route is fine if Q1 holds.

## 4. Computer check

`tools/planar_branching_resolution.py` builds the cells below a given tree. It takes the zero faces as given, finds each return chain by linear algebra over proper reducts, and extends to products by the Leibniz rule. Then it checks that every return problem is solvable, that ∂² = 0, that reduced homology vanishes mod 2 and mod 10007, and that π₁ is trivial. For π₁ the pair fillers are actual reduction paths. The retraction of §3 is not used, so this is a separate test of its conclusion.

| Systems | What they test |
|---|---|
| aa → a, aa → 1, aaa → 1; ab → 1 with ba → 1 | self-overlaps, identity right sides, critical sets of up to 5 moves, a non-Anick family |
| a → b, a → c, b → e, c → e; one rule written twice | several moves with the same support |
| monoids: associativity and both units | overlaps with a nullary operation and identity right sides, up to 5 moves |
| two orthogonal systems by hand, one overlapping one with constants | nested disjoint moves, nullary operations |
| 60 random orthogonal and 60 random overlapping confluent systems, up to 4 trees each | 78 have a rule with identity right side and 41 have a nullary operation in a left side |

All pass. Three negative controls are detected: leaving out the critical pairs, leaving out the critical triples, and leaving out the squares of nested disjoint moves.

*Limits.* The check is about chains and π₁ below given small trees. It does not test the topological statements, colours, or infinite systems.

## 5. What follows

- Both checks have passed: Q1 in `reviews/planar-operad-squier-comparison-check-2026-12-22.md`, and Q2 and Q3 here. So Claim D for (R1)–(R3) is proved at argument level and independently checked. "Settle chapter 8's multimap judgment" (S40) owns lifting the "given Claim D" condition from the rewriting form.
- Nothing is left open by this check.
