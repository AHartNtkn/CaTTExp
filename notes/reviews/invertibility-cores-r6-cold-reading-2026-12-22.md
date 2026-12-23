# Cold reading of the revised round-six cores prompt

*2026-12-22, thread "Rewrite the kernel summary sheet", at the coordinator's request. The object is `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` as of PR 2071, by "Get the groupoid core by comprehension". By hand. I compared the known results with their checks and did not reprove them.*

**Verdict: ready to send, with the edits below.** The lead question is general and well posed: every cut d ≥ 2, then the general form for every graded sequence, then the k-cores. The prompt is self-contained. The known results are stated at the strength of their checks.

## Corrections of content

1. **The encode–decode sketch was wrong as written.** It used the fibrations Hom_X(iⁿx, iⁿ–) over X. X lies over N, so homs between different grades are empty. For y at the grade of x, the colimit at y is the hom of T, but at iy it is empty. So the shift is not an equivalence, and the family does not descend to T. *Repair:* with r and s the grades of x and y, use Hom_X(i^{s+n}x, i^{r+n}y). Replacing y by iy then advances n by one. The conclusion for points at a common grade is unchanged. `groupoid-core.md` §1.18 has the same slip in F_n := (iⁿ)* L_X(iⁿx).
2. **The globe tests asked for too much.** Their premises asked about cells of every level ≥ k, while spec §3.9 and the check ask about level k only. The outline of cut one verifies only level 1, so it did not meet the premise as written. The level-k form is the one that the check proves sound. Test (i) also used "k-groupoidal" with an index that differs by one from item 4's.
3. **The gluing lemma was stated for all globes and then used for points.** The points form is now the one stated (`truncation-from-homs-points-only-check-2026-12-22.md` §5), with the reason why A_0 still needs the higher globes at d ≥ 2.
4. **Free fibrations.** "Together with their cells" did not say which cells. On the side of q ↓ C they are the cocartesian cells of item 7.
5. **The consequence used for (4)** follows from items 7 and 8, not from item 8 alone.

## Wording

- A note at the top says what changed since the previous version.
- Transport stability in item 8 says which family must factor through w, as (LOC-fib) does.
- "Items 1–7 have no recursion into objects" is now "items 1–8".
- The computation of the source of c_X is said to hold at every cut, as the check of the absorption note found.
- "Radial uniqueness" is replaced by what it says.

## Compared, no change needed

- Item 8 against (LOC-fib) in spec §9.2, base change and functoriality included.
- Cut one against both checks: absorption, the four comparisons, the retraction for (4), and points at d = 1.
- The three obstacles at d ≥ 2 against §5 of the cut-one check.
- The countable structure still interprets item 3 with the globe tests, because its invertible cells are those of the underlying (∞,ω)-category.

## Owner

The slip in `groupoid-core.md` §1.18: "Get the groupoid core by comprehension".
