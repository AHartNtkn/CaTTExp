# S129: the (D, D) kept-head reading, plan

State on main: `rocq/Core/StructuresDualGeneralTable.v` (PRs 4171, 4216) builds D-images of structure formers as T_R⁻¹(F′[e]), with each comparison of heads computed once and kept in a table. Results:
- In the build: 22 survey rows, plus 5 of 9 last lift cells.
- Outside the build: the lift cell at E3, (nat-β) at E3, EG and Q, and the last lift cell at Q i=11.
- Refused: (nat-β) at Ep3, the last lift cells at Ep2, Ep3 and Q i=12, and (unit) at Cs. The lift cell at EG did not finish in 60 min.

Scratch in /mnt/project-files/r2-wip/s129-exchange/ (GenX.v, XD.v, README.md):
- `xwhole`: exchanged via terms, compared as wholes. Waits on the reader fix of "Move the formalization to Rocq" (cells over a tree without shapes).
- `flip`: c3(cw⁻¹, y, cu) ≡ y′⁻¹, from the crossed comparison. Checks generically.

Next, for (unit) at Cs: entry C of the row at the dual index holds the D-image m of the lift cell at s, at arguments e′(x′) (some inverted). The D side has lc_s at D(args). The two have to be compared by reading u := the image of lc_s (`h_img` of its hat) on both sides: D-side at D(args)[s_D], dual side at the arguments σ′ found by matching u against the dual term. That is recursion on u:
- variables: cmpS of the arguments, or `flip` at turned ones;
- heads of u: kept comparisons. For coherence heads this is a congruence (one coherence over Δ̂ after contraction). For structure formers it needs θ/w and the unit cells η_A of comparing-translations.md §5, with each comparison joined to its unit cell at the diagonal (parts 1–4 there; part 4 is argued only).

Needed in code: a flag on cmpS/make_genS for "no D on the D side" (D-side map = identity), kept hats keyed apart from D-hats, and kept hats built from the arguments that actually differ at each use.

Steps, each its own PR:
1. Kept comparisons of coherence heads: the D side read with no D, entries tripled where the arguments of that use differ, and the unit cell η_A(a) as the comparison of equal arguments over objects. Built in `rocq/Core/StructuresDualGeneralTable.v` (the mode `md` = false, keyed by `key`), checked on f ; h ≡ g ; h from c : f ≡ g (`kept_comp`). The unit cell part is not built yet: an entry whose arguments agree while its two types differ is refused.
2. The trade of x̂ for w (θ/w) in the build of a kept structure former, with the value η_R(G(x)) at the diagonal.
3. The reading of u = the image of a head on both sides in `cmpS`, with `flip` at turned components; then (unit) at Cs.
4. `xwhole` once the reader accepts cells over a tree without shapes; then the exchanged rows, with c abstracted to a variable at the second pair.
