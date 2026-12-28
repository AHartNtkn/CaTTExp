# S129: the (D, D) kept-head reading, plan

State on main: `rocq/Core/StructuresDualGeneralTable.v` (PRs 4171, 4216) builds D-images of structure formers as T_R⁻¹(F′[e]), with each comparison of heads computed once and kept in a table. Results:
- In the build: 22 survey rows, plus 5 of 9 last lift cells (Ep2 passed with step 4 for via whiskerings, refused since they are (con) terms).
- Outside the build: the lift cell at E3, (nat-β) at E3, EG and Q, and the last lift cell at Q i=11.
- Refused: (nat-β) at Ep3, the last lift cells at Ep2 (since (con)), Ep3 and Q i=12, and (unit) at Cs. The lift cell at EG did not finish in 60 min.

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
4. `xwhole` once the reader accepts cells over a tree without shapes; then the exchanged rows, with c abstracted to a variable at the second pair. **Done for Ep2 while whiskerings were via terms** (PR 4264, 2026-12-28, after the reader fix S148, PR 4219); since PR 4257 they are (con) terms and Ep2 is refused again. In `StructuresDualGeneralTable.v`:
   - two via terms whose arguments match only up to an exchange are compared as wholes (`xwhole`): contract the marked cell, (coh-β) on each side, and one coherence joining the two values over the contracted context;
   - when the marked cell's argument is not a variable, or a later argument differs (at Ep2 a loop on f ; g at g = lc₂ against g = lc₃), the later arguments are written over the earlier ones and the comparison is made over that prefix of the arity, then substituted back (`xwhole_m`); `xwhole_tri` compares the marked cells first;
   - a head's comparison whose untripled entry has different arguments at a use is retried with those entries tripled (the masks of step 1, now also with D);
   - a head is compared only with the same head at the dual index. Without this, a positional retry compared lc₂ with lc₃′ and built an untyped cell; that was the last failure at Ep2;
   - the whole comparisons (and `xhat`) are checked by the kernel against D-side ≡ P-side before they are used; the retry and `flip` are not, but every row is checked by `svD` at the end, so they can only make a row fail.
   Still refused: (nat-β) at Ep3 and the last lift cells at Ep3 and Q i=12 (Q 12 rerun with this change, outside the build), not yet traced again.

## Stopped (2026-12-28)

Anthony stopped the formalization here; it goes to an external team. State for resuming:
- On main: steps 1 and 4 for via terms. Step 4 no longer fires, since whiskerings are (con) terms (PR 4257); `last_rows_tb` expects Ep2 refused.
- Branch `claude/s129-con-port-1798446587` (on top of the (con) branch of "Move the formalization to Rocq"): `xwhole_con`, the masked retry in the D mode and the same-head check in `makeS`. `xwhole_con` works over the D side's arity without the value p, with p and the P side's arguments written over the earlier entries (`abs_alls`: every choice where arguments repeat), contracts the last pair (`pairs_at`), applies (con-β) on each side, joins the values (refl or one coherence) and finishes with one (con). At Ep2 one of the two whiskering pairs checks. The other has a repeated argument (x₁ twice), and the version that tries every abstraction had not yet been run.
- Ep3, traced (scratch in /mnt/project-files/r2-wip/s129-exchange/README.md). The exchange also sits inside composites, comp(u, lc₂) against comp(u, lc₃), not only inside whiskerings. One pair is a plain coherence cell against a whiskering with different types, so it needs the transport of the tripled entry. One coherence over the used part of the context (`xcoh`) did not help.
- Steps 2 and 3 are not started. Step 3 is needed for (unit) at Cs.

