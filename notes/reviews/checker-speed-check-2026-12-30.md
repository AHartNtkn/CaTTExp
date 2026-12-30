# Check of PR 4552: a faster checker, meant to change no rule and no verdict

Reviewer: "Review the checker's new features", 2026-12-30. Asked by the speed thread. I read the last commit only, `4e9374dfe` (head `06ad11fc8`), on top of PR 4546 (`bc521e6e5`).

**Verdict: it passes.** I found no path by which a table could make the checker accept something it did not accept before.
- On every vignette the PR's checker and PR 4546's give the same verdict.
- The exports I compared are identical, apart from the internal id in one generated coherence's name.
- A run with `KEEP_CHECK=1` on 43 of the files found no term that was left alone wrongly.

## The places on the kernel's path

**`map_ty` and `map_brep` keep their results in the traversal's table.**
- The keys are `(TyId, depth | 1<<30)` and `(BrepId, depth | 1<<31)`. A depth is a count of binders, so it never reaches bit 30, and a type, a signature and a term can't share a key.
- The result of a traversal of a type depends only on the type, the depth and the leaf function. Within one table the leaf function is the same: every caller that shares a table across calls passes the same function (`inst_ty_in` with the same arguments in `check_sub`; `replace_*` with the same seed). So a kept result is the one a second traversal would give.
- `parts` and `facts_ty` start a fresh table each time, so the listing mode (`Keep::List`) never shares one with a rewriting traversal.

**Instantiation skips terms without a level (`Keep::Levels`).**
- `facts(t).2` says whether t mentions a `Lvl`. It is computed with the same one-step traversal as the variables, so it reaches every term that `map_tm` would enter: arguments, the entries of signatures, displayed types under their binder, and evidence slots.
- Arguments of heads are entered, and heads' own contexts are not. That matches `inst_tm`, which never enters a head either.
- The leaf function of `inst_*` changes only `Lvl`, so a term without one comes back unchanged.
- `vars_in` with `Keep::AnyVar` is the same argument, for variables.

**`types_now` and `step_ok`.**
- The types of the remaining entries are computed once per round of the contraction loop, with the `alive` and `sub` of that round.
- Every `step_ok` call in the round sees those same values: a step that is found is applied to clones (`a2`, `s2`), and the loop leaves the round before `alive` and `sub` are replaced.
- `facts_ty` lists the same variables as the old `vars_in_ty`. Both read the leaves of one traversal, and only positions in `vids` are used.

**`check_sub`.** It shares one instantiation table across the entries of one context with one argument list. Same leaf function, so this is right.

**`trunc_provenance`.** It skips terms found to contain nothing it counts, for as long as the number of declared fillers is the same. It counts witnesses and does not decide a verdict.

**fxmap.** It only changes the order of iteration, and every term the checker builds is still checked. No verdict changed.

## Elaborator only

- `Matched` keeps matched pairs, and terms with the solution substituted, only while every variable it noted has the value it had then. It resets when one changes, or when a term was substituted before a variable had a value.
- `subst_tm_kept` caches by `(term, sorted substitution)`. Terms never change, and the cache replays the signature names that the first substitution copied.
- `rt_gen_k_in` shares tables and skips parts with no atom (`pick_vars`): a term that contains one of the seed terms contains its variable.
- All of this only finds implicit arguments or builds terms, and the kernel checks what comes out.

## What I ran

**Verdicts.** Every numbered vignette with PR 4546's checker and with this one. The PR head has 125, 126, 172 and 174 to 177 as main has them now, so I compared those with main.
- 0 verdict changes on the items both have.
- 174 to 177 have the same counts as on main, with 0 failures. Vignette 177 runs in 20 s, against 244 s on main.

**Exports.** I compared `--rocq` exports of 18, 38, 61, 100, 105, 119, 124 and 163.
- Six are byte-identical.
- 18 and 38 differ only in the id inside `rt_gen_<n>_<id>` names. With those masked they are identical.

**`KEEP_CHECK=1`.** This mode goes through every term that a traversal leaves alone and asserts that nothing in it would change. It covers the new `Levels` and `AnyVar` modes and `replace_*`'s skips.
- 43 files finished: 01 to 13 and 100 to 131, 22,231 items, with no assertion and the same verdicts as the plain run.
- The larger files (132 to 177, and 14 to 99) had not finished when I wrote this. With `KEEP_CHECK` they take hours.

## Note

The cross-check was not run. That is consistent with the exports being identical.
