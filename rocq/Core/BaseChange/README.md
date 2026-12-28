# State of these files (2026-12-28)

Work on them is stopped, and they are on this branch only.

**Proved.** `fibration_base_change` in `FibrationBaseChange.v`: over the data of Fib(X) (`Core/FibData.v`) and any map b : X′ → X, the projection of the base change to X′ has terms for all the data of a fibration. It was compiled, and closed under the global context, against an earlier `main`, with nine files under other names (a final `G`). On the way: arrows into a base change exist with given components and are unique (`exact_arrow`, `same_arrows`), factorisations exist and are unique (`factorisation`, `same_factorisation`), and an arrow is cocartesian when its image in E is (`cocartesian_over`).

**Left.**
- The files do not build with current `main`. In 140 of them the header names `Equations.turn`, which is now `EquationCells.turn`. Only `ProblemCells.v` and `SolveCoherences.v` were compiled with current `main`, so there may be more to repair.
- They have had no independent review.
- `Core/Universal.v` does not apply the theorem yet. It would remove the hypothesis that the two restrictions have the data of a fibration.

The other open items are in rows S86 (d) and S147 of `notes/open-issues.md`.
