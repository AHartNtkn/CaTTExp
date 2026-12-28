# Honesty review: grades of initial algebras in the Rocq kernel (PR 1966)

2026-12-22. Reviewed at `1008b63b`: `rocq/Kernel/ObjectGrades.v` and `ObjectGradesExamples.v`. Compared with spec §3.2 and §9.1 as they stand on main, and with ledger S82.

**Verdict: passes.** The rule is sound for the fragment it covers, relative to (O-init-g), which the spec has as a lemma at sketch level. There are no hidden axioms. Two hypotheses need work before the hook can be assembled (points 1 and 2).

## What was checked

- **Build and axioms.** The full build passes. `rocqchk` reports no axioms, no type-in-type, no unsafe fixpoints and no assumed positivity.
- **`mu_rule` against (O-init-g).** The grade is the largest over the source parameters of the least grade each one has, and at least 1. A smaller grade says more, so this is the right direction. A source parameter without a mark gives no grade. A compound source gives no grade, even when it mentions no sort, which is a restriction and not an error.
- **`inv` operations.** Only X → X is allowed, for each sort. An `inv` operation out of a parameter or between two different sorts gives no grade. Two `inv` operations X → X keep the grade.
- **(T-init) in the ledger.** The gap with two `inv` operations of arity 2 or more is no longer open: S82 records it as refuted for every n ≥ 1, and the spec now allows only X → X. The PR matches the restricted statement.
- **D3 of S82.** (O-init) needs an unbased sort or a base with the mark. The D3 case cannot be stated here: a sort with a map to a parameter is not a declaration (`Brep.v` rejects it), nor is a mark `grpd` on a sort, and both get no grade. (O-init) itself is not encoded. Whoever adds based sorts or marked sorts to `Brep.v` must add D3 as a rejected example.
- **`grades_subst`** is exactly the `objects_stable` field for this hook, given the same for `extra`.

## Points

1. **`grades_unfold` assumes more than `objects_natural` provides.** It asks that no definition has any BREP name. `objects_natural` gives only `plain`: no definition has a name that has a rule. Some BREP names have no rule at any index, for example `mk_brep b_all 0 5 2`, whose sort position is among the parameters. There is a table of definitions that is `plain` and defines that name (checked in Rocq). So `plain` does not imply the hypothesis, and the theorem as stated does not give `objects_natural`. The conclusion does not need it: with the hypothesis "if `brep_rule` accepts b at some index, then b is not defined", the proof goes through with a small change (checked). `brep_natural` in `BrepNatural.v` has the same hypothesis, so R2's planned bridge from `plain` to `separate` (`archive/port-scope.md`, row R2) has to go this way too, or `plain` has to cover every name that is not reserved for definitions.
2. **`extra` cannot see the grades of subterms.** It is a function of the marks and the term only. A FULL object over an initial algebra needs the grade of that algebra, so `extra` would have to repeat the whole recursion, BREP case included. It would be better to give `extra` the computed grades of the arguments, as `mu_rule` has them.
3. **Name the rule precisely.** `mu_rule` is (O-init-g). It gives `grpd` grades, not truncation, so the comments should cite (T-init) only for its condition on Δ.
