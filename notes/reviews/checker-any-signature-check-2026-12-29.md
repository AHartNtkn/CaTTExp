# Check of PR 4440: `Any{Δ}`, the export, and the notes N-1/N-2

*2026-12-29, "Review the checker's new features". Follow-up to PR 4438 (`checker-full-over-star-check-2026-12-29.md`).*

**Verdict: passes.** There is one difference from Rocq that is harmless (D-1).

## 1. `Any{Δ}`

**Can `car(Any{…}; X)` get anywhere without being inferred?** No. `Any{Δ}` makes the same brep as `First{Δ}` (`sig_mk_star(false, …)`), and skips only `sig_table` at its creation. Every use as an object goes through `infer`, which asks for the table: `car(Any{…}; X)` as a type, a term `y : S -> car(Any{…}; X)` in a context, `ups`, `liftS` and `UnitB`. All of these are refused with the first signature's own message, for example "ends in a carrier over an object, so the next entry is o". If Δ is a legal first signature, `Any{Δ}` *is* `First{Δ}`, and `car(Any{(X)(m : S → X)}; X)` is accepted, which is right. So `Any` adds only the rows Mor, Nat and NatB, and (nat) calls `sig_any` (sig.rs l. 957). A Mor with a contravariant entry is refused at (con) by the condition on C.

**`sig_any` against `between_any` (Places.v l. 127).** Both ask for covariant sources and target, and that the target is not the total object of El (`not_total`). The entries over ⋆ are checked by `check_star` in both. That covers the self value, another variance and another source, all refused under `Any` too. There is one difference:

*D-1.* An entry that ends in a carrier over ⋆ **without its value** is accepted in `Any{…}` by the checker, also in the middle of the signature: `Any{(X)(F : Fib(X))(z : S → X)(y : S → X)}` passes NatB, and so does a cell `q : z → z` without a value. Rocq's `entry_ok` asks `closed es` before each further entry, so it refuses the middle case. Like the checker, it accepts the case where the entry is last, since `any_signature` does not ask `closed` of the whole list. This is harmless for (nat): (nat) is "1_σ is initial among the morphisms out of σ", which holds for any signature with covariant entries, and the value is only further data of a morphism. "No value" was refused for the existence of first structures, which `Any` does not have. But it is an "other verdict" that replay may show. Either make `sig_any` ask for the value after such an entry, as Rocq does in the middle, or list it as a known difference. The first is simpler.

## 2. `over_object` (rexport.rs)

X → B is written as `P` (a projection) only if B mentions no entry, and every later entry that ends in X is followed by its cell o, which mentions that entry and p but not its own w-side. Otherwise it is a field. That is the condition under which the first signature would have read it as a base. It only changes what Rocq is asked.

## 3. Orientation in replay.ml

For a motive whose two ends are both U(Ψ), replay supplies `Some (Cocart, After)`. U(Ψ) lies over a core, which is a groupoid, so every variance and side give the same family, and the choice does not change what is proved. It only matters to the table, which wants one. The fact that it applies only when *both* ends are structures is right: a pulled-back family has its own orientation.

## 4. N-1, N-2, KEEP_CHECK

The two comments say what my review asked. With KEEP_CHECK set, every subterm that a `keeping` traversal leaves alone is traversed again in full, under `Keep::Nothing` with a fresh memo, and asserted unchanged. The callback cannot have side effects there: the term was kept because it has none of the variables the callback acts on.

## Corpus

Default: 0 failures. KLIM_LEGACY: only vignette 75, by design. KEEP_CHECK=1: every vignette passes except 103, which had not finished after more than 10 minutes of CPU (no assertion fired; the assert would abort at once). The full re-traversal of every kept term is quadratic on 103's large terms, so this is cost, not a failure. The author's own KEEP_CHECK run, which they will report, should cover 103 with a longer limit.
