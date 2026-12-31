# Review of PR 4735: (T-hom-pt) at n = 1 as a checked term, and imports that keep each file's meaning

*2026-12-30, thread "Review the checker's new features". Head e1992d07f, base 7ffb1d486. I read vignettes 280 to 286 (statements and imports) and `notes/truncation-from-homs-by-cubes.md` §4 and §6. In `elab.rs` I read `read_alone`, `import_plain`, `import_as`, `define_core`, `include` and the change in `same_def`, and in `parse.rs` `new_name` and the lexer.*

**Verdict: it holds.** The theorem's hypotheses and conclusion are the ones asked for. I found no way to make a name change its meaning through the new imports, or to identify two `con`s or opaque names.

## 1. (T-hom-pt) at n = 1

- **Hypotheses.** `tr1D`'s c and m are, word for word, those of `cCb` and `mCb` in vignette 234. They are 205's `cS1` and `mS1` at K := Core(C), W := ⊤, q := !, e := incl. So they are the homs between points being 0-truncated, with W = ⊤, and nothing else.
- **Conclusion.** `comp(sP_187(C), d1(C)) == id(P3(C))` is the type of vignette 187's `gdP`, the datum (s, ε) of `trunc 1` that `tt1e` gives ‖A‖₁. `tr1D` is `gdP` at `tr1C` and `tr1M`.
- **No assumptions.** Vignettes 280 to 286 have no `symbol`, no opaque block and no `trunc-datum`, `trunc-lim` or `families` pragma. The datum pragma that 187 carries is for ‖A‖₁ (`tt1s`, `tt1e`), not for C.
- **Native.** 286 with its imports: 5,842 items, 0 failed, 29 s.
- **The note matches the terms.** Every name §4 cites exists where it says: `gsc`, `gsm`, `hc0`, `hm0`, `hQc`, `hQm`, `u_RZ` (285), `sgmE` (283), `RZ`, `ZR` (231). §4 step 7 is `kE` and `kEq`/`kEo` in 286. §4 says (cubes) is used once, for one endomap, and the file agrees. §6 gives n ≥ 2 an owner. One small fix: the note says `zeta`, and the term is `zeta_234` since PR 4698.

## 2. The new imports

**What changes.** `import "f"` reads f once (`read_alone`), with none of the importer's names in scope, and caches the result per path. Its names then come in only if each is absent here or `same_def` to the one here. Otherwise the import is refused, with the file of each meaning named. `import "f" as p` binds p::name, `p` may stand for one file only, and a name with `::` cannot be defined (`new_name`). `include` reads in place, through `define`.

Pragmas are per file (`run_file` sets `surface` and `insert` from the file's own text and restores them), so a file read alone does not take its importer's mode.

**Attempts** (all on the head):

| Attempt | Result |
|---|---|
| define `two` here, then import a file where `two` is another term | refused, both files named |
| a transparent `let ok` here, then import a file where `ok` is opaque | refused |
| `import "x" as p` and `import "prelude" as p` | refused, "p is the prefix of another file" |
| `include` of the same file twice | the second `con J` and opaque `ok` refused, by `define` |
| x imported as p and also plain | one `J` (`J(c) == p::J(c)` by refl) and one `ok`; `p::ok` stays opaque |
| `let p` beside the prefix `p` | allowed, separate names |
| `p::J_beta` for a `con` under a prefix | the right β, accepted |

## Minor

- m1: `import_plain` adds `let_src`, `notation`, `fams` and `star_cells` with `or_insert`, so the importer's entry wins without a check. For `let_src` this is harmless, since the names already passed `same_def`. `import_as` copies no `let_src`, so a p::name is not elaborated again at arguments outside normal form under `surface` (PR 4676). That gives a refusal, not a wrong statement, but it is worth a line in the README.
- m2: the note's `zeta` should be `zeta_234`.
