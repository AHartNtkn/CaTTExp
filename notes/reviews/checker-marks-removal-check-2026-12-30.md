# Review of PR 4578: marks removed from kcheck (S94)

Reviewed 2026-12-30 at head abe3c4e1a. The review was asked to check the PR against the coordinator's six-point list, not only against the diff.

**Verdict: holds.** Every point of the list is met. No accepted item depends on a label, and the verdicts match the PR's claims. There are four minor findings (M-1 to M-4), none blocking.

## The list, point by point

**1. Mark syntax, the object-mark judgment, label reads and opaque marks are deleted.**
- `^inv`, `^ps` and `^{…}` are refused with a pointer to the entry to write, and FULL and SUB are refused.
- `Marks`, `--lint-marks`, `--infer-marks`, the evidence layer (`by`, `uniby`, `epsby`), (LAM-inv) and the old Inv(ev₁) route are gone.
- A grep of `src/` for mark, label and evidence finds only:
  - item labels of checks, which are names;
  - lemma labels in `rw`;
  - stale comments (M-2).
- Inv is reached only by being built:
  - `des` refuses with "(DES) needs … inv";
  - the export's `Des` case writes a built term or refuses "Inv of … is given, not built".

**2. What has no replacement is refused and listed in S94.** The S94 row lists ps and mix, linv, grpd k for k ≥ 2, use₁ at level 3 and in inner gaps, Inv of LamC, a datum for formers, the trunc 1 filler (30:14), T-lim at n ≥ 0, (T-init), (T-hom-pt) and the squash filler. The status column of that row is stale (M-1).

**3. The vignettes are rewritten with data entries.** They use `{e : Inv(x)}`, `{g : Grpd(C, 1)}` and `{t : Trunc(C, n)}`. 23, 45 and 46 are deleted, as are the linv probes of 04 (setid becomes a let).

**4. The README section "What the checker accepts beyond the kernel" is gone.** Its seven items end up as follows:
- cones, cones with lax arrows, tcut and first structures are now in "Notation for limits and initial models" as notation, with producers that the kernel checks;
- the object-mark judgment, the trunc n parameter of a coherence head and the evidence layer are listed under "Gone".

**5. spec/10-surface.md Q3.1 and Q3.2 agree with each other and with the checker.** Entries replace marks. Implicit `{…}` data are filled only by a built Inv. ps means the entries of Inv(□_r) written out, which the checker refuses until it is built (S94). Q6.2 and Q9.1 are adapted the same way. Q9.1's "the elaborator writes the filler where a construction gives it" is a plan; the checker refuses it under "a datum for formers".

**6. Vignettes ≥ 100 are unchanged.** No file numbered 100 or more is in the diff, and every item of those files has the same verdict as on main (see below).

## Verdicts, main's checker on main's files against the PR on its files

I compared every numbered vignette item by item.
- Files ≥ 100: identical.
- Files < 100: failures go from 213 to 199. The changes:

| file | change |
|---|---|
| 19 and 20 | 8 and 7 FAILED → ok (opaque Inv by L.c and L.d) |
| 23, 45, 46 | deleted |
| 04 | the linv probes removed |
| 29 | 12 items ok → FAILED (grpd 2, a listed gap) |
| 30 | gpdid ok → FAILED (trunc 1 filler, a listed gap) |

- No other item changed its verdict. That includes 05:96 and 41:39, 42 and 45, the two shared-variable bugs.

## Probes

The probes are in this review's history and were run with the PR's kcheck.

| probe | verdict |
|---|---|
| implicit `{ia : Inv(a)}` with no entry for the argument | refused |
| the same with an entry | ok |
| `inv_l(a)` without an entry, and of comp(f, g) with Inv of g only | refused |
| of comp(f, g) with both entries | ok |
| `Inv(comp(f, g))` as an entry (about a non-variable) | refused |
| an opaque let with a non-invertible body, used invertibly | refused |
| a Grpd(D, 1) parameter filled from nothing, or from another object's Trunc | refused |
| an Inv entry in a coherence's context, (a : f → g, Inv(a)) ⊢ g → f | accepted: the context contracts to (x, y, f), and the type to f → f |
| Grpd and Trunc entries in a coherence's context | refused (review D-1) |

## Second check

Files 05, 08, 18, 19, 22, 24 (grpd datum), 40, 41, 72 and 74:
- 3,201 items accepted by both and 7 refused by both, with 0 other verdicts and 0 known differences;
- 160 of 160 lets exported.

The 24 items not exported are all refused items ("Inv of … is given, not built", or an opaque definition), so nothing accepted is missing.

## Minor

- **M-1.** The status column of S94 still says "the grpd_k reads left are level 3 … and the rest are β, Λ, cones, opaque heads, ps and evidence". The row's text says no label is read. Bring the status in line: what is left are gaps, refused.
- **M-2.** Stale comments that describe the mark routes:
  - check.rs:2301 ("The `trunc n` atom of `Marks` is the surface shortcut");
  - the doc of `trunc_provenance` ("witness atoms and head telescope parameters");
  - the `TrK::Cum` doc ("The atom stays only when …");
  - syntax.rs:84 ("a label for reports");
  - grpd.rs:428 ("an object labelled trunc n");
  - syntax.rs:508, an evidence doc comment now attached to `Store::tm`.
- **M-3.** A `Trunc(D, 0)` entry does not give D's grpd₁ datum: `flip`, which takes `{gc : Grpd(C, 1)}`, is refused at D with only `{td : Trunc(D, 0)}`. On the sheet, ⋆^{≤n} is the telescope with grpd_{max(n+1,1)} (S74), so either Trunc(C, n) should carry those entries, or the gap should be listed in S94. The refusal is safe either way.
- **M-4.** In M-3's case the message reads "D has no grpd₁ datum here, and Inv(ev₁) is not reached: another former: MM", but D is a variable, not a former.
