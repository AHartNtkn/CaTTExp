# Review: removing the legacy paths from the checker (PR 4467, second round)

Reviewer: the review thread, 2026-12-29. Head 571eecbb6 against the merge base fc191cfe9 and the head of the first round, 4b44f943b. The first round is in `checker-betac-arrow-derived-check-2026-12-29.md`.

**Verdict: what the PR does is right, but it leaves old paths reachable. Under Anthony's rule they block.** On 2026-12-29 Anthony ruled that legacy code has been banned since the start of the project. The coordinator asked that superseded code that can still be reached (fallbacks, legacy modes, flags that choose an old path) count as a blocking finding. The four things the author asked about hold. But the old Inv judgment is still reachable, both by default and by a flag. Five more flags choose old paths. And 75 `fail` items now pass for the wrong reason.

## The four questions

1. **The flag folding kept each default.** The diff against 4b44f943b removes 192 flags. Each valued `kenv` flag is inlined with its default; for example `KOTL_OBJ` is now `"W,L,l1,k1,B,uy"` and `KOTL_ORD` is `"W,L,l1,k1,!L0,B,uy"`. On vignette 38 :42, the refusal shows the same construction trace as before the fold (`rr 819 FOLD 812 MV2MV2 813s1 404 s2 407 SQE 814`). At :45 the trace has `rr 819` where it had `rr 820`. That is a counter, probably from the reset fold table, and it changes no verdict. 25 reads of the environment are left. All of them are debug prints, plus `KEEP_CHECK`. **Holds.**
2. **The refusals are plain errors.** In the paths the PR names, yes. A panic in the β-construction is now a refusal (`aclamc.rs` near line 404), and `internal_depth` is restored after it, which fixes S-1 of the first round. **Holds for the PR's paths.** See L-1 for the others.
3. **The corpus failures are exactly the listed items.** All 117 vignettes, 19,961 items, merge base against head: no failures before. 170 items pass before and fail now, and the count in each vignette is the note's: 04:8, 06:13, 07:6, 08:1, 09:4, 10:1, 13:4, 14:9, 18:1, 21:4, 22:17, 24:25, 25:21, 26:7, 27:4, 38:4, 39:7, 40:14, 41:20. No item newly passes, and no item was added or removed. **Holds.**
4. **The cross-check.** With Rocq 9.3.1 on the head I get 12,935 accepted by both, 228 refused by both, 0 known differences, 39 without an answer and 0 with another verdict. The PR says 12,937 and 37. The two items moved between "accepted" and "no answer", and the machine was busy, so that is the 20-second limit. **Holds.** Note S174, found today: the export never includes a `let`, so these numbers say nothing about lets that no check uses.

## L-1 (blocking). Old paths that are still reachable

- **The old Inv judgment by default.** `cohinv.rs` has a `legacy_inv` path. It counts `cohinv_legacy` and returns the given entries `GivC`/`GivD`, and it is reached without any flag.
- **`--old-inv`.** `old_inv` chooses the old Inv judgment (`check.rs` near 4660, `cohinv.rs` near 1280).
- **`--fold-inv`, `--no-lam-inv`, `--pseudo-default`, `--unfold-opaque` and `--opaque-all`** are still in `main.rs`. For each, either it chooses a superseded path, and it goes, or it is a current tool, and the README says why it is not legacy. `--unfold-opaque` and `--opaque-all` look like analysis tools. `--no-lam-inv` and `--pseudo-default` choose old judgments.

These are outside what this PR set out to remove, so this is not a defect in its diff. But under the new rule they need an owner and a date. My recommendation: the checker thread lists them in its next PR and removes them, or records which are current tools.

## L-2 (blocking). 75 `fail` items now pass for the wrong reason

75 items marked `fail` are still refused. But they are now refused with "unknown name" (their `let` used a refused former and is gone) or with the refusal of the old former itself. So they no longer test what their labels say. Example: 04-limits :50, "a cone over a pseudo pullback needs invertible cells", is now refused with "unknown name 'pb'". The count in each vignette: 04:5, 06:2, 07:2, 08:1, 10:1, 13:2, 14:2, 21:1, 22:11, 24:9, 25:8, 26:4, 27:4, 28:3, 30:10, 38:2, 39:1, 40:3, 41:4. Each should be rewritten on the current formers or removed. A test suite that passes only because it can't parse its own tests misleads.

## Smaller

- `elab.rs` near line 2166 still builds `Tm::BetaCL` for Lim heads that are not cones. The surface refuses those formers, so nothing can reach it. Under the same rule it should go, with the old formers' code, which the PR says is deleted in the next PR.
- `catch_unwind` stays as the way a panic in the β-construction becomes a refusal. That is acceptable as long as it maps to an error and not to a second path, which it now does.

## Owners

L-1, L-2 and the dead code: Build a runnable kernel checker and dogfood proofs. They are added to `notes/open-issues.md` as S175.
