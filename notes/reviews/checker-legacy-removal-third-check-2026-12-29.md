# Review: removing the legacy paths from the checker (PR 4467, third round)

Reviewer: the review thread, 2026-12-29. Head c16fe654c against its merge base with main, 8bec93ca7. The second round is `checker-legacy-removal-check-2026-12-29.md` (S175).

**Verdict: it holds, and S175 is answered.** Only the listed items changed verdict, and nothing newly passes. I found no reachable superseded path. Of the flags that are left, every one but `--opaque-all` changes no verdict. `--opaque-all` changes thousands, by design, so the note's sentence about the flags needs one correction. That is not a blocker.

## 1. Only the listed items changed verdict

I ran all 121 numbered vignettes on both builds and matched each item by file, label and occurrence.

- Base: 24,713 items, none failing. Head: 24,636 items, 240 failing.
- **240 items go from ok to failed, and no other verdict changes.** Nothing newly passes and nothing is added.
- Per file, the failures are exactly the note's two tables:
  - the 170 from the formers (04:8, 06:13, 07:6, 08:1, 09:4, 10:1, 13:4, 14:9, 18:1, 21:4, 22:17, 24:25, 25:21, 26:7, 27:4, 38:4, 39:7, 40:14, 41:20);
  - plus the 70 from Inv (02:2, 04:2, 08:6, 09:1, 10:2, 17:1, 19:8, 20:7, 21:3, 22:1, 23:2, 29:12, 40:5, 41:7, 45:1, 46:8, 75:2).
  - Together that is 28 files, which is what the note says.
- **77 items are gone, all `fail` items that were refused before.** 73 are in their own file, and those match the note's deletion table vignette by vignette (04:5, 06:2, 07:2, 08:1, 10:1, 13:2, 14:2, 19:1, 21:1, 22:11, 24:9, 25:8, 26:4, 27:4, 28:3, 30:10, 38:2, 39:1, 40:2, 41:1, 78:1). The other 4 are the same items counted again in files that import them.

My 75 in round two used a different test ("unknown name" or the refused former, read from the head's message). The author's selection compares each message with the base, which is the better test. The difference is two items.

## 2. The remaining flags

These are the flags left in `main.rs`: `--quiet`, `--md`, `--raw-print`, `--goals`, `--rocq`, `--lint-marks`, `--infer-marks`, `--hole-sweep`, `--rw-sweep`, `--unfold-opaque`, `--opaque-all`, `--cohinv-audit`, `--canon` and `--serve`. I ran the corpus with each of the following and compared every item's verdict with the plain run:

| Flag | Files | Verdicts changed |
|---|---|---|
| `--raw-print`, `--lint-marks`, `--cohinv-audit`, `--unfold-opaque`, `--canon` | 121 | 0; the same 28 files exit 1 |
| `--goals` | 120 (one was killed for memory) | 0 |
| `--md` | 121 | the exit codes match the plain run file by file (its format is not parsed) |
| `--infer-marks` | 97 (the rest were killed for memory, or stopped) | 0 of 23,298 items |
| `--opaque-all` | 121 | **6,493 items change** and 43 more files fail (e.g. 05-nat `add_z`) |

`--opaque-all` makes every typed `let` opaque and checks the file that way. That is what it is for (README: "where do proofs use unfoldings?"). It does not choose a superseded path, so it is not legacy. But it is not a tool that "re-runs items in a changed copy and reports", as the note says. It changes the verdicts of the run itself. **Correction:** the note should say so, or the flag should report its findings beside a plain run, as `--unfold-opaque` does. `--canon` is missing from the note's list of flags.

I did not run `--hole-sweep`, `--rw-sweep` or `--serve`.

## 3. Nothing superseded is reachable

- `legacy_inv`, `old_inv`, the (PS-fac) and (OBJ-seg) label read, and `catch_unwind` are gone from `checker/src`.
- The flags named in S175 are gone.
- `inv_coh_raw0` (`cohinv.rs`) is the rule for variables and coherences, then the datum routes. No label is read.
- The environment variables left are debug prints, plus `KEEP_CHECK`, which asserts that a traversal leaves a term unchanged and decides nothing.

Three comments are stale and should be fixed with the next change:
- `check.rs` near 3082 still says "Only the formers the rebuild has not reached keep their labels (legacy_inv)".
- `grpd.rs` near 429 says the label is still read for a former, "counted as legacy". The code calls `inv_coh`.
- `cohinv.rs` near 756 says "before the label is read".

## What is open

- The 240 failing items are owned by the checker thread: 170 return with their slices, and 70 with the rebuild of Inv. The deleted `fail` items come back with their slices (the note says where their text is in git).
- S175 can close once this merges. The flag sentence and the three comments are small corrections for the author.
- I did not rerun the cross-check. The author reports 12,709 / 228 / 0 / 39 / 0 before merging main, and a run on the merged head is in progress.
