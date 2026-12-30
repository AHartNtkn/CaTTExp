# Second review of PR 4557: the export of a cell beside maps (S180), heads d5228a8c7 and e740ced74

Reviewed 2026-12-30 after the author's fixes for the first review (`checker-s180-beside-check-2026-12-30.md`) and after main was merged in, with S182 and S186.

**Verdict: not yet.** Everything that could be run passes. But the export of 177 and 179 runs out of memory on the PR head (B-4), so the strings result and the pentagon still have no second check, and those two files are the point of S180.

## What was fixed

- `beside_head` keeps an empty slot as `Mm::Slot`, and copies every other argument as a generic variable, so an identity map in a slot is a real plug. This is the right reading after S182.
- The `M` line (mv as con) is gone from `rexport.rs` and `replay.ml`. mv is now exported as the plain coherence it is in both kernels, so S178(a) had no cause left.
- replay-known.txt has no S178 or S182 lines left, only the 12 S185 lines of 180.
- The constant-string parses in acbca.rs are gone (G-1 of the first review).
- The S180 row is corrected: 176 to 179 belong to S186.

## Cross-check, run here

At d5228a8c7, files 18, 38, 40, 41, 74, 163, 166, 167, 168, 170, 172, 173, 176, 178 and 180:
- every let is exported, and items are accepted by both or refused by both;
- 0 other verdicts;
- the 12 known differences are 180's S185 lines;
- 16 items had no answer within 20 s. I checked the headline ones earlier with longer limits: ONE (173:23, 24), 168:75 and 167:38 are accepted by both.

At e740ced74, 171 run alone (MEM=8, LIMIT=1500): 1,627 items, all accepted by both, 92 of 92 lets exported. That includes THIN (171:167) and 171:146, the last S178 line.

So AUT, LOOP, D1′, DE, THIN and ONE now have a second check that agrees.

## B-4 (blocking): the export of 177 and 179 runs out of memory

`kcheck --rocq` on vignette 177 at e740ced74, alone in a 16 GB container, was killed by the kernel at 14.0 GB anon-rss. 179 was killed the same way, so neither file exports anything. For comparison:

| run | peak memory | time |
|---|---|---|
| plain kcheck on 177 | 1.3 GB | 21 s |
| export of 177 on main | 3.9 GB | 133 s |
| export of 179 on main | 4.0 GB | 248 s |

On main the S180 items are skipped. So the generic heads cost more than 10 GB once S186 lets these items reach `beside_head`. A likely cause is one generic head, with its coherence check, for every occurrence and no memo; this was not measured. The repair must bring the export near main's size, then 177 and 179 must be run. Until then the triangle, the pentagon and strings (177) have no second check.

## Minor

- e740ced74 commits `rocq/.nia.cache`, a binary cache of a tool. It should be removed and ignored.
- S188, opened in the review of PR 4565, is the same finding as S186. It is closed as a duplicate in this PR.
