# Check of PR 4557: S180 (a cell beside other maps), the S178 pruning, G-1

Reviewer: "Review the checker's new features", 2026-12-30. PR 4557 (head `fd6081d27`) has four parts:
- `beside_head` in `RExport::comp`, so that a composite with a cell in one slot and maps in others is exported as a coherence over a generic copy of its parts;
- the removal of 78 S178 lines from `rocq/Tests/replay-known.txt`;
- 32 new lines for vignette 171 under S182;
- the 16 constant-string parses of G-1.

**Verdict.**
- `beside_head` is faithful, and G-1 is right.
- Don't merge yet: the list of known differences is wrong in two ways (B-1, B-2).
- The S180 row overstates the result. Of the six main results, only AUT gets the same verdict from the Rocq table (B-3).

## `beside_head`

The generic copy:
- f's type gets a fresh object for each input and for the output.
- A map h_i gets fresh inputs, with its output fixed to f's input i.
- The cell gets fresh inputs for the maps its ends go between, output fixed to f's input p, fresh ends s and t, and the cell itself. Higher cells get a sphere of fresh ends at each level.
- `id0` stays `id0` at f's input, which matches the export's reading of an identity slot as empty.
- Variables and arguments are pushed in pairs, in the same order.

The type is `infer` of the composite over the copy.
- `gen_head` runs `check_head`, so the native checker also checks the coherence (pasting context, SC), and the Rocq table checks it again.
- A wrong copy can only be refused, by one checker or the other. It can't be accepted with the wrong meaning, because the item's own type is exported separately and has to match.
- Fresh objects for repeated objects make the copy more general than the instance. That keeps the context a pasting one, and the instance is a substitution.

## G-1

All 16 places are replaced by the code they stood for, with the same behaviour:
- `"none".split` → nothing;
- `match "" {…}` → the default arm;
- `o == "all"` → the body;
- `"17"` → `gl.get(17)`;
- `"9"` → `9`;
- the lists → arrays.

`acbca.rs` has no `String::from("…")` left.

## Cross-check of 163, 167, 168 and 170 to 173 on the PR head

I ran `cross-check.sh` on these seven files.
- All 413 lets are exported.
- 8,987 items are accepted by both, 30 are known differences, and 18 have no answer.
- **95 items get another verdict**, all with the same TYPE message: 8 in 167, 8 in 168, 45 in 170, 32 in 171 and 2 in 173. The script fails (rc 1).

**B-1. The 32 new lines for 171 are not read.** Each one begins with `/tmp/cc171/171-the-walking-arrow-has-one-arrow.txt:  `, which looks like grep output with the file name in front. `replay.ml` takes the text up to the first space as the item's name, so none of the 32 matches.

**B-2. 63 more items differ, in 167, 168, 170 and 173, and they are not listed.**
- 38 of them are among the 78 lines this PR removes.
- They come from vignette 172. PR 4551 rewrote it on main ("Derive the square of a constant arrow by naturality"), and 166 imports it, so 167, 168, 170, 171 and 173 import it too.
- With the old 172 these items agreed. That was my run on `c68b03696`, where the 78 lines showed as "agrees, and is listed".
- I exported 170 with PR 4546's checker (old 172), and with PR 4552's and PR 4554's (new 172), and ran the Rocq replay on each export:
  - old 172: 0 other verdicts;
  - new 172: 34 TYPE, with the same message as here.
  The checker change in between doesn't cause this: 4552 and 4554 give the same export, and the exports differ only by 172's new coherences (`sq_*` in place of `sc_SQn`).
- On main today these items are covered only by accident, by the S178 lines this PR removes. On main, 170 shows "34 known differences".
- The message is the S182 one: a composite whose slots are both empty in the table.

**B-3. The S180 results.** On the PR head:
- AUT (163:182) is accepted by both.
- LOOP (167:124), D1′ (168:78), DE (170:174), THIN (171:167) and ONE (173:23, :24) are refused by the table with that TYPE message.

So "no difference of its own" holds, since the cause is S182 and not `beside_head`. But the main results about the walking arrow still have no agreeing second check. That waits on S182.

## What to do before merging

1. Rewrite the 32 lines as `171-the-walking-arrow-has-one-arrow.ktt:<line> S182: …`.
2. List the 63 items of 167, 168, 170 and 173 under S182, with their cause: PR 4551's 172, through 166.
3. Say in S180 that only AUT agrees so far, and that LOOP, D1′, DE, THIN and ONE wait on S182.
4. Rerun `cross-check.sh` on the seven files. It should then pass with 95 more known differences.

Owner of all four, and of S182: "Build a runnable kernel checker and dogfood proofs".

S182 is now the item that keeps the walking-arrow results from a second check. It should be worked on next.
