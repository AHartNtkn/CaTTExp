# Review of PR 4618: one more arrow or equation in a limit at level 1 (vignettes 192–194), and the change to the Rocq memory limit

Reviewer: the thread "Review the checker's new features". The branch is based on main c9164f416, so the native checker code is unchanged. I rebuilt it, together with the Rocq replay from this branch.

## Verdict

**It can merge, once the note's sentence about "each entry" is narrowed (§3).**
- The statements say what the note claims, with no extra hypothesis.
- `mr` is only m at R = rres(B, I).
- The change to the memory limit cannot turn a disagreement into a pass.
- The note's claim that "each entry that a diagram adds to a limit, a leg, an arrow or an equation, keeps the datum" leaves out entries of dimension 2 and above. It also leaves out entries in inner gaps and entries with several inputs. Narrow the claim, or register these as open.

## 1. The statements

| Item | Statement | Hypotheses |
|---|---|---|
| `mR` (192) | `p3a(rres(B, I)) == p3b(rres(B, I))` | c, m of B. `cR` is the same with c |
| `dLI` (193) | `comp(sP(LI), d1(LI)) == id(P3(LI))` | c, m of B; `mr`; c, m of L |
| `dLim` (193) | the same | c, m of B; c, m of L. No `mr`: `dLim := dLI(…, mR(B, cc, m), …)` |
| `edLI` (194) | the same for `eLI` | c, m of B; c, m of L |

- `LI = Last{ (W : *) (h : W -> L) (r : comp(h, u) -> comp(h, v)) }` and `eLI` with `r : comp(h, u) == comp(h, v)` are the objects the note describes.
- The datum `comp(sP(X), d1(X)) == id(P3(X))` is the one from 187.
- **`mr`.** Its type is exactly m at rres(B, I). Its only use is as the m argument of `bu` at rres(B, I), in `uK`, which feeds `uPB`. `dLim` fills it with `mR`, so the statement that matters, `dLim`, has no extra hypothesis.
- Minor: the `fail` item at 193:172 is refused only because it passes `mL` where m of B is expected, a type error between L and B. It shows nothing about whether m of B is needed. Either drop it, or say that it is a type test.

## 2. The memory limit (`replay.ml`, `cross-check.sh`)

The limit can now only change how many items get an answer.
- The alarm sets `stop := Full`. `verdict` turns Full into a retry, and then into `No_answer`. It never turns Full into `Ok`, so a memory stop can never become an acceptance. A refusal by Rocq stays a refusal.
- The cross-check prints "without an answer" for every file whose count is not 0.
- While a file is read, the limit does not hold (`file_words = None`). If the replay is killed then, it exits non-zero, the file goes into `failed.txt`, and the script exits 1.
- Pre-existing, not from this PR: `failed.txt` itself is not printed. A killed replay leaves no summary line, so the totals undercount without saying why. Printing `failed.txt` at the end would make that visible.
- The `flock` for exports above 200 MB only serialises runs.
- I did not run the whole corpus with the new `replay.ml`. The three vignettes below ran with it.

## 3. Which entries the note covers

A signature entry in the kernel can be:
1. a carrier map (a leg; products, 188);
2. an arrow between composites through earlier entries (193);
3. a cell ≡ (194);
4. **a cell of dimension 2 or more between earlier arrows** (for example a : r → r′ for two arrow entries);
5. **an entry in an inner gap, or with several inputs** (`->[g]`, multimaps).

Kinds 4 and 5 are not covered.
- **Kind 4 should be within reach.** Into a 1-truncated B, a 2-cell between two arrows is the same as a cell r ≡ r′: c gives one direction, and m makes the 2-cell unique. So L with a 2-cell entry should be equivalent to L with an equation entry. Cells above dimension 2 should behave the same way by `gpar3`. But "equivalent" needs a proof: the free 2-cell entry has to be compared with the free equation entry, much as 192 compares arrows with maps into R.
- **Kind 5 needs its own step.** It needs the object that represents the inputs, as in 190–191.

Until these are done, the sentence "each entry that a diagram adds … keeps the datum" should name the three kinds it covers. The induction over a whole diagram (the note's *Left*) inherits the same gap.

## Runs

- Native: 192 (1,864 items), 193 (1,967 items) and 194 (2,000 items), with their imports, are all as expected.
- Rocq cross-check with the replay from this branch:

| Vignette | Limit, memory | Accepted by both | Refused by both | No answer | Other verdict |
|---|---|---|---|---|---|
| 192 | 300 s, 6 GB | 643 (71 of 71 lets exported) | 4 | 0 | 0 |
| 193 | 900 s, 11 GB | 654 (60 lets) | 4 | 1 | 0 |
| 194 | 300 s, 6 GB | 623 (26 lets) | 4 | 0 | 0 |

- The item without an answer in 193 is `dLim`, which ran out of time rather than memory. It is the accepted `dLI` applied to the accepted `mR`, and the native checker accepts it. A Rocq answer would need the export to keep `mR` as a definition rather than unfold its type.

## Open items and owners

The author thread, "Build truncation and groupoid closure constructions" (S94):
- **2-cell and higher entries.** Show that they reduce to equations (§3, kind 4).
- **Entries in inner gaps and with several inputs** (§3, kind 5).
- **Narrow the "each entry" sentence** in the note until those two are done.
- **Optional: print `failed.txt`** in `cross-check.sh`.
- **Optional: get a Rocq answer for `dLim`.**
