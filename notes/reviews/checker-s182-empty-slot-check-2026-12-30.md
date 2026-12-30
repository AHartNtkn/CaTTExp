# Review of PR 4565: an empty slot is its own term (S182)

Reviewed 2026-12-30 at merge commit 111620981, independently of the author. Asked: (1) does kcheck still identify a composite with an identity in a slot with the one whose slot is empty; (2) did the statements of LOOP, D1′, DE, THIN, ONE and of vignettes 178 and 179 get weaker in the adaptation; (3) do known-difference lines hide a remaining mismatch.

**Verdict: the repair holds.** There is one new finding, and it is not caused by this PR. The triangle and the pentagon (179:36 and :37), and the lets of 176 and 177 they rest on, have never had a second check, and the S180 repair will not change that (P-1, recorded as S188).

## 1. kcheck no longer identifies the two terms

- `Mm::Slot` is a separate term, written `_`. `fixed_slots` is gone, and `RExport::comp` writes `-` only for `Mm::Slot`. This removes the legacy code that patched the export after the fact.
- Every place where the source built `id(X)` to mean "left alone" now builds `slot(X)`. That is 52 call sites in acbca, acone, acut, cone, grpd, grpd2, sig and check (`row_restrict`, `src_action`). I read every hunk.
- Only two uses of `canon["id0"]` remain, and neither is in a slot:
  - check.rs:468 builds the head ru′;
  - mufirst.rs:509 is a (nat) case for an identity map.
- `slot_img` maps an identity coherence to a leaf. That is its value in 𝔉 (the side condition), not an equality of terms, so it is right.
- Probes, run with the PR's kcheck:

| item | verdict |
|---|---|
| `kk(rnA(s))`, with rnA : mcomp(s; id(J), _) == s, at k := id(J) | ok |
| the same with rnB : mcomp(s; id(J), id(T)) == s | refused: "expected mcomp(s; id(J), _) == s" |
| refl : mcomp(s; id(J), id(T)) == mcomp(s; id(J), _) | refused |
| refl : mcomp(s; id(J), _) == s | refused |
| refl : mcomp(mcomp(s; k, _); id(J2), _) == mcomp(s; k, _) | refused (no unit law) |
| refl : mcomp(mcomp(s; k, _); _, id(T)) == mcomp(s; k, id(T)) | refused (no flattening) |
| refl : comp(id(X), f) == f | refused |
| mcomp(s; _, _) | refused: "write f" |

- Minor (G-1): the surface accepts the unary `mcomp(f; _)` and makes it f, because `mcomp_canon` drops a composite whose slots are all empty. The binary form is refused. The sheet has no term "f with every input left alone" other than f, so nothing is identified. Still, one spelling would be cleaner: refuse the unary form too.

## 2. No statement got weaker

- LOOP (167:124) is unchanged. The statements in 168, 170, 171, 173, 178 and 179 are unchanged too: these files are not in the diff.
- The adapted files (167, 172, 163, 165 and the earlier ones) change only slot spellings: `id(X)` → `_` where the input is left alone.
- An `id(X)` is still in a slot in four files. Each is meant there:
  - 172 (43 lines): sq_rn is now mcomp(s; id(J), _) == s, the unit law over the two-vertex tree, as the S182 row asked;
  - 43, 54 and 79: tests of identities in slots.
- The theorems keep their statements word for word. Their lets now mean the composite with the input left alone, which is what the files always said in words. No hypothesis was added and no conclusion changed.

## 3. Cross-check: nothing is hidden

- **On main** (files 163 to 179): 12,529 items accepted by both and 0 real differences. The 37 "other verdict" items are all "agrees, and is listed". They are 6 of the 7 S178(a) lines for 167 and 31 for 170; those lines were S182 and are now stale (PR 4557 removes them). 171:146 has no answer within 20 s.
- **This check did not cover the headline results on main.** On main and on the parent commit alike, the export leaves out "a cell in a slot beside other maps" (S180, PR 4557 still open). So LOOP, D1′, DE, THIN, ONE and AUT were not exported.
- **Main with PR 4557 (fd6081d27) merged locally.** I resolved the conflict in `RExport::comp` by adding the beside branch to the new comp, with `beside_head` keeping an `Mm::Slot` as a slot.
  - 455 of 459 lets were exported, with 12,596 accepted by both and 0 real differences. The same 36 stale listed lines agree.
  - Run longer (LIMIT up to 1500 s, MEM=12): LOOP (167:124), D1′ (168:78), DE (170:174), THIN (171:167), ONE (173:23 and :24), AUT (163:182), 167:38 and 168:75 are all accepted by both. In the earlier run of PR 4557 they all failed with TYPE (S182).
- **kcheck verdicts** over all numbered vignettes, before (parent commit) and after: identical. 213 FAILED/ACCEPTED lines in each. They are the slice-5 retirement ("this Δ is not a first structure of the sheet yet") and are not touched by this PR.

## P-1 (new, S188): the triangle and the pentagon are never exported

The export leaves out 176:16, 17, 19 and 20 (4 of 13), 177:19, 22, 24, 25, 34 and 35 (on main also 177:16 and one more, under S180), and 179:25, 27, 31, 33, 36 and 37. Among these are "check the triangle, with no hypotheses" (179:36) and "check the pentagon, with no hypotheses" (179:37).

The reason is not S180. It is "argument for N is ny of type sFy(…) == jy, expected cj(tr(asE(…))) == jy". sFy and sFm are opaque (176, block oStep). The export unfolds opaque definitions in the head's type, but not in the type of the variable ny, so its own re-check fails. kcheck accepts these items. The S180 repair does not change this: the merged run leaves out the same six lines of 179.

The S180 row says strings (177) and the pentagon (179) are "in the same case". They are not, and the row should say so. The fix belongs in the export: unfold in the binder types too, or keep opaque names as heads. Then run 176, 177 and 179. Owner: "Build a runnable kernel checker and dogfood proofs", which owns the export.
