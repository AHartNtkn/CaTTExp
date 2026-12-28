# Review of PR 4190: limits with lax arrows as cones (slice 2, behind KLIM_ARROWS)

I reviewed the PR head against origin/main (three-dot diff), built it in a worktree, and ran the corpus in four modes.

**Verdict: passes, with two findings (V-1, G-2) and one nit.** No new trusted rule enters. The types agree with the old former when that is actually tested, and the default modes are unchanged.

## (1) No new trusted rule

The new files are acbeta.rs, aclamc.rs, acsig.rs, acut.rs, adf.rs and chain2.rs, plus acone.rs's additions. I grepped them:

- Every head goes through `mf_head` (73 call sites) or `cone_gen_head` (1), both of which go to `gen_head` and then `check_head`. No `mk_head` is called without its check.
- They build only existing formers: `Lift`, `Unit`, `UnitB`, `Nat`, `NatB`, `ArrL`, `Up` and `Car`.
- There are no legacy terms (`Beta`, `Lam`, `Pi`, `Cone`), no `des`, no `has_mark` or `obj_marks`, no `lam_inv`, and no reads of `.marks`.
- The cone.rs addition `ac_lk` is (unit) at C₀ with base `cone_l1b` of (unit) and (unit-β), as `cone_lk` does.
- The other changes outside the new files only make functions `pub(crate)`, plus the `KDEBUG_HEAD` message prefix, which affects nothing else.

## (2) Vignette 81 against the old former — V-1

The claim holds, but vignette 81 does not test it. All its items are over `Last{…}`, and a `Last{…}` cone with arrows is read by the new code in every mode. The flag only changes how `Lim{…}` elaborates. So the two runs are the same computation: 92402 nodes and 118 heads in both, item for item. The vignette's comment, "by default the old Lim former checks the same items", is false.

To test the claim, I took vignette 04's `lpb := Lim{ (a c b : *) (f : a -> c) (g : b -> c) | A, C, B, F, G }`. On it I ran 04's "Λ on cells over a lax pullback" item and 81's "betaC lpb, leg c" item. Both check by default, where the old former gives 0 heads, and both check under `KLIM_ARROWS=1`, where the new code gives 93 and 7 heads. So the stated types agree.

Fix: state vignette 81's items over `Lim{…}`, so the default run uses the old former and the flagged run the new one, or keep both versions.

## (3) Corpus

| Mode | Result |
|---|---|
| default | passes |
| `KMU_LEGACY` | passes |
| `KLIM_LEGACY` | only 75 fails, as designed |
| `KLIM_ARROWS=1` | exactly 12 files fail, as the note says: 04, 18, 21, 22, 23, 24, 25, 38, 39, 40, 41, 44 |

## (4) The list of gaps — G-2

I checked the first failure in each file:

| Gap in the note | Files | First failure |
|---|---|---|
| (a) betaC at an arrow entry | 18, 38 | `betaC: at a leg here (arrows: not yet)`, at betaC(…; f) in 38 |
| (b) Inv of Λ on cells | 04 | (DES) needs the Λ-on-cells mv to be inv |
| (c) rw | 21 | "applies nowhere" inside the arrow-cone lift |
| (d) source and positivity, P₂ library | 22, 24, 39–41 | 22's first failure is a type mismatch at `pi(B6; f) -> pi(B6; g)` against υ₃ → υ₄, then cascades (`setfill` unknown) |
| (e) list and multimap apexes | 25 | "whiskering by a non-cell" |
| (f) a hole in Λ on cells | 44 | "a hole needs a known type" |

**G-2.** Vignette 23 is not gap (b). It fails at "FULL-mark at an object mark", with `inv_l(al)` for al : u → v into fib(p, y ; ι). fib is a `Lim` with arrows, the lax pullback of p along a point. Its (T-lim) object marks, joined by (FULL-mark), make cells into it invertible. On the sheet, an arrow cone gets no object marks, because the `obj_marks` cone branch is only for discrete cones (`cone_legs`). So the missing piece is **(T-lim)/object marks at a cone with arrows**.

That is a seventh gap. It is a decision read like "(T-lim) at a cone", which slice 6 owns. Please add it to the list as (g), with 23, and name its owner.

**Nit.** The message for (a) says "at a leg here", but it fires at an arrow entry. It should say "at an arrow entry".
