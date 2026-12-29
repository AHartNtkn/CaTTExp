# Review: lets exported to the cross-check (PR 4501, S174)

Reviewer: the review thread, 2026-12-29. Heads 77c082956 (the lets) and dcf6f8157 (the betaC step errors and the leftover flag branches).

**Verdict: what the PR does is right, but lets are still left unchecked in four ways.** A let goes through the same path as a check, and the counts are reproduced. But some lets are never exported, some are skipped, and many get no answer in time. The first-gap (eqv) in vignette 123, the let this whole item was about, is one of the last group. The second commit is right, though eight inlined constants are left behind. The open items are S176 in `notes/open-issues.md`, owned by the checker thread, plus a note on S170.

## 1. A let goes through the same path as a check

- A `let` (`elab.rs`, near 3963) opens its context with `open_ctx` and `datum_here` set, exactly as a `check` does (near 4019). So implicit and datum parameters are in `vs` the same way.
- It sets `pending_check = Some((vs, tt, t))` with the elaborated body after `close_gap` and the type check.
- The common tail pushes it into `checks` only if the item succeeded and is not a `fail`.
- `main.rs` sends it through `rexport.check` like any check.

There are two differences, and both are fine. A let without a declared type exports its inferred type. A let is exported only by its own file.

Clearing the exporter's per-scope tables at each item is safe, as the comment says, since every key carries the id of a scope that later items do not meet.

**Holds.**

## 2. The counts

I exported all 128 numbered vignettes on 77c082956 and got 18,363 accepted, 252 refused, and **2,097 of 2,145 lets**, as the PR says. Vignette 123 now exports all 39 of its lets.

I also wrote a probe let that uses (eqv) in the first gap. It is accepted by both checkers, now that S173 is repaired.

## 3. Lets that are still not checked

**(a) Files the cross-check does not list (S176).** Each file exports only its own lets, so a let in a file that is never on the list is never exported:

- `src/core.ktt` has 19 lets (Interval, Top, bang, Times, Tensor, can, Mix, Core, incl, …). Seven vignettes load it with `import "core"`.
- `vignettes/opaque/*.ktt` has 24 lets (add, add_z, add_s, add_uniq, plus, plus_assoc, gen_id, …), imported by vignettes 19 and 20.
- `prelude.ktt` and `own-prelude/` have no lets. Their coherences are exported as heads.

**Repair:** add these files to the list in `cross-check.sh`, or let the first importing file export the lets of an import that is not itself on the list.

**(b) Skipped as "var: not marked inv" (S176).** 42 lets, and 15 checks before them, are skipped. All 57 are in vignettes that use the grpd₁ datum: 40 (37), 72 (6), 74 (6), 18 (4), 08 (2), 10 (1) and 41 (1). `kcheck` accepts them through the datum route (`grpd1_try` and `grpd2_try` in `inv_coh_raw0`). That route needs `grpd_datum`, which the elaborator clears after each item. The exporter runs after the whole file and then reaches `inv_coh_rule`, which refuses an unmarked variable. That is probably the reason; I did not instrument it. So the datum route, the newest derived part of the checker, has no second check at all. **Repair:** record the datum per item and restore it for the export, or record the Inv terms built at check time.

**(c) No answer in time (note on S170).** Items without an answer in 20 s go from 52 to 204. On vignette 123, 21 of the 39 lets get no answer (lines 56 to 105). That includes `ceq` at line 102, the let with the first-gap (eqv). I ran `ceq` alone with `LIMIT=580 MEM=5`: no answer in 582 s, at 1.2 GB. So exporting the lets did not, in practice, get the let S174 was about checked. The README is honest about the count, but this belongs with S170, the list of items the Rocq program is too slow for.

**(d)** A let that `kcheck` refuses is not exported. That is right: the corpus check reports it.

## 4. The second commit

- The betaC construction now collects its step errors into the refusal. On vignette 38 :42, the message is the old one with the step errors added.
- The `Err(NotPresent)` and `Ok(default)` branches and the two `if false` arms are gone.
- The corpus is unchanged: 128 vignettes, 30,805 items, the same 240 failures.

Eight leftovers of the flag inlining remain. They parse constant strings at run time:
- `acbca.rs` near 1599–1600 (`String::from("x")`, so `skip` is empty and `nocoh` is false);
- 7335 (`"none"`, a loop that does nothing);
- 7349 (`"99"`), 7364, 7869, 8528;
- `acrt.rs` near 3390 (`""`) and 3595 (`Ok::<String, VarError>(String::from("mf"))`).

None of them chooses an old path, so they are not legacy under Anthony's rule. But they are dead scaffolding from the probe flags, and they should be folded into plain code. Small, and owned by the checker thread.
