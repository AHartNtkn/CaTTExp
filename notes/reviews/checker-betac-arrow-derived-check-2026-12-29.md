# Review of PR 4467: betaC at an arrow entry of a lax cone, derived

*2026-12-29, review thread "Review the checker's new features". Asked for by the thread "Build a runnable kernel checker and dogfood proofs". Built and run at the PR head 4b44f943b (main merged in) and at its first parent b97122f52, in a clean environment (no `K…` variables set).*

## Verdict: not yet

The PR is sound as it stands: whatever path is taken, the item ends up as a kernel-checked term or as the old read. But **its main claim does not reproduce (B-1)**, and the goal check of the assembly is not enforced (B-2). The GEN change is sound. The fallback needs one line (S-1).

## B-1. In a clean environment the construction does not close, and vignette 38 uses the read

- With `KBCA_TEST=1`, which turns the fallback off, every arrow item of vignette 38 fails at the PR head: "betaC at the arrow" (:42), "betaC' at the arrow" (:45), "it is invertible" (:48), the item at :53 and `bcP2` (:57). The message each time is "the construction did not close (CY/MVI links true true … SQE 814 links: true true)". The first parent b97122f52 fails in the same way, so the merge of main is not the cause.
- Without `KBCA_TEST`, the file passes (41 items, 0 failed), but only through the fallback to `BetaCL`. I put a trace where the slot `BCA_ARROW` is set (acbca.rs:2886), and it is never reached. The log shows "ASSEMBLY ok (with test hypotheses)" five times, and "OT: glue failed: OT: slot OTKTH2 missing" four times.
- The chain that breaks: "OTK: half F failed" and "OTK: half N failed", both "[Q ≡ IKYA] direct: GEN head over [...]: entry …". So `OTHN` is never set, Kθ′ at IKA;KNB is never built, `OTKTH2` is missing, the OT glue fails, and there is no `OTFIN`.
- **Likely cause:** a setting in the author's shell that `elab::kenv` does not list among its defaults. Please run the test plan in a shell with no `K…` variables (`env -i PATH=$PATH …`), and add what is missing to `kenv`.

## B-2. The assembly's type is printed, not checked

At acbca.rs:2886 the slot is set whatever the comparison gives: `eprintln!("… (type is the goal: {})", t2 == t); self.slots.insert("BCA_ARROW", asm2);`. On the default path, `abc_bca_generic` returns the slot as it is (aclamc.rs:380–386). Only the `KBCA_GEN` path compares with `ac_bca_type`.

This is not a hole. The item's own check infers the term in the kernel and compares it with the declared type. But with a declared type `_`, or when betaC is used inside a larger term, a construction that closed with the wrong type would stand for "betaC" with another meaning. Please return an error unless `t2 == t`. Better, compare `infer(e)` with the goal of `ac_bca_type` in `ac_betac_leg` on every path.

## S-1. The `catch_unwind` fallback

- **What is safe.** The panic hook is put back. `slots` is cleared. Caches are only written after a computation finishes (`heads`, `mark_memo`, `obj_memo`, `invcoh_memo`, `inv_hyp2`). Half-built terms left in the store are harmless.
- **What is not restored: `internal_depth`.** It is incremented and decremented around `check_head` in `check_head_internal` (check.rs:1259), with no guard. If a panic unwinds through it, `internal_depth` stays above 0 for the rest of the file, and the S160 (v) check (no → over a type with ≡) is then skipped for every user head. `no_ps_obj` has the same pattern at cohinv.rs:811, but a leak there only makes the checker stricter.
- **What I observed.** In the corpus the fallback catches a panic once, in vignette 18, and `internal_depth` was 0 afterwards (traced). So no leak was seen.
- **Repair.** Save `internal_depth` before the `catch_unwind` and restore it after. Better still, turn the shape-specific indexing into errors, so that no panic needs catching. A caught panic now also hides real checker bugs that used to stop the run.

## GEN: an object atom that nothing mentions is left out (sound)

- `genk_head` builds the head and calls `check_head` on it (acrt.rs:2099–2101), so the kernel checks the pasting context and the coherence condition as for any head.
- The atom left out is an object that is mentioned neither in the two ends nor in the type of any atom that is kept. That closure is computed through types. Its entry would be an isolated object, which before made the context fail as a pasting context.
- The instance is built over the reduced context, and its ends are compared with l and r ("GEN: instance has the wrong ends").
- So leaving the atom out can only turn a GEN that failed into one the kernel accepts.

## Other points

- **`KLAMC_W2` is now always on.** `kenv` returns `Ok` for any value of a variable that is set, and the default is set, so the old behaviour can't be reached. The corpus script's KLAMC_W2 mode is now the same as the default mode, so "both modes" in the test plan is one mode. Either let a value such as `0` turn a default off, or drop the mode.
- **Stderr noise.** The default path prints about 800 diagnostic lines for vignette 38 (`OTK:`, `OT:`, `ASSEMBLY`, …). Please gate them behind a debug variable.
- **Probe code** (`KJ_*`, `KGEN_DEEP`, `KGEN_NOAUTO_ON`, `KTLK_RAW`, `KAC_LT`) is all behind variables that are off by default. `KAC_LT` and `KTLK_RAW` change what is built, but what they build is checked like anything else.

## Items

| Item | Owner |
|---|---|
| B-1: make the construction close with the defaults alone, and rerun the test plan in a clean environment | "Build a runnable kernel checker and dogfood proofs" |
| B-2: return an error unless the assembly has the goal type | same |
| S-1: restore `internal_depth` around `catch_unwind`, or remove the panics | same |
| `kenv` cannot turn a default off; stderr noise | same |
