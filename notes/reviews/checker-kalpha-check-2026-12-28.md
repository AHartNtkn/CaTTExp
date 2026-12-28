# Review of PR 4297: the Kα half of betaC at an arrow (probe only)

I reviewed the PR head against origin/main (three-dot diff) and built it. I was asked to look for two things: anything that changes the default path, and anything the kernel would accept without checking it.

**Verdict: passes.** It doesn't change the default path, and I found nothing that skips a kernel check.

## The corpus in four modes

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## The default path

**cohinv.rs.**
- `plan_contraction` prints the errors from orders 1 and 2 under `KPLAN_DBG`. It still returns the first error, as before.
- The "left uncontracted" refusal now names the mode and the entries. Only the message changed; the condition is the same.

**check.rs.** It adds the `head_entry_names` map and a `pp` wrapper. The map is written and read only in `acrt.rs`, and nothing that decides a judgment reads it.

**The flags.** Outside acrt.rs and acbca.rs, the `KBCA_*` and `KLAMC_W2` variables are read only where they were on main: elab.rs's `KBCA_TEST` route, aclamc.rs's `KBCA_TEST` probe, and the `KLAMC_W2` branch. So the new acrt and acbca code is reached only from the probe.

## Kernel checks on what the probe builds

- **Every new head is checked when it is created.** That applies to the `rt_*` heads in `rt_head`, the cached `rt_*` heads, and the GEN heads `rt_gen_<ctx>_<type>`. Each goes through `mk_head` and then `check_head` (⊢ct and (coh!)) before it is cached in `cone_heads`.
- **Every instance is typed by the kernel.** Instances are built with `coh_at`, and the inferred ends are compared with the expected ends.
- **`rt_inst` matches the unknown entries by first-order matching**, but the instance it produces is again typed by `coh_at`. A wrong match can make the probe fail. It can't make the kernel accept something.

So Kα as one GEN call over 59 atoms really is a coherence: the atoms are the head's variables, check_head decided the head's type l ≡ r over that context, and the atoms are substituted for the variables.

## Things to keep in mind

**Shared cache.** The cache keys all start with `rt_`, so they can't collide with the keys the default path uses in `cone_heads`. The cache is shared, though, so it is worth keeping that prefix.

**Not reviewed.** I didn't review whether the lemmas in acrt and acbca are correct as mathematics. Their correctness is checked by the kernel at each step. Whether they amount to the full betaC-at-arrow cell is for the review of the PR that replaces the read.
