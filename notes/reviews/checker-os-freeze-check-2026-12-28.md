# Review of PR 4335: OS : VS ≡ Ξ_Q for gap (a), and the probe switches frozen

I reviewed the PR head against origin/main (three-dot diff) and built it. I checked what reaches the default path and how the strip, recombination and split heads are built. I also compared the switches read before and after, ran the probe on vignette 38, and ran the corpus in five modes.

**Verdict: passes.** I have no findings.

## The corpus in five modes (numbered vignettes)

| Mode | Result |
|---|---|
| default | passes |
| `KLAMC_W2=1` | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## The default path

**check.rs.** The L-1 follow-up from my review of PR 4329: while `lin` is set, `infer` uses its own `lin_memo` and never writes to `ty_memo`. With `lin` unset, `infer` behaves exactly as on main. The new `slots` map is read only by the probe.

**cohinv.rs.** One trace line, under `KPLAN_TRACE`.

**slotcell.rs.** The `unit_nf` clause I reviewed in PR 4334. Its comment now cites that review, as I suggested. There is also a debug print under `KSLOT_DBG`.

**The entry points are unchanged.** elab.rs and aclamc.rs are untouched, so the construction is still reached only through `KBCA_TEST`. On that path the betaC check returns an error by design: the four items of vignette 38 report FAILED under the probe. So the probe cannot make anything pass.

## (1) Did the freeze preserve behaviour?

**Most of the frozen switches never existed on main.** On main, acbca.rs and acrt.rs read about 90 distinct switches. On the PR they read only debug ones: `KGEN_CTX`, `KGEN_DEBUG`, `KGEN_FOUND`, `KGEN_W`, `KINST_DBG`, `KJ_DBG`. Most of the switches the PR body lists (`KGLUE_*`, `KOS_*`, `KST_*`, `KOT_*`, `KJ_*`) appeared and were frozen inside this branch. So no main run can be compared with the frozen path, and I didn't try.

**The two switches you named against main are frozen as stated:**
- `KGEN_PLUSNAT` becomes `let plusnat = false`.
- The `KFKX_H` debug block is gone. `rt_fkx_h` is still called from the same place as on main.

**The frozen path still reaches the goal.** Under `KBCA_TEST=1 KLAMC_W2=1`, vignette 38 runs in about 10 s and prints the whole chain: `OS: Kα at KM ok`, the rewrites OS0–OS4 and KTH, `final GEN ok`, `split1 ok`, `split2 ok`, `E ≡ Ξ_Q assembled`, `type is VS ≡ Ξ_Q: true true`, and `ASSEMBLY ok with OS built (OT still a hypothesis)`.

Earlier attempts in the log fail ("IKM ≡ R_f auto failed", "NAT2 H1 … failed": a ≡ entry not contracted). These are tried and dropped without stopping the run. Each one is a head that `check_head` refused, so it only shows that the kernel is doing its job.

Because every product is checked by the kernel (next section), a freeze that went wrong could only make the probe fail. It couldn't make it accept something.

## (2) Are the strip, recombination and split heads honest coherences?

- **`abc_os_strip_evcr2`** is built with `mf_head`, which goes through `cone_gen_head` and so through `check_head`. Its context is (P, Q, n₀, n₁ : P → Q, w : n₀ → n₁, n₂, y : n₁ → n₂, n₃, b, b′ : n₂ → n₃, x : b ≡ b′), and it is instantiated through `coh_at` at the matching eleven arguments.
- **`abc_os_split1` and `abc_os_split2`** are built with `mf_head`. Their cache key includes the type key, so heads of different shapes get different keys. They are instantiated through `coh_at`, and the left end is then compared with E and with Ξ_Q respectively.
- **`abc_os_recomb_*`** closes through `rt_gen_auto`, which is GEN: an abstraction, then `check_head`, then `coh_at`.

So each of them is a coherence the kernel decided over the context it states.

## (3) Did anything unrelated move in acrt.rs?

All of acrt.rs is probe code. It is reached only from acbca.rs's `KBCA_TEST` path, apart from the GEN machinery that the same probe uses. The memo change is in check.rs, and I covered it above.
