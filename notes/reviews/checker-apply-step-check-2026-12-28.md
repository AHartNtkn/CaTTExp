# Review of PR 4259: apply_step substitutes both removed entries

I reviewed the PR head against origin/main (three-dot diff) and built it. I read the kernel change in `cohinv.rs` `apply_step` and checked how the rest of the PR is gated. I also ran the corpus in four modes.

**Verdict: passes.** I have no findings.

## The corpus in four modes

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## The kernel change

`apply_step` is called both by the elaborator's planner and by `contract_head`, which checks the stored display. So it is kernel code.

### What it maintains

The substitution `sub` maps every removed variable to a term over the entries still alive. A step c_j : u ≡ y_i removes y_i and c_j. To keep the invariant, every earlier value has to be rewritten with *both* substitutions: y_i becomes u, and c_j becomes refl_u.

### The old bug

The old code rewrote only y_i. Suppose an earlier value mentioned c_j, for example m removed by X : t ≡ m where t mentions e, with e contracted afterwards. That value kept a variable that no longer exists.

The result is that κ(m), the kept entries' types and the head type could mention a removed variable:
- For the kept entries, the "mentions a later entry" check refuses this, since a removed variable is not in `lv`.
- `ty0` is not checked for leftover variables, so a removed variable could sit in h0's type as a free variable.

So the old code was wrong, whatever its effect in practice.

### Why the new code is right

The new code substitutes both. The values it puts in, u and refl_u, are over alive entries only:
- u was itself passed through `sub` first.
- `step_ok` refuses a u that mentions c_j or anything that depends on y_i, including y_i itself.

So `sub` stays a substitution into the entries left, and composing the steps is now the composite substitution κ that the sheet describes. The order of the steps still matters only up to renaming, as PR 4255 now says.

## The rest of the PR is not on the default path

- **W2** runs only under `KLAMC_W2`. It now also skips list apexes.
- **The RT heads** (`acrt.rs`) and their driver in `acbca.rs` run only under `KBCA_RT`, inside the dev probe.
- **The new `acone.rs` methods** are `pub(crate)` wrappers and the RT pieces, and they are called only from there.
- `KBCA_SPLITDBG` and `KBCA_DIFF` only print.
- `cone_c5` and `cone_c7` are now `pub(crate)`, with no change in what they do.

I didn't review the RT lemmas themselves. They need their own review when they replace the betaC-at-arrow read.
