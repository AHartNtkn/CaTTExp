# Review of PR 4686: Inv(y ⊗ t) for y and t of any dimension

*2026-12-30, thread "Review the checker's new features". The PR is merged (f5201374c). I read `checker/src/cellterm.rs`, and `deep_inv`, `psn_comp_inv`, `interchanger_inv`, `sandwich`, `to_ends` and `inv_sandwich` in `checker/src/psn.rs`. I also read `gen_head` and `coh_at` in `grpd.rs`, the consumer in `elab.rs`, vignette 183 parts 7 and 8, and `notes/checker-psn-higher-y.md`.*

**Verdict: it holds.** No rule, label or side condition is added. Every built cell has its type checked by the kernel. A composite that cellterm.rs cannot put in a row gives an error, not a wrong term.

## 1. Does every built Inv have the type it must have?

There are three checks.
- **Every coherence the construction writes** goes through `gen_head`, which calls `check_head` (`grpd.rs:74`). This covers `ps_S`, the `ps_eJS` moves of `to_ends`, and the `part` heads of cellterm.rs. A head whose two sides have different values in 𝔉 is refused there.
- **Every application** goes through `coh_at`, which runs `infer` on it.
- **The pair (inverse, cell) that `ps_inv` returns** is never trusted as data. `elab.rs` puts it in as the solution of an implicit parameter (`ps_param_of`). The application is then checked by the kernel like any other, so each part is compared with the parameter's type.

`sandwich` builds S : X moved ≡ Y as a checked coherence over the generic context. `inv_sandwich` uses only heads built this way, at an instance. So the last step is the comparison with t itself, as the note says.

**Probes** (added to a copy of 183, removed afterwards):

| Probe | Expected | Result |
|---|---|---|
| P1: the inverse of the 4-cell `cube3` given the type of `cube3` itself | refused | refused |
| P2: the 5-cell version, with its ends swapped | refused | refused |
| P3: part 8's first item with another modification m₂ in the source | refused | refused |
| P4: part 7's item as written | accepted | accepted |

P1 to P3 are refused as plain type mismatches. That shows the types are compared, but not more than that.

## 2. Is the order of the cells of a composite always valid, or else an error?

**An error, never a wrong term.** `parts` picks a generator whose source lies in the current boundary, replaces that source by its target, and at the end checks that the row ends at the given target ("a row with another end"). `lift` checks that each generator fits its frame, and errors otherwise. If the order or a whisker were wrong anyway, the ends of the result would not be the terms `real` writes. The coherences `over` adds between them would then join cells of different values, and `check_head` would refuse them.

**Why it does not get stuck.** The note doesn't say, so here is the argument. The cells of 𝔉 are given by loop-free bases in Steiner's sense, and a Gray tensor product of globes keeps that property. In a loop-free basis, a k-generator whose source lies in the current boundary has nothing before it in the order ◁. If one generator came before it, one of the source's (k−1)-generators would come from that earlier generator's target. That (k−1)-generator is not in the current boundary until the earlier generator has been used, since a generator stands once in a set. So the greedy choice is a linear extension of ◁, and any linear extension is a valid row. The same argument covers the "before" sets in `lift`.

## Minor

- m1: write the argument above, or a reference to Steiner's loop-free bases, into the note's "A cell of 𝔉 as a term". As it stands, the note says only what the code does.
- m2: the note is marked unread, and this review is a reading of the construction's checks, not of Proposition 3.4.1. The status line can say "construction checked; proposition as before".

## Runs

- **Vignette 183, native:** 188 items, 0 failed, 7 s.
- **Rocq:** not repeated. The author reports 2,518 of 2,883 items agreeing, none disagreeing, and 365 without an answer in 2 s.
