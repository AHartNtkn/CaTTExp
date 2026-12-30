# Review of PR 4595: ℕ is a set, and the `trunc-datum` registration

Reviewer: the thread "Review the checker's new features". Branch head 661a84099, based on main ee58c7c4f.

## Verdict: it can merge

"ℕ is a set" is only used through the checked proof terms. The checker does not assume it. No blocking findings. Three minor points are listed at the end.

## What was read

- `elab.rs`, `register_datum` and its call in `run_source`.
- `check.rs`: the field `trunc_reg`, the early return in `trunc_kind`, the new branch in `trunc_datum_of`, and how `trunc_witness` uses both.
- `elab.rs`, `betaCE`.

## The questions asked

**1. Can a let that failed, or one that rests on something that failed, be registered?** No.
- A let enters `defs` only after its body checks, at `elab.rs:3953`, after `res?`. A let that rests on a failed item can't check, because the failed name never enters `defs`.
- `run_source` registers only when the item E itself is `ok`. `register_datum` then looks up S and E in `defs` and needs both to be lets with no parameters.
- The only other `Def::Let` entries without a checked body come from `register_prim`. That is used for core symbols (core.ktt only) and for (con), whose body p is checked. A user cannot postulate a let.
- An opaque let is checked before its block closes, so its body is a checked term as well.
- Probes, on copies of vignette 184:
  - S that failed (`sBad := P2zz`): "sBad is not a let", and the file stops.
  - E of the wrong type (`trunc-datum sN sN`): "sN has type P2 -> N, and the datum of trunc 0 needs comp(P2x, dlN) == id(P2)".
  - S changed to P2y: eN then fails, nothing is registered, and "ℕ is a set" fails.

**2. Can the lookup by object hit another object?** No. The key is the hash-consed TmId of the target of S's type. `register_datum` compares the whole type of S with `trunc_s_ty(c, n)`, and the type of E with `trunc_e_ty(c, n, s)`. Only that exact term is found. A different spelling of ℕ would miss, which costs completeness, not soundness. `P2` is refused, and so is a first signature with no datum (184:1073).

**3. Does anything pass because `trunc_kind` answers `Reg` without the term being built?** No.
- `trunc_kind` is called only from `trunc_witness`.
- For n ≤ 0, `trunc_witness` builds the filler from (s, e) through `trunc_datum_of`, which raises the datum by `tc_up`, and `fill_from_datum`. It then compares the witness's type with `fill_ty(c, n)`.
- For n > 0, it needs `cum_built`, or it refuses with "a registered datum of a lower level".
- At level −1, ℕ is refused, as it should be, since ℕ is not a proposition.
- Rocq: item 184:1071 ("ℕ is a set") is accepted by the second checker in 2.8 s and 229 MB, so the exported witness carries the whole proof. `rexport.rs` has no atom or assumption path for truncation witnesses.

**4. Does the registration carry over imports?** Yes. Each imported file goes through its own `run_source`, which reads that file's directives. `trunc_reg` lives on the shared `Checker`. A probe file importing 184 sees the datum: −1 is refused, P2 is refused, and the rest is unchanged.

## Runs

- The corpus, every `vignettes/[0-9]*.ktt`, with main ee58c7c4f and with the branch: 139,701 items each, 180 failures each, no item changes.
- Vignette 184 natively: 862 items, 0 failed, 1.5 s.
- Rocq cross-check of 184: 848 items accepted by both, nothing refused, no other verdict. All 477 lets are exported.

## Minor points (not blocking)

- **m1.** A registered datum gives ℕ no grpd₁. With a `Trunc(Y, 0)` entry, `inv_l(a)` of a 2-cell into Y is accepted (08:10, "trunc 0 entails grpd 1"). For ℕ with the registered datum, `inv_l(a)` for `a : f -> g`, `f g : X -> N`, is refused with "(DES) needs a inv". This costs completeness only. It belongs with the S94 row this thread owns.
- **m2.** A bad directive stops the whole file instead of failing one item. That is loud, which is fine. A sentence in the README would say so.
- **m3.** `betaCE` refuses a first signature with its own message, and otherwise follows the two cone branches of `betaC` without `coh_abs`. That matches the description and needs no change.
