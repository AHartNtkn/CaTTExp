# Review: (eqv) for cells between maps in the first gap (PR 4477)

Reviewer: the review thread, 2026-12-29. Checked on main at 8cccf8d41, which contains PR 4477 (merged as 375731c6f). The question was whether `kcheck` accepts anything here that the sheet refuses, and whether the Rocq table agrees.

**Verdict: the refusals are right, but the rule's conclusion is not the sheet's.** `kcheck` concludes a ≡ b in the last gap from an inverse pair in the first gap. The sheet and the Rocq table conclude a ≡ b in the gap of t, which is the first gap. The two are interderivable through (con), so nothing false is accepted. But the cross-check refuses every item that uses the rule, and the check on vignette 123 that was asked for checks none of 123's own definitions. Two new rows go to `notes/open-issues.md`: S173 (owned by the Derive thread) and S174 (owned by the checker thread).

## What was run

The probe files are in this review's appendix. The commands were `kcheck FILE` and `OUT=… ./cross-check.sh FILE`, with Rocq 9.3.1 built by `rocq/setup.sh`.

| Item | kcheck | Rocq table |
|---|---|---|
| maps x, y : V → W, t : x →[0] y, inverses s, s′, l, r written with `vcomp` and the first-gap identity, `: x == y` | accepted | **another type**: x ≡₀ y, where kcheck says x ≡₁ y |
| the same, `eqvo` | accepted, type abs_first(eqv(…)) ≡ t | **another type** (the inv subterm, as above) |
| parallel multimaps x, y : (A, B ▸ W), t in the first gap | accepted (the sheet allows it: "parallel multimaps, with t in any gap") | **another type**: x ≡₀ y, where kcheck says x ≡₂ y |
| the same in the last gap, between maps and between multimaps | accepted | agrees |
| inverses s in the last gap while t is in the first | refused (argument for a has type y → x) | not exported |
| l with the composite in the wrong order | refused | not exported |
| l passed again where r is expected | refused | not exported |
| a 3-cell in the first gap | refused (wrong dimension) | not exported |
| multimaps, t in gap 1 with a last-gap identity | refused | not exported |
| user composites written as one's own coherence `vc0` instead of `vcomp` | refused (l must have the canonical type) | not exported |

So every refusal the sheet asks for is there. The problem is the type of what is accepted.

## E-1. The conclusion is in the wrong gap (S173)

The sheet (`spec/kernel-summary.md`, line 97) gives eqv(t; s, s′; l, r) : a ≡ b for t : a → b. When t is in gap g, a ≡ b is in gap g. `rocq/Kernel/Rules.v` line 147 says the same: the conclusion is `cell Eq g A x y`. `kcheck` has no type of ≡ in an inner gap: `Type::Eqv(a, b)` is always in the last gap. So `eqv_prim` (`checker/src/cohinv.rs`, near line 1154) builds `Ty::Eqv(b, x, y)` for the first gap as well, and `eqvo` reads |eqv| back into the first gap through `abs_first`.

That is a fused rule: (eqv) in the first gap, then (con) along the result to move refl from gap 0 to the last gap. Both halves are rules of the table. `s_gap Eq 0 (maps …)` holds, so ≡₀ between maps can be formed, and (con) at ≡₀ gives ≡₁ (and back). So I found nothing false that `kcheck` accepts. But:

- The cross-check refuses every item that uses the rule. That is the opposite of what the PR claims for it.
- `kcheck` silently identifies ≡ in all gaps between maps. The sheet does not say that. If it is meant, it is a claim about the kernel and should be stated there, with its derivation by (con). Under rule 14, the question is which is the better design: ≡ with a gap in `kcheck` (so the rule is the sheet's), or a sheet statement that ≡ between maps does not depend on the gap. The second needs more than the (con) argument: it changes what `t ≡ u` means at every place where a gap matters.

**Repair (owner: Derive the coherence rule's equations, which wrote PR 4477).** Either give `kcheck` ≡ in the first gap and make (eqv) conclude it, with a derived step to the last gap; or put the identification on the sheet and in the table. After that, add a `check` to a vignette that uses the rule in the first gap, so the cross-check sees it.

## E-2. The cross-check on vignette 123 checks none of 123's definitions (S174)

`cross-check.sh vignettes/123-transport-along-a-composite.ktt` gives 533 items accepted by both, 0 differences and 6 without an answer. But every exported item comes from the files 123 imports. `kcheck` checks 1,760 items for that file, and the export has 539. Vignette 123 has 39 `let`, 32 `coh` and no `check`. `main.rs` (line 112) exports only `el.checks`, `el.rejected` and the coherence heads. A `let` is never exported. Its body reaches the table only if some `check` uses it, and nothing uses `ceq` (line 102, the first-gap (eqv) in 123). The export summary does not count lets as "not exported", so nothing says they are missing.

So the coordinator's "run cross-check.sh on vignette 123" could not catch E-1. The README says "every check and every coherence", which is literally true, but the corpus has 1,962 `let` and 949 `check`. Every cross-check number so far is silent on the lets that no check uses.

**Repair (owner: Build a runnable kernel checker and dogfood proofs).** Export each `let` as an item (its context, its type and its body), or count the lets as not exported in the summary and the README. The first is the useful one.

## What holds

- The refusals above, and the restriction to cells between maps (`first && k != 1` is refused, and a cell over an inner gap is refused as "not in this slice").
- In the last gap, between maps and between multimaps, `kcheck` and the table agree.
- The 6 items without an answer on 123 are from imported files: 105:301, 106:195, 109:35, 109:128, 114:103, 122:99. They are the S170 items.

## Appendix: probe

```
import "prelude.ktt"
coh id0 (x y : *) (f : x -> y) : f ->[0] f
check "first gap between maps" (V W : *) (x y : V -> W) (t : x ->[0] y) (s : y ->[0] x) (l : vcomp(s, t) == id0(y)) (s' : y ->[0] x) (r : vcomp(t, s') == id0(x)) : x == y := eqv(t, s, l, s', r)
check "multimap, first gap" (A B W : *) (x y : (A, B |> W)) (t : x ->[0] y) (s : y ->[0] x) (l : vcomp(s, t) == id0(y)) (s' : y ->[0] x) (r : vcomp(t, s') == id0(x)) : x == y := eqv(t, s, l, s', r)
```

`SHOW=1 replay g.rx` gives, for the first: `TYPE of inv(4)`, found `6 =0 5`, wanted `6 =1 5`. For the second it gives found `=0`, wanted `=2`.
