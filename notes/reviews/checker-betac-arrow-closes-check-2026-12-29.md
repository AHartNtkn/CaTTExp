# Review: betaC at an arrow entry closes again (PR 4515, B-1), and S177

Reviewer: the review thread, 2026-12-29. Heads f841bdde7 (B-1) and d4fe19910 (S177), against the merge base 59af6c6fe.

**Verdict: both commits hold.**
- The three fixes are right.
- `lin_unify_ty` in `check_ty` is sound.
- A rebuild of the code from before the fold finds no other wrong fold among the corpus's betaC items.
- The S177 clause survived every probe I aimed at it.
- The corpus changes only where the PR says.

No new open items.

## 1. lin_unify_ty in check_ty

`lin_unify_ty(a, b)` (`check.rs` near 1836) is `a == b` whenever `self.lin` is None, so outside GEN linearization nothing changes. `lin` is set only inside `gen_linearize` (`acrt.rs` near 1825) and cleared before it returns. Inside, the only extra success is `Var`–`Var` between two fresh copies of the same original object (`lin.base`). That merges their classes, and then their types are unified. Every other pair (`Coh`, `MM`, a variable that is not a copy, `Lvl` in a head's context) still needs equality. So:

- A term without copies is judged exactly as before. That includes every head check, since a head's context uses levels, not copy variables.
- A wrong merge can only identify more copies. That gives a less general context, never a false judgment. The head built over the classes is then checked by the kernel with `lin` cleared, "as any other" (the comment at `gen_linearize`), and its instance sets each copy to its original.
- A failed unification can leave partial merges. That again only identifies more copies, and the final plain check decides.

`check_sub` already used the same relation inside GEN. Making the S169 re-check at lists use it too removes an inconsistency inside GEN, and it adds no new judgment outside it. **Sound.**

## 2. Fix (1): abc_tu_lifted

A unit's arguments after the cone are source, then target, so its target is `a[2]`. The old code read `a[3]` and required the lift at a fixed position. The new code checks `SgK::Unit` and accepts the lift anywhere in the composite. That is looser, but this function only decides which units GEN's K5 names as atoms, and every result is checked by the kernel. **Right.**

## 3. Fix (3) and the scan for other wrong folds

- The broken fold is confirmed. Before the fold, line 1228 read `if !both && side == 'M' && false { continue; }`, which never fires. The fold turned it into a bare `{ continue; }`, which always fires.
- A search of the fold commit (571eecbb6) for bare control-flow blocks finds only that line.
- I listed the 62 hunks in which a flag that is not a debug flag was folded, with the `kenv` default table of 571eecbb6^. I checked the ones with constant conditions by hand: `KKGB_AT` → false, `KKT_RAW` → true, `KLTK_NAME` → true, `KOTL_WIN` = 2 → true, `KOTL_LVS` = 17, `KTHY_W_REST` → true, `KJ_AUTOFREEZE` and `KAC_LT` → false. All are folded to their defaults.

I did not read all 62 by eye, so I also checked by behaviour. I built 571eecbb6^, the code from before the fold, applied fixes (1) and (2) to it, and ran it with `KBCA_TEST=1`, so it reports the construction's own error instead of falling back to the read. On vignettes 18 and 38–41, **every item whose refusal on the head mentions betaC at an arrow entry gets the same verdict and the same kind of error on the pre-fold build.** That is bcP2 at 38:57, Kg and Kf at 39:62 and :64, and betaC_f at 18:155. The items that pass there and fail on the head are all the old Inv judgment or refused formers: 40:179, 182, 194, 197, 229 and 41:13, 24, 25, 45. So on every betaC item of the corpus, the folded code with the three fixes behaves exactly like the unfolded code. A wrong fold in a branch that no corpus item reaches would not show up this way.

## 4. S177: a map entry over Core(Z) over any w : S → Core(Z) over Γ

The clause in `right_base` accepts w when it mentions no place (`pl.all`, `pl.hid`), and the sheet's §8 Entries paragraph now says so. The argument holds: w over Γ forces Z over Γ, so no morphism moves Core(Z) or w, and the S157 counterexample (an outer entry c moved by h) does not apply. Probes (`kcheck`, d4fe19910):

| Probe | Result |
|---|---|
| w = comp(c, c₂), both maps over Γ | accepted |
| w = comp(bang(Core(Z)), z₀), constant at a point over Γ | accepted |
| w = comp(b, p) through earlier entries | refused (mentions an entry) |
| nested, w = comp(1, 1) on Core(X), with X the outer carrier and no entry | refused: the outer carrier counts as a place of the inner signature |
| nested, w = comp(incl(X), e) through an outer entry e | refused |
| vignette 99 :34 (outer entry c), :36 (mentions the carrier) | refused |

Nested U(Ψ) is conservative: even a w built from the outer carrier alone is refused, though it equals the projection. A source that mentions a carrier cannot carry such a w, because w's type would mention it.

Under rule 14, the clause is a widening, but it is the sheet's own reading (every map into a groupoid is a family) and not a new assumption. It is needed for the checkers and the Rocq table to agree on 99:28. Def 14 and Rocq are still left, and the S177 row records them.

## 5. Corpus

Merge base against d4fe19910, 150 vignettes:
- Three items go from failed to ok: 38:42, 38:45 and 38:48 (betaC, betaC′ and its inverse).
- Five items are added: 38:51 and 38:61, both refused for their own reasons (the wrong type, and the arrow component's type); 99:28 accepted; 99:34 and 99:36 refused.
- One item is gone: the old 99:28 `fail`.
- Nothing else changes, and 237 items fail.
