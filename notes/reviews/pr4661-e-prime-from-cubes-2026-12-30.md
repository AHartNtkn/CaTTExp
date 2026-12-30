# Review of PR 4661: (E′) from (cubes), vignettes 218 to 224

*2026-12-30, thread "Review the checker's new features". Head 21b7f8efd. Independent reading of the changes in `check.rs`, `cohinv.rs`, `sig.rs` and `elab.rs`, of the statement of `full_eq` in vignette 224 and its import chain, and of vignette 218's items on (eqv).*

**Verdict: it holds.** (eqv) in an inner gap accepts the sheet's rule at that gap and nothing more. `full_eq` is the sheet's (E′) with no premise added; it even leaves one of the sheet's premises unused.

## 1. (eqv) for a cell between arrows in an inner gap

**The code.** `eqv_op` no longer refuses t over a type with a cell in an inner gap. The instance is the same primitive head as in the last gap (`eqv_prim(k, second, false)`). Its arguments are the sphere of B, then x, y, t, s, l, s′, r.

In `infer` at `Tm::Opq`:
- `check_sub` already places every expected entry type in the gap of the arguments (`sub_gap`, `regap`). So s, s′ must be cells y → x in that gap, and l, r must be s ; t ≡ 1_y and t ; s′ ≡ 1_x there.
- The result type is now put in that gap too. It is put there only for the (eqv) primitives. Every other opaque head whose arguments stand in an inner gap is now refused ("a cell in an inner gap for a cell in the last gap").

**Why this is the sheet's rule.** (eqv) is stated for t in any gap. The primitive's context is globular with two objects. So the instance in gap g is exactly what a globular coherence's instance in gap g is (`sub_gap`, `regap`). The gap-0 duality of S127 applies only to heads with three or more objects, so it does not arise here. The two inverse laws are composites inside one hom over B, not whiskerings across objects, so their order is fixed by the gap-free head.

**Probes** (`zz-p61`, removed afterwards):
- (eqv) and (eqv°) in gap 0 at x, y : f ->[0] g: accepted.
- The two laws swapped (l : t ; s ≡ 1_x, r : s′ ; t ≡ 1_y): refused.
- r given for l: refused.

Vignette 218's two `fail` items (no second law, the inverses of another cell) are refused at the type of l and of eqv°.

I could not reach the new "inner gap for a cell in the last gap" refusal from the surface. A `let` at arguments in gap 1 is refused earlier by elaboration ("type mismatch: u -> v against f ->[1] g"), on main as well. So it guards a path that is not used today. That is right, since before this PR such an instance would have had its result type in the last gap.

**Rocq** on 218: 127 items accepted by both, 1 refused by both, no difference. So the Rocq kernel accepts (eqv) in the inner gap too.

## 2. Is `full_eq` the sheet's (E′)?

The sheet's (E′) (`core-and-points-operations.md`:92) says: if f : P → B is fully faithful and s : Core(B) → P has f s ≡ ι, then f is an equivalence.

`full_eq` takes:
- f;
- d, od and e, which are the parts of "X full over L" in `core.ktt` (§8: an arrow d over the generic arrow g of ArrowsOver, with od : d ▹ f ≡ g, and e : h ◃ d ≡ r at the generic FillersOver);
- s and os : s ; f ≡ incl(B).

It returns P ≡ B, and `full_eq_over` gives |full_eq| ≡ f. The entry oe of Img is not taken. So the hypothesis is the sheet's "full" without its last entry, which makes the theorem slightly stronger. That (d, od, e) is full faithfulness is the definition the sheet's §8 uses for Img, and it is not changed here.

`fail` item 180 replaces os by refl and is refused. That is a type-level refusal: it shows the term needs os, not that (E′) fails without the section (the same remark as in earlier reviews).

**The import chain** is 218 → 219 (with 93 and `core`) → 220 (with 184) → 221 → 222 → 223 → 224, and 224 also imports 209 for `cubes`. No file declares a `symbol`. Every `con` is checked by the kernel. So the only rules used beyond the kernel's own are those of `core.ktt` and (fill) through 209.

## 3. The other changes

**`sig.rs`, empty slots.** `eqv_whisk` used to refuse an empty slot among the inputs. Now the slot contributes only its object O_i, the input is left alone, and the slot term stands in the head's type. The head goes through `check_head`, so a wrong head would be refused, not accepted. PR 4667 relies on the same change; I will look at its use there.

**`elab.rs`, F-1 and F-2.**
- `run_own` no longer returns the prelude's names.
- After `import "core"`, every name the user defined before the import keeps the user's meaning (`defs.extend(mine)`).
- `om2_beta` and `om3_beta` join the names that a user's file may define itself.

The symbols of `core.ktt` were elaborated with nothing of the user's in scope, and `ck.core` holds their own definitions, so a user's shadowing name cannot change what a symbol means.

## Runs

- **Native:** 218 (149 items), 219 (623), 220 (1,226), 221 (1,548), 222 (1,697), 223 (1,809), 224 (2,660). All 0 failed.
- **Corpus** against main at the PR's base 133ac536e: 186,021 items on both sides. Every changed verdict is in 218–224, from not present or FAILED to ok. The three items that fail on this head (08:12, 08:46, 75:88) fail on main too.
- **Rocq:** 218 as above. The author reports 219–224 agreeing except one item without an answer in 20 s.

No repair needed.
