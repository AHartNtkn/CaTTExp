# The settled surface's producers in `checker/` (ledger S73(a))

*Thread "Build the surface producers", 2026-12-16. Builds follow-up F1 of `surface-decisions.md` §10 for the options settled there: holes filled by RC and by the filler tactics (Q5.1 C, Q9.4 B), lifts by pattern matching with β inserted (Q7.2 B), and families by recursion elaborated to DESC₀ (Q9.3 B) on the slice of DESC the checker has (discrete colimits, `kernel-checker.md` K15). Implicit currying (Q8.3 B) was built by the checker thread with multimaps (`curry_path`, K14), so it is not repeated here. Everything here is an untrusted producer in the sense of `trust-policy.md`: its output is an ordinary kernel term, which the kernel re-checks with `infer` and the item's type comparison. A wrong fill is rejected, never accepted.*

## 1. What was built

| piece | where | what it does |
|---|---|---|
| holes `?` | `parse.rs`, `elab.rs` (`expr_want`) | a hole is elaborated where its type is known: the body of a `check`, of a `let` with a declared type, an argument of a named head or of a `let` definition whose type the other arguments and the expected type fix, a clause of a `match`, the argument of `inv_l`/`inv_r` (reversed type), and inside BREP formers by their typing rules: the legs of a limit cone (W → θⱼ at an object entry, c_x ; θⱼ → c_y at an arrow entry j : x → y) in `Lam`, `beta` and `LamC`, the cells of a limit's `LamC` (src → tgt), the body of an initial model's `LamC` under the binder (read off the expected ends Λ(c₁) → Λ(c₂)), and the map of `eta`/`eta'` (which is the expected end itself, so a hole there is read off, not filled) |
| bidirectional heads | `elab.rs` (`app_head_want`, `app_let_want`) | the arguments without holes and the expected type fix the head's levels (a `let`'s parameters); each hole is then filled at its type, once every level its type mentions is fixed |
| the filler | `fill.rs` (`Checker::fill`) | in order: (1) the identity, when both ends are the same term; (2) one coherence head over the generalisation of the gap (T₁'s `insert_head`, shared with the checker thread): the globular filler's output when the ends have the same strict normal form (coherence case), RC's one-head output when they are the two layerings of one Gray cell (operation case, e.g. lax naturality at an element arrow); (3) for 2-cells between maps, β on paths (§3); (4) `inv_l` of a one-head fill of the reversed type, which the mark judgment accepts only when a factor is marked (pseudo naturality by (PS-fac)); (5) a named coherence whose type is an instance of the hole's (Q5.1 C: names and holes) |
| failure report | `fill.rs` (`nf`, `pt_show`) | a hole none of these fills is reported with what each step said and the strict normal forms of its two ends, as labelled pasting trees over the atoms with definitions folded (Q9.4's report). Equal normal forms mean the gap is coherence-shaped and the one-head step (its generalisation or the side condition at a lax step) is what failed; different normal forms mean no coherence connects the ends |
| `match` | `parse.rs`, `elab.rs` (`match_lift`) | `match B { op => value \| … }` at a type B → A is `rec(B; A, values…)`, the values in the order of B's operations, the carrier read off the type; clause values may be holes |
| `--hole-sweep` | `elab.rs` (`sweep_item`), `main.rs` | the measurement of §4 |
| `fam` | `parse.rs`, `elab.rs` (`fam`, `fam_access`) | §3b: `fam S { op => v \| … }` is DESC₀'s `glue(S; E₀, p₀, …)`; `famp`, `famin(op; F)`, `famsq(op; F)`, `famfib(op; F)` are `gp`, `gin`, `gsq` and the comparison at the piece named by its operation |
| `vignettes/17-producers.ktt` | | 84 items: every producer with positive and negative controls |

The verdicts of vignettes 01–16 are unchanged, item by item, against the branch this work is based on (`claude/project-thread-e1ojwa` @ 6d703e9). No kernel rule changed: `check.rs` gained two memo/stat fields and nothing else.

## 2. Holes (Q5.1 C, Q9.4 B)

Examples from `17-producers.ktt`, each a kernel verdict on the filled term:

- `comp(comp(f, g), h) -> comp(f, comp(g, h)) := ?` (associator), and at a loop `f : x -> x` (T₁'s anti-unification gives each occurrence its own variable, so N → N-style loops are fine).
- `vcomp3(?, whiskL(f, whiskR(a, k)), ?)` at `comp(comp(f, g), k) -> comp(f, comp(h, k))`: the expected type and the middle argument fix both holes' types (two re-bracketings).
- `then(?, b)` with `then` a `let`: the parameters are solved from b's type and the expected type.
- Lax naturality `first_b(u, al) -> first_a(u, al) := ?` is the interchanger (operation case). Its reverse is refused: the hole report says the one-head fill exists for the reversed type but is not invertible. With `al^ps` the same hole is filled by `inv_l` of the interchanger, by (PS-fac).
- `first_b(u, vcomp(al, be)) -> first_a(u, vcomp(al, be)) := ?` first failed: the generalisation opened up `vcomp(al, be)`, whose support F → G → F is not a pasting context, and only the named head `ich` filled it. After this was reported, the checker thread made T₁ retry with the maximal subterms common to both sides kept whole (b5187ef), and one head fills it now. The named-head step (Q5.1 C) stays as the last resort; in the vignettes it is no longer reached.
- Chains with several holes (2026-12-22, ledger S73): in `vc4(s1, vc4(?, vc4(s2, vc4(?, s3))))` each hole lies between two explicit steps, but the inner composites are elaborated before the outer ends are known. An argument of a named head whose type has only some of its levels fixed is now elaborated against a *partial* expected type (the fixed levels put in, the others placeholders that `match_pat_ty` matches without binding), so each hole gets the end its neighbour fixes. When such an attempt fails inside (a hole the filler cannot close), that error is reported instead of "cannot determine the type". `39-trunc-m1` uses this for 4-cell chains of up to 21 steps and 10 holes.
- `comp(f, g) -> comp(f', g') := ?` is refused with "strict normal forms [f ;0 g] and [f' ;0 g'], different": there is no horizontal composite.

## 3. Lifts by pattern matching, β inserted (Q7.2 B)

```
let add (m : top -> N) : N -> N := match N { s => succ | z => m }
check "2 + 2 ⇒ 4" : plus(two, two) -> comp(comp(two, succ), succ) := ?
```

A 2-cell hole between maps is filled, when the one-head step fails, by rewriting both ends to β-normal form. A path is the strict normal form of a map (its atoms left to right); a redex is an adjacent pair `Lam(B; W; c) ; π(B; …)` (B an initial model, or a limit at an object entry), contracted by the β cell the kernel types; each step is whiskered by the rest of the path (`whiskL`/`whiskR` with left-nested composites), the right-hand side's steps are taken backwards with β′, and the re-bracketings in between are one-head fills. All of vignette 5's computation cells are holes in `17-producers.ktt` (m + 0 ⇒ m, (m + _) ∘ succ ⇒ succ ∘ (m + _), 2 + 2 ⇒ 4 in one step and in full, m + 2 ⇒ succ(succ(m)), and a gap where both ends reduce). Every inserted β is `inv` (BREP head marks, `10-surface`), so as Q7.2 says, an inserted β never changes a statement.

**Finding (Q7.1 × Q7.2).** Two declarations of one positive context are one kernel object (Q7.1, by hash-consing), so the names of the operations belong to the declaration, not to the object: `let N2 := Mu{ (Y : *) (o : top -> Y) (t : Y -> Y) }` is `N`, whose interned names are N's `X, z, s`. A `match` or `fam` therefore takes its clause names from the declaration it names, a `let` with or without parameters (`match N2 { o => … | t => … }` works, and an alias that permutes the names of a context, `Bool'` with tt and ff swapped, puts each case at its own piece), and falls back to the object's first declared names only when the object is written some other way. The independent review of PR 1024 found that fallback could pick the other piece for a parametrised `let`; that case now reads the declaration (`17-producers`). The clause order is free; the elaborated model is in the context's order.

## 3b. Families by recursion (Q9.3 B), on DESC₀'s discrete slice

```
let Code (P Q : *) : * := fam Bool { ff => Q | tt => P }
check "the fibre over true is P" (P Q : *) : P -> pb(famp(Code(P, Q)), true) := famfib(tt; Code(P, Q))
```

`fam S { op => v | … }` gives one clause per operation op : A → X of S, in any order. The value is the piece's map p : E → A, or, when A is ⊤, just the fibre E, and p is then the unique map E → ⊤ (`Lam(top; E; )`). It elaborates to `glue(S; E₀, p₀, …)` in S's order; the kernel's DESC₀ checks it (pieces over groupoids, Lemma G0). Over a discrete index there are no higher compatibility cells to produce, which is why this slice needs no new search. A recursive operation (`s : X -> X` of ℕ) is refused with a message that names the slice. What Q9.3 calls the open part, producing the compatibility cells over diagrams with arrows, starts when DESC over such diagrams is in the checker (S73, checker thread).

## 4. Measurement: every derivable cell of vignettes 01–12 as a hole

`kcheck --hole-sweep FILE` replaces, one at a time, each application of a named head whose type has higher dimension than its context (the derivable cells: coherences and Gray-directed operation cells such as the interchanger and the cube, not composites like `comp`, `vcomp` and whiskerings, which are the proof's content) by `?`, and records whether the item still checks.

| file | sites | filled | in a `let` without a type |
|---|---|---|---|
| 01 coherence | 2 | 2 | 0 |
| 02 lax naturality | 2 | 0 | 2 |
| 03 Gray cube, EH | 14 | 2 | 12 |
| 04 limits | 15 | 15 | 0 |
| 05 ℕ | 13 | 13 | 0 |
| 06 ℤ | 5 | 5 | 0 |
| 07 circle | 0 | 0 | 0 |
| 08 marks | 21 | 7 | 14 |
| 09 (LAM-inv) | 9 | 9 | 0 |
| 10 surface | 5 | 5 | 0 |
| 11 insertion | 3 | 3 | 0 |
| 12 ℕ with insertion | 5 | 5 | 0 |
| **total** | **94** | **66** | **28** |

- **Every site where a hole can have a type was filled: 66 of 66.** The fills include β on paths inside the legs of vignette 4's swap ; swap ⇒ id, the unitor under ℕ's binder in vignette 5's step 3, and η's maps. In the first run four of them (the cube at composite arguments in 03, the inverted cubes in 08) needed a named head, because T₁'s generalisation ran past its leaf budget; after the checker thread's fix (b5187ef, common maximal subterms kept whole) one head fills them.
- **The other 28 are in `let`s without a declared type** whose position the rest of the body does not fix (the hexagons of 03, the marked variants in 08, `nat` and a padded layering in 02). There the body is the statement, so a hole has nothing to be filled at. That is what an untyped `let` means, not a gap of the producer.
- Before the former rules were added (first run of the sweep), 17 sites inside BREP formers had no type: 5 under an initial model's binder, 7 maps of `eta`/`eta'`, 4 maps in a limit `LamC`'s lists, 1 cell of a limit β's cone. All 17 are filled now; the one-head step works under the binder because the elaborator fills the body over the generic variables before closing it.

## 5. Open items (owner: this thread unless named)

1. **Families over diagrams with arrows (Q9.3's compatibility cells).** Waits on DESC over diagrams with arrows, cocartesian data and DESC_{k≥1} in the checker (checker thread, S73). While it waits: nothing else of Q9.3 is buildable, since the discrete slice is done (§3b).
2. ~~Holes whose type needs another hole's type first~~: `vcomp(LamC(N; N; ?), eta(N; ?))` now fills (η's map is read off the one end the expected type fixes, then the unitor's type follows; `17-producers`, "gen ⇒ id, with holes"). Closed.
3. **The marked filler** (ledger F4c) stays open; step (4) of the filler is a heuristic that the mark judgment checks, not that filler.
4. **Normal forms beyond the globular class.** The report's normal forms cover generators whose boundaries are generators. A generator with a composite boundary (a computad, e.g. `add_s(m) : comp(succ, add(m)) -> comp(add(m), succ)`) has no labelled-tree normal form, and the report says so. This affects only the failure message; filling goes through T₁'s anti-unification, which needs no normal form.
5. ~~T₁'s leaf budget and over-fine generalisation~~: fixed by the checker thread (b5187ef). Closed.
