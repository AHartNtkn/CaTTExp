# Surface decisions Q2.2–Q9.4, settled by evidence

> **The checker reads no marks now.** Invertibility is written as entries `Inv`, `Ps`, `Mix`, `Grpd(C, k)`, `Trunc(C, n)` (`checker/README.md`). The counts for Q3.1 to Q3.3 were made with an earlier checker, whose options `--lint-marks`, `--infer-marks`, `--pseudo-default` and `--section-all` do not exist now. What the surface does is in `spec/10-surface.md`.

*Thread "Finish the surface walkthrough", 2026-12-16. Settles every open surface question of `spec/` (Q2.2–Q9.4; Q2.1 was removed and Q6.1 was decided with Q0.2), under project standard 3: the evidence decides, and each decision says what it rests on. Inputs: the option texts in each chapter's "Open surface questions" section, the mockups in `archive/surface-mockups.md`, and new measurements made with `checker/` (below). Earlier decisions are taken as fixed: diagrammatic order and `x ; F` (Q0.1), objects as terms (Q0.2), automatic coherence insertion (Q0.3; *not in fact decided, see §11*), distinct names (Q1.1), top-dimensional arguments with names as user abbreviations (Q1.2), contexts in any order (Q1.3), files carry no meaning (§0.1), and trust by kernel re-checking (`trust-policy.md`, S62). Any decision here can be reopened by new evidence or by Anthony.*

> **Provisional (2026-12-22).** Anthony asked to have the ergonomic choices explained slowly, and these were settled without that. They stay provisional until the walkthrough has covered them (ledger T7). `stated-preferences.md` §4.1 lists which ones depend on strict or inserted coherences, to start with those.

Each decision says what kind of evidence it rests on:

- **(M) measured:** an experiment in `checker/` on the vignettes.
- **(P) by precedent:** follows from one of the earlier decisions listed above, applied the same way.
- **(S) by structure:** follows from what the spec says the construct does (for example, that it changes no judgment).

## 0. New tools in `checker/`

All of these are untrusted options of `kcheck`. They change no verdict: the verdicts of vignettes 01–09 are identical before and after this change (diffed item by item).

| tool | what it does | question |
|---|---|---|
| folded error printing (K6) | error messages print a node as the definition the author applied (`hc_plus(a, b)`, `comp(f, g)`), not the elaborated head with every implicit argument; `--raw-print` restores the old form | Q2.3 |
| support report | a failed side condition prints both supports by their maximal cells (`a⊗g` is a cell of 𝔉 with one factor per hom), says which clause failed, and adds "The reversed type is accepted" when it is | Q2.3 |
| `--pseudo-default` | simulates M2 and Q6.3 B: every unmarked declared cell of dimension ≥ 2 gets `ps`, every unmarked arrow of a limit diagram gets `inv`; reports each check whose statement changed | Q3.1, Q6.3 |
| `--lint-marks` | for each passing check or let, tries dropping each written mark (and weakening `grpd k` to k + 1, `trunc n` to n + 1); reports marks the item does not need | Q3.3 |
| `--infer-marks` | simulates Q3.3 B: forgets the written `inv`/`ps`/`grpd`/`trunc` marks, starts from the strongest assignment and lowers one mark one step at a time (400 random orders) while the check passes; reports the distinct minimal assignments found | Q3.3 |
| `section S (…)` … `end S` | Q3.3 D, with used-only scoping: an item receives the section assumptions its context, type or body names, closed under dependency; `--section-all` gives it all of them | Q3.3 |
| `vignettes/10-surface.ktt` | the tests below that are not covered by files 01–09 | Q2.2, Q2.3, Q3.3, Q4.2, Q7.1 |

Also fixed: the parser accepted `grpd 0`, which spec §3.2 does not have (k ≥ 1), and the entailment `grpd_k ⇒ linv_p` was then not monotone (`grpd 0` did not entail `linv 2`). `grpd` now needs k ≥ 1 and `trunc` needs n ≥ −2. No vignette used either.

## 1. Chapter 2

### Q2.2 How a horizontal composite across objects is written: **Option B** (the ∂⁻-layering) (M)

- From the ∂⁻-layering `hc(a, b)`, the other layering and a padded layering are reached by derivable cells with no marks (`10-surface`, the two "B:" checks).
- Under C, getting from the composite to the ∂⁻-layering needs the interchanger's inverse. It is rejected unmarked and accepted only with `b^ps` (the two "C:" items).
- Across the vignettes, no proof needs an inverse under B that it did not already need. Under C, `02-lax-naturality` fails at its first use of ⋆ unless a `ps` is added (`archive/surface-mockups.md` §1).
- A writes the same term at about three times the length. B elaborates to A, so the explicit layering stays writable.

### Q2.3 How a failed side condition is reported: **B and C together, with definitions folded** (M)

The options are not exclusive, and the measurement shows each one supplies a different part of a useful report. The report for the reversed interchanger now reads:

```
side condition fails for ich_rev : hc_plus(a, b) -> hc(a, b). Source support {a⊗g, f'⊗b},
target support {a⊗g', f⊗b}. Coherence clause: the supports differ. Operation clause: needs
source {a⊗g', f⊗b} and target {a⊗g, f'⊗b}. The reversed type is accepted.
```

- *Folding.* Before K6, the type was printed as `vcomp[x, z, comp[x, y, f, z, g], …` and cut off at 160 characters. Definitions are shared nodes (K1), so the printer looks up the definition each node came from.
- *B (supports).* The supports show the actual error: the requested source is the operation clause's target and the other way round. For the 3-cube (`cube_rev`, 13 variables) each support has three maximal cells, so the report is still short.
- *C (reversed type).* Costs one extra side-condition run, with no search.
- *Kept out:* C's general form, "nearest accepted type". The reversed type is the only case that needs no search, and B's supports already show what any other mismatch is.

## 2. Chapter 3

### Q3.1 Where marks are written: **M1** (marks on declarations only) (M)

`--pseudo-default` run over vignettes 01–09:

| effect of M2 | count |
|---|---|
| negative controls that are now **accepted** (a lax statement silently became a pseudo one) | 6: `02` "lax naturality has no inverse", "earlier factor pseudo is not enough"; `04` "the comma square has no inverse" (through the `let comma` diagram); `08` "PS-fac is one-sided", "OP-ps needs every top factor pseudo", "OBJ-seg needs the block's dimension to reach k" |
| positive checks that still pass but now state the **pseudo** theorem, a weaker one (e.g. the Gray cube and Eckmann–Hilton in `03`) | 15 |
| positive checks that fail under M2 | 0 |
| marks M2 saves | 11 (8 `ps`, 3 `inv` on limit-diagram arrows) of 51 written |

So M2 saves about a fifth of the marks, and in exchange it changes 21 of the files' statements without any error. That is §0.4's objection to it, now measured.

M0 has the opposite cost. Of the 44 uses of (DES) in the vignettes, 38 are on derived cells (`nat(u, al)`, `cube(…)`, `swap2`, `succ`, …), and under M0 each of these needs its own written mark. Under M1 they need none.

### Q3.2 Whether the surface offers a `pseudo` abbreviation: **Option B** (no abbreviation) (M)

- No vignette marks a boundary variable because a top cell is pseudo. Both `--lint-marks` and `--infer-marks` show no minimal assignment that combines `ps` on a cell with marks on its boundary variables.
- The rules that read `ps` read it only on the top cell: (PS-fac), (OP-ps), S47.
- So A's `pseudo` would always add hypotheses that no proof in the files uses, which makes the stated theorem weaker.

### Q3.3 How object marks are supplied: **A (per declaration) plus D (sections, used-only scoping), with B as a lint, not as inference** (M)

This changes the spec's earlier recommendation (D with B). The reason is a measurement.

- **B as inference is not well defined.** `--infer-marks` over vignettes 01–09 finds 48 checks. 28 need no mark at all. Of the 20 that need marks, **15 have between 2 and 6 incomparable minimal assignments**. For example, "pseudo naturality" checks with any one of `al^ps`, `u^inv`, `B^{grpd 1}` or `C^{grpd 2}`, and the OBJ-seg cube with any one of six. Since there is no weakest assignment, B would have to pick one, and the theorem the user gets would depend on search order. §0.4's argument for B ("the most general by construction") assumed a unique minimum, and the rules do not have one.
- **Written marks are already minimal.** `--lint-marks` finds no mark in vignettes 01–09 that can be dropped or weakened, and every written assignment is one of the minima `--infer-marks` finds. The two exceptions are checks whose purpose is to test an entailment (`08` "trunc 0 entails grpd 1"). So A loses no generality in these files, and the lint keeps it that way for authors who are less careful.
- **D with used-only scoping works and composes with the lint.** In `10-surface`, the section `natural` declares `al^ps` and `Y^{grpd 1}`. Each check receives only what it uses, and `--lint-marks` reports nothing. With `--section-all`, the lint reports `Y^{grpd 1}` unused in the first check and `al^ps` unused in the second. Elaborating a section is prepending to the context, so the kernel sees an ordinary context.
- **What B's machinery is still good for:** the lint, and an on-request report of all minimal assignments of a lemma, so an author can choose among them (`--infer-marks`). Both are untrusted and change no statement.
- **Kept out: per-file defaults.** §0.1 still forbids them. A section is explicit syntax with a visible scope.

## 3. Chapter 4

### Q4.1 Whether the user sees ⊢hpol: **Option C** (report only) (S)

- §4.4 makes ⊢hpol an optimisation inside the trusted checker. It changes the size of a presentation and never what is derivable.
- So B's annotation would assert a performance property in the source. Its failure would be an error about something with no meaning in the theory.
- C explains sizes (which matter for check time, K1) and adds no syntax.
- A gives no explanation when a presentation's size jumps.
- *Measured (2026-12-16, after K8):* the checker now has 2-dimensional diagrams and prints a ⊢hpol report line for each such base, never changing a verdict (`checker/vignettes/14-diagrams.ktt`; `kernel-checker.md` K13). The lax limit of a 2-cell and μ : f ; f ⇒ f are reported as positive path 2-polygraphs. The monoid-shaped base and the bubble are reported as having no rule, with the reason (an identity in a boundary). The report says why a base costs more, and the source carries nothing. C stands.

### Q4.2 How bases are written: **Option A** (contexts) (M, P)

- With named heads (Q1.2), a context already reads like a polygraph presentation. `10-surface`'s "a monoid-shaped context" is `(m : comp(f, f) -> f) (e : id(x) -> f)`, where the head the author names is the bracketing.
- B's word-to-term step would choose bracketings for the author. Q0.3's insertion option would connect the bracketings, so B would add a second syntax for contexts and nothing that A with heads cannot write. *(Corrected 2026-12-22: Q0.3 is open, not decided, so this precedent does not hold. The measured evidence stands. With strictness always on, the point would be met by conversion instead of insertion.)*
- *Measured (2026-12-16, after K8):* in `14-diagrams` the monoid-shaped base is a diagram context `(x : *) (f : x -> x) (m : comp(f, f) -> f) (i : id(x) -> f)`, checked with its cones and legs. The bracketing of a boundary is visible in the kernel: the cone component over a 2-cell goes through P of its boundary paths, and P(comp(comp(f, g), h)) and P(comp(f, comp(g, h))) differ by an associator. So B's word-to-term step would fix the legs' types for the author. A stands.

## 4. Chapter 5

### Q5.1 Whether derived constructions are visible as names or only as elaborator output: **Option C** (both) (P, M)

- Named operations already exist: they are user abbreviations (Q1.2). The vignettes are written that way (`nat`, `gen_id`, `cone`).
- The filler implements automatic insertion for the coherence fragment (T₁), which is option B on that fragment. *(Corrected 2026-12-22: Q0.3 is open, not decided, so this precedent does not hold. The measured evidence stands. With strictness always on, the point would be met by conversion instead of insertion.)*
- Under S62 a hole-filler is an untrusted producer whose output the kernel re-checks, so B costs no trust. Its remaining cost is reporting a failed RC call, which the Q2.3 report (supports, folded names) covers.
- *Status (2026-12-22):* the named half of C stands. Whether the surface also inserts automatically was open with Q0.3. It is settled by evidence (2026-12-30): cells between ≈ ends are inserted, as part of strictness. The filler is built (F1).

### Q5.2 How much of the generated term the user sees: **Option B** (type shown, term stored by reference) (M)

- K1 of `kernel-checker.md`: the checker takes definitions by reference at no trust cost, and check time follows the DAG size. Measured: m + 10,000 by β-steps checks in 1.4 s, with a tree size of 5.9·10¹⁰.

## 5. Chapter 6

### Q6.1 Element notation: decided with Q0.2 (kernel form `x : ⊤ → C`).

### Q6.2 How diagrams are given to `lim`: **Option A**, with named shapes as user abbreviations (M, P)

- `04-limits` defines `pb`, `pbmap` and `comma` as `let`s over kernel diagrams. The marking each one uses is visible at its single definition, and every use reads like B.
- B as a built-in would hide the marking choice in the name, which is the hazard the option text names (`comma` marks one leg).
- The mockups' saving of 2 of 5 cone components per pullback map is `pbmap`'s, and it is available under A.

### Q6.3 Whether lax is the default marking: **Option A** (lax unless marked) (M)

- Same experiment as Q3.1: B flips `04`'s "the comma square has no inverse".
- It saves 3 marks in the files (the `inv` on the pseudo pullback's arrows, written once each in `let pb` and the diagrams).
- The kernel reading and §0.4 agree.

## 6. Chapter 7

### Q7.1 How free objects are named: **A, named by a user abbreviation** (`let N := Mu{…}`) (M)

- `10-surface` declares the same positive context twice, with different variable names (`Nat1`, `Nat2`). The two are **the same kernel object**: hash-consing interns `Mu{…}` in level form, so `id(Nat1) : Nat1 -> Nat2` checks. A different context (`s^inv`) gives a different object.
- So the cost the spec gives for B ("two declarations of the same context are equivalent but not equal objects") does not arise when the declaration is an abbreviation. B's readable name is then A with `let`, which needs no new declaration form.
- The option text is corrected to say this.

### Q7.2 How lifts are written: **Option B** (pattern-matching notation elaborating to `rec`/`Lam` with β inserted); the explicit forms stay writable (M, P)

- The option text's worry was that inserted β cells matter when lax and pseudo comparisons are mixed. They do not: every β is `inv` by BREP's head marks, including β on a **lax** cell constructor. Over the directed loop S (l unmarked), both `inv_l(beta(…))` and `inv_l(betaC(…; l))` check (`10-surface`, last block).
- So inserted β cells are invertible coherence-like cells, and they never change a statement. β is not one of the coherences that strictness would identify, so it is inserted whichever way Q0.3 is settled.
- In `05-nat`, maps are defined by `rec` 13 times and computed by `beta` 6 times. Pattern matching writes the first group as equations and inserts the second.
- Building the elaborator is follow-up F1.

## 7. Chapter 8

These decisions follow from Q0.1/Q0.2's principle (align the surface with the kernel, never pick a convention because it is familiar) and from Q0.3, which was wrongly recorded as decided (corrected 2026-12-22: Q0.3 is open). They were decided before the checker had multimaps. *Re-tested 2026-12-16* with the multimap slice in `checker/` (`checker/vignettes/15-multimaps.ktt`; `kernel-checker.md` K14): all three stand. The measurements are under each question.

### Q8.1 How multimaps are written: **Option A** (`t : (X₁, …, Xₙ ▸ Z)`) (P)

- In B, swapping two arguments of a curried function type silently turns a lax transformation into an oplax one (the option's worked example).
- In A the input list is the time order, read left to right like everything else under Q0.1.
- *Measured:* a lax transformation is `(B, D1 |> C)` and an oplax one `(D1, B |> C)`, with ⟦D¹⟧ an ordinary input (one sort). They are different types. The kernel's rows curry the lax one to `D1 -> B\C` or `B -> C/D1`, and the oplax one to `D1 -> C/B`. Asking for the lax cell at `D1 -> C/B` is a type error that names both types. In a curried notation all of these would be `B → D1 → C` up to argument order, which is the hazard the option text describes.

### Q8.2 Which residual names the user sees: **Option A** (`A\C`, `C/A`) (P)

- Under Q8.1 A, the slash is read off the input list: `A\C` is the residual with A as the **leftmost** input, (A, – ▸ C), and `C/A` the one with A rightmost.
- That positional reading is what the multimap the user writes shows, so there is nothing to misremember. The lax/oplax hazard of `conventions.md` §3.2 comes from naming by orientation, which is what B does.
- Users can still define `Fun^lax(A, C) := A\C` (Q0.2's abbreviations).
- *Measured:* the checker prints residuals positionally, `(A\C)` and `(C/A)`, in every type and error. In `15-multimaps` each error that mixes up lax and oplax shows the swap directly, for example `B -> (C/D1) against D1 -> (C/B)`. The source syntax is still `lres(A, C)` and `rres(C, A)`. Parsing infix `\` and `/` is a surface detail left to F1.

### Q8.3 Whether currying is explicit: **Option B** (implicit, inserted at type mismatches), with `curry`/`uncurry` still writable (P, M)

- The inserted ε are invertible. Since (LAM-inv) (S67(a), on in the checker), the corresponding η/Λ pattern of `04-limits`'s swap is derivably `inv` (`09-lam-inv`), so implicit currying inserts only invertible cells, as Q7.2 does. This does not depend on Q0.3.
- The insertion point is fixed by the types: (Φ ▸ A\C) against (A, Φ ▸ C) curries on the left, (Φ ▸ C/A) against (Φ, A ▸ C) on the right.
- *Measured:* implicit currying is an untrusted producer in the checker (with the insertion pragma). At a mismatch it peels residuals off the expected and the actual output and inserts the row's c (currying) or r(x) = e ∘ (1, x) (uncurrying), as many steps as needed. The kernel re-checks every inserted term. `15-multimaps` inserts one step on the left, one on the right, one uncurrying, and two steps for (A, B ▸ C) against ( ▸ B\(A\C)). It never moves a time slot past an input: the lax cell at `D1 -> C/B` and the input swap stay type errors (negative controls). The search is deterministic, because the expected type fixes which residual is peeled at each step. ε is not inserted (c and r are), and ε is `inv` by the head mark wherever it is written.

## 8. Chapter 9

### Q9.1 Whether `trunc n` is written or inferred: **Option B** (inferred for formers, declared for variables) (M)

- The checker already does this through (T-lim) and (T-init). "A pullback of sets is a set" writes no mark on `pb(F, G)`, and "ℕ is a set" writes none on `N`.
- Each of those files checks in 2–3 ms with the closure rules run on every object.
- Variables follow Q3.3.
- One exception an inferring surface must model: `linv_p` does not pass through limits directly, only through `grpd_1` (`04` negative control).

### Q9.2 How INIT instances are introduced: **Option A** (positive context, named with `let`) (M)

- Of the four initial models in the vignettes, only ℕ fits `inductive N | zero | succ N`.
- ℤ needs `s^inv`, S needs a cell constructor `l : b -> b`, and S¹ needs `l^inv`. So B's declaration form would have to grow marks and cell constructors, which is context syntax again.
- A's cost is one line per model, plus one line per generic operation (`zero`, `succ`).

### Q9.3 How descent data are supplied: **Option B** (recursion syntax elaborating to DESC₀), with explicit gluing data still writable (P)

- This is the same choice as Q7.2, for families instead of maps.
- The elaborator must produce the higher compatibility cells. Under S62 it is an untrusted producer and its output is re-checked.
- Whether it can always produce them is the open part. It is follow-up F1, blocked on DESC in the checker and on K5 (the cone rule with cell variables, S52(b3)), which already blocks S¹'s uniqueness statement.

### Q9.4 Whether the filler tactics run automatically: **Option B** (at every hole whose two ends have the same normal form) (P, S)

- The globular filler is certified total on parallel pairs with the same normal form (`FillTotal.fill-ok`), so an automatic fill never fails where `fill` would succeed.
- Running fillers automatically applies Q0.3's insertion option to a larger class of fillers. *(Corrected 2026-12-22: Q0.3 is open, not decided, so this precedent does not hold. The measured evidence stands. With strictness always on, the point would be met by conversion instead of insertion.)*
- The option text's worry, failures reported in normal forms, is handled like Q2.3: print the two normal forms with definitions folded (K6).
- The marked version of the filler is still open (F4c).
- *Status (2026-12-22):* the first point stands. Whether fills happen without the user asking was open with Q0.3. Settled by evidence (2026-12-30): gaps between ≈ ends need no fill, and other holes are filled where the user writes `?`.

## 9. Summary

| question | decision | basis |
|---|---|---|
| Q2.2 | B: ∂⁻-layering | M |
| Q2.3 | B + C, folded names | M |
| Q3.1 | M1 | M |
| Q3.2 | B: no `pseudo` abbreviation | M |
| Q3.3 | A + D (used-only), B as lint/report only | M |
| Q4.1 | C: report only | S |
| Q4.2 | A: contexts | M |
| Q5.1 | C: both (the automatic half is the strictness of Q0.3, 2026-12-30) | M |
| Q5.2 | B: stored by reference | M |
| Q6.1 | kernel form (with Q0.2) | decided 2026-11-22 |
| Q6.2 | A, shapes as user abbreviations | M, P |
| Q6.3 | A: lax unless marked | M |
| Q7.1 | A, named by `let` (same object) | M |
| Q7.2 | B: pattern matching, β inserted | M |
| Q8.1 | A: `(X₁, …, Xₙ ▸ Z)` | P |
| Q8.2 | A: `A\C`, `C/A` | P |
| Q8.3 | B: implicit currying | M |
| Q9.1 | B: formers inferred | M |
| Q9.2 | A: positive context with `let` | M |
| Q9.3 | B: recursion syntax over DESC₀ | P |
| Q9.4 | B: automatic fill, which is the strictness of Q0.3 at ≈ ends. Other holes when written `?` (2026-12-30) | S |

## 10. Follow-ups

- **F1. The surface elaborator for the settled options:** pattern matching (Q7.2), hole filling by RC and the filler tactics (Q5.1, Q9.4), families by recursion (Q9.3), implicit currying (Q8.3, after F3). It is an untrusted producer beside T₁. T₁ (coherence insertion) is owned by the checker thread (`kernel-checker.md` §6). **Built 2026-12-16** (thread "Build the surface producers", `surface-producers.md`): holes `?` (one head, β on paths, a reversed fill under marks, named heads; 66 of the 66 derivable cells of vignettes 01–12 that can have a type are filled as holes), `match` for lifts with β inserted, `fam` for families over discrete colimits elaborating to DESC₀. Implicit currying was built by the checker thread (K14). Open: families over diagrams with arrows, which wait on DESC there (S73).
- **F2. K8 in the checker** (2-dimensional limit diagrams, product sources), then re-test Q4.1 and Q4.2. Done 2026-12-16 by the checker thread (`kernel-checker.md` K8, K13); β, η and Λ on cells over 2-dimensional diagrams remain (S73(b)).
- **F3. Multimaps in the checker**, then re-test Q8.1–Q8.3. Done 2026-12-16 by the checker thread for the slice in `kernel-checker.md` K14. Q8.1–Q8.3 stand. The rest of the judgment (inner-gap cells, the probe pair row, gap marks, n ≥ 1 cuts) stays with S73(c).

## 11. Provenance of the decisions taken before this note

The spec states each decision without its date or author. Anthony's exact words, with the date, the conditions and the design in place, are in `stated-preferences.md` §§1–2, along with what lapsed and what rests on it. Q0.3 is kept here because this note leaned on it:

| question | status | record |
|---|---|---|
| Q0.3: **settled by evidence 2026-12-30**, strictness always on (`spec/10-surface.md` §10.2). It was open from 2026-12-22 to 2026-12-30 | not decided by Anthony | S19. Anthony's words (2026-12-14, replying to a description of an elaborator that inserts associators and unitors as kernel terms): "hmm, if that can be done everywhere, then this is more convenient than switches. It's essentially something like an "auto" proof feature. If the choice is between this and switches, I'd want this." On 2026-12-22 Anthony said that reading this as a decision was wrong ("I never agreed to that"). The remark is conditional on insertion working everywhere. That is not yet the case, since the filler refuses some holes (`notes/conservativity-reduction.md` §7.3). It was also made when the kernel was uniform L. In Anthony's words (2026-12-22): "that question was asked when we were using the old Uniform L design, which was significantly more restrictive in terms of its options. In particular, we disproved the possibility of having proper semi-strictness in that setting, which is why this question even came up." So the remark has no standing over two-tier L, where semistrictness has not been disproved. **Q0.3 is open.** This row previously said Anthony chose the elaborator. |
