# The settled surface's producers in `checker/` (ledger S73(a))

> **The checker reads no marks now.** Invertibility is written as entries `Inv`, `Ps`, `Mix`, `Grpd(C, k)`, `Trunc(C, n)` (`checker/README.md`). The tables below were measured with an earlier form of the vignettes.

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
| gaps of every kind | `gap.rs` | §6 (2026-12-30): goals of type ≡, goals between maps with several inputs, and congruence |
| `glue`, `gluemap`, `fam(S; G)` | `glue.rs`, `families.ktt` | §7 (2026-12-30): families over diagrams with arrows |
| `fam` (*removed with DESC₀; §7 replaces it*) | `parse.rs`, `elab.rs` (`fam`, `fam_access`) | §3b: `fam S { op => v \| … }` is DESC₀'s `glue(S; E₀, p₀, …)`; `famp`, `famin(op; F)`, `famsq(op; F)`, `famfib(op; F)` are `gp`, `gin`, `gsq` and the comparison at the piece named by its operation |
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

*History: DESC₀ and this syntax are gone. §7 is the form for the present kernel.*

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

1. ~~**Families over diagrams with arrows (Q9.3's compatibility cells).**~~ Closed 2026-12-30 by §7. What §7 does not give is listed there.
2. ~~Holes whose type needs another hole's type first~~: `vcomp(LamC(N; N; ?), eta(N; ?))` now fills (η's map is read off the one end the expected type fixes, then the unitor's type follows; `17-producers`, "gen ⇒ id, with holes"). Closed.
3. **The marked filler** (ledger F4c) stays open; step (4) of the filler is a heuristic that the mark judgment checks, not that filler.
4. **Normal forms beyond the globular class.** The report's normal forms cover generators whose boundaries are generators. A generator with a composite boundary (a computad, e.g. `add_s(m) : comp(succ, add(m)) -> comp(add(m), succ)`) has no labelled-tree normal form, and the report says so. This affects only the failure message; filling goes through T₁'s anti-unification, which needs no normal form.
5. ~~T₁'s leaf budget and over-fine generalisation~~: fixed by the checker thread (b5187ef). Closed.

## 6. Gaps of every kind (S73, S66)

*Added 2026-12-30 by "Fill in more proof steps automatically". Code: `checker/src/gap.rs`. Tests: vignettes 214 and 215, and the former refusals in 33, 34 and 49. No rule changed. Each cell that is put in is a kernel term, and the kernel checks it.*

`insert.rs` closes a gap between cells of type → over a globular context, with one coherence. `gap.rs` does the rest.

| Goal | Example | What is put in |
|---|---|---|
| type ≡ | (f ; g) ; h ≡ f ; (g ; h), or a ; (a⁻¹ ; a) ≡ a for a : f ≡ g | one coherence over the entries of type ≡ |
| maps with several inputs | (m ; f) ; g → m ; (f ; g) for m : (A, B ▸ C) | one coherence over a planar context, in any gap |
| an argument of `liftS`, `oneS`, `betaS…`, `Nat`, `Unit`, `Con` | the cell of a cone into a pullback | the argument gets its type from its entry, so a hole or a gap there is like any other |
| a composite with a part that differs | (d ; μ) for d the distribution of a whisker | the congruence: h[σ] ≡ h[σ′] from σᵢ ≡ σ′ᵢ, one coherence over the context of h |
| a name or a construction with an argument that differs | twice((f ; g) ; h) against twice(f ; (g ; h)) | (con) at ≡ over that argument. Later arguments whose type mentions it are moved along. Then the next argument |
| a given cell whose own ends are composites | a : (f ; g) ; h → k under associators | each associator F′ → F becomes the arrow of one chosen F′ ≡ F, and then F and F′ are variables |
| a composite in which one cell needs an end taken apart and another needs it whole | v₁ : s → w ; w′ next to v₂ : w → w″ | the factors with one value are matched, each is moved to one form, and then the factors and their ends are variables |
| an argument whose type differs below its top boundary | mid(a, b, …) with b in another bracketing | the argument is whiskered by coherences at that level |
| the second end of a goal s → u or s ≡ u with another type than s | a square (r ▹ h) ; h_b ≡ h_a ; r′ | u is moved to the type of s |
| h preserves the entry r | r ; T(h) ≡ S(h) ; r′ where the kernel wants r⟨h⟩ ≡ S(h) ; r′ | the comparison r⟨h⟩ ≡ r ; T(h), see below |

**What is refused.**

- *Different cells.* A congruence is only put in between two cells with one normal form (`approx.rs`). So nothing that the user would have to choose is filled this way.
- *Interchange where two answers fit.* At cells whose ends are identities, α ; β and β ; α are joined by two different cells, the braiding and its inverse. One coherence exists for each, and which one is found depends on the search. The filler refuses these (`gap_one_choice`). Other interchanges are filled when the user writes a hole, and in the strict-surface mode they are not.

**Objects whose index is rebracketed** (`checker/src/indexnf.rs`, vignette 244, added 2026-12-30). Pb(p, f ; (g ; q)) and Pb(p, (f ; g) ; q) are one object of the surface, because ≈ is a congruence for every former (`spec/10-surface.md` §10.2). The elaborator does this in two ways.

1. *One kernel object.* Each entry of a signature gets its boundary in normal form when the signature is written.
   - A map becomes a word bracketed to the left, without identities. Letters that are not entries of the signature are composed first, if they stand next to each other. So Pb(p, f) with p and f in this form has the form too.
   - A cell of dimension 2 or more is moved to the normal form of its own boundary. Then the first cell that was met with the same value stands for all of them.
   - Substitution can lead out of the form: Pb(p, q) at q := f ; (g ; h). A `let` is then elaborated again at its arguments.
2. *An inserted map.* Two kernel objects can stay different: the type of an opaque name is fixed, so at a composite argument its index is not normal, and the moving in step 1 can fail. Where one object is used for the other, the elaborator puts in the lift of the universal structure of the one, with each entry moved to the type it has in the other. This is the map e of `reviews/pr4638-strict-surface-2026-12-30.md`.

If step 1 fails, the index stays as it was written. So a failure costs an inserted map and not a refusal, unless the entries cannot be moved in step 2 either.

*What is not done.*
- An equality that goes through e and back, such as x ; e ; e⁻¹ ≡ x, is not closed by the elaborator. It holds by uniqueness of the lift.
- Step 2 does not cover signatures with entries over ⋆.
- For cells of dimension 2 or more, step 1 chooses the first cell it meets and does not build one from the value (K-2). The result depends on the value only, once one member of the class has been moved. If the first ones cannot be moved, whether two writings give one kernel object can depend on their order (D-5 of the same review).
- A signature that mentions the variables of a displayed type is not looked at.

**Maps that preserve an entry** (`gap.rs`, `nat_plain` and `nat_square`, vignette 271, added 2026-12-30). A map h out of `First{ … }` preserves an entry r when a cell compares r moved along h with the entry r′ of the other structure. The kernel writes the first as r⟨h⟩, an instance of (nat). The user writes a composite, and the elaborator puts the comparison in. No rule is added: the comparison is (nat) at its own type, given at 1_σ by (nat-β) and coherences.

| Entry | What the user shows | The comparison |
|---|---|---|
| an operation r : S → T, with one or several inputs, or none | r ; T(h) ≡ S(h) ; r′ | r⟨h⟩ ≡ r ; T(h) |
| a cell r : p → q, or r : p ≡ q, between composites p and q of operations | (r ▹ h) ; h_q ≡ h_p ; r′, for h_p and h_q the pastings of the cells for the operations in p and q | r⟨h⟩ ≡ h_p⁻¹ ; (r ▹ h) ; h_q |

The same holds for maps into `Last{ … }`, on the other side. Uniqueness of the lift out of the object of natural numbers, of the lift into streams, and of the lift out of the free object with a unit e, a map s and a law e ; (s ; s) → e are then one line each, from the squares that a textbook asks for.

*Limits.* The ends p and q have to be words of maps with one input (an entry that is a cell between maps with several inputs is refused), and r is a cell of dimension 2. For the other entries the user writes r⟨h⟩ as the kernel shows it.

**The strict surface is the default** (2026-12-30). A file is read strictly unless it says `-- kcheck: kernel` (it is written in kernel terms, and its definitions are used as they are) or `-- kcheck: insert` (any coherence that fits is put in, and indexes are not normalised). What turning it on in all vignettes showed:

- *Repaired.* A hole `?` now takes an interchange or an inverse law on the strict surface too, as §10.2 of the spec says; gaps that nobody asks for do not. A cell of an inner gap is moved to another bracketing by ≡ at its ends, since it does not compose with the cells of the last gap (vignette 290). The same for an argument of that kind in the middle of a composite. A map made with cells, such as a value moved along ≡, is no longer read as a word of maps.
- *Kept.* The body or the type of a definition elaborated again at given arguments is kept. In §6 of 2026-12-30 this saved nothing, because few files were strict; in a chain of strict definitions the work doubled with each step.
- *Each file on its own.* With the imports in kernel terms, 224 of 248 vignettes pass strictly and as fast as before. Of the other 24, one is slower and the rest have items that fail. In those that were looked at, a long composite of cells of type ≡, written by hand for the literal indexes, no longer fits after the indexes are normalised, and no single coherence closes the gap; in vignette 97 a signature over Core is refused.
- *All at once.* A definition that leaves the normal form is elaborated again at each new list of arguments, with everything it uses. In the libraries for truncation and for families, where chains are 100 definitions long, that is 10 to 50 times slower or runs out of memory, also with results kept.

So the files that others import, and the 24, say `-- kcheck: kernel`. The others are strict.

**Q0.3 is settled by the evidence of this section (2026-12-30): the surface is strict.** The comparison was:

| | the surface is strict | the elaborator inserts |
|---|---|---|
| x : V → Pb(p, f ; (g ; q)), used where V → Pb(p, (f ; g) ; q) is wanted | accepted, and the user sees one object | accepted. The term shown is x ; e, for the map e between the two pullbacks |
| two proofs that meet at the two objects | they compose, and nothing is shown | they compose through e, which a later goal may mention |
| twice((f ; g) ; h) ≡ twice(f ; (g ; h)) as a goal | true by reflexivity: `refl` is accepted | needs a cell. `?` fills it |
| a goal after such a step | its ends are printed in one bracketing | its ends contain the associators that were put in, and the normal form hides them only in comparisons |
| what has to be trusted | the elaborated term is checked in both cases. If it is not kept, Theorem F≡ has to be trusted | the elaborated term |

The cells of this section are needed for both options: with a strict surface they are what the elaborated term contains.

## 7. Families over a diagram with arrows

*Added 2026-12-30. Code: `checker/src/glue.rs` and the definitions in `checker/src/families.ktt`. Tests: vignette 216.*

PO is the first structure with a : A → X, b : B → X and an arrow r : f ; a → g ; b.

```
let GL := glue PO(A, B, C, f, g) { a => EA | b => EB | r => h, hc }
```

This is a family over PO: EA over A, EB over B, and over the arrow the map h : f\*EA → g\*EB over C, where hc is its cell over C. In vignette 101 the same family takes ten definitions.

- **What it stands for.** The signature of PO with (F : Fib(X)) after the carrier, and after each entry e its value `over_e`. Rule (effective) is (lift) of PO at this structure. `gluemap(PO; GL)` is that map PO → GL, and `fam(PO; GL)` is the family over PO, which can be used wherever a family is expected. `ups(GL; over_a.i)` says that its restriction to A is EA.
- **The clause of a map** is a family over its source, also `pull(t; E)`.
- **The clause of an arrow** r : u → v over C is h, hc. The ends may be any composites that end in an entry with a value, in any bracketing. The kernel asks for a map C ×ᵤ F.E → F.E over v instead. `families.ktt` makes it from h, hc and the values of the two entries, once and for all. If hc is left out, it is filled if it can be.
- **`s over (w, c)`** gives a value as the kernel asks for it, over the entries before it. Cells of type ≡ need this form, with their inverse data.
- **Variance and side** are read off the families. For cart families h goes from the value of v to that of u.
- **Not covered,** because the signature over ⋆ does not have these entries: maps with several sources (take the tensor of the sources) and cells between arrows (write the 2-cell as an arrow with a further input ⟦D¹⟧). Signatures with more than one carrier are not covered by `glue` and are written by hand.
