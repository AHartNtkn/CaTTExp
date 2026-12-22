# Do the split marks belong in the kernel? (2026-12-14, ledger S48)

> **Archived 2026-12-22.** Whether `lsplit` and `rsplit` belong in the kernel. Split marks are marks of uniform L and are not in the two-tier kernel.

> **Current state (2026-12-16):** `lsplit` and `rsplit` are gone; the kernel has one split mark for the whole family V + Split, selected per object (option C of §7 here). Current statement: `spec/02-lax-core.md` §2.3, `spec/03-invertibility-markings.md`; decisions in `design-decisions.md` §11–12. The text below is the research record and may describe superseded designs.

*Thread "Decide whether split marks belong in the kernel". Anthony asked (2026-12-14): if we took the high-level, big-picture description of the project as it stands, would it be obvious that `lsplit` and `rsplit` are included? This note answers by the standards (3: options with practical comparison, the evidence decides; 4: the most general version).*

## 0. Verdict

*Update, later on 2026-12-14 (§7): the open question of option C was answered (V + Split is admissible and decidable, with a structural description). By the evidence in §7, the kernel now has one mark `split` for the whole family. The two separate marks stay removed.*

**No. They do not fall out of the project's aims. They are a leftover of the route by which the uniform core was found, and they are removed from the kernel (option B below).**

The deciding facts:
1. The claim that made them look principled, that "the visible laws on pasting diagrams are exactly the two splits", so that the equational object modes form a forced finite list (`design-decisions.md` §9.3, spec §3.9), is **false** by a verified answer. r9 Response 3 gives infinitely many independent admissible laws S_{d,p} visible on pasting diagrams, which do not even hold in T₁₂ (§3.1). The two splits are the two degree-4 laws of one particular theory, T₁₂, not a canonical list.
2. The general version (let a user mark an object with any equational law) is not available: admissibility of a law set is undecidable (r8) and not closed under unions (r9 Response 4) (§3.2).
3. Of the equational modes, `ord` is the one with a reason in the aims: it is what the reference model's objects satisfy, and with it on every object uniform L derives exactly two-tier L. `iord` is the pseudo step of the lax / pseudo / strict pattern. Neither split has a comparable reason, and nothing in the project uses them except one example (§3.4).

Removing them changes nothing derivable over contexts without split marks, and it removes one parameter (the per-object law set S(Δ)) from the side condition.

## 1. The project in one paragraph

CaTTExp designs a proof assistant in the style of CaTT whose intended reading is the ω-category of ω-categories with lax transformations, 𝒦 (spec §0.1). It is one system, not a family of model classes: no switch, setting or file chooses what a development is about, and every assumption is a context variable or a mark on one (S31, S32). Among candidate rules the kernel takes the most general by derivability (§0.4): the uniform lax core L, whose side condition is computed in V, the least admissible theory, so interchange is directed at every level. The less general systems are recovered by **marks**, following the lax / pseudo / strict pattern: `inv` and `ps` on cells; on objects, unmarked (directed inner interchange), `iord` (inner letters invertible), `ord` (inner letters trivial, which gives back two-tier L, the theory 𝒦 actually satisfies). Universal properties are cells, never definitional equalities. Marks are read uniformly as locality classes (U3), cell marks are schemes (S39), and the side condition reads one free model F(Δ, μ_Δ^eq) (U2).

## 2. What that description predicts about object hypotheses

Read from the paragraph, an object hypothesis belongs in the kernel when it is one of these:
- **a step back down the generality ordering.** `ord` is the step from uniform to two-tier L. It is the one that 𝒦's objects satisfy, and it is forced as an acting-through-the-side-condition mark by E13;
- **the pseudo step of the lax / pseudo / strict pattern**: `iord`;
- **an h-level or a groupoid level** (`trunc n`, `grpd_k`). These are standard properties of ω-categories, and U3 reads them as locality classes;
- **a user scheme**, where the kernel has the general mechanism (cell marks, S39).

The splits are none of these. They sit sideways between V and two-tier L, matching no row of the ordering (uniform ⊂ two-tier ⊂ P) and no named class of objects. The description would not lead anyone to them. They come from the catalogue of laws of T₁₂, the strict theory that the research line built while looking for a uniform core (E6, E12). They became per-file switches because "some models satisfy them and some do not" (E12), which is choosing a class of models. When that reason was withdrawn (S31, S32), they became object marks instead of being deleted (§1.8). The argument for keeping them was that they are weaker parts of `ord` (§3.3 below), together with the belief that they are the only visible laws (§3.1).

## 3. The evidence

### 3.1 The splits are not a forced list

`design-decisions.md` §9.3 and spec §3.9 say: on pasting diagrams the laws that change some free object are exactly the two splits, so the equational modes are lsplit, rsplit and `ord`, and that list is not user-extensible. That holds for the laws in the original catalogue (r8: R and the left split are visible, the prime left splits L_p and the D_{d,p} are invisible). It does not hold for laws in general:
- **r9 Response 3 (verified 2026-11-20).** On the eight-span arity Δ of (K63), with two proper 4-loops X, Y, the law S_{d,p} says that the direct crossing E(X^{dp}, Y) equals the paste of p crossings of X^d past Y. Each S_{d,p} fails in V, so it is visible on a pasting diagram. Every selection of them admitted by a weighting f is admissible over V. The profiles of V + {S_{1,p} : p ∈ I} embed the inclusion order of sets of primes, so there are infinitely many independent visible laws, with infinite antichains. "Each nontrivial S_{d,p} fails in V, since it already fails in T": these laws are **not** laws of T₁₂.
- **r9 Response 2.** The analogous degree-5 split of a crossing of a composite loop, I₂(H_e², H_l) against the paste of two I₂(H_e, H_l), "differ even in T₁₂".

So the visible laws over V form an infinite family that is not a lattice. The two degree-4 splits are the members that happen to hold in T₁₂. Picking them out is picking a class of models from a catalogue, the thing S32 rules out.

### 3.2 The general version is not available

The general form of "an equational mark" would let a user mark an object with any law on inner letters. Two verified results block it as a kernel mechanism:
- admissibility of a law set over V is undecidable (r8, group triviality; single Horn laws co-r.e.-hard), so the kernel cannot check that a declared law keeps requirement 3 (no reverse interchangers);
- admissibility is not closed under finite unions (r9 Response 4: S₁ = {A = B} and S₂ = {A² = B³, d² = c³}, each admissible over V, union not). So two admissible marks cannot be assumed to combine, even before one asks how they combine on different objects of one context.

`ord` escapes both problems because it kills every inner letter, so its quotient is 𝔉 (requirement 4), which is admissible by definition. The marks that act only through U1 (`iord`, `grpd_k`, schemes) escape them because they never enter acceptance.

### 3.3 "Deleting them keeps `ord` and bans its weaker parts" (the §1.8 argument)

`ord` has infinitely many weaker equational parts: every law on inner letters holds where inner letters are trivial, every S_{d,p} included. The kernel can offer none of them in general (§3.2). It offers one canonical weakening, `iord`. Offering two more, chosen because they are T₁₂'s, does not make the kernel more general. Standard 4 is about the kernel's derivability (fewer derivable cells, more models), and removing split marks leaves that unchanged: the unmarked kernel computes in V either way. It removes two **hypotheses** a user could state, not any generality of the core.

### 3.4 What they were used for

Outside their own infrastructure (`SplitMarks.agda`, the duality exchange, the per-object filter of §1.9, E15(d)), the splits appear in:
- spec §3.6 Example (a), directed Eckmann–Hilton inside an object, invertible with `lsplit` and an `inv` input;
- the split branch of (OP-inv_S′)(iii) and the rule (INN-fac_S);
- spec §2.3 example (b), the inner strip.

No derived construction (chapters 5–9), no ordinary-mathematics development, and no outbox prompt's main question needs a split mark. The sent prompt `free-model-invertibility-r3.md` asks about all four theories V + S, but the kernel uses its answer only at S = ∅ with O_inv and O_triv (§5).

### 3.5 The definition was never pinned down

The spec says both sides of each split are pure inner "in every degree", with the law schema the same at every level (§2.3, on paper). It also says that marking every object with both splits gives T₁₂'s pasting profile, and cites (K73) for admissibility. (K73) covers finite T₁₂-valid equation sets, that is, the **degree-4** laws. Read as a schema in every degree, lsplit contains power splits that fail in T₁₂ (§3.1), so the "T₁₂ profile" row would be false, and admissibility of the whole schema is unproved. Read at degree 4 only, the mark is a degree-4 law with no counterpart in higher degrees. Either reading leaves the spec inconsistent somewhere. That is a sign of a construct that was carried over rather than designed.

## 4. Options

### A. Keep `lsplit`, `rsplit` as object marks (status quo)

- *Can:* assume exactly the left split, or exactly R, on chosen objects; directed Eckmann–Hilton invertible from `(C)^lsplit` and `a inv`; the inner strip u ≅ v from `(C)^lsplit`.
- *Can't:* assume any other visible law (S_{d,p}, the degree-5 composite splits). The menu is two arbitrary entries of an infinite family.
- *Cost:* per-object law sets S(Δ) in the side condition, the landing-object filter and its decidability argument (§1.9), mixed markings, the duality exchanging the two marks, (INN-fac_S) and a split branch in (OP-inv_S′)(iii), two Agda modules. It also needs a repair either way: the "forced list" claim (§3.1) and the degree question (§3.5).

### B. Drop the splits as marks; keep `iord` and `ord` (adopted)

- *Can:* everything in contexts without split marks, unchanged; every 𝒦-style (all-`ord`) development, unchanged; mixed `ord` heads, unchanged: the decision device still imposes the splits on crossings landing in `ord` objects, where they hold because inner letters are trivial (spec §2.3).
- *Can't:* state "C satisfies the left split but its inner letters need not be invertible". To use a split on C, assume `iord` (for invertibility consequences) or `ord` (for coherences).
- *Worked examples.*
  - Directed EH₁ : b ∗ a ⇛ a ∗ b in C. A: invertible from `(C)^lsplit` and `a inv`. B: invertible from `(C)^iord` by (ORD), with no condition on a; with C unmarked and a, b both `inv`, not invertible (`Uniform/NoSplitMarks.agda`: `ehK-iord`, `ehK-ord`, `ehK-a-inv`, `ehK-both-inv`).
  - The inner strip u = ι(A₁ ∗ A₂, B) against v = the paste. A: `coh(u → v)` accepted in the coherence case from `(C)^lsplit`. B: with C unmarked there is no cell either way, as in V; with C `ord` both are accepted, through 𝔉 (all-`ord` heads) or through the device (mixed heads).
  - The interchanger and its reverse, the horizontal composite: unchanged in every option.
- *Cost:* none beyond the edits listed in §5. It simplifies §2.3 (the side condition reads only `ord`), §2.7 and §3.6.

### C. One mark `split` for the whole family of composite-crossing laws

Replace the two marks by a single one meaning "every crossing of a composite (left or right, at every inner cut and every degree) is the paste of the crossings". This is the uniform analogue of the Gray-category axioms (the interchanger of a composite is the composite of interchangers), the one candidate in the family with a description that does not name T₁₂.
- *Can:* everything A can with both marks, and the degree-5 power splits, on the objects that carry it.
- *Can't, yet:* it is not known to be admissible. (K73) covers finite T₁₂-valid sets, and this family is neither finite nor T₁₂-valid (§3.1). Even if admissible, it is not known that any developments or models need it.
- *Status:* recorded as a question, not adopted (§6). Under standard 1, the open admissibility question is not held against it. It is not adopted because no development needs it and its definition rests on that open question. Adding it later is conservative: a new mark only adds hypotheses, so option B does not close it off.

### D. General equational marks, or user schemes for objects

Let users declare an equational law on the inner letters of an object, as schemes do for cells.
- *Can:* in principle, any of the laws above.
- *Can't:* be checked. Admissibility is undecidable and not closed under unions (§3.2), so the kernel could not tell whether a declared law collapses a directed interchanger into an invertible one. A declared law that is not admissible breaks requirement 3, and with it the meaning of the side condition.
- *Dropping `ord` too in favour of D* would lose the one equational mode the aims need (two-tier recovery, the reference model). D is not viable as a kernel mechanism. User *cell* schemes (S39) are unaffected, because they act through U1, never through acceptance.

### Comparison

| | A (status quo) | B (adopted) | C (one `split` mark) | D (general laws) |
|---|---|---|---|---|
| unmarked judgments | V | V | V | V |
| 𝒦-style (all `ord`) | two-tier L | two-tier L | two-tier L | needs `ord` kept |
| hypotheses between V and `iord`/`ord` | two, arbitrary | none | one, canonical if admissible | any, unchecked |
| decidable side condition | yes (§1.9) | yes | open (admissibility open) | no in general |
| in the aims (§2) | no | yes | arguable | no |
| changes needed | repairs to §3.9, §2.3 table | §5 | a proof first | — |

## 5. Effects of B

- **Spec.** §0.1 (the example of a mark), §2 preamble and §2.3 (no split marks; the device's use of the split laws at `ord` objects; examples (b) and (c); status), §2.4 (strip row), §2.7 (D_all exchanges the laws as theories, not marks), §2.8, §3.2 (atoms and entailment), §3.6 (rules: (INN-fac_S) removed, (OP-inv_S′)(iii) reads ord-tgt only; Example (a); semantics; status), §3.9 ("Not schemes": the equational mode is `ord` alone), §8.6 (wording), README chapter table.
- **Notes.** `design-decisions.md` §1.8, §1.9 (superseded headers) and §9.3 (correction); `unified-engine.md` §3, §4 tables; `object-marks.md`; `design-preference-audit.md` P8 entry.
- **Agda.** `Uniform/ObjectMarks.agda`: `lsplit`, `rsplit` removed from the atoms, entailment and soundness (type-checks). New `Uniform/NoSplitMarks.agda`: the kernel's rules are `MarksRepaired` at the setting ∅; (INN-fac_S) is dead; a join letter needs the target `iord`; the new rule set (inv and ps) is contained in the old one at every setting; the EH examples. `Uniform/SplitMarks.agda` is marked superseded (kept as the record of the removed design; its `law-trivial` still justifies "`ord` ⇒ split laws" in the device). `Uniform/SplitMarksPerObject.agda` is now read with the landing function "lands in an `ord` object".
- **Ledger.** New row S48 (this decision). S31 (superseded), S39 (c) (corrected), E15 (d) (the per-object theory is now the mixed-`ord` device only).
- **Outbox.** `free-model-invertibility-r3` was answered and verified the same day (`answered/free-model-invertibility-r3-2026-12-14.md`). Its question covered all four V + S. Both splits buy exactly one more degree of exactness for the Gray invertibility test, and no setting is exact in degree 6, which agrees with this decision. The follow-up (r4, held by the thread that processes answers) is to ask about V alone (S = ∅) with M, O_inv and O_triv. The new question for option C is `outbox/inner-split-family.md`.

## 6. Open, and what would overturn this

- **Option C's question** (ledger S48(a), owner: this thread). Is V + (every composite-crossing law, both sides, every inner cut and degree) admissible, and does anything need it? Posed in general form in `conjectures/outbox/inner-split-family.md`. If it is admissible **and** a development or a named model class needs a hypothesis strictly between V and `iord`, C is added as one mark. That is a conservative extension. **Answered 2026-12-14 (verified, `conjectures/answered/inner-split-family-2026-12-14.md`): admissible**, in every dimension, with decidable equality and reachability, and with a natural algebra class (interchangers functorial in each variable at every cut, as in Gray categories). The first condition is met; the second (a development or model class that needs it) is open.
- **What would overturn B.** A construction or a named class of objects (for example, a class of oriented categories whose inner interchange satisfies exactly one split) whose development needs a split hypothesis that `iord` or `ord` cannot replace.

## 7. Option C adopted (2026-12-14, after the inner-split-family answer)

**What the answer settled** (`conjectures/answered/inner-split-family-2026-12-14.md`, verified):
- V + Split is admissible in every dimension, with decidable equality and reachability. The left-only family and the family restricted to degree ≤ 6 are admissible too, and the invariant covers every subfamily (§10 there).
- Its algebras are exactly the V-algebras whose interchangers are functorial in each variable at every cut, the "strict cubical V-algebras" of §9 there. That is the axiom by which a Gray category's interchanger is functorial, and the one that V's own outer interchanger already satisfies (the cut-0 splits are in the base B).

**Re-deciding C by the evidence.** §4 held C back for two reasons. One was that its admissibility was open, which is now settled. The other was that no development needed it. Under standard 1 the second is not a reason against. The concrete reasons for C are these:
- *It is canonical.* The objection to A was arbitrariness: two degree-4 members of an infinite family, picked because they are T₁₂'s. Split is the whole family, with a universal description that does not mention T₁₂. It is self-dual under D_all (the mirror exchanges left and right inside the family), whereas A's two marks were swapped by D_all.
- *It is a property of objects that the aims name.* Spec §0.1 and §2.3 list objects whose own composition interchanges directedly (Gepner–Heine's oriented categories) as models that uniform L admits beyond 𝒦. `split` says that such an object's inner interchange is as structured as the ambient outer interchange: directed, but functorial in each variable. That is the natural intermediate between V (no structure) and `ord` (trivial).
- *It is more general than the only alternative for its consequences.* Without it, every consequence of a split law needs `ord` (coherences) or `iord` (invertibility). With it, a lemma about the inner strip u ≅ v holds for every `split` object, a strictly larger class than the `ord` objects. A lemma that inverts directed Eckmann–Hilton from one invertible input holds for `split` objects whose inner letters need not be invertible. By standard 4, the weaker hypothesis wins when it is checkable, and now it is.
- *It costs one mark.* The per-object machinery is the §1.9 filter on a single family. The mark rules are `MarksRepaired` at the diagonal settings (∅ or both). Nothing about unmarked contexts changes.

**Worked examples, with C.**
- Inner strip: `coh(u → v)` and `coh(v → u)` are accepted when C is `split` or `ord`, and are invertible (coherence case). With C unmarked or only `iord`, there is no cell.
- Directed EH₁ in C: invertible from `split` and a `inv`, or from `split` and b `inv` (either input, since both splits hold), or from `iord`, or from `ord` (`Uniform/SplitMark.agda`: `ehS-a`, `ehS-b`; `NoSplitMarks`: `ehK-iord`).
- An interchanger and its reverse: unchanged.
- Gray invertibility test: with both splits it is exact through degree 5 instead of 4 (free-model r3), so `split` targets get a slightly more complete mark judgment.

**Decision.** The kernel has the equational object marks `split` and `ord`, with `ord` ⇒ `split`. Acceptance computes in F_{V+Split(Δ)}(Δ), with the inner letters into `ord` objects killed (spec §2.3). The mark rules restore (INN-fac_S) in the form "target `split`, either input `inv`", and the split branch of (OP-inv_S′)(iii) as "every object `split`" (spec §3.6). Agda: `Uniform/SplitMark.agda` (new), and `Uniform/ObjectMarks.agda` with the atom `split`.

**Open (owner: this thread).**
- S48(c): the limit clause for `split` (a limit of `split` objects is `split`). §9 of `object-marks.md` proves it for `iord` and `ord` under the contextual reading, and the same argument should apply to Split, but it is not written out. It is a field of `Formers` in `ObjectMarks.agda` until then. *(Decided 2026-12-14: the argument does not transfer, because (Cyl-Split) is false; the field is removed and a limit is `split` only through `ord`. See `object-marks.md` §10.)*
- S48(d): decidability of the per-object selection, V + Split(Δ). The answer's procedure (§7–8) with the §1.9 landing filter, argued on paper. The answer's §10 covers admissibility of every subfamily, and the filter keeps the enumeration effective. It has not been independently checked.

**What would overturn this.** A defect in the answer's charge argument, or a failure of the per-object filter (S48(d)). Either would send the kernel back to option B, which loses nothing that unmarked contexts can derive.

