# Design audit against Anthony's stated preferences (2026-12-14)

> **Archived 2026-12-22.** Audit of the 2026-12-14 spec against Anthony's stated preferences; its rows S38–S45 are done. The preferences themselves are in `stated-preferences.md`.

*Thread "Audit design against Anthony's stated preferences" `cmsg_018pe2CvdFGDdsWgn8Tjn5gb1pw8GFnvjGUu1aN4oxWJkx`. Spec at main @ 64137c3. Ledger rows S38–S45.*

The question: given every piece of feedback and aesthetic judgment Anthony has given, which parts of the current design would he likely object to? This note lists his stated preferences with their sources (§1), then each place the current spec or formalization conflicts with one of them, with evidence and a fix (§2), then the places that look like conflicts but are consistent (§3). The open-design map of the same day (`design-ambiguity-map.md`, thread "Map remaining design ambiguities") is not repeated here; where an item below overlaps one of its proposed threads T1–T7, the row says so.

## 1. Stated preferences

| # | Preference | Source |
|---|---|---|
| P1 | No universes, ever. Lawvere-style binders (System F ∀, (co)ends) are welcome. | standard 5; walkthrough 2026-11-21 |
| P2 | No definitional β/η or other equalities beyond CaTT's; universal properties witnessed by cells. | standard 5 |
| P3 | Rule classes matching the aesthetic and usability of published CaTT variants; "general classes of rules and constructions". | standard 5; project brief 2026-11-18 |
| P4 | Most general version (lax over pseudo) until a concrete reason to specialise. | standard 4 |
| P5 | A growing list of special-purpose rules is "extraordinarily bad"; seek a small fixed set of general principles. | walkthrough 2026-11-21 (F10) |
| P6 | Replace separate commitments by general infrastructure so the systems "unify and simplify" and talk to each other. | project chat 2026-11-25 (S37) |
| P7 | Invertibility should not be special; it is one declared infinite tower among others. | 2026-11-24 (S35) |
| P8 | No mechanism for choosing a class of models; no per-file switches ("why would we allow that in the first place?"); files carry no meaning. Models remain a legitimate justification tool. | walkthrough 2026-11-24 (S31, S32) |
| P9 | "Why are we using strict anything, ever?" Strictness only as a decision device. | walkthrough 2026-11-24 (S29) |
| P10 | Users cannot assert existence: no postulates; assumptions are context variables. | walkthrough 2026-11-23 (S28) |
| P11 | Kernel and surface kept apart; optimisations live above the kernel, proved conservative ("if we only had the kernel, this concept wouldn't arise"). | chat 2026-11-21; walkthrough 2026-11-22 (S19, S24) |
| P12 | The spec states the current answer only, no history. | walkthrough 2026-11-21 (S18) |
| P13 | Why two object constructions (descent and initiality) if one would do? | chat 2026-11-23 |
| P14 | Surface aligned with the kernel rather than with historical convention. | walkthrough Q0.1 |

## 2. Likely objections

Ordered by how directly they contradict something Anthony said.

### 2.1 The engine unification lives only in a note; the spec still has the disparate mechanisms (P6) — S38

**What he asked for.** On 2026-11-25 he suspected the engine lacked coherence and asked for general infrastructure replacing separate commitments. The thread "Unify the engine's disparate mechanisms" found it: `unified-engine.md` U1 (one mark judgment read in the free model F(Δ, μ_γ)), U2 (one `coh` rule reading F(Δ, μ_Δ^eq)), U3 (marks as locality classes), U4 (one representability schema).

**What the spec says today.** None of it. `grep unified-engine spec/` finds two mentions, both in chapter 9. Chapter 3 still lists fifteen propagation rules with separate soundness lemmas. Chapter 2 §2.3 and chapter 3 §3.6 still choose the side condition's theory three ways: V + S(Δ) from split marks, 𝔉 by the separate rule (COH-ord) when every object is `ord`, and nothing for mixed heads (E15). The note's own inventory (§1) counts at least eight separate Agda encodings of the mark rules.

**Ownership gap.** S37(b) (restate chapter 3 as U1 clauses and §2.3/§3.6 as U2) and S37(c) (Agda re-encoding over `FreeModelMark`) are owned by a finished thread. The 2026-12-14 ownership audit assigns S37(c) to T1 but leaves out S37(b).

**Fix.** Restate chapter 3's propagation rules as the decidable clause list of the U1 judgment, and §2.3's rule as the single U2 rule with (COH-ord) and the splits as instances. The mixed case can enter as "accepted when E15's procedure decides it", or stay excluded by a stated clause until E15 closes. Assign S37(b) to T1 together with S37(c).

### 2.2 Invertibility is still special in the kernel (P7) — S39

**What he asked.** Whether invertibility needs treating specially rather than as one declared tower among others. The answer (S35, `mark-schemes.md`) was "no principled reason", and schemes were proposed as the general form.

**What the spec says today.** §3.9 is still marked **[proposal]**. The kernel has a fixed menu of atoms, `inv`, `ps`, `ps*` on cells and `trunc n`, `grpd_k`, `iord`, `ord`, `lsplit`, `rsplit` on objects (§3.2), with a hand-written entailment table (`trunc n ⇒ ord` for n ≤ 1, `grpd_k ⇒ iord` for k ≤ 2, …) and bespoke rules for each. There are two kinds of mark with different machinery: cell marks (would-be schemes) and "object modes" that act through the side condition (§3.9 "Not schemes").

**Why he would object.** The answer he got agreed with him, but the design didn't change. The entailment table is the kind of per-case list P5 objects to, and U3 already shows it is a consequence of one argument: if every mark is right orthogonality to a set of maps between finite computads, then entailment is inclusion of orthogonality classes.

**Fix.** (a) Adopt schemes as the kernel form of cell marks, with Inv, Ps and Grpd_k as instances whose closure rules are their closure certificates (S35(f)), or record the concrete obstruction. (b) Replace the entailment table by U3's reading: each atom is a locality class, entailment is derived. (c) Present the object modes as U2's equational marks, which is a forced finite list: the visible laws on pasting diagrams are exactly the two splits (§2.3). This belongs with T1, which owns S35 and S37.

### 2.3 Two sorts of objects and a second judgment in chapter 8 (P3, P6) — S40

**What the spec says.** Chapter 8 adds a **multimap judgment** `t : (X₁, …, Xₙ ▸ Z)` with its own planar substitution, corollas, rows, cut and directed-cut rules, and a **sort discipline**: representables ⟦Θ⟧ form a probe sort distinct from chapter 7's free objects ⟦Θ⟧♭. Rule GB-shape (§8.8) exists only to connect the two, because without it elements ⊤ → C and points ( ▸ C) are unrelated and ⊗ has no projections. The Agda has two separate ⊤ heads (S26m).

**Why he would object.** Two parallel representations of the same objects, glued by a bridge rule, is the pattern P6 asked to remove. A multimap judgment with cut rules is not one of the rule classes §0.3 lists, and no published CaTT variant has one (P3). The one-sort option K3 was rejected because it loses conservativity over L; that is a real reason, but the comparison only considered one way of having one sort.

**Fix.** Analyse a one-sort presentation in which a multimap is a map X₁ ⊗ … ⊗ Xₙ → Z and the corollas and rows are INIT/REP instances (U4 already reads ⊗ as INIT and \, / as REP, but only "with multimap entries in contexts", which is circular). Find exactly which step of K3 breaks conservativity, and whether a sort-free formulation that keeps L's coherences fixed (§8.6) avoids it. Fits T3 ("Decide colimit and free-object primitives"), which already owns S26m.

### 2.4 The rule classes have outgrown §0.3, and chapter 1 doesn't list the kernel (P3) — S41

**What §0.3 says.** "Rule classes are those of the published CaTT variants: context formation, type formation, the `coh` rule …, substitution, signature constants with decidable validity, and inductive judgments in the style of `⊢ps`."

**What the kernel actually has, outside that list:**
- the binder INIT (allowed by §0.2, but not listed in §0.3);
- chapter 8's multimap judgment and its cut rules (§2.3 above);
- a new **context-entry kind**, lax-functor variables F : A ⇝ B, with a term former dcoh_S(u, v) whose term records a support set (§9.8). Chapter 1's syntax has no such entry and the §1.6 head table doesn't list dcoh;
- DESC (§9.2), whose premises are "the higher compatibility cells the diagram's shape requires", a shape that is never given as a computed context function the way chapter 5's Cone(Γ) is;
- (DES) destructors, INIT's rec, GB-shape's ι_Θ, GB-probe and GB-pt, also missing from the §1.6 table.

**Why he would object.** P3 is his first stated aim: "general classes of rules … in line with the aesthetic styling … of the existing rules". A reader of chapters 0–1 is told the kernel is CaTT-shaped and finds out in chapters 8–9 that it isn't entirely.

**Fix.** (a) Make §1.6 list every head and binder in the kernel, including DESC, dcoh, DES, rec and the chapter 8 formers. (b) Give DESC-glue and DESC-or a computed descent-data shape, Desc(Γ; E), as CaTT_lim does for cones, so that DESC is a head over a generated context rather than a rule with informally described premises. (c) Rewrite §0.3's list to the rule classes the kernel actually uses, each with its published precedent (CaTT_lim's heads over generated shapes, ICaTT's destructors, Lawvere binders), and treat whatever has no precedent as a finding: the multimap judgment (§2.3) and the lax-functor entry (§2.6). (a) and (c) are done in this PR. (b) goes to T4, and it also covers a further point: DESC-glue concludes that the glued fibration exists without naming a head for E or p, which no CaTT rule does.

### 2.5 DESC is a bundle of special cases, and the rule list is growing again (P5, P13) — S42

**What the spec says.** Chapter 9 says "the list is fixed" at DESC and INIT. But DESC is seven clauses (DESC-pb, -univ, -glue, -uni, -grpd, -tr, -or), each restricted to where descent holds in Cat_ω, and around them sit further rules: the h-level closure clauses per former (T-unit, T-graph, T-trunc, T-hom, T-lim, T-coprod, T-init, (O-init)), still-open closure clauses T-init and T-hom⁻ (F10g), a proposed separate rule for universality of finite coproducts (U-⊔, F12d), the lax-functor rule dcoh_S, and two chapter 8 rows.

**Why he would object.** He called a growing list "extraordinarily bad" and asked why descent and initiality are both needed. The F10 answer collapsed many rules to two names, but one of the two names now covers seven clauses with three special-case variants (groupoid-indexed, truncation, oriented), and new clauses are still being proposed.

**Fix.** (a) Look for one descent statement that specialises to all clauses. A candidate is descent for **marked** (partially lax) colimits: DESC-or with marks, where marking every arrow gives DESC-glue, a groupoid index gives DESC-grpd, and DESC-tr is the truncated case. This is the same marked-shape pattern chapter 6 uses for limits. Per standards 2 and 11, the outbox prompt should ask for the most general descent theorem in Cat_ω and in oriented categories that specialises to all seven clauses, or a proof that no single statement does. (b) Derive the per-former mark clauses from U3 (locality classes are closed under limits and INIT by one argument each) instead of listing them. (c) Decide U-⊔ under the same criterion: if it is a clause of a general descent statement, it is not a new rule. Fits T4 ("Finish the universe-free ordinary-math rules").

### 2.6 Lax functors come in by two mechanisms (P3, P6) — S43

**What the spec says.** §9.8: lax functors out of a finite loop-free shape P are maps out of a constructed context P^lax (no rule), while lax functors out of an arbitrary object A are a special context entry F : A ⇝ B with the rule dcoh_S.

**Why he would object.** Two treatments of one notion, one of which adds a context-entry kind outside CaTT's syntax.

**Fix.** Analyse a single object former A ↦ A^lax (the lax-functor classifier, left adjoint to the inclusion of strict functors into normalised oplax ones; c_∞N(A) in the strict case), so that F : A ⇝ B is an ordinary map A^lax → B and dcoh_S becomes a derived coherence. Check whether A^lax is an INIT instance or needs its own existence proof in the (∞,ω) setting. If it exists, P^lax for finite P is its instance and §9.8 has one mechanism. Fits T4.

### 2.7 INIT is pseudo by construction, while limits are lax by default (P4) — S44

**What the spec says.** §9.3: model morphisms are **strong** (an invertible cell for every variable of Δ). The recorded reason is that with fully lax morphisms pointed objects have no initial model. Chapter 6 does the opposite: limits are lax unless a diagram variable is marked, and partial laxness is available.

**Why he would object.** P4 says specialise only for a concrete reason, and the reason given covers only the all-lax case. The intermediate option, lax on some variables and strong on marked ones, as for partially lax limits, was not analysed. §7.4's free object as a lax colimit of the point suggests that some lax initiality problems do have solutions.

**Fix.** State marked INIT (model morphisms lax on unmarked variables, strong on marked ones) and characterise the markings for which initial models exist. A conjecture: they exist when every unmarked variable is a cell variable, or an operation whose target X enters only through lax cotensors in the direction that matches the morphism's laxness. Attempt a proof, and write an outbox prompt asking for the general characterisation (standard 11). Owned by T4.

### 2.8 History and duplication in the spec (P12) — S45

`spec/02` §2.3 example (b) ("Earlier versions wrote W here"), §2.6 ("Before 2026-11-29 the first part read …"), `spec/03` §3.9 ("The earlier form …") and `spec/09` §9.6 ("no longer a primitive") reintroduced history after S18 was fixed. §0.1 stated "files carry no meaning" twice. **Fixed in this PR**: each passage now states the current rule, with the false simpler rule kept only as a present-tense counterexample.

## 3. Checked and consistent

- **Split marks (P8).** The per-file switches became object marks `lsplit`, `rsplit` rather than being deleted. This matches his S32 clarification: what he rejected was choosing a class of models, and a mark on an object is a hypothesis in the context, discharged by substitution, like any other assumption (P10). Deleting them would have kept `ord` while banning its weaker parts, which runs against P4. The only remaining issue is presentation, covered by S38 and S39(c). **Revisited 2026-12-14 (ledger S48, `split-marks-review.md`):** removed after all. The two splits are not a canonical list (r9 Response 3), `ord` has infinitely many weaker parts that no kernel can offer, and `iord` is the canonical one.
- **Strictness (P9).** Chapter 2 now presents the side condition as a combinatorial test, with strict free objects only as its decision device (S29, done).
- **⊢hpol (P11).** Moved above the kernel (§0.6, S24).
- **Postulates (P10).** The signature is closed to users (§1.6, S28). The fallback "a development that needs a cell outside `inv` declares it `inv` as a hypothesis" (§3.7) is a context mark, not a postulate.
- **Definitional equality (P2).** None found. INIT, DESC, limits and the closed structure all conclude cells or `inv` marks. The surface strictification he approved (S19) stays outside the kernel.
- **Universes (P1).** None found. INIT is a Lawvere-style binder, as §0.2 allows.
- **Limits lax by default (P4).** Chapter 6 takes the lax limit unless a variable is marked.
- **The stop at directed interchange (P4).** It is justified by the reference model, which he said is acceptable (S33 withdrawn).
- **Kernel vs implemented checker.** The certified checker is still two-tier L. That is a formalization gap, not a preference conflict, and it is covered by the ambiguity map (T6).

## 4. Owners

| Row | Item | Owner |
|---|---|---|
| S38 | Spec restatement of chapters 2–3 as U1/U2 (= S37(b)) | unowned (proposed T1, added to its row) |
| S39 | Schemes as kernel form; entailment from U3; object modes as U2 marks | unowned (proposed T1) |
| S40 | One-sort chapter 8 | unowned (proposed T3) |
| S41 | §0.3 rule classes and §1.6 head table (a, c): done in this PR. Desc(Γ; E) shape and named heads for DESC's conclusions (b) | unowned (proposed T4) |
| S42 | One descent statement; U3-derived mark clauses; U-⊔ | unowned (proposed T4) |
| S43 | Laxification former A^lax replacing dcoh_S | unowned (proposed T4) |
| S44 | Marked (partially lax) INIT | "Finish the universe-free ordinary-math rules" (T4) |
| S45 | History in the spec | closed (this PR) |

*Follow-up 2026-12-14:* the review for vestigial elements (`vestigial-review.md`, ledger S49) applied the S48 test to every element.
