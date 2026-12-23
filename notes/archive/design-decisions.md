# Design decisions: the lax side-condition theory and context checking: archived sections

**Archived 2026-12-22.** Sections moved out of the live note [`../design-decisions.md`](../design-decisions.md), with their old numbers. Reason: it is about uniform L, which the kernel does not use (it is two-tier).

## 1. Lax interchange: which theory the side condition computes in

### 1.1 What the choice actually changes in a CaTT-style kernel

Uniform L keeps CaTT's syntax and changes only the side condition of `coh`. Whether `coh(Γ, u → v)` is derivable over a pasting context Γ is read off the free object F_T(Γ) of a fixed strict theory T (`pseudo-vs-gray.md` §2.5, §7). So:
- **a law of T is never a definitional equality.** If T proves ⟦u⟧ = ⟦v⟧, the kernel gets coherences u → v and v → u, which are cells like any others. Every option below satisfies constraint 5 in the same way.
- **The rule's form does not depend on T.** Only the oracle behind the side condition changes. Every option has the same rule classes as published CaTT variants.
- **Generality is set inclusion.** If T interprets into T′ fixing P, every judgement derivable over T is derivable over T′. Fewer derivable coherences means more models.

### 1.2 Facts that constrain the choice (all proved, see `open-issues.md` E6)

- (K47)–(K50): T₁₂ satisfies requirements 1–5 in every dimension with H ≠ 1. (K52): normal forms in every degree; equality and reachability on F_T₁₂(Γ) are decidable.
- (K44), (K51): the **inner composite-crossing law** (direct crossing of A₁ ∗ A₂ past B = paste of the two crossings) is optional. A tagged model separates the two sides, and the joint theory without the law still satisfies 1–5.
- (K55): on the T₁₂ signature the **right split R** and the **prime left splits L_p** are independent of each other and of T₁₂'s other laws. Any selection of them can be omitted by taking the common laws of T₁₂ and the separating tables (r7 Response 2, "Take the common theory of the primary T coordinate and the tests for just the laws one wants to fail"). (K56): the divisibility laws D_{d,p} give a further infinite family.
- (K54), (K57): no initial and no weakly initial theory exists. In particular, no single theory is sound for every admissible theory's models. Generality can also be inflated without content: duplicating T₁₂'s upper operations gives an admissible theory with an involution (K54).

### 1.3 The options

**L1. Fix T₁₂.** The side condition is reachability in F_T₁₂(Γ).
- Derives: every coherence that T₁₂'s laws give. That includes an invertible cell between the direct inner crossing of a composite and the composite of crossings, and all the splits.
- Rules out: every model in which an inner crossing of a composite differs from the paste of crossings: the tagged model of (K44), the tables M_q of (K55), and U_N of (K56).
- Decidable: yes, by (K50) and (K52).

**L2. Fix the most general known theory J, with the catalogued laws as switches.** J is the common theory of T₁₂ and the separating algebras for each catalogued law:
- the tagged model of (K44)/(K51), which fails the inner composite-crossing law;
- the marked algebra of (K51), which fails R;
- the cyclic marked tables M_q for every prime q, which fail every L_p.

J(S) is J with the laws in S switched back on, which means dropping their separating algebras. J(all) = T₁₂.
- Derives: what holds in every one of these models, which is everything T₁₂ derives except the catalogued laws and their consequences.
- Rules out: nothing that L1 allows. Every T₁₂ model is a J model.
- Decidable: yes (Lemma J-dec, §1.5).
- Developments import upwards: a J(S) development is valid in J(S′) for S ⊆ S′, because the identity-on-letters quotient sends steps to steps (argued in prose) and the abstract lemma that such a map sends paths to paths is machine-checked (`Join/BoundedReach.agda`, `Transport.transport`).

**L3. J plus laws as hypotheses.** Keep J's side condition, and let the user declare a catalogued law as a signature cell over its generic context, marked invertible. All its instances then follow by substitution.
- Derives: the law itself, but not its higher coherences. The side condition does not see a declared cell, so two different uses of it are not related by any coherence.
- Decidable: yes. The cost falls on the user (example (c) below).

**L4. The theory-independent kernel E.** A coherence is derivable iff its type is inhabited in **every** admissible theory.
- Derives: only what all admissible theories share, so it is sound in all of their models. That is the strongest possible reading of "most general".
- Status: nobody knows whether E is the side condition of any admissible theory, or whether it is decidable. (K57) shows that E is not the image of any single weakly initial theory. It does not show that E fails requirement 3 or 4.

### 1.4 Worked examples

(a) **The strip C_{2,1}.** Inside a hom, take two composable inner cells A₁, A₂ and a cell B in interchange position. Let u = ι(A₁ ∗ A₂, B) be the direct inner crossing and v the paste of ι(A₁, B) and ι(A₂, B). Both have the same Gray image. *(Corrected 2026-11-21: this used to write W. The outer W-strip on C_{2,1}, a degree-5 lift, is a different pair. It stays distinct and unconnected after localization in every setting, including with both switches: ledger E13.)*
- L1: ⟦u⟧ = ⟦v⟧, so `coh` gives an invertible cell u ≅ v.
- L2 (law off): u and v are distinct cells with no cell between them. In the tagged model they really differ.
- L2 with the inner law switched on: same as L1.
- L3: the user declares κ : u ≅ v once, over C_{2,1}.
- L4: unknown. It depends on whether every admissible theory relates u and v by some cell, and (K57)'s U_m suggests that not all do.

(b) **A loop.** In a context with an inner endomorphism A and an adjacent B, compare W(A ∗ A, B) with W(A, B) pasted with W(A, B). Over a pasting context these terms arise only by substituting A₁, A₂ := A into example (a). So in every kernel above, L₂ for this A is decided by the strip law. The independent prime laws only become visible as separate kernel choices if F_T(Γ) of some *pasting* Γ contains an inner endomorphism they act on. F_T₁₂(Γ_{2,2r}) does contain loops (the powers of H, (K45)), so this is possible. Whether it happens is open question Q-vis (§1.6).

(c) **Three-fold composite, L3's cost.** With a declared κ, the crossing of A₁ ∗ A₂ ∗ A₃ past B can be split into single crossings in two ways (κ on the left pair first, or on the right pair first). Under L1 both routes are equal cells, so `coh` relates them. Under L3 the side condition does not know κ, so the two composites of κ instances are unrelated until the user declares a 6-cell, then a 7-cell for the next coherence, and so on. L3 cannot replace switching the law on in the side condition.

(d) **Reductions.** In every option, making inner interchangers identities gives two-tier L, and making all of them identities gives CaTT (requirement 4 for J(S) is part of the r7 Response 2 construction). So markings like `ord` behave the same under every option.

### 1.5 Lemma J-dec (decidability of every switch setting)

**Lemma.** For every finite pasting diagram Γ and every switch set S (finite, or the full prime family), reachability between two cells of F_{J(S)}(Γ) is decidable.

*Proof.*
1. Equality is decidable. A cell of F_{J(S)}(Γ) is a generated tuple (Response 2): a T₁₂ coordinate, which is decidable by (K52), plus the values in the separating algebras. The tagged and marked algebras are finite in each degree. For the whole prime family, Response 2 reduces equality of two given terms to finitely many exceptional primes plus one common answer, a finite linear-algebra computation.
2. Paths have bounded length. J(S) has the T₁₂ signature and a subset of T₁₂'s equations. So the projection to T₁₂ sends a J(S)-path to a T₁₂-path with the same letters, and the positive grading of (K45)/(K50) bounds its length by the gradings of the endpoints.
3. Steps are finite. At fixed boundaries the contextual alphabet is finite (K50).
4. Steps 1–3 make reachability decidable. This abstract step is machine-checked in `archive/agda/src/CaTTExp/Join/BoundedReach.agda` (`Reach.Bounded.reach?`, no postulates). ∎

*Correction 2026-11-21 (ledger S14).* Step 2 is false in general. The gradings are conserved along paths but do not bound their length: some free objects have loops, such as the loop H of V at degree 4 on Γ_{2,2} (pairwise distinct powers), and a positional self-loop at degree 5 on the 2 × 2 grid in T₁₂ (`notes/archive/uniform-checker.md` §1.1, PR #380). The conclusion stands by another route. At fixed faces and weight the vertex set is finite (K58), and reachability in a finite closed universe is decidable with no length bound (r10 Response 3; `Uniform/FiniteGraph.agda`). The same correction applies to step 1 of Lemma V-dec below.

The cyclic tables for composite N (needed to switch off the D_{d,p} with p | d) need the same linear algebra over ℤ/N. That step is not written out, so those switches are not in the default J yet (§1.6).

### 1.6 Decision (superseded 2026-11-20 by §1.7)

**Original decision: the kernel's side condition computes in J (L2). Each catalogued law is a per-development switch, and T₁₂ is the setting with every switch on.**

Reasons:
1. **L2 against L1.** Both satisfy requirements 1–5, both are decidable, and both have the same rule form. J is strictly more general: the tagged model and the M_q are J models but not T₁₂ models. Standard 4 then picks J unless there is a concrete reason to specialize. No derivation is known yet that needs a catalogued law. The switches keep T₁₂ one setting away, and imports run upwards.
2. **L2 against L3.** Hypotheses do not reach the side condition, so a declared law brings an unbounded tower of coherence declarations (example (c)). Switches put the law into the oracle, where all its coherences come for free.
3. **L2 against L4.** L4 is the right target if it exists, but its admissibility and decidability are unknown. Per standard 1, that is a question to ask, not a reason to drop it: it is now the main question of `archive/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md` (answered 2026-11-20, `archive/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`: on pasting diagrams a least admissible theory V exists and is decidable; see its Verification section). If it has a positive answer with a decidable side condition, it replaces J.
4. **Stability.** A newly discovered independent law joins the catalogue as a new switch. A development records its switch set, so later additions to the catalogue do not change what it checked against.

**What would overturn this.**
- A positive answer to the least-theory question in r8 (then use that theory).
- A proof that some catalogued law is needed for a core construction, such as cones over composites at inner levels or the directed Eckmann–Hilton of E7 (then that switch defaults to on, with the reason recorded here).
- A failure of the combined J construction under the in-house re-check (then fall back to the largest verified sub-selection).

**Open items (owner DSGN unless stated).**
- (J-chk) Re-check in-house that all separating algebras can be combined at once with exact quotients. Response 2 asserts this ("use (K51)'s argument with all the selected tests at once") and it was verified at construction level.
- (Q-vis) Which catalogued laws are visible on free objects of finite pasting diagrams? A law that is not visible does not change the kernel, so it need not be a switch.
- (ZN) Decidability for the composite-N tables (§1.5), then add the D_{d,p} switches to the default.
- Outbox: the least-theory question, merged into `archive/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md` as its main question (standard 11); answered 2026-11-20 (`archive/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`), follow-up `archive/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md` (answered 2026-11-20), next follow-up `archive/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md`.
- LCORE's uniform rule takes the switch set as a parameter (message sent to LCORE).

### 1.7 Revised decision (2026-11-20, after the r8 answers)

The r8 answers (`archive/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`, verified) meet overturn condition 1 in the form the kernel uses.
- **L4 exists.** Let B be the forced base and V = B + the round-5 guarded equations. Then V is admissible, F_V(Γ) = F_B(Γ), and F_V(Γ) maps generator-preservingly to F_E(Γ) for every admissible E. So on every finite pasting diagram, a directed cell or an equality exists in F_V(Γ) iff it exists in every admissible theory.
- **Q-vis.** The right split R and the inner composite-crossing law are visible on pasting diagrams. Every L_p and D_{d,p} is invisible, because every chronological 3-endomorphism in a free object on a pasting diagram is an identity.
- **Q1(a) is negative** (no least or minimal law set on arbitrary algebras). The kernel never sees those algebras, so this does not matter for the decision.

**Decision. The side condition computes in V. The switches are the visible laws: the inner composite-crossing law and R. A setting S means the side condition computes in V + S.** *(Superseded 2026-11-24 by §1.8: the switches became object marks.)*

Reasons:
- V is the most general possible choice, not just the most general known one. Every judgement it derives is derivable in every admissible theory, so a V development is sound in the models of every admissible theory. That is L4, and it removes reason 3 of §1.6.
- The catalogue shrinks to the visible laws. L_p and D_{d,p} do not change the kernel, so they are not switches, and (ZN) is moot.
- (J-chk) leaves the critical path, because J is no longer the default.
- L1 and L3 lose for the same reasons as before.

**Lemma V-dec.** For every finite pasting diagram Γ, equality and reachability in F_V(Γ) are decidable.

*Proof.* The proof follows Lemma J-dec.
1. V has the T₁₂ signature and a subset of T₁₂'s equations. So the identity on letters sends a V-path to a T₁₂-path with the same letters, and the positive gradings of (K45)/(K50) bound its length by the endpoint gradings.
2. At fixed boundaries the contextual alphabet is finite (K50).
3. Equality of two V-terms of the same weight is decidable. A derivation of the equality uses only defining pairs between terms of that same weight, since the gradings are conserved by every equation of V ⊆ T₁₂. So equality is connectivity in the finite graph whose vertices are the terms of that weight at those boundaries and whose edges are one-step applications of V's defining pairs. That graph is finite by step 2.
4. Steps 1–3 satisfy the hypotheses of `Reach.Bounded.reach?` (`archive/agda/src/CaTTExp/Join/BoundedReach.agda`), so reachability is decidable. ∎

*Correction 2026-11-21 (ledger S14).* Step 1's length bound fails where F_V(Γ) has loops, as in the loop H at degree 4 on Γ_{2,2}. Step 3 is unaffected, since it uses finiteness of the vertices of one weight, not path length. Reachability is decidable by breadth-first search over that finite vertex set (r10 Response 3; `Uniform/FiniteGraph.agda`), so the lemma stands.

**Switch settings V + S.** T₁₂ is admissible and contains both visible laws, so the all-on setting has T₁₂'s pasting profile. **Updated 2026-11-20 (r9 Responses 2–5, verified; K73 in `archive/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md`):** every finite set of equations true in T₁₂ is admissible over V, so V + {R} and V + {inner law} are each admissible, and all four settings (none, R, inner law, both = T₁₂) are available. **Decidable (2026-11-20, r10 Response 3, verified):** equality and reachability in F_{V+S} are decidable for every S, in every dimension, uniformly in Γ, the degree and the switch bits, and the comparison maps F_{V+S}(Γ) → F_{V+S′}(Γ) are computable. Lemma V-dec therefore extends to every setting. Two caveats. First, r10 found that `SwitchLaws` enabled both binary splits under the inner-law bit, so the "inner law" and "both" settings had the same free tables. Corrected 2026-11-20 (LCORE): this was a modelling error in `SwitchLaws`. The inner composite-crossing law is the left split (§1.2: the direct crossing of A₁ ∗ A₂ past B is the paste of the two crossings), so the inner-law bit now enables only the left split, and R is the separate right-split bit. The four settings are distinct: on the suspended 2 × 3 interval, V, V + R, V + inner law and T₁₂ have 49, 14, 29 and 2 cells respectively (`scripts/e6/interchange_fibre_decorations.py`, which now selects the left split alone for the inner-law bit). r10 Response 3's algorithm covers the left split selected alone, as the response states. Second, the procedure is not polynomial on shared terms, and the problem is P-hard; polynomial time remains an implementation question under E12. Admissibility is not closed under unions in general and the pasting profiles are not a lattice, but neither caveat affects these two laws, which are both true in T₁₂. Imports still run upwards: F_V(Γ) maps generator-preservingly into F_T₁₂(Γ), and `Transport` applies.

**The degree-5 loop in T₁₂ does not contradict (K49) (settled 2026-11-21, ledger S14).** The S3 work found that on Σ(Σ[2] ∨ Σ[2]) with both splits on, the 4-paths X = χ(b₂a₁) χ(b₂a₂) χ(b₁a₁) χ(b₁a₂) and Y = χ(b₂a₁) χ(b₁a₁) χ(b₂a₂) χ(b₁a₂) are equal, both being the full crossing of b₁b₂ past a₁a₂ split in the two orders. So the positional square X ⇛ Y is a 5-loop (`Uniform/GridFiveExamples.agda`, `Square22.loop-T`). The question was whether this refutes (K49)/(K48) or whether T₁₂ lacks one of the splits. Neither.
- *T₁₂ has both splits.* r5 Response 34 ("the completed strong theory of Response 33 has the law") and r7 Response 2 ("T satisfies all of them by the two full split laws"). On a suspension the two splits are the suspended outer law (K15), which already makes the two expansions of w = χ(a₁a₂, b₁b₂) equal in T at degree 4. So the all-on setting is T₁₂'s pasting profile, as §2.3 of the spec says.
- *The loop is a whiskered square, not a (K49) rectangle.* (K49) is about the elementary four-input interchanger CDAB ⇒ CADB: there is a temporal cut of the source 3-word with the early inputs A, B on one side and the late inputs C, D on the other (r5 Response 11: "at both outside 3-boundaries all early events precede all late events"). Here the active inputs are χ(b₁a₁) and χ(b₂a₂). The source word is b₁b₂a₁a₂, and no prefix of it contains b₁ and a₁ without b₂. The outer moves χ(b₂a₁) and χ(b₁a₂) straddle the cut. So the loop is [χ(b₂a₁) | I₂(χ(b₁a₁), χ(b₂a₂)) | χ(b₁a₂)], the cut-3 whiskering of the bare square I₂ : χ(b₂a₂) χ(b₁a₁) ⇛ χ(b₁a₁) χ(b₂a₂) on b₁a₁b₂a₂ → a₁b₁a₂b₂. The bare square is directed in every setting: its two 4-paths are distinct, since no split merges crossings of different b's past different a's, and no positional square leaves a path whose left-window move is already first. This is the suspension of the loop H of (K34), which is likewise a whiskered binary interchanger in degree 4. Requirement 3 is about elementary interchangers, not their whiskerings (r6 §2 (K25), scope note: "the reverse of an inner interchanger after right whiskering by p … does not by itself contradict requirement 3"). r5 Response 14 already records the phenomenon: "an exchange can have a return in an arbitrary top context while every four-input rectangle in the theorem is directed."
- *Downstream.* Nothing changes. The four settings, their counts 49, 14, 29, 2 on the 2 × 3 interval, the admissibility of V + {R} and V + {inner law} (K73), and the breadth-first decision of S14 all stand. The only correction is wording: a loop at degree 5 must be described as a whiskered square. "A degree-5 rectangle with a reverse" would be a counterexample to (K49), and this is not one.

**What would overturn this.**
- A proof that a visible law is needed for a core construction. That law's setting then becomes the default for that construction's development.
- Answered: the intermediate settings V + {R} and V + {inner law} are admissible (K73).

**Open items.**
- (FV) An explicit description of F_V(Γ) and of what T₁₂ adds. **Answered 2026-11-20 by r9 (verified):** q : F_V(Γ) → F_T₁₂(Γ) is finite-to-one in every degree, and a V-cell is a T₁₂ normal word with decorated faces and a rank-selected word index (K65). Fibres are unbounded (2^{m−1} on suspended strips) but all those identifications come from R (K66). Visibility of pasting-diagram laws is decidable, so (Q-vis) is decidable for any proposed switch (K67). A closed-form description of the decorations is asked in r10 Q3.
- Whether F_J = F_V on pasting diagrams. This is now only of interest for comparison.
- Admissibility of V + R and of V + inner law separately. **Answered 2026-11-20 (K73): both admissible.** Uniform normal forms for V + S are asked in r10 Q2.
- LCORE: point the default setting at V (message sent).

### 1.8 Revised decision (2026-11-24): the two crossing laws are object marks, not a file setting (ledger S31)

*Superseded 2026-12-14 (§11, ledger S48): `lsplit` and `rsplit` are no longer marks. The per-object split theory of §1.9 survives only as the decision device for mixed `ord` heads, with the splits imposed at `ord` objects.*

**Decision.** There are no switch settings. The left split (inner composite-crossing law) and the right split R are **object marks**, `lsplit` and `rsplit`, written on object variables in the context like `iord` and `ord`. A coherence over a pasting context Δ with objects a₀, …, aₙ computes its side condition in V + S(Δ), where S(Δ) is the set of splits carried by every one of a₁, …, aₙ (`ord` carries both). With no marked object, that is V. *(Refined the same day in §1.9: the kernel imposes each split only on the crossings landing in the objects that carry it; for uniform markings the two agree.)* A substitution may send an `lsplit` (`rsplit`) variable only to an `lsplit` (`rsplit`) or `ord` variable. (COH-ord) is unchanged. Spec §2.3 and §3.6 state the rule.

**Why the file setting goes.**
- *It chose a class of models.* §1.6–1.7 justified the switches by "some models with directed inner crossings satisfy these laws and some do not", and let a development declare which kind it was about. The project has no intended model and no mechanism for choosing a class of models (spec §0.1 after ledger S32). That justification is gone.
- *It was the only assumption outside the context.* Every other hypothesis a judgment uses (a mark, a declared variable) is in the context and is discharged by substitution. The setting was a per-file global, so the library split four ways with one-way imports, and nothing in a judgment showed which laws it used.
- *Under the generality ordering it only added cells.* V with no laws is the least admissible theory (§1.7). A setting S ≠ ∅ only adds derivable cells, everywhere in the file at once.

**Why the laws are not simply deleted.** A split is a property of particular objects: it says how crossings in the homs into one object behave. The kernel already states properties of this kind as object marks: `iord` (inner letters invertible) and `ord` (inner letters trivial). `ord` is strictly stronger than either split: both sides of each split are pure inner terms (below), so they are equal wherever inner letters are trivial. Deleting the splits but keeping `ord` would make the only way to use a split to assume much more. A concrete case is directed Eckmann–Hilton inside an object C (spec §3.6 Example (a)). With `(C : ⋆)^lsplit` and a `inv`, (INN-fac) makes EH₁ invertible. With no marks it is not invertible. With `ord` it is invertible, but `ord` assumes inner letters into C are trivial, and with (COH-ord) it also joins the loop H to 1_w and the outer W-strip (E13), which the split alone does not. A mark constrains only the objects it is placed on, so an unmarked object is still checked in V and no generality is lost.

**E12's original reasons, re-examined.**
- *The separating models* (the tagged model of (K44)/(K51), the marked algebras) show that each split is independent of V and of the other split. That makes each mark a non-redundant hypothesis. It does not say that the hypothesis belongs at file level.
- *The unbounded coherence tower* (§1.4(c)) is an argument against a law as a declared cell κ, which the side condition cannot see. A mark acts through the side condition, as (COH-ord) does, so every higher coherence of the law comes from the oracle. The argument therefore supports marks as much as it supported switches.

**What is lost and what is gained.** Nothing expressible before is lost: for a context with at least one hom, marking every object a₁, …, aₙ with S gives S(Δ) = S, the old setting (`Uniform/SplitMarks.uniform-recovers`; the judgments then agree by congruence, and a context with no hom has no inner letter, so its law set is irrelevant). What is gained is per-object precision. A development can assume the left split for one object and nothing for another, and a lemma proved over unmarked objects applies to marked ones by substitution, since stronger marks only enlarge S(Δ) (`meet-mono`, `invM-mono`, Agda-checked for the pointwise mark order; substitution itself is on paper).

**Check: both laws are pure-inner in every degree.** S31 asked for this first. In T₁₂'s signature the splits of an **outer** interchanger (along a 0-cell) are axioms of the base, (7) `χ-∘ˡ`, `χ-∘ʳ` in `Join/SepAlgebra.agda`, so they are already in V. The two visible laws are the splits of an interchanger along a k-cell with k ≥ 1. Each side is built from that interchanger, identities, composition and whiskering only. At degree 4 this is **Agda-checked** (`Join/SwitchLaws.law-inner`; `Uniform/SplitMarks.Degree4.law-trivial`: any predicate closed under those constructors holds of both sides). In higher degrees the law schema is the same at each level k ≥ 1, ι(F ⨾ F′, G) = paste of ι(F, G), ι(F′, G) and its mirror (`closed-structure.md` §D.4.3), with inner letters only, so the statement holds by the same induction (paper). Consequence: `ord` ⇒ `lsplit`, `rsplit`. Both sides of each law are parallel (they are the two sides of one equation of T₁₂), and in a model with trivial inner letters into C both are identities, so they are equal. The parallelism step is by the typing of T and is not mechanized.

**Soundness (paper).** Fix a model, an algebra of an admissible theory, and an assignment γ that respects marks: each γ(aᵢ) satisfies the splits marked on aᵢ in every hom 𝒦(X, γ(aᵢ)). Every hom of F(Δ) runs from some aᵢ to some aⱼ with j ≥ 1, so it lands in an object carrying every law of S(Δ) (`SplitMarks.meet-lb`). So γ sends each generating instance of the S(Δ) congruence to an equality, and the model's map out of F_V(Δ) factors through F_{V+S(Δ)}(Δ). The designated lift of an accepted coherence is interpreted through that factorization. This is the (COH-ord) argument with the S(Δ) congruence in place of "inner letters killed".

**Decidability.** S(Δ) is one of the four law sets, each decidable by r10 Response 3 (§1.7). Nothing new is needed.

**Duality.** D_all exchanges the left split and R (`closed-structure.md` §D.4.3), so on marks it exchanges `lsplit` and `rsplit`.

**Open (owner DSGN, folded into E15).** *Settled 2026-11-24 in §1.9: the kernel imposes each split only on crossings landing in objects that carry it.* For a mixed head, the meet S(Δ) can be weaker than necessary. The left split could be imposed only on inner crossings landing in the objects that carry it, giving a theory between V + S(Δ) and V + (the union of the objects' splits). Whether that per-object quotient is admissible and decidable is the split-mark analogue of E15(a). The meet is sound and decidable now, so the rule does not wait on it.

**What would overturn this.** A construction whose correctness needs a split law to hold on an object that the construction itself introduces, not on an object variable of the context. A mark could not express that. None is known.

### 1.9 Split marks per object (2026-11-24, ledger E15(d))

*Superseded 2026-12-14 (§11, ledger S48): `lsplit` and `rsplit` are no longer marks. The per-object split theory of §1.9 survives only as the decision device for mixed `ord` heads, with the splits imposed at `ord` objects.*

§1.8 computed a mixed head in V + S∧, where S∧ is the set of splits carried by every object a₁, …, aₙ. That is sound and decidable, but it ignores the marks of objects that carry more. The marks say that the split holds for crossings landing in the marked object. So the rule now computes in the theory generated by exactly those instances. Their 0-whiskerings by 1-cells out of the hom are derived too, and may land in unmarked objects. That is sound, because Gray composition preserves equalities in every model.

**Definition.** For a marked pasting context Γ, V + S(Γ) is V together with every ground instance of the left split (right split) on Γ whose crossing lands in an object aⱼ marked `lsplit` (`rsplit`) or `ord`, closed under composition and whiskering. An instance of the generic split arity on Γ sends the arity's two objects to some aᵢ, aⱼ with i < j and its cells to cells of the hom 𝒦(aᵢ, aⱼ), possibly composites across intermediate objects. Its crossing **lands in** aⱼ.

**Comparison.** With S∧ the meet and both splits on top, F_V(Γ) → F_{V+S∧}(Γ) → F_{V+S(Γ)}(Γ) → F_{T₁₂}(Γ), all identities on letters, because the generating instances are nested. What is **Agda-checked** is the nesting of the split-law relations and of their generated congruences on untyped raw degree-4 terms, Law S∧ ⊆ LawO ⊆ Law allS (`Uniform/SplitMarksPerObject.agda`: `lower-⊆`, `upper-⊆`, `meet→perObject`, `perObject→all`). V's own equations, typing, and the identification of allS with T₁₂ are not in that file. The same file also checks the following: constant marks give exactly the old setting (`const-⊆`, `const-⊇`), stronger marks give more laws (`mark-mono`), and both sides of every per-object law are pure inner, so seed lists are kept (`lawO-inner`, `seedsO-≈`). The landing-object function is a parameter there, not computed from a pasting context.

**Requirements 3 and 4.** They hold because F_{V+S(Γ)}(Γ) sits between F_V and F_{T₁₂}. The reverse of an elementary interchanger would map to one in F_{T₁₂}(Γ), which has none. The projection to 𝔉(Γ) factors through F_{T₁₂}(Γ).

**Substitution (requirement 5, mark-respecting form).** A substitution σ : Δ → Γ that sends each object of Δ to one with at least its marks sends each selected instance on Δ to a selected instance on Γ. The instance's landing object aⱼ goes to σ(aⱼ), which carries the same split. Composition and whiskering are preserved. So σ induces F_{V+S(Δ)}(Δ) → F_{V+S(Γ)}(Γ). This is on paper.

**Soundness.** As in §1.8, but per instance. An assignment γ respecting marks sends a selected instance landing in aⱼ to an instance in a hom 𝒦(γaᵢ, γaⱼ), and γaⱼ satisfies that split there. Equalities are preserved by composition and whiskering. So the model's map out of F_V(Γ) factors through F_{V+S(Γ)}(Γ). This is on paper.

**Decidability (argued in-house, extending r10 Response 3).** Response 3 decides equality and reachability in V + S by four steps.
1. It grounds the enabled switches into a **finite, computable list** of ground 4-path pairs on Γ. These are the substitution instances of the height-3 arity into the common, finite skeleton through dimension 3.
2. It decides equality as connectivity in the graph of one-step replacements, by those pairs under fixed contexts, among the finitely many raw lifts of a T₁₂ normal word between normalized faces.
3. Above degree 4 it carries the identifications through the lower labels.
4. It decides reachability by breadth-first search over the finite vertex list.

For S(Γ), the only change is in step 1. Response 3's unfiltered list contains every instance on Γ, including the 0-whiskerings of an instance by 1-cells out of its hom: "composites, any attached contexts, and identity specializations are instances of that same diagram". Step 2 relies on that closure, since it adds edges only under the in-hom contexts "that occur in the layer". So the filter must keep the closure (independent review, 2026-11-24). Keep a listed ground pair iff it is a 0-whiskering, by 1-cells on either side, of an instance whose crossing lands in an object with the matching mark. Whether a pair is such a whiskering is decidable. It asks whether the operands of its crossing factor through a hom 𝒦(aᵢ, aⱼ) followed by a whiskering, and that is a question about finitely many cells of the common finite skeleton through dimension 3. The test is a test in the theory, not only on syntax, because the inner crossing is natural under 1-whiskering in the base: ι(f F, f G) = f ι(F, G) and ι(F g, G g) = ι(F, G) g (`Join/SepAlgebra.agda`, `ι-w1L`, `ι-w1R`), so a whiskered instance and the instance of the whiskered operands name the same cell. The filtered list is finite, computable and closed under 0-whiskering by construction. 0-whiskering is the only context that leaves a hom, because there is no horizontal composite of higher cells across objects (§2.3 example (a)). The correctness argument of each later step uses only these facts:
- every listed edge is an equality of the theory;
- every derivation step is a contextual application of a listed pair;
- the comparison to T₁₂ reflects identities.

All three hold for the filtered list. The first holds by definition. The second holds because the theory is generated by the marked instances, whose whiskering closure is the filtered list. The third holds because the map to T₁₂ exists. Response 3 itself says the algorithm "also works if a left split is selected individually", which is a filter by law. Filtering by landing object is the same kind of selection, at the level of ground pairs. **Conclusion:** equality and reachability in F_{V+S(Γ)}(Γ) are decidable, uniformly in Γ, the degree and the marking. The upper cost bounds of r10 Responses 3–21 apply unchanged, since the filtered list is no longer than the unfiltered one. P-hardness also holds, because uniform markings are a special case.

**Decision.** The kernel computes in V + S(Γ), not in V + S∧. This is the content of the marks, closed under whiskering, and it is sound and decidable. Nothing stated over S∧ changes for uniform markings, since the two agree there (`const-⊆`, `const-⊇`). The marks rules of spec §3.6 keep reading their split premises on the meet S∧. That is conservative, because each object a₁, …, aₙ carries S∧, and it is what `Uniform/SplitMarks.agda` checks.

**What is not mechanized.** The landing-object function on actual pasting contexts. The decision procedure itself, which is r10 Response 3 with a filter. Substitution. The model-level factorization.

## 5. Interpretation of a coherence head in V + S: designated lift or forced lift

*Thread "Settle the designated-lift choice", 2026-11-24. Ledger S11 (and S1 (d), which made the provisional choice). Agda: `Uniform/ForcedLift.agda`.*

*Terminology: "setting S" below means the set of split laws in force at a head. Since §1.8 it is read from the object marks of Δ (S(Δ)), not declared per file; nothing here depends on how S is chosen.*

### 5.1 The question, and why it is re-derived

The kernel interprets a coherence coh_{Γ,A}[σ] as σ_*(c), where c is a cell of F_{V+S}(Γ) from ⟦t⟧ to ⟦u⟧ whose Gray projection π(c) has full support (spec §2.2). For ν and 𝔉 there is exactly one such c. In F_{V+S}(Γ) there can be several. On 2026-11-21 (S1 (d)) the spec fixed a **designated lift** per head: the identity in the coherence case, otherwise the first shortest witnessing path in the decision procedure's enumeration order. That decision was provisional. Its premise was that all lifts of one head are connected by higher cells, so the choice would not matter up to coherence (S11).

E13 (verified 2026-11-21) refuted the premise. The loop H and 1_w on Σ[2] ∨ Σ[2], and the strip routes u and v in settings without the inner law, are parallel lifts with the same Gray image that are not connected, even after every inner letter is inverted. So the decision is re-derived here from current knowledge rather than patched.

### 5.2 A fact the provisional decision missed: the choice changes judgments

The spec said "the kernel's judgments do not depend on the choice". That is false. The coherence clause compares the images ⟦t⟧ and ⟦u⟧, and those images are built from the interpretations of the coherences inside t and u. So a different choice of lift changes which later coherences are accepted.

**Worked example (the strip, setting ∅).** Inside a hom, take composable cells A₁, A₂ and a cell B in interchange position (C_{2,1}). The head h = coh_{C_{2,1}, s → t} with s → t the boundary of the strip's Gray cell has two lifts: the direct crossing u = ι(A₁ ∗ A₂, B), one letter, and v = the paste of ι(A₁, B) and ι(A₂, B), two letters. They are parallel, π(u) = π(v), and no cell connects them in either direction (r5 (K44)/(K51); E13 for the inverted case). Let k = coh_ι[A₁ ∗ A₂, B], whose image is u, and k′ = the composite of coh_ι[A₁, B] and coh_ι[A₂, B], whose image is v.
- Designated lift u (the current rule, since u is shorter): coh(h → k) is accepted, in the coherence case, and coh(h → k′) is rejected.
- Designated lift v: the reverse.

So the type "h is the direct crossing" is inhabited or not depending on an enumeration order. Agda: `Strip.routes-differ`, `Strip.pu-shortest`, `Strip.strip-not-forced` in `Uniform/ForcedLift.agda`, on a toy two-route layer with trivial supports whose values separate the routes by construction, as (K44) does in V; the separation in V itself is cited, not re-proved.

A second defect: an enumeration order is not part of the free object. A duality (J = all, `closed-structure.md` §D.4) or any other letter-preserving isomorphism of free objects need not send the first shortest witness to the first shortest witness. So the designated lift is not known to commute with the system's own symmetries.

### 5.3 The options

- **(A) Designated lift by enumeration** (the provisional rule). Accept a head iff some lift exists; interpret it by the first shortest witness.
- **(B) A canonical structural choice.** Accept a head iff some lift exists; interpret it by a lift picked by an intrinsic criterion. Two natural criteria are (B1) fewest letters, which picks u on the strip, and (B2) most split (only elementary letters on generator operands), which picks v.
- **(C) The lift is part of the term.** Heads become coh_{Γ,A,c}, one for every lift c. Nothing is chosen, and every lift is a primitive term.
- **(D) Forced lift.** Accept a head iff its lift is forced: some *simple* witness exists (a path of letters that visits no vertex twice), and all simple witnesses have the same value. The interpretation is that value. A path with a repeated vertex contains a cycle. Every cycle of F_{V+S}(Γ) projects to an identity of the loop-free 𝔉(Γ), so it adds no support, and cutting it out leaves a witness. So simple witnesses are exactly the witnesses with their cycles removed.

### 5.4 Worked examples

| Head | (A) | (B1) | (B2) | (C) | (D) |
|---|---|---|---|---|---|
| Strip h, settings ∅, {R} | accepted, value u (enumeration) | accepted, u | accepted, v | two terms, values u and v | **rejected**; u and v are still terms: k and k′ |
| Strip h, settings with the inner law | accepted, u = v | same | same | two terms with equal value | accepted, value u = v (toy check: `StripInner.computed`) |
| coh(w → w) on Σ[2] ∨ Σ[2] (lifts 1_w, H, H², …, pairwise unconnected) | accepted, 1_w | 1_w | 1_w | infinitely many terms | accepted, value 1_w. The only simple path w → w is the empty one (`simple-loop`, `coh-forced`, `Loop.identity-forced`). |
| The elementary interchanger χ_{α,β} on ΣD¹ ∨ ΣD¹ | accepted | accepted | accepted | one term | accepted (one letter, no other route) |
| Any head of ν or 𝔉 (P, two-tier L) | unchanged | unchanged | unchanged | unchanged | unchanged: 𝔉 is loop-free and full-support cells are unique (Lemma 2.2.1), so the lift is always forced |

In (D) the coherence case needs no separate treatment. The identity is the unique simple witness whenever ⟦t⟧ = ⟦u⟧, so the loops that made "uniqueness of the lift" fail for 1_w against H never arise.

### 5.5 Comparison

- **Generality (standard 4, spec §0.4).** Every (D) derivation is an (A) derivation **with the same interpretation**, whatever the enumeration order: on a forced head every shortest witness is simple, so it has the forced value (`designated-agrees`, from `shortest-simple`; Agda, under the hypothesis CutFull, which is the cycle fact in 5.3). Likewise for (B1), since a fewest-letter witness is a shortest one, and for (C), taking c to be the forced value. (B2) is not compared: a most-split witness need not be simple. The inclusion is strict: the strip head of setting ∅ is accepted by (A), (B), (C) and rejected by (D). So (D) derives the fewest cells. Every model of (A), (B) or (C) is a model of (D), and (D) is the most general of the four.
- **No unforced judgments.** (A) and (B) accept coh(h → k) or coh(h → k′), a statement that the free object does not force: in the tagged model of (K44), u ≠ v. (D) accepts only heads whose interpretation the free object determines. This is the CaTT principle that a primitive coherence's filler is determined by its type.
- **Symmetries.** (D) is defined from the free object alone (vertices, letters, supports, equality of cells), so every letter-preserving isomorphism of free objects, in particular the duality J = all, sends forced heads to forced heads and forced values to forced values (on paper; immediate from the definition). (A) is not known to have this property. (B1) and (B2) have it when their pick is unique. (B1) is not unique when two shortest witnesses tie; a candidate tie is the pair of two-step segments of the loops L₀ and L₁ on the 3 × 4 grid (r10, "the threshold grid"), argued, not checked.
- **Rule classes (standard 5, spec §0.3).** (A), (B) and (D) keep CaTT's head (Γ, A) with a side condition on Γ alone. (C) puts a cell of the decision device into the syntax, against §0.3 and the S29 principle that strict free objects are only a decision device.
- **Decidability.** All four are decidable. For (D): simple paths have length at most the number of vertices, so it is enough to enumerate the finitely many paths up to that length, keep the simple witnesses, and compare their values (`DecideForced.forced?`, Agda, over any finite closed universe of vertices, given decidable equality of values, which F_{V+S} has by r10 Response 3). The cost is higher than (A)'s breadth-first search, which only finds one witness. Cost does not change the rule (§1.7).
- **What (D) could lose.** (D) rejects heads whose filler is not forced. The strip loses nothing: u and v remain terms (k, k′). The general claim needed is **Lemma F (forced generation)**: every cell of F_{V+S}(Γ) between images of derivable terms is the value of a term built by composition and substitution from forced heads. Equivalently, uniform fullness (S30) holds for (D) whenever it holds for (A). Lemma F is open. The critical cases are top letters with no shorter decomposition, such as the lift W(A, B) of a binary globe tensor on ΣD² ∨ ΣD²: (D) needs W to be the forced value of its own head. An unknown is not a reason against (standard 1). Lemma F gets a proof attempt and an outbox prompt (`archive/conjectures/answered/forced-lift-generation-2026-11-25.md`).

### 5.6 Decision (2026-11-24)

**(D), the forced lift, is adopted** for uniform L in every setting. The spec's §2.2 interpretation paragraph and §2.3 step 3 are restated accordingly. The P and two-tier rows are unchanged. The provisional designated lift (S1 (d)) is withdrawn.

Consequences recorded:
- Spec chapter 3's uniform rules (`spec/03` §3.6) read "the designated lift c" as "the forced value c". Their soundness argument holds for any lift, so it holds for the forced one. They now apply to fewer heads (only accepted ones).
- The S19 sub-item "insertion vs designated lifts" becomes: if the inserted head is forced, its value is κ_*(c) as soon as κ_* is injective on vertices, because κ_* then sends simple witnesses to simple witnesses. If the inserted head is not forced, insertion does not apply.

**What would overturn this.**
- A counterexample to Lemma F: a cell between term images that is only the value of an unforced head. Then (D) would name strictly fewer cells than F_{V+S} has, and the choice between (D) and a canonical choice (B) would be re-derived from that example.
- A proof that every lift set is a singleton after loop removal. Then (A) and (D) coincide, and the restriction costs nothing. The strip already rules this out in settings ∅ and {R}.

### 5.7 Lemma F is false (2026-11-25)

`archive/conjectures/answered/forced-lift-generation-2026-11-25.md`, Response 1, verified there. The first "what would overturn this" case above has occurred.

**The counterexample.** Take Γ = ΣD⁴ ∨ ΣD⁴, in every setting S. The auxiliary bridge B = b₄¹ of the round-5 raising recursion is a single proper letter of global degree 6, with boundary (1) D⁰⁰Y_v⁰X_v¹ → X_u⁰D¹⁰Y_v¹. The same boundary has a second simple witness (2): the elementary exchange of the disjoint updates X and Y, followed by the smaller bridge b whiskered by Y_v¹. Both have the same Gray image and full support, and their values differ (B-count 1 against 0, by rigid factorization). So the head (∂⁻B → ∂⁺B) is **not forced**.

B is also not reachable another way. Every forced value, composite and substitution instance has B-count 0 in degree 6. So B is not the value of any term built from forced heads, in any arity. Suspending gives failures in every degree ≥ 6. Through degree 5, every native head is forced on its arity, including W, h, ι, K and J (Q3 of the prompt, positive). If any witness value may be named (the family G⁺), every cell is reachable. So the loss is due to forcedness alone. Forcedness of a generic letter is decidable by one finite reachability computation per tag.

**What this does and does not cost (in-house reading, 2026-11-25).**
- **Inhabitation of the boundary type: not settled by this example.** Under (D), the type ∂⁻B → ∂⁺B is inhabited by the term for path (2) if the exchange and the smaller bridge b are (D)-terms. The exchange is an elementary interchanger, forced by Q3. *Correction (2026-11-25, §5.8):* b is **not** of degree ≤ 5. It is a hom-5 cell like B (global degree 6), on the smaller arity ΣD⁴ ∨ ΣD³, so the degree-5 result does not cover it, and whether b is forced is open. What (D) certainly loses is the **cell** B: no (D)-term denotes it.
- **(A) and (B1) name B.** B is the unique shortest witness (one letter against two), so the designated lift and the fewest-letters lift are both B, and (2) is reached as a composite. (C) names both. (B2) (most split) needs checking on this pair.
- So (D) names strictly fewer cells than F_{V+S} has, from degree 6 on. Whether this loses any **type inhabitation** is the open question that now decides between (D) and (B1). One example would be a type whose only inhabitants in F_{V+S} use B, such as a head with B in one face. S30 (uniform fullness) is exactly the statement about such types.

**Status of the decision.** §5.6 stands until the re-derivation that §5.6 itself calls for is done. Its owner is the thread "Settle the designated-lift choice" (ledger S11). The inputs are: (i) whether (D) loses inhabitation of any type (a head whose face contains B is the first test); (ii) whether (B1) is well defined, i.e. has unique fewest-letter witnesses (the 3 × 4 grid tie is still unchecked), and whether it respects dualities; (iii) Agda: add B's boundary pair as an example in `Uniform/ForcedLift.agda` (two simple witnesses with different values, as `Strip`, with the values separated by a count as in rigid factorization), per standard 9.


### 5.8 Re-derivation after Lemma F failed (2026-11-25)

*Same thread. Agda: `Uniform/ForcedLift.agda`, modules `LetterHeads`, `Bridge`, `StripE`.*

**What the counterexample shows, and what it does not.**
- (D) names exactly the heads whose type has a single filler in F_{V+S} after loop removal. B's type has two unconnected fillers, B and path (2). So B is a structure cell that every V + S-algebra has, but it is **not canonical** in the sense of S30, where completeness asks for every coherence with an essentially unique filler. Lemma F's failure therefore does not show that (D) misses a canonical coherence. It shows that (D) cannot name every **cell** of F_{V+S}.
- A head "with B in one face" is not a (D)-type at all: its face would have to be the image of a (D)-term, and no (D)-term has image B. The right form of input (i) is about types that (D) *can* form. **(i′)**: if x, y are parallel cells of G (images of (D)-terms) and F_{V+S} has a full-support cell x → y, does G have a cell x → y? The first test is B's own boundary, whose faces lie in G. (D) inhabits it iff the smaller bridge b is in G. b is a degree-6 head on ΣD⁴ ∨ ΣD³; its forcedness is one finite reachability computation (Response 1, "Finite classification"), not yet run. A plausible pattern, not checked: each raising bridge factors as an exchange and the next smaller bridge, down to the seed J, which is forced. In that case every bridge's type is (D)-inhabited, by a composite.
- (§5.7 said the exchange and b have degree ≤ 5. That is wrong for b; corrected above.)

**A sharper fallback than (B1).** If (D) is too small, the minimal enlargement does not need an enumeration order or a letter count:
- **(E) Forced heads plus native letter heads.** Accept a head iff it is forced, or Γ is the arity of a native letter ℓ of V (generator operands, no whiskers), the head's type is ℓ's boundary, its endpoints differ, and ℓ is the only native letter with that boundary. The interpretation is ℓ.

Properties (Agda, `LetterHeads`): the value is unique, also when a head is both forced and a letter head (`E-unique`); (D) ⊆ (E) (`D⊆E`); (E) accepts nothing the old rule rejects (`E-sc`); a letter head's one-letter path is a shortest witness (`E-shortest`), so on a single head (E) agrees with (B1) wherever (B1)'s pick is unique (the extension to derivations is on paper). `Native` is an abstract parameter: which letters are native, and that a letter head's context is that letter's own arity, are modelling inputs, not encoded; `only` asks for equal values, not equal letters. On the toys: (E) accepts the bridge's head with value B (`Bridge.bridge-letter-head`), which (D) rejects (`Bridge.bridge-not-forced`, also computed by `forced?`), and (E), like (D), rejects the strip head (`StripE.strip-rejected`; the toy is instantiated with no native letters, reflecting that u = ι(A₁ ∗ A₂, B) has a composite operand).

Comparison of (E) with (B1):
- **Fullness.** Response 1 proves G⁺(Γ) = F(Γ) by showing that each native letter's single step is a witness on its own arity. Every native letter is an (E)-head, so (E) generates all of F_{V+S}, as (B1) does. (Argued on paper: it uses Response 1 and that the real letters are native on their arities.)
- **No order, no count.** (E) names letters by their tag. It needs no tie-breaking, so the open 3 × 4 tie question (input (ii)) does not arise for it. It needs only that no two native letters share an arity and a boundary, which can be checked per tag by rigid factorization.
- **No unforced identifications from instances.** (B1) accepts the strip head with value u and so derives coh(h → coh_ι[A₁ ∗ A₂, B]). (E) does not.
- **Generality.** On single heads, where (B1)'s pick is unique: (D) ⊊ (E) ⊊ (B1) ⊊ (A)-with-any-order, by derived cells. The strict inclusions are the bridge and the strip.
- **Duality.** (E) is defined from the signature and the free object, so a duality that sends native letters to native letters respects it. J = all does, since it acts on V's signature. This is argued on paper. (B1) respects dualities only where its pick is unique.

So **(B1) is dominated**: wherever a larger rule than (D) is wanted, (E) gives the same cells (on paper, via G⁺ = F) with fewer judgments and no well-definedness question. Input (ii) is moot for the decision. It is recorded as open but not needed.

**Decision (2026-11-25).** **(D) stands.** It is the most general rule (standard 4), it derives every coherence whose type has a single filler, and Lemma F's failure costs a non-canonical cell, not a canonical coherence. An open question is not a reason against it (standard 1).

**What would overturn it.** A negative answer to (i′): a (D)-formable type that F_{V+S} inhabits with full support but G does not. The first candidate is B's boundary if b ∉ G. Then the kernel would reject a judgment that every admissible theory validates, and **(E)** is the replacement, not (B1). The question goes to the outbox as `archive/conjectures/answered/forced-inhabitation-2026-11-27.md`, and the computation for b is the first in-house step.

### 5.9 Two answers that together locate a defect in the operation clause (2026-11-29)

*Thread "Process new researcher responses". Sources: `archive/conjectures/answered/forced-inhabitation-2026-11-27.md` and `archive/conjectures/answered/uniform-primitive-generation-2026-11-27.md`, both verified 2026-11-29.*

**(i′) holds, in the form it was asked.** Every hom-type between cells of G that F_{V+S} inhabits is inhabited by a cell of G, in every setting and dimension. This includes types whose inhabitants have partial support. In particular b is forced, so B's boundary is inhabited in G by path (2), and the "what would overturn it" clause of §5.8 does not fire. (E) is not needed for inhabitation.

**But G was defined with a different support than the spec's.** The forced-lift prompts (forced-lift-generation, forced-inhabitation) call a witness full when its projected support contains **every generator of Γ**. `spec/02-lax-core.md` §2.2 asks that π(c) have **full support in 𝔉(Γ)**. By Lemma 2.2.1 that means the whole Steiner basis of 𝔉(Γ), so the operation case is π(c) = τ_Γ in τ_Γ's own degree. The two readings agree for ν. They differ for 𝔉 and F_{V+S}, where the top basis element is a tensor of generators, not a generator. Example: the binary join h(A, B) : BCA → ABC on L = ΣD² ∨ ΣD² has degree 4. Its projection contains A and B but not the degree-5 element A ⊗ B. It is a forced witness under generator support (every native head through degree 5 is forced, §5.7). Under the spec's reading it is neither an operation case nor a coherence case.

**The spec's rule loses that type.** uniform-primitive-generation proves the following, in every setting and even when every lift is admitted:
- every degree-4 cell reachable from the spec's heads by substitution and composition is built from 4-generators, the prisms r and t, ι, composition and whiskers;
- in that graph BCA does not reach ABC (checked by hand and by `scripts/e6/t_binary_interval.py`).

So the type BCA → ABC over L is (D)-formable, since its faces are term images. F_{V+S} inhabits it by h, which is forced on its arity, so this is a canonical coherence. Yet no term of uniform L as specified inhabits it. **This is exactly the failure §5.8 named as grounds to overturn the rule**, but caused by the support notion, not by forcedness. It is also a failure of FULL for uniform L (S30, `lax-sc-completeness.md` §6).

**The options, compared on this evidence.**
- *(D-basis), the spec as written.* It rejects h's type. That is a lost canonical coherence.
- *(D-gen), the forced lift with generator support in the operation clause of the V + S row* (the coherence clause is unchanged). This is the rule G of the two prompts. By forced-inhabitation it inhabits every type between term images that F_{V+S} inhabits. It names h directly, and B's type through path (2). The ν row is unchanged, because there generator support equals basis support. The 𝔉 row should keep basis support: it has no forcedness condition, and under generator support two different cells (for example βα and αβ on ΣD¹ ∨ ΣD¹) would both pass.
- *(E), forced plus native letter heads.* It also names h, as a letter head. It names more cells than (D-gen), for example B itself, at the cost of a tag-level modelling input.

Under standard 4, (D-gen) is the most general rule that loses no inhabitation. It has the fewest accepted heads that still cover every inhabited type. **Recommendation: adopt (D-gen) for the V + S row.** The decision and the spec change are with the S11 thread, which owns this rule.

Two points need checking before the spec changes:
1. *The projection statement.* Spec §2.6 says every accepted uniform coherence projects to an accepted two-tier coherence. Under (D-gen) that is no longer literally true: π(h) is not a single graySide head. Soundness in Gray models has to go through the free-model map instead, interpreting the head as the image of c along F_{V+S}(Δ) → 𝔉(Δ) → the model. That argument is on paper only.
2. *Decidability.* The forced-lift check (`DecideForced.forced?`) is unchanged; only the fullness predicate passed to it changes.

**Agda (standard 9, owner S11 thread).** Three steps:
- encode the six-schedule interval on ΣD² ∨ ΣD² and machine-check that BCA does not reach ABC without h. That is the defect of (D-basis) on its smallest instance;
- instantiate `Uniform/ForcedLift.agda`'s fullness predicate at generator support;
- check that h's head is accepted and forced there.


### 5.10 Decision on the support notion: (D-gen) (2026-11-29)

*Thread "Settle the designated-lift choice". Inputs: §5.9; `lax-sc-completeness.md` §6.1 (Lemma 6.2, Theorems 6.3–6.4, on paper); Agda `Uniform/JoinInterval.agda`.*

**(g) (D-gen) against (E).** Both rules are inhabitation complete. (D-gen) is by `lax-sc-completeness.md` Theorem 6.3. (E) is because every native letter is named, so its cells are all of F_{V+S} (G⁺ = F). They differ in which cells they name and in what they assume.
- *Cells.* (D-gen) names exactly G, the cells generated by forced heads. (E) also names the non-forced native letters, for example the raising bridge B (§5.7). G ⊊ F, so (D-gen) derives strictly fewer cells. By §0.4 it is the more general rule, and it loses no inhabitation.
- *Inputs.* (D-gen) reads only the free object: witnesses, supports and equality of cells. (E) also needs to know which letters are native on which arities, and that no two native letters share an arity and a boundary.
- *Shared properties.* Both are choice-free, both reject the strip head, and the forced-lift check decides both.

**(D-gen) is adopted** for the V + S row: generator support in the operation clause, with the forced-lift condition and the coherence clause unchanged. The ν row is unchanged, since generator and basis support agree there. The 𝔉 row keeps basis support, because it has no forcedness condition, and under generator support both layerings βα and αβ on ΣD¹ ∨ ΣD¹ would pass. Spec §2.2, §2.3 and §2.6 are changed accordingly.

**What changes elsewhere.**
- *Soundness (i).* An accepted head no longer projects to an accepted two-tier head: π(h) is neither τ nor an identity. Soundness in every two-tier model goes through translation instead, using two-tier fullness: each head becomes an L^V term with image π(c) (`lax-sc-completeness.md` Theorem 6.4, on paper). Spec §2.3 *Semantics* and §2.6 now say this. The generality ordering is stated for derivations, not single heads.
- *The cycle-cutting hypothesis* (CutFull, §5.5) holds for generator support by the same argument as before: a cycle projects to an identity, so it adds only the support of a vertex the path already visits.
- *Chapter 3.* There is a third Gray case, π(c) neither τ nor an identity (the join h). No propagation rule covers it yet, so such heads get no `inv`. That is sound but possibly incomplete against two-tier L + `ord`. New ledger item S11 (j), for the marks thread.

**Agda (h).** `Uniform/JoinInterval.agda` encodes the six-schedule interval on ΣD² ∨ ΣD² with the edge list of the verified answer. The edge list is cited, and so are the supports: a three-bit support (A, B, A ⊗ B), with every vertex and letter using A and B and none using A ⊗ B. These are modelling inputs, not derived, and they alone decide the generator-versus-basis split on this example:
- `no-ABC`: without h, BCA does not reach ABC;
- `BasisSupport.no-witness`, `h-rejected`: under basis support, with the modelled supports, no path BCA → ABC is a witness, so the head is rejected;
- `GenSupport.h-forced`: under generator support, `ForcedLift`'s predicate instantiated at generator support accepts the head as forced with value h. This holds for every assignment of values to paths, because the only path BCA → ABC is h (`only-h`).

That every degree-4 cell generated by basis-support heads is a path in the graph without h is the answer's lemma. It is cited, not encoded.

**What would overturn this.** A failure of either [argued] input of Lemma 6.2 (F = ν on linear diagrams; the sesquicategory compositions reducing to ∗_{d−1} and whiskering) that breaks inhabitation completeness. Then (E) would be compared again on that example. *Update 2026-12-14:* both inputs are proved (`lax-sc-completeness.md` §6.2, Lemmas 6.6–6.8), so this overturn condition can no longer fire; what remains under the decision is forced-inhabitation Q1 (verified) and two-tier fullness (Theorem 1, on paper).

### 6.1 The question

U1 (`unified-engine.md` §2.1) fixes what `inv` *means* for a coherence: q_μ(c) has a two-sided inverse in F(Δ, μ), where c is the forced value. It does not say how the kernel decides it. Chapter 3 decides it by a list of clauses. The verified r2 answer settles three facts.
- **(F1) At 𝔉, invertibility is decidable and letterwise.** A cell is invertible iff every basis tensor of its top row has a marked positive-dimensional factor.
- **(F2) In every V + S, it is not letterwise.** There is a cell c = h(A, B)·e₁ on a 3-dimensional pasting diagram that becomes invertible, although every path representing c contains the letter h(A, B), and q(h(A, B)) is not invertible.
- **(F3) In every V + S, it is semi-decidable** by certificates: an inverse path and two finite equational derivations in the localized presentation. Whether it is decidable is open.

### 6.3 The options for V + S

1. **Clauses only.** Keep (OP-inv_S′), (INV-fac_V), (INN-fac_S), (ORD) and the rest. This is decidable and sound. By (F2) it is **provably incomplete**, because (OP-inv_S′) asks each outer top letter to be invertible, and (F2) is a cell where that fails although the cell is invertible.
2. **Clauses plus a certificate premise (COH-cert).** A coherence also gets `inv` when it carries a certificate: a path u over Δ ∪ M⁻ and two finite derivations of c·u = 1 and u'·c = 1 in the presentation of F(Δ, μ). (COH-cert) is checkable in finite time: each step is an instance of a schema of the relation table, and the guards are decidable. It is not inferable. By (F3) it is complete for U1. This is the evidence layer of §3.7 (S21) in its free-model form.
3. **An exact test.** This is only available at 𝔉 (§6.2), and it is already there.

### 6.4 Worked examples

- *(a) The (F2) cell.* Take Γ = ΣD¹ ∨ ΣD¹ ∨ Σ(Σ[2]) with B₂ and β₂ marked, and the cell c = h(A, B)·e₁. Option 1 rejects it, because h(A, B) is an outer top letter that is invertible neither from A nor from B. Option 2 accepts it with u = e₂ · r̄(A, β₂)⁻¹ and the derivation through the join equation and (20). Two caveats:
  - c is reached by a single head only if (D-gen) accepts a head over Γ with forced value c. The S3 procedure that would decide this is not implemented.
  - The composite term (head for h) ; (head for e₁) is not `inv` under any option, since (COH) for a composite reads only its arguments' marks.
- *(b) The second letter e₂ = ι(B₂, χ(a, b)), whiskered.* Option 1 as it stood rejects it in setting ∅, because (INN-fac_S) asks for the left split. But (20) holds in the base B whenever the right input is a literal cut-0 crossing. So e₂ is invertible in every setting. This is a **new sound clause**, (INN-fac_χ): an inner interchanger whose right (left) input is a literal cut-0 crossing is `inv` when its left (right) input is, with no split mark. It is Agda-checked from the unit and split laws at the fixed other input (`Uniform/InnerInv.agda`, `LeftAt.left-inv-at`, `RightAt.right-inv-at`, honesty review passed 2026-12-14). That (20) and (21) supply those laws for a literal crossing is read off the relation table, not encoded. It is adopted into option 1 at once.
- *(c) A two-tier head, Γ = ΣD¹ ∨ ΣD¹ with α marked.* The interchanger α ⊗ β is accepted by (INV-fac) and by the top-row test, in agreement with Proposition 6.1. The same head in V + S without `ord` is accepted by (INV-fac_V), since a two-leaf tree passes criterion (1). Option 2 adds nothing here.

### 6.5 Comparison

| | Option 1 | Option 1 + (COH-cert) |
|---|---|---|
| Derives | the clause instances | everything U1 derives, given a certificate |
| Complete for U1 | no ((F2)) | yes ((F3)) |
| Kernel checks | syntax-directed clauses | the clauses, plus derivation checking against the relation table (the table S3 already needs) |
| Inference without the user's help | yes | the clauses only; certificates come from a bounded search in the elaborator |
| Effect if U1 turns out decidable in V + S | the clause list stays incomplete | (COH-cert) becomes redundant and can be replaced by the decision procedure, with no derivation lost |

(COH-cert) loses nothing and derives strictly more. By §0.4 (the most general version), option 2 is taken. The certificate is a premise of the mark judgment. It is not a definitional equality: no term is identified with another, and the judgment `inv` is unchanged in meaning. It sits in the same place as the side condition, as a decidable check on data the term carries. Whether this matches the aesthetic of published CaTT variants (standard 5) is noted as a point for Anthony. ICaTT's inverses are terms, and (COH-cert) is the closest analogue that does not need definitional equalities.

### 6.6 Decision (2026-12-14)

- **𝔉 and every head read through 𝔉:** the clause list of §3.3 plus (PART-ord) is the exact decision procedure (Proposition 6.1).
- **V + S:** the clause list, extended by (INN-fac_χ), plus (COH-cert). The kernel's `inv` judgment is U1 in every setting. Its inference is the clause list, and its completeness comes from (COH-cert).
- **Open, with owners:** decidability of U1 in V + S (`archive/conjectures/answered/free-model-invertibility-r3-2026-12-14.md`, in-house attempt continues in this thread); a kernel head whose forced value breaks letterwise (needs S3's procedure); the Agda encoding of (COH-cert) (certificate checker over an abstract relation table, this thread, S37(c)).

**What would overturn this.** A decision procedure for V + S would make (COH-cert) redundant, and then it would be replaced. If certificates are judged out of style for the kernel (standard 5), the fallback is option 1, which is sound and incomplete, with the incompleteness documented.

### 6.7 Option B, partial, adopted (2026-12-15, ledger S49(b))

The 2026-12-14 decision kept the whole clause list in the kernel beside (COH-cert). Option B moves the clauses above the kernel. It was deferred in case option C (an exact decision procedure, r4) would replace both. Re-derived on the evidence, with an independent review (2026-12-15) that found the first draft's argument too broad:
- **Derived (admissible from (COH-cert)):** (COH-inv), (OP-inv_S′) without its `ps` branch, (INV-fac_V), (INV-obj), (ORD), (INN-fac_S), (INN-fac_χ). For each, `unified-engine.md` §2.2 gives the lemma "the value is invertible in F(Δ, μ_γ)", so by `check-complete` each instance has a certificate (**Agda** `Uniform/OptionB.agda`, over the abstract presentation, with those lemmas as per-clause hypotheses).
- **Kept as kernel rules, two gaps:**
  - *Gap A, `ps`.* F(Δ, μ) has no `ps` relations. (PS-fac_V) makes α ⊗ β `inv` on ΣD¹ ∨ ΣD¹ with β `ps`, but the crossing is not invertible in the relation-free quotient (Proposition U1.4(3)). So the `ps`-reading clauses ((PS-fac_V), two-tier (PS-fac), the `ps` branch of (OP-inv_S′)(i)) are not admissible. The (PS-fac) row of the `unified-engine.md` §2.2 table was wrong on this and is corrected there.
  - *Gap B, mixed `ord`.* The two-tier rules and (PART-ord) are sound in models through 𝔉. The original-only quotient F(Δ, μ_γ) is not 𝔉 from degree 5 on (r3, r4: only saturation of every object is exactly Gray). So `unified-engine.md` §3's "all `ord` ⇒ F(Δ, μ) = 𝔉(Δ)" is too strong, and it is corrected there too.
- **Same judgments, same inference.** The kernel still has the kept rules, so nothing is lost. The elaborator builds certificates for derived-clause instances per clause, or by unbounded search, which terminates on true instances. The bounded search of §6.5 is for user-requested certificates only.
- **Cost.** Every `inv` coherence from a derived clause now carries a certificate that the kernel checks. Some of these, such as (ORD) and (INV-fac_V), were linear-time and syntax-directed before.
- **Why not wait for C.** C would replace the certificate premise with a decision procedure, a change to the one remaining rule. Unknown is not a reason against (standard 1).
- **Completing B (owner: this thread).** Add `ps` relations to F(Δ, μ) (for each `ps`-marked x and positive y composed before it, y ⊗ x inverted, saturated), and prove them sound in every model. Take the saturated quotient as the (COH-cert) presentation, which is sound by Theorem U1.1's argument, since `ord`/`iord` quantify over all inner letters. Then the kept clauses become derived too, except (OP-ps_S′).

**What would overturn this.** A derived clause whose per-clause lemma fails in F(Δ, μ_γ). That would move it back to the kept list.

## 11. Split marks leave the kernel (2026-12-14, ledger S48)

*Thread "Decide whether split marks belong in the kernel". Full analysis: `archive/split-marks-review.md`.*

**Question (Anthony).** Taking the big-picture description of the project, would `lsplit` and `rsplit` obviously be included?

**Options.** A: keep both as object marks. B: drop them, keep `iord` and `ord`. C: one mark for the whole family of composite-crossing laws. D: general user-declared equational marks. Worked examples and the comparison table are in `archive/split-marks-review.md` §4.

**Facts that decide.**
- §9.3's premise is false in general. Over V there are infinitely many independent visible admissible laws (r9 Response 3, S_{d,p}), not laws of T₁₂, and r9 Response 2 shows T₁₂ lacks the degree-5 composite splits. The two degree-4 splits are T₁₂'s, not canonical.
- D cannot be checked: admissibility is undecidable (r8) and not closed under unions (r9 Response 4).
- `ord` is canonical (its quotient is 𝔉, it recovers two-tier L, it is what 𝒦's objects satisfy), and `iord` is the pseudo step. Nothing outside the split infrastructure needed the splits, except Example (a) of spec §3.6, where `iord` now does the job.
- The researcher answer free-model-invertibility r3 (verified 2026-12-14) adds that both splits buy exactly one more degree of exactness for the Gray invertibility test, and no setting is exact in degree 6.

**Decision: B.** Acceptance reads V and the `ord` marks. (INN-fac_S) and the split branch of (OP-inv_S′)(iii) are removed. The mixed-`ord` device keeps the split instances landing in `ord` objects (§1.9's filter, landing function "is `ord`"). Agda: `Uniform/NoSplitMarks.agda`, `Uniform/ObjectMarks.agda` without the two atoms. C is an open question, not a rejected option. Adding a mark later only adds hypotheses (S48(a), `archive/conjectures/answered/inner-split-family-2026-12-14.md`).

**What would overturn this.** A development or a named class of objects that needs a split hypothesis that `iord` or `ord` cannot replace. With S48(a) answered positively, that would bring in option C, not A.

## 12. One split mark (2026-12-14, ledger S48(a))

The question §11 left open was answered: V + Split, the whole family of composite-crossing laws at every inner cut and degree, is admissible and decidable, and its algebras are those whose interchangers are functorial in each variable (`archive/conjectures/answered/inner-split-family-2026-12-14.md`, verified). By the comparison in `archive/split-marks-review.md` §7, option C is adopted. The kernel has one equational mark `split` besides `ord`. It is canonical (the whole family, self-dual under D_all), it describes objects whose inner interchange is as structured as the ambient outer one, and it is strictly weaker than `ord` for every consequence of the split laws, so standard 4 takes it. The two separate marks of §1.8 stay removed. Spec §2.3, §3.6; Agda `Uniform/SplitMark.agda`. Open: S48(c), (d), (e).

**S48(d), the per-object procedure.** The answer's §10 says its charge invariant covers every subfamily of Split, and that for an effective selection of schemas the finite equation enumeration of §7.2 stays effective. V + Split(Δ) is such a selection. Its generating instances are the split schema instances I_d(U, V) whose own crossing lands in a `split` or `ord` object; the landing object is the 0-boundary of the operands, so membership is decidable at every degree. Their 0-whiskerings out of the hom are not listed separately: §7.3 step 5 applies every listed instance under all fixed actions and prefixes and suffixes, which supplies them. *(Revised 2026-12-14 after the independent check below. The first version filtered the whiskering closure by §1.9's factorization test, which would need the all-degree naturality of I_d, checked only at degree 4.)* The equality algorithm (§7.3) and the reachability search (§8) use only that the listed replacements are equalities of the theory and that every derivation step is a listed replacement in context. Both hold for the filtered list. So V + Split(Δ) is decidable. Independently checked, below.

**S48(c), the limit clause (decided 2026-12-14, final revision the same day).** Under the bare instance reading of `split`, limits of `split` objects are not `split` (the lax arrow object fails). Readings tried, in order: ObsSplit (verified; closure known only for graph-indexed limits), ObsSplit⁺ (refuted: `ord` does not imply it), P = `ord` ∨ H (verified, but global). The adopted reading is ParObsSplit: Split pairs observed by postwhiskerings and cut-0 principals are equal whenever parallel (local-marks-lax-limits answer, verified). It is local, implies the instance reading, which is all the kernel uses, is implied by `ord`, holds at every V + Split object, and is closed under every genuine finite lax limit. It contains P, so it is at least as general. So (O-lim) covers `split` for every limit. Details: `object-marks.md` §10 (fifth decision).

**What would overturn this.** A defect in the answer's charge argument, or in the per-object filter (S48(d)). Either sends the kernel back to §11 (option B).

**Independent check of S48(d) (REV, 2026-12-14): pass, with one simplification.** Checked against `archive/conjectures/answered/inner-split-family-2026-12-14.md` §§5–8 and §10.
- *Admissibility of the subfamily.* §10 of the answer: the charge table works with any split schemas omitted, since existing equations still preserve charge, and fewer replacements keep the directedness invariant. The steps that depend on the family use only charge conservation and positivity: §5 (guards add nothing, because tests have positive charge), §6 (windows), §7.1 (argument bounds) and §8 (reachability vertices). All of these hold for any subset of ground split instances on Γ, schema-closed or not. Requirement 4 holds because every split is true in the Gray and strict quotients. Substitution (requirement 5) holds in §1.9's mark-respecting form, since the landing object goes to an object with at least its marks.
- *Decidability.* §7.3 step 5 builds the edge set from "the actual defining equation instances in this list, in both directions and under all allowed fixed actions and chronological prefixes and suffixes". Completeness (any derivation is a path) uses only that each derivation step is a listed instance in context. So the filter can be applied to the **schema instance itself**: keep a split instance I_d(U, V) iff its own crossing lands in a `split` or `ord` object. Its whiskerings out of the hom, and every other context, are then supplied by step 5's contexts. This is decidable, because the landing object is part of the instance's data (the 0-boundary of its operands), at every degree. So V + Split(Δ) has decidable equality and reachability, uniformly in Γ, the degree and the marking.
- *Simplification.* The sentence "Membership is decidable by the same test as §1.9: does the crossing's operand pair factor through a hom 𝒦(aᵢ, aⱼ) … followed by a whiskering?" is not needed, and as stated it would need more than is checked. §1.9's test is correct "in the theory" because of the degree-4 naturality ι(fF, fG) = f ι(F, G) (`Join/SepAlgebra.agda`). The analogue for every inner square I_d at every cut is not checked anywhere. Filtering on the instance's own landing object and letting §7.3's contexts generate the closure avoids that lemma. The two descriptions give the same congruence.
- *Scope.* The theory contains split instances at `ord` objects, but not `ord`'s inner identities. The charge invariant would not survive those identities, since a proper letter has positive charge. They act through (COH-ord), as in §1.9's "decision device". If a later rule computes in V + Split(Δ) together with the inner identities at `ord` objects, that combination needs its own decidability argument.
- *Inherited caveat.* The answer was verified at construction level (read against [P], [r5], [r9]; script re-run), not re-derived line by line. This check inherits that.

**S48(d): closed at argument level.** The simplification is adopted in the paragraph above and in spec §2.3. The scope point is E15(a): the exact mixed-`ord` row of spec §2.3 is exactly that combination; the kernel uses the sound sub-procedure there (`ord` counted as `split`), so no current rule depends on it.

**The combination in E15(a) reduces to one more parameter (2026-12-14, thread "Take over orphaned invertibility and colimit items") [corrected 2026-12-14 after the free-model r5 answer, Part C].** Let O_ord and O_split be the `ord` and `split` objects of Δ (disjoint). Read /O_ord in the **saturated** sense, which is the kernel's semantics of `ord` (spec §3.6; `archive/ord-recovers-two-tier.md` §7): every contextual inner letter landing in an `ord` object is an identity, on every input, including inverse-generated ones. Then F_{V+Split(O_split ∪ O_ord)}(Δ, μ)/O_ord = F_{V+Split(O_split)}(Δ, μ)/O_ord.
- *Proof.* A split instance whose crossing lands in an `ord` object a equates two composites of contextual inner letters landing in a, whatever its arguments are. Under saturated selection all of them are identities, so the instance already holds. ∎
- *Correction.* The first version of this paragraph used the original-only quotient (kill only letters with original lower arguments) and claimed the same. **That is false** once `inv` generators are inverted. A universal split law also applies to arguments such as AA⁻ and to new inverse arguments, and its instances there need not have identity-valued letters in the original-only quotient. r5 Part C §1 gives a degree-5 W on ΣD² ∨ ΣD² that changes from non-invertible to invertible. The kernel never used the original-only form, so no rule changes.
- *Consequence.* The combination REV's check flagged is no new kind of theory. The exact F_m test is the question of `archive/conjectures/answered/free-model-invertibility-r4-2026-12-14.md`, equality and invertibility in F_T(Γ)[M⁻¹, O_inv]/O_triv, with T = V + Split(O_split) in place of V: one more parameter, a set O_split of objects disjoint from O_triv at which the split instances hold. That parameter is exactly S48(e)'s O_split. So E15(a)'s combination and S48(e) are one question, and the next free-model round asks it as one general prompt (standard 11), after r4's answer is in.
- *What does not transfer.* The charge invariant of the inner-split answer does not survive /O_ord (REV's scope point: proper letters have positive charge). So decidability of F_m is not inherited from V + Split(Δ). The reduction removes the split instances at `ord` objects but leaves the inner identities, which are the hard part of E15(a) and of r4.
