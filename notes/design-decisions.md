# Design decisions: the lax side-condition theory and context checking

*Owner: thread "Choose lax core and context-check designs" (DSGN). Written 2026-11-20. Ledger rows E12, B25 and (§3) D7.*

## 0. How these choices are made

These two questions stopped being research questions when the latest answers came back:
- lax interchange: there is no initial theory over P, not even a weakly initial one, and there are infinitely many independent laws (r7, (K54)–(K57));
- context checking: homotopicality of finite polygraphs is undecidable, co-r.e.-complete already on positive 3-polygraphs (HPOL r4).

Neither result picks a design, so the choice is made here, under the project standards:
- every coherent option is described, with worked examples of what it derives and what it rules out;
- the options are compared on decidability of type checking, the CaTT rule aesthetic, no universes and no definitional equalities;
- proved facts decide. Where they leave a tie, the most general option wins (standard 4).
- A claim that is still open is not held against the option that needs it. It gets a proof attempt here, and an outbox question if the attempt stalls.

Each decision ends with what would overturn it.

---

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
4. Steps 1–3 make reachability decidable. This abstract step is machine-checked in `src/CaTTExp/Join/BoundedReach.agda` (`Reach.Bounded.reach?`, no postulates). ∎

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
4. Steps 1–3 satisfy the hypotheses of `Reach.Bounded.reach?` (`src/CaTTExp/Join/BoundedReach.agda`), so reachability is decidable. ∎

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

---

## 2. Context checking: homotopicality of bases

### 2.1 Where homotopicality entered

The weighted-limit line concluded that "the right hypothesis of the weighted-limit rule is homotopical (Free(Γ) ≃ F_n(Γ))" (`limits-metatheory.md` §9.3). The finite-presentation theorems for totals (B14: `conjectures/answered/fibration-presentations-characterization-r4-2026-11-20.md` items 3–5, 10, 12, 13, 16) assume a homotopical base. The evidence for the hypothesis was item 8: over the bubble σ : 1_x ⇒ 1_x the strict base is F(σ) = B²ℕ, which groupoidifies to K(ℤ,2), so even the terminal weight has no finite presentation.

### 2.2 Facts

- Bubble-free is necessary in every dimension (Theorem N). In dimension 2 it is also sufficient, but **bubble-freeness is itself undecidable for 2-polygraphs** (`answered/homotopy-polygraphs-2026-11-19.md` item 3). So "bubble-free 2-skeleton" is an exact criterion but not a decidable one.
- In dimension 3 bubble-freeness is not sufficient: the positive 3-polygraph A : α₀g ⇛ α₁g, B : gβ₀ ⇛ gβ₁ has a circle fibre.
- Homotopicality is co-r.e.-complete on positive 3-polygraphs (HPOL r4). So **no sound and complete r.e. certificate system for homotopicality exists**. Any witness system certifies a strictly smaller r.e. class, and no extension of it can close the gap.
- Decidable sufficient classes are known: pasting contexts and their Gray tensors; graphs (all 1-polygraphs, loops allowed); positive 2-polygraphs (Chanavat Cor. 3.39); the partition test; positive-to-one polygraphs and their duals; positive 3-polygraphs without matching idle overlaps (RC r6 Response 5); orientals of finite semisimplicial sets (Chanavat Thm 3.35); typing into a fixed finite catalogue of certified templates. All of these except the catalogue are closed under suspension.

### 2.3 The options

**C1. Pasting contexts only.** Decidable and homotopical.
- Rules out: equalizers (the parallel pair x ⇉ y is not a pasting context), pullbacks (the cospan x → z ← y), loops, and every 2-dimensional base that is not a pasting diagram. Too narrow for ordinary mathematics.

**C2. A fixed decidable class.** Take the union of the §2.2 classes.
- Derives: limits over graphs (equalizers, pullbacks, loops), over positive 2-computads such as μ : a·a ⇒ a, and over orientals.
- Rules out: correctly, the bubble and the RC r6 3-polygraph. Wrongly, every homotopical base outside the class. By the co-r.e.-completeness result, no decidable class can avoid this.
- Pitfall: an "exact" test such as bubble-freeness is undecidable in dimension 2 and unsound in dimension 3. The RC r6 polygraph is positive and bubble-free but not homotopical, so a bubble-freeness test would accept it.

**C3. Explicit witnesses.** An inductive judgement Γ ⊢hpol in the style of ⊢ps. Its base rules are the §2.2 classes and its closure rules are proved closure theorems: suspension; adjoining 1-generators in dimension 2; adjoining fresh globes along two vertices (fibration r2, vertex-attachment lemma).
- Checking is decidable when the derivation is given or syntax-directed. The rules fit the CaTT aesthetic.
- Necessarily incomplete (§2.2), but extensible as closure theorems arrive.

**C4. Read bases weakly, and check nothing.** A CaTT diagram over Γ is a context morphism out of Γ, which is a functor out of the free *weak* ω-category Free(Γ), never out of F(Γ). Interpret every base as Free(Γ). Homotopicality is then not a premise of any kernel rule.
- Derives: limits over every finite context, including the bubble and the RC r6 polygraph, with their weak meaning. Over a homotopical base this meaning agrees with the strict one.
- Rules out: nothing a CaTT diagram can express. A functor out of the strict F(σ) = B²ℕ is not expressible in CaTT anyway.
- Decidable: there is no check to decide. Weight presentations still carry their certificates (B14), and those are checked as before.
- Item 8 does not apply: over Free(σ) the total of the terminal weight is Free(σ) itself, presented by σ.

### 2.4 Worked examples

| Base | C1 | C2 | C3 | C4 |
|---|---|---|---|---|
| parallel pair x ⇉ y (equalizers) | rejected | accepted (graph) | accepted (graph axiom) | accepted; fast path |
| μ : a·a ⇒ a on a loop a | rejected | accepted (positive 2-polygraph) | accepted | accepted; fast path |
| bubble σ : 1_x ⇒ 1_x | rejected | rejected | rejected | accepted; weak meaning, over a resolution |
| RC r6: A : α₀g ⇛ α₁g, B : gβ₀ ⇛ gβ₁ | rejected | rejected by the no-matching test (the overlap on g matches); a bubble-freeness test would wrongly accept | rejected unless some closure rule covers it | accepted, over a resolution |
| HPOL r4 semi-Thue family G(T,w,v) | rejected | rejected | homotopical members are accepted only by a lucky closure derivation, and no r.e. system accepts all of them | accepted, over a resolution |

### 2.5 Proposition W (finite presentations over arbitrary bases)

C4 needs the B14 theorems for bases Free(Γ) with Γ arbitrary.

**Proposition W.** Let Γ be any finite n-polygraph, and T : Free(Γ) → ω a coherent weight with values Free(Π_b)[W_b⁻¹], dim Π_b ≤ m. Then ∫T has a finite marked presentation of dimension ≤ n + m.

*Proof attempt.*
1. **Resolution of the base.** Free(Γ) is an iterated homotopy pushout of globes along their boundaries. That holds by definition of Free, not by homotopicality. Run the bounded-model calculus of `answered/fibration-presentations-characterization-r2-2026-11-19.md` §2 on it: homotopy pushouts give dimension max{b, c, a+1}, and globe attachments keep dimension. This gives a finite complicial model K of dimension ≤ n. The conversion L_n (same answer, §2.3) gives a finite polygraph Γ′ that is **homotopical** (oriental of a semisimplicial set, Chanavat Thm 3.35), of dimension ≤ n, and a finite set W′ of its generators with Free(Γ′)[W′⁻¹] ≃ Free(Γ).
2. **Pull back and present.** Let ℓ : F(Γ′) → Free(Γ) be the localisation. Then T∘ℓ is a coherent weight over the homotopical base Γ′. Item 13 (the uniform presentation Ω) gives (Ω′, S′) with Free(Ω′)[S′⁻¹] ≃ ∫(T∘ℓ) and dim Ω′ ≤ n + m.
3. **Localise the total.** Let Ŵ be the cartesian-marked generators z_{w,x} of Ω′ for w ∈ W′ and x a source-fibre vertex. These are the lifts of W′. By Lemma Loc-total below, ∫T ≃ ∫(T∘ℓ)[Ŵ⁻¹] = Free(Ω′)[(S′ ∪ Ŵ)⁻¹]. Localising does not add generators, so the dimension stays ≤ n + m. ∎ (modulo Lemma Loc-total)

**Lemma Loc-total** (remaining step). For B an (∞,ω)-category, S a set of cells, ℓ : B → B[S⁻¹] and T : B[S⁻¹] → ω, the map ∫(T∘ℓ) → ∫T exhibits ∫T as the localisation of ∫(T∘ℓ) at the cartesian lifts of S.

*Attempt.*
- B[S⁻¹] is the pushout of B along marked trivialisations ∐ D_{k+1}^t → ∐ D_k^♭ (Loubaton Def. 3.2.1.6, Prop. 3.2.1.7; (Loc), `limits-metatheory.md` §9.2).
- Pullback along the left cartesian fibration ∫T → B[S⁻¹]^♯ preserves colimits (Loubaton Thm 3.2.3.15, as in item 3). This must be used in its marked form, for the marked trivialisation; that check in Loubaton is still to be done.
- So ∫T is the pushout of ∫(T∘ℓ) along the totals over the trivialisations, and it remains to show that the total over D_{k+1}^t → D_k^♭ is the localisation at the lifts of the top cell.
- Over a globe, the weight is determined by a k-cell of ω whose top part is invertible. Its total over D_{k+1} is a Gray cylinder on the fibre, and inverting the lifted top cell gives the total over D_k^♭ by item 2 (tensor-localisation). Item 2 is stated for X[S⁻¹] ⊗ I. The globe case needs it for D_k ⊗ fibre, which is the same lemma with the factors exchanged.

This last step was posed as Question 3 of the fibration-presentations r4 prompt. **Proved 2026-11-20** (`conjectures/answered/fibration-presentations-characterization-r4-2026-11-20.md`, Response 1, verified). The globe case D_k → D_{k−1} follows from the suspension classification and the tensor-localisation lemma, and the general case from a homotopy pushout of globe trivialisations with Loubaton's pullback–colimit theorem. Steps 1–3 are confirmed, so Proposition W holds unconditionally.

**Effectiveness.** The resolution (Γ′, W′) is found by a terminating search, because a resolution always exists. A finite equivalence certificate (item 15) is checkable. So the kernel can accept any finite base. The certificate becomes trivial (Γ′ = Γ, W′ = ∅) exactly when Γ carries a ⊢hpol derivation. That is C3's role under C4: an optimisation that keeps presentations small, never a gate.

### 2.6 Machine check: what the encoded rules actually require

`src/CaTTExp/Lim/WeakBase.agda` (type-checked locally, Agda 2.6.3, no postulates):
- Mikhail's cone recognition rules, with both the printed and the strict linearity test, **accept the lax cone over the bubble** σ : 1_x ⇒ 1_x. Its projection over σ is p_σ : ρ⁻¹_q ⇛ ρ⁻¹_q ; (q ▷ σ), where ρ⁻¹_q is the cone cell over the coherence 1_x. So the encoded rules accept a cone over a non-homotopical base, and nothing in them requires homotopicality. That is one instance, not a general theorem, and these rules are known to be permissive (Defects D5). An independent reviewer checked that the recognisers reject the reversed orientation and the σ-free cell.
- The **specified** cone construction `coneC` (the repaired rule, `Repaired.agda`) is undefined on the bubble. It is also undefined on the well-formed positive base μ : a·a ⇒ a, which is homotopical by Chanavat Cor. 3.39 (a prose citation, not machine-checked). The reason is that `projTy` (Repaired.agda) only handles generators of dimension ≤ 2 whose boundaries are variables. So the restriction in the encoded repaired rule is "variable boundaries and dimension ≤ 2", not homotopicality. The Agda checks the two instances; the general statement is read off `projTy`.
- Extending `coneC` to term boundaries is the cone-over-coherences problem N^cone (B5, CONE). That problem, not homotopicality, is what the limit rules depend on. It is dimension 1 proved, dimension 2 from RC(2). This finding goes to CONE and LIM-F.

### 2.7 Decision

**Bases are read weakly (C4). No kernel rule checks homotopicality. Homotopicality enters only as the optional certified judgement ⊢hpol (C3, with the decidable §2.2 classes as base rules). Its only effect is to let a weight presentation use the base itself instead of a resolution.**

Reasons:
1. **It removes an unfixable incompleteness.** Every option that checks homotopicality (C1–C3) rejects homotopical bases, and the co-r.e.-completeness result shows that no extension can close that gap. C4 accepts every base.
2. **It matches what CaTT diagrams mean.** Diagrams are maps out of Free(Γ). The strict-base reading behind §9.3 came from the bubble example read through F(σ), which CaTT cannot express.
3. **It is the most general option** (standard 4), it is decidable (nothing to decide), and it adds no rule forms. ⊢hpol is an inductive judgement in the style of ⊢ps, and it sits off the critical path.
4. **What it needs is already owned or posed.** Lemma Loc-total (§2.5) is posed. N^cone (§2.6) is owned by CONE and the RC line.

**What would overturn this.** A counterexample to Proposition W, meaning a weight over a non-homotopical base with no finite presentation. Then the fallback is C3 as a gate for presentation-based weights only, with C4 kept for everything else.

**Open items.**
- ~~Lemma Loc-total.~~ Proved 2026-11-20 (fibration r4 Response 1, verified); Proposition W is unconditional.
- Extend `coneC` to term boundaries (N^cone). Owner CONE/LIM-F, notified.
- Encode ⊢hpol with the §2.2 base classes. Owner DSGN (Loc-total is now proved). **Started 2026-11-20:** `src/CaTTExp/Lim/Hpol.agda` decides the first base rule, positive path 2-polygraphs: objects, 1-cells between objects, and 2-cells between nonempty composites of 1-cell variables. Their homotopicality is cited from Chanavat Cor. 3.39, not formalised. It accepts the parallel pair and μ : a·a ⇒ a, and rejects the bubble. Still to add: pasting contexts, orientals, positive-to-one, the no-matching positive 3-polygraphs, top weight ≤ 2, and closure under suspension. The homotopy-polygraphs r5 answer adds decidable classes: finite strict cells with abelian tests, top weight ≤ 2 in any dimension, and one-resource semaphores.
- B24 (HPOL) is no longer on the critical path of any kernel rule. It remains a research item, and its decidable classes (r5 Q3) feed ⊢hpol.

---

## 3. Closed structure: which rules the kernel takes

*Added 2026-11-20 by the thread "Add Gray biclosed rules to the core" (GBIC), after the verified r3 answer (`conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`). Ledger row D7.*

### 3.1 The options

**G1. Representable factors only.** Keep (lhom) of `internal-hom.md` §5.1 and the B ⊗ Θ rule of `closed-structure.md` E.2 as primitives.
- Derives: B ⊗ ⟦Θ⟧ and [Θ, C] for representable Θ, lax transformations between arbitrary functors (E.4).
- Rules out: B ⊗ C and Fun^lax(C, D) for arbitrary C. Lax-functor-category currying with both factors arbitrary is not expressible.

**G2. The r3 templates.** ⊗, \ and / are type formers. Pairing, the two evaluations, probe pairing and the point are corollas. Currying c and its comparison ε are cut templates at every ball dimension, and there is a directed-cut template (`closed-structure.md` F.7.4).
- Derives: everything G1 derives (as derived rules, F.7.4 item 5), plus B ⊗ C, C\D = Fun^lax(C, D) and D/C = Fun^oplax(C, D) for arbitrary objects, with every currying equivalence and probe absorption.
- Rules out: reverse cells (orientation is inherited from hypotheses), and the unsound all-levels bijection of E.1 (time slots never move past a bound object).
- Decidable: yes (Lemma GB-dec). Exact: initial over the lax-grid model (Response 2). The kernel's extensions (element generators, probe bound arguments, the L core as probe base) are covered by the in-house Lemma GB-ext, whose independent check is D7c.

**G3. A uniform contractibility test on Gray pasting types,** in Mimram's CCCaTT style. Here every sequent passing one structural test would get a coherence.
- Status: no such test is known. Response 1 of r3 shows that a test justified by inhabitation in every model is unsound for the free theory: a goal can hold in every ambient model and still have no map in the free theory. Per standard 1 that only rules out tests of that kind. A uniform test that is generative, not modelwise, is not excluded. Any such test would have to derive exactly G2's cells, since G2 is exact.

### 3.2 Worked examples

(a) **Fun^lax(C, D) for C = the walking span.** G1 has no object for it. G2 gives C\D, with evaluation (C, C\D ▸ D). A lax transformation α between F, G : B → C\D is (B, ⟦D¹⟧ ▸ C\D), which corresponds by the left row to (C, B, ⟦D¹⟧ ▸ D).

(b) **The walking square.** In context (h : (Q, X ▸ Z)), G2 admits no template whose goal is the reverse of a square at a time slot. Specializing X = ⟦D⁰⟧, Z = Q and h = the unit would give a reverse square in Q, which does not exist. G1 and G2 agree here.

(c) **The naive bijection.** (B ⊗ C, ⟦D¹⟧ ▸ D) against (B, ⟦D¹⟧ ▸ C\D)? G2 does not relate them, because the left row keeps the time slot after C, which is (C, B, ⟦D¹⟧ ▸ D). This matches E.1's counterexample at B = C = D¹.

### 3.3 Decision

**The kernel takes G2. (lhom) and the B ⊗ Θ rule become derived rules.**

Reasons:
1. G2 strictly extends G1, and everything G1 derives is a derived rule of G2.
2. G2 is decidable and exact, and its rule classes are those of `coh`: generic contexts, template recognition and invertible witnesses. There are no universes and no definitional equations (standard 5).
3. G3 has no candidate test. Any candidate must reproduce G2, so G2 is the reference it would be measured against.

**What would overturn this.**
- A counterexample to Lemma GB-ext. The kernel would then keep G2 for data-sorted signatures and treat element variables through G1's rules.
- A uniform generative test (G3) that is decidable. It would replace the template list, with G2 as its specification.

**Open items.** D7c (an independent check of Lemma GB-ext), and D7d (Agda, `src/CaTTExp/Gray/Biclosed/`), owned by GBIC.

---

## 4. Free objects and probes: rule GB-shape

*Superseded 2026-12-14 by §10 (one sort): the probe sort is identified with chapter 7's free objects, and GB-shape is retired. This section is kept as the record of the two-sort design.*

*Added 2026-11-21 by the thread "Write the consolidated system spec" (SPEC), at the coordinator's request after `ordinary-math.md` §6.5.2 (FSET, PR #361). Ledger rows S13 and F8a.*

### 4.1 The gap

The kernel has two kinds of "shape object", and no rule relates them.
- **Free objects** (chapter 7, `free-objects.md`; written ⟦Θ⟧♭ here and in `ordinary-math.md` §6.5.2, ⟦Θ⟧ in `spec/07`). They are data objects. Maps ⟦Θ⟧♭ → C are Θ-shaped diagrams of elements of C, by LIFT. ⊤ ≃ ⟦D⁰⟧♭, and an element of C is a map ⊤ → C (chapter 6).
- **Probes** (chapter 8, `closed-structure.md` F.7.4; written ⟦Θ⟧). They are the probe sort of the multimap judgment. A point of C is a nullary multimap ( ▸ C), and (⟦Θ⟧ ▸ C) is a probe diagram. The unit row makes (L, ⟦D⁰⟧, R ▸ Z) ≃ (L, R ▸ Z), so a point is also (⟦D⁰⟧ ▸ C).

The graded countermodel 𝒢 of `ordinary-math.md` Theorem 6.4 (a) satisfies every current rule. In 𝒢, elements ⊤ → C are families of points of every component C_n, while points ( ▸ C) are points of C₀ alone. So no comparison between elements and points is derivable, in either direction.

### 4.2 Audit: where the notes and spec identify the two silently

Each place below is true with GB-shape. Without it, the statement is unsupported.

| Place | What it identifies | Effect without GB-shape |
|---|---|---|
| `internal-hom.md` §5.1, "Status 2026-11-20: derived" | (lhom) is stated for Δ ⊳ C = maps out of the free object ⟦Δ⟧♭. The derived rule C/⟦Θ⟧ is about probe multimaps (⟦Δ⟧ ▸ –). "Nothing in this section changes meaning" equates the two. | The derived rule gives (lhom-Λ/♭) for probe Δ only. The data form, including the D⁰ check "points of [Θ, C] are Θ-diagrams", is not derived. The same applies to §5.2–5.6, which use Δ ⊳ –. |
| `closed-structure.md` E.2, "Status 2026-11-20"; `spec/08` §8.4 (B ⊗ ⟦Θ⟧) | E.2's B ⊗ Θ took Θ as a shape of data diagrams. F.7.4 item 5 reads it as B ⊗ ⟦Θ⟧ with a probe. | E.2's rule is derived for the probe reading only. Its consistency clause (B = ⟦Δ⟧) holds inside the probe sort only. |
| `spec/06` §6.5 table, "lax cotensor [⟦Θ⟧, C]: lim over Θ of the constant diagram"; `spec/08` §8.4, "[Θ, C] := C/⟦Θ⟧" | Two definitions of the lax cotensor: a limit whose maps in are data diagrams, and a residual whose maps in are probe multimaps. | Two objects, with no derivable comparison between them. |
| `spec/07` §7.3, "Why A1 is the primitive"; ledger S10; `free-objects.md` §4.4 update | It says chapter 8's probes ⟦Δ⟧ "use A1's form", i.e. that they are free objects. | False as stated. The A1 choice still stands on the pushout argument alone, which does not use probes. |
| `spec/08` §8.1, "(⟦Δ⟧ ▸ C) is a Δ-shaped diagram in C" | Probe diagrams and chapter 7's diagrams Diag(Δ, C). | Probe diagrams only. Globular probes ⟦Dᵏ⟧ in a time slot are ambient k-cells (the time-slot reading of §8.1), but a time slot needs a data input beside it, so this does not reach the nullary case. |
| `spec/09` §9.6 | Presents GB-shape and L-× as "added". | They are proposals (ledger F8a, F8b). |

Places checked and found consistent: chapter 6's elements, hom objects and T-hom (all about ⊤ → C); chapter 9's G, DJ, dcoh_S (elements ⊤ → –); chapter 8's rows, conservativity and dualities (probe sort only); `design-decisions.md` §3.2 (b) (probe sort only); the Agda `Gray/Biclosed` modules (probe sort only, plus the weakening row in `FunSets.agda`, which assumes GB-shape at D⁰).

### 4.3 The options

**K0. Status quo.** Two notions of element and of shape diagram, related by nothing.
- Derives: what the current rules derive, read with the corrections of §4.2.
- Rules out: projections out of ⊗, weakening, and every bridge in §4.2 (Theorem 6.4 (a)).

**K1. GB-shape at D⁰ only (weakening).** The corolla ι_{D⁰} : (⟦D⁰⟧ ▸ ⊤) and the row "⊤ at slot i": H = (L, ⊤, R ▸ Z), B = (L, ⟦D⁰⟧, R ▸ Z), r(x) = x ∘ᵢ ι_{D⁰}.
- Derives: elements = points, since (⊤ ▸ C) ≃ (⟦D⁰⟧ ▸ C) ≃ ( ▸ C). Projections out of ⊗ and the comparison κ (`ordinary-math.md` §6.5.2 (ii)).
- Derives at globes: an ambient k-cell between elements e, e′ : ⊤ → C is (⊤, ⟦Dᵏ⟧ ▸ C) by the time-slot reading. The ⊤ row followed by the unit row turns it into (⟦Dᵏ⟧ ▸ C). So probe globes are cells between elements.
- Not known: whether (⟦Θ⟧ ▸ C) ≃ maps ⟦Θ⟧♭ → C for non-globular Θ. That would need probes to decompose along the pasting of Θ, and no current rule glues probes (§4.5).

**K2. GB-shape at every pasting shape Θ** (`ordinary-math.md` §6.5.2 (ii)). The corolla ι_Θ : (⟦Θ⟧ ▸ ⟦Θ⟧♭) and the row "shape at slot i": H = (L, ⟦Θ⟧♭, R ▸ Z), B = (L, ⟦Θ⟧, R ▸ Z), r(x) = x ∘ᵢ ι_Θ.
- Derives: everything K1 derives, and maps ⟦Θ⟧♭ → C ≃ (⟦Θ⟧ ▸ C) for every Θ. So every bridge of §4.2 holds.

**K3. One sort: identify ⟦Θ⟧♭ with ⟦Θ⟧ as a single object.**
- Rejected. The sort discipline (`spec/08` §8.1) is what makes the biclosed rules conservative over L (§8.5, GB-ext step 4). If probes are data objects, an object variable in an output position can be a probe. A row's output can then feed a pure judgment, and conservativity over L is lost.

### 4.4 Worked examples

1. **An element as a point.** For e : ⊤ → C, its point ( ▸ C).
   - K0: no term.
   - K1, K2: the c of the ⊤ row applied to e, then the unit row.
2. **An arrow between elements as a probe 1-cell.** A 2-cell θ : e ⇒ e′ between elements, as (⟦D¹⟧ ▸ C).
   - K0: no term.
   - K1, K2: θ is (⊤, ⟦D¹⟧ ▸ C) by the time-slot reading. The ⊤ row at slot 0 gives (⟦D⁰⟧, ⟦D¹⟧ ▸ C), and the unit row gives (⟦D¹⟧ ▸ C).
3. **A composable pair.** Θ = (x → y → z), i.e. D¹ ∨ D¹. A pair of composable arrows of elements is a map ⟦Θ⟧♭ → C (chapter 7). The lax cotensor C/⟦Θ⟧ of chapter 8 classifies probe diagrams (⟦Θ⟧ ▸ C).
   - K2: the shape row at Θ identifies the two.
   - K1: each arrow transfers by example 2. Gluing the two at y as a probe diagram needs a pasting rule for probes, which the kernel does not have.
   - K0: no transfer.
4. **The two lax cotensors** (§4.2, third row). lim_Θ(const C) represents maps ⟦Θ⟧♭ → –. C/⟦Θ⟧ represents (⟦Θ⟧ ▸ –) at the probe slot.
   - K2: both represent the same functor through the shape row, so they are equivalent by the uniqueness of representing objects (GB-cut at n = 1).
   - K0, K1: no derivable comparison, except at globes in K1.
5. **Projections out of ⊗.** (A, W ▸ A).
   - K1, K2: w₁(1_A) ∘₁ !_W (`ordinary-math.md` §6.5.2 (ii)).
   - K0: not derivable (𝒢).

### 4.5 Comparison

| | K0 | K1 | K2 | K3 |
|---|---|---|---|---|
| Rules added | none | one corolla, one row | one corolla and one row per Θ | sort merge |
| Sound in Cat_ω | yes | yes (⟦D⁰⟧ and ⊤ are both the point) | yes (ι_Θ is the identity of Θ) | yes |
| Conservative over L (`spec/08` §8.5) | yes | yes: data output | yes: data output | **no** |
| Decidable (Lemma GB-dec) | yes | yes: one more template family | yes: one more family, indexed by Θ, bounded by the goal as for the probe-pair row | — |
| Elements = points | no | yes | yes | yes |
| Shape diagrams = probe diagrams | no | globes only (others unknown) | yes | yes |
| Bridges of §4.2 | none | globular instances | all | all |

### 4.6 Verdict (by the evidence)

**K2**, on the evidence so far. Adoption waits on an independent check of the exactness argument for the shape row (GB-ext step 1 with ι_Θ as an element generator; F8a, FSET). Soundness in Cat_ω is proved, and the countermodels 𝒢 and 𝒬 passed their independent check.
- It is the most general option that keeps conservativity (standard 4). K3 loses conservativity, and K0 and K1 derive strictly less.
- Every claim in §4.2 then becomes true as written, so the notes need pointers, not rewrites.
- Its cost over K1 is one template family indexed by Θ, decided by the same matching as the probe-pair row.
- Its soundness is immediate in Cat_ω. Its exactness is at argument level (GB-ext step 1, `ordinary-math.md` §6.5.2 (ii)).

**What would overturn this.**
- That exactness check failing for Θ ≠ D⁰. K1 would then be the choice.
- A proof that K1 derives the shape row at every Θ, for example from a pasting rule for probes. K1 and K2 would then coincide, and K1 is the smaller statement.

### 4.7 Decision (2026-11-21)

**K2 is adopted.** The independent check of the exactness argument passed at argument level (ledger S13).
- By the left and right rows, O(L, ⟦Θ⟧♭, R; Z) ≃ Map(⟦Θ⟧♭, L\Z/R) and O(L, ⟦Θ⟧, R; Z) ≃ O(⟦Θ⟧; L\Z/R). This uses probes as bound arguments (GB-ext (ii)). So the row family is a single locality condition: ⟦Θ⟧♭ represents O(⟦Θ⟧; –) on data through ι_Θ. GB-ext step 1 applies, and Cat_ω is local because ι_Θ = id.
- Steps 3–5 are unchanged. ι_Θ is an element generator, and no profile has a data input with a pure output.

Precisions recorded:
- (a) The check treats ⟦Θ⟧♭ as a data atom. Its identification with chapter 7's free object is sound in Cat_ω. Exactness of the combination with LIFT is outside GB-ext, as for every non-biclosed chapter.
- (b) GB-dcut for this row puts the time slot at a fixed gap of L or R, as for the pair row. The row adds no slot of its own (`spec/08` §8.8).
- (c) Derived: ⟦Δ⟧♭ ⊗ ⟦Θ⟧♭ ≃ ⟦Δ ⊗ Θ⟧♭, by the pair and probe-pair rows. This is true in Cat_ω.

The corrections in §4.2 stand as statements of what needs GB-shape. With K2 adopted, each place there now holds as originally written.

---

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

## 6. How `inv` is decided over the uniform core (2026-12-14, ledger S37(a))

*Thread "Settle the uniform-L mark judgment". Inputs: the verified answer `conjectures/answered/free-model-invertibility-r2-2026-12-03.md` (verification 2026-12-14); `unified-engine.md` §2 (U1); spec §3.3, §3.6, §3.7.*

### 6.1 The question

U1 (`unified-engine.md` §2.1) fixes what `inv` *means* for a coherence: q_μ(c) has a two-sided inverse in F(Δ, μ), where c is the forced value. It does not say how the kernel decides it. Chapter 3 decides it by a list of clauses. The verified r2 answer settles three facts.
- **(F1) At 𝔉, invertibility is decidable and letterwise.** A cell is invertible iff every basis tensor of its top row has a marked positive-dimensional factor.
- **(F2) In every V + S, it is not letterwise.** There is a cell c = h(A, B)·e₁ on a 3-dimensional pasting diagram that becomes invertible, although every path representing c contains the letter h(A, B), and q(h(A, B)) is not invertible.
- **(F3) In every V + S, it is semi-decidable** by certificates: an inverse path and two finite equational derivations in the localized presentation. Whether it is decidable is open.

### 6.2 A consequence: at 𝔉 the clause list is already exact

**Proposition 6.1.** For heads read through 𝔉, the two-tier clauses of §3.3 together with (PART-ord) of §3.6 accept a coherence as `inv` exactly when U1 does. These are the heads accepted by (COH-ord), all of two-tier L, and the 𝔉 row.

*Proof.* Take a coherence with forced value c and Gray image π(c). There are three cases.
- *Coherence case.* π(c) is an identity, its top row is empty, and (COH-inv) fires.
- *Operation case.* π(c) = τ_Γ. Its top row is the sum of the top basis tensors of each hom, each with coefficient 1. These are exactly the top generators g of U(Γ), and each g is the Gray cell of its factors. (OP-inv) asks for g[γ] `inv` for every top g. (INV-fac) gives that exactly when some factor of positive dimension is marked. (INV-obj) covers the tensors whose factors are all of degree 0, which occur only for global 1-cells, where (D3) part 1 applies.
- *Partial case.* (PART-ord) asks for the same per-generator condition on the whiskered Gray generators of π(c). These are the basis tensors of its top row.

In each case the clause condition is the top-row test of (F1), and (F1) says that test is exact. ∎

So readings 1 and 3 of the ambiguity map (§1.2 there) coincide at 𝔉. The only question is V + S without `ord`.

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

---

## 7. Colimits and free objects: primitive heads or INIT instances (2026-12-14)

*Still current, with one refinement (§13, ledger S52): INIT is itself derived from BREP (Proposition B.1 of `binder-representability.md`), so colim := μ(Cocone) and ⟦Γ⟧ := μ(Δ_Γ) are BREP instances. Current statement: spec §6.3, §7.2, §9.3.*

*Thread "Decide colimit and free-object primitives" (T3). Ledger rows S37(e), S37(g), S23. Evidence: `unified-engine.md` §5.3 (Proposition U4.1, Corollary U4.2, Lemmas U4.3 and U4.5) and §5.5.*

### 7.1 The options

**C1. Separate primitives (spec before this decision).** colim, ucocone and couni over coTr_n (spec §6.3); FREE, GEN and LIFT_k (spec §7.2); INIT (spec §9.3).
- Derives: everything below.
- Semantics: couni at every level over a general Γ is sound in the strict model (dual of Theorem A). Its (∞,ω) soundness for general Γ is the dual of B17, which is open. LIFT_k's (∞,ω) soundness rests on C3's open items (C3a, C3b, C3 (I)).

**C2. Covariant formers as INIT instances.** colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), ⟦Γ⟧ := μ(Δ_Γ). ucocone and GEN are the generic model η. couni_n and LIFT_n are INIT's level n (INIT-J1, J2 and the cotensor levels). lim stays the contravariant primitive (REP).
- Derives: the same objects. The universal properties agree at every level by Lemma U4.5 (argument level), with level 0–1 at sketch level (§5.3).
- Semantics: INIT is sound in Cat_ω for every positive context (verified 2026-11-21), and both contexts are positive. So colimits and free objects get (∞,ω) soundness at every level from that one theorem, with no B17 dual and no C3.
- Cost: the user-facing couni with a coTr_n premise becomes a derived rule. Deriving its *syntax* needs the context equivalence between coTr_n(Γ; c)[γ] and the transposed cocone context (S37(e′)). Until that equivalence is written out for all Γ, a level-n cocone transfor is given to the kernel as a model in [⟦Dⁿ⟧, c].

**C3. Everything as a limit.** Initial models as lim of the forgetful diagram over the models (`unified-engine.md` §5.5). Interderivable with INIT on positive contexts (Proposition U4.4), but the premise of its universal property is a coherent natural family over all models, which needs a parametricity principle the kernel does not have. Not a candidate for the kernel's statement; it is the semantic reading of C2.

### 7.2 Worked examples

1. **Pushout of a span B ← A → C, both legs marked.** C1: colim over the span context with couni. C2: μ(X, q_B : B → X, q_C : C → X, q_A : A → X, q_f : q_A ⇒ f ; q_B inv, q_g : q_A ⇒ g ; q_C inv). A map out is a model, i.e. two maps out of B and C with an invertible square, which is the pseudo pushout's universal property. Same object, same level-0 data.
2. **A cocone morphism over an unmarked arrow f : x → y (n = 1).** C1: couni_1 over coTr₁, with m_f : m_x ∗₁ q⁺_f ⇛ q⁻_f ∗₁ (f ∗₀ m_y) unrestricted. C2: a model in [⟦D¹⟧, c], whose q_f transposes to exactly that m_f (Lemma U4.5 step 4). Same data, unrestricted in both.
3. **⟦D¹⟧.** C1: FREE on (x, y, f). C2: μ(X, e_x, e_y : ⊤ → X, e_f : e_x ⇒ e_y), already checked in Agda (`Binder/FreeAsInit`, `d1-tel`, `d1-lift0`).
4. **(∞,ω) soundness of a lax colimit over a 3-dimensional Γ.** C1: open (B17 dual). C2: an instance of the verified INIT theorem.

### 7.3 Decision

**C2.** colim and ⟦Γ⟧ are read as INIT instances. The spec states colim's and FREE's rules as derived forms of INIT. lim stays the one contravariant primitive.

Reasons: C2 removes two head families (P6, P5 of `stated-preferences.md`), it is the most general form (one schema), and it gives soundness at every level from a verified theorem where C1 has open items. The only thing it does not yet give is the derivation of couni's coTr_n *syntax*, which is a convenience form of the same universal property (S37(e′)).

**What would overturn this.** A failure of Lemma U4.5 for some Γ (a cocone datum in coTr_n that is not a model in the cotensor, or the reverse), found while writing out S37(e′). The colimit would then keep its own head at the failing levels.

---

## 8. Contraction at (∞,1)-category targets: rule L-× (2026-12-14)

*Superseded as a primitive (ledger S53): L-× is now derived from the row (×-out) and the gap mark mix(A|W). Current statement: spec §8.1, §8.3, §9.6. This section is kept as the record of the L-× decision.*

*Thread T3. Ledger rows F8, F8a, F8b, F8c. Evidence: `ordinary-math.md` §6.5.2, the verified answer `conjectures/answered/gray-cartesian-local-targets-2026-11-21.md`, and the independent check of Proposition 6.6 recorded in F8b.*

### 8.1 The options

- **X0. No contraction.** Function sets stay the primitive F8 (exp, exp-λ, exp-uni). [A, B] and A\B are then unrelated objects even for sets (Theorem 6.4 (b)), and the diagonal of g : ℕ → ℕ\ℕ is not expressible through A\B.
- **X1. L-set only** (contraction at `trunc 0` targets). Sound outright (Proposition 6.6 (i)). Derives F8 for sets only.
- **X2. L-× at `grpd_2` targets.** The row H = (A × W, S ▸ B) → (A, W, S ▸ B), r(x) = x ∘₀ κ, for `B grpd_2`. Sound at every `grpd_2` target relative to cited theorems (Campion Thm 3.14, Cor. 3.15; Goldthorpe Lemma 3.0.3), maximal (Proposition 6.6 (ii): any target with contraction is `grpd_2`), and it derives F8 for every `grpd_2` B (Proposition 6.5).
- **X3. Contraction at every target.** Unsound: by maximality it would force every target to be `grpd_2`.

### 8.2 Worked examples

1. **Cantor's diagonal** n ↦ g(n)(n) + 1 for g : ℕ → ℕ\ℕ needs ev out of ℕ × (ℕ\ℕ). X0: only through the separate F8 object [ℕ, ℕ], which is not ℕ\ℕ. X1, X2: ev := the L-× cut of e^ℓ.
2. **Functions into a 1-category.** Maps ℕ × W → C for an (∞,1)-category C as multimaps (ℕ, W ▸ C). X1: no. X2: yes.
3. **A directed target.** For B = ⟦D²⟧ (not `grpd_2`), maps D¹ × D¹ → B and D¹ ⊗ D¹ → B differ (the Gray square has a non-invertible 2-cell). X2 does not apply, correctly; X3 would identify them.

### 8.3 Checks

- *Sort discipline and conservativity over L (spec §8.5).* The row's output B is a data object, and its premise is a mark on a data object. No pure judgment is derived through it, so GB-ext step 4 is unaffected.
- *Decidability (Lemma GB-dec).* One more template family, matched on a goal whose first input is a product A × W, and the side condition `B grpd_2` is syntax-directed (chapter 3).
- *Mirror duality (spec §8.7).* × is symmetric and `grpd_2` is preserved by every duality, so the mirror of the row is the row with A and W swapped. The row table stays closed under the mirror.
- *Locality reading.* L-× is locality of `grpd_2` objects at κ (`unified-engine.md` §4.1). In Cat_ω this is not an extra condition: κ-local objects are exactly the (∞,1)-categories (verified answer). The exactness result for G2 (§3) is about the biclosed fragment and is not affected; L-× only adds a sound rule at marked targets.

### 8.4 Decision

**X2: L-× is adopted** as a row of the chapter 8 table. F8 is derived under L for every `grpd_2` target and retires as a primitive there (it keeps its statement under P). F8c (whether K derives F8 by an unrelated route) is moot and closed. X2 is the most general sound option (standard 4) and the only one that derives F8 beyond sets.

**What would overturn this.** A failure of one of the cited theorems (Campion's strong Gray-monoidality of τ_k, or product preservation by τ_k). The row would then be restricted to `trunc 0` targets (X1), whose soundness does not depend on them.

## 9. Cell marks as schemes, entailment derived, object modes forced (2026-12-14, ledger S39)

*Thread "Settle the uniform-L mark judgment". Inputs: `mark-schemes.md` §6–§9 (verified closure answer of 2026-11-25); `unified-engine.md` §2 (U1), §3 (U2), §4 (U3); spec §3.2, §3.9.*

**The question.** S35 answered that invertibility has no principled claim to special treatment, and `mark-schemes.md` §6 concluded by standard 4 that schemes are the general form. Spec §3.9 still says "[proposal]", and the kernel still has a fixed menu of atoms with a hand-written entailment table. There are three parts.

### 9.1 (a) Schemes as the kernel form of cell marks

**Options.**
- (i) Keep the fixed menu `inv`, `ps`, `ps*`.
- (ii) Schemes in the kernel, with Inv, Ps and Grpd_k as built-in instances.

**Comparison** (`mark-schemes.md` §6, updated):
- *Every current judgment.* Both keep them all, since the built-in schemes keep their rules.
- *What (ii) adds.* Towers that (i) cannot declare: one-sided inverses at every level, the property scheme HAdj, full dualizability.
- *Closure.* Under (i) it is per built-in mark. Under (ii) it is per scheme, by a closure certificate (§9.2 there), whose checking is decidable. The built-in closure rules ((COH-inv), (OP-inv), (INV-fac), (DES-inv), (PS-fac), (OBJ-k)) are the built-in schemes' certificates, already proved.
- *Rule classes (standard 5).* The same: ICaTT's inv-intro and destructors, indexed by a scheme, with no equations.

**How (ii) fits U1.** A scheme P is a finite marked context extension over a generic cell. In F(Δ, μ) a P-marked variable adjoins P's ∃-clause cells, which are new generators with their boundaries, just as `inv` adjoins x⁻ and two equations. So (COH) for P reads "the forced value carries a P-tower in F(Δ, μ)". Its clauses are the scheme's closure certificate, together with (S-coh′) for coherence-case heads. U1 needs no new rule form.

**Decision: (ii).** It derives strictly more and loses nothing. Its obligations are listed as owned items (§9.4).

### 9.2 (b) Entailment derived, not tabulated

U3 reads each mark as right orthogonality to a set J_m. Then m ⊑ m′ exactly when J_{m′} lies in the saturation of J_m (`unified-engine.md` Proposition U3.1(3)). **Decision.**
- *The kernel's entailment is defined as this inclusion.* The table of spec §3.2 stays as the list of proved instances:
  - `trunc n ⇒ ord` and `grpd_k ⇒ iord` come from Lemma 2.1 of `object-marks.md` (inner letters have hom-dimension ≥ 2);
  - `ord ⇒ iord, lsplit, rsplit` holds because killing a letter inverts it and makes both sides of a split identities;
  - the remaining entries are the obvious inclusions.
- *User schemes.* P ⊑ Q is accepted only with an **entailment certificate**: recipes building Q's clause cells from a generic P-tower, of the same form as a closure certificate (decidable checking, sound by the greatest postfixed point). Inclusion of saturations is not decidable in general, so the kernel never infers entailment for user schemes.

### 9.3 (c) Object modes as U2's equational marks

*Corrected 2026-12-14 (§11, ledger S48): the premise below, that the visible laws on pasting diagrams are exactly the two splits, holds only for the original catalogue. r9 Response 3 gives infinitely many independent visible admissible laws S_{d,p}. The equational object mode is `ord` alone.*

U2's object marks are exactly those that impose equations on inner letters. On pasting diagrams the laws that change some free object are exactly the two splits (spec §2.3, "visible"). Killing every inner letter (`ord`) is the largest such quotient that stays below 𝔉's requirement 4. **So the equational object modes are a forced finite list:** `lsplit`, `rsplit` and `ord`, generating the lattice none < lsplit, rsplit < both < `ord`. They are not user-extensible: an invisible law changes no free object and so no judgment. `iord` and `grpd_k` are invertibility marks. They act through U1, never through acceptance (U2). `grpd_k` is the scheme Grpd_k. `iord` is a ∀-tower over inner letters of every shape, which no finite scheme names (`mark-schemes.md` §4.1), so it stays a built-in U1 mark.

### 9.4 What remains (owner: this thread)

- ~~Soundness of the generic scheme rules ((S-mark), (S-proj), (S-intro), (S-∀), (S-sub)) is a sketch in `mark-schemes.md` §2. The proof is due.~~ Proved 2026-12-14 (`mark-schemes.md` §9.5, Theorem 9.5): towers are the final coalgebra of a polynomial functor, the rules are its projections, Lambek inverse and reindexing, and certificates are coalgebras. Agda for it joins S35 (d), (f).
- Agda work, S35 (d) and (f):
  - projections on evidence and ∀-clauses;
  - closure certificates as data, with the RInv instance;
  - the entailment certificate.
- ~~(S-coh′) is suspension-stable in uniform L (S35 (e′)).~~ Settled 2026-12-14 (`mark-schemes.md` §9.1, Lemma D): general suspension stability of coherence-case acceptance is false in uniform L (the stationary split (7) suspends to the inner strip), but the generic check only evaluates over disks, where F_V(Dᵐ) is the strict globe, so the check is suspension-stable.

**What would overturn this.** A scheme whose generic rules are unsound for a reason the closure certificate cannot see would send (a) back to (i) plus named extra schemes. The likely place to look is a proof-relevant scheme's projections.

---

## 10. One sort in chapter 8: shapes are free objects (2026-12-14, ledger S40)

*Thread T3 "Decide colimit and free-object primitives". Evidence: `one-sort-closed-structure.md` (§0–§6 comparison, Prop. S40.1; §7.2 repaired exactness; §7.3 independent check).*

### 10.1 The options

- **S0 (two sorts, status quo since 2026-11-21).** Chapter 8's probes ⟦Θ⟧ are a sort of their own; chapter 7's free objects ⟦Θ⟧♭ are data objects; GB-shape (§4, K2) relates them, one rule per shape; context entries obey a sort discipline; Agda has two ⊤ heads.
- **S1 (one sort, keep the multimap judgment).** ⟦Θ⟧ is the free object. Any object may stand in any position. The unit of ⊗ is ⊤ = lim_ε. GB-shape becomes the identity.
- **S2 (no multimap judgment).** Multimaps as maps out of ⊗, rows as INIT/REP instances. Depends on lax functors (S43); not decided here.

### 10.2 What each derives (worked examples)

- *Element versus point.* S0: ⊤ → C and ( ▸ C) are related only through GB-shape at D⁰. S1: the unit row at ⊤ is the identification. Both derive the projection (A, W ▸ A) and κ_{A,W}.
- *Cotensor.* S0: chapter 6's lim_{Θ°}(const C) and C/⟦Θ⟧ agree via GB-shape. S1: they represent the same functor directly.
- *The counterexample to the old step 4.* x : (⟦D⁰⟧ ▸ ⟦D⁰⟧\⟦D¹⟧) is a pure-shaped multimap built from a data input. S0 rules it out by the sort discipline. S1 allows it, so the old conservativity proof (GB-ext step 4) does not apply; S1's conservativity is proved differently (Prop. S40.1, relative to C5⁺).

### 10.3 Comparison

| | S0 | S1 |
|---|---|---|
| sorts, bridge rules | two sorts, one GB-shape per Θ | one sort, none |
| decidability | Lemma GB-dec | Lemma GB-dec (⟦Θ⟧ is a recognisable head) |
| soundness in Cat_ω | proved | proved (probes and free objects are both Θ) |
| exactness | Response 2 | re-proved, §7.2, checked §7.3, with A1 |
| conservativity over L | pure part by sort discipline; ⟦Θ⟧♭ part needs C5⁺ | "exactly CaTT's in the single hom, up to equivalence" (corrected 2026-12-22, `one-sort-closed-structure.md` §2), relative to C5⁺ (Prop. S40.1) |
| Agda | two ⊤, `SortDisc` | one ⊤ (`Binder/OneTop`), `SortDisc` to be removed |

C5⁺ is needed by both, so it does not separate them.

### 10.4 Decision

**S1 is adopted**, with **amendment A1**: chapter 8's model class requires the unit to be terminal (every multimap space into the unit is contractible). A1 is a locality test, holds in Cat_ω and in the glued model, and is what makes ⟦D⁰⟧ ≃ ⊤ hold as chapter 7 reads it. Spec: chapter 8 §8.1 and §8.8, chapter 7 §7.5, chapter 6 §6.6, chapter 9 §9.6.

Open around it: S40(c) (preservation for generators with ⊗-headed outputs), owned by thread "Review the one-sort closed-structure argument"; the Agda change (S40(b) Agda part, S26m (1)), owned by T3.

**What would overturn this.** A counterexample to C5⁺ that hits pure contexts in S1 but not S0's protected probe copy; or a defect in §7.2 found later. Either sends chapter 8 back to S0 with §4's GB-shape.

---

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

---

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


## 13. One universal-construction schema: BREP (2026-12-15, ledger S52)

The kernel states one representability schema with a binder, BREP (`binder-representability.md` §1). It has a former ∀Δ.Φ over a bound positive context Δ (possibly empty) and a cone target Φ, legs at every model, a cone rule along strong model morphisms, Λ, β, η and Λ on cells. Chapter 6's REP is its instance with an empty bound part, and the limit form of INIT is its instance with Φ = X. INIT-form, J1 and J2 are derived from BREP by Freyd's argument in syntax, with no span translation (Prop. B.1, proved; Agda `CaTTExp.HIT.LimFormInit`). Colim and ⟦Γ⟧ remain μ(Cocone) and μ(Δ_Γ). The comparison is in `binder-representability.md` §5: one schema instead of two; INIT derived unconditionally, where Kernel I needs S46 for the limit form; no change to side conditions or decidability; soundness inherited from INIT's (proved) and B.3. **What would overturn this:** a defect in B.1, or a construction that needs INIT-J1/J2 with a different strength than BREP's cone rule provides. Open: S52(a)–(c).

## 14. Selections of Split are theorems, not marks (2026-12-16, ledger S63)

*Thread "Revisit trust policy, split_F and the universe cost"; full comparison in `archive/split-kernel-form.md`.* S55 had made the split mark a parametric family `split_F` over decidable selections of Split's schemas (spec §2.3, 2026-12-15). Options compared: A, keep the parameter; B, one mark `split` with the selection family as metatheory; C, `iord` and `ord` only. **Decision: B.** A's entailment needs inclusion of selections decided, which is undecidable for decidable predicates, so A was not a fully specified decidable system without an extra description language; A makes the mark lattice per object infinite, which spec Q3.3's mark inference relies on being finite; and no development or model class needs a proper sub-selection as a hypothesis. The generality is kept by two theorems: the family theorem (every selection is admissible, decidable and limit-closed; S55) and degree compactness (a derivation with types of dimension ≤ N reads only the schemas of degree ≤ N + 1, so its conclusions hold where only those finitely many schemas hold; argued, `archive/split-kernel-form.md` §3.2). Adding A later is conservative (§3.3 there). B over C is §12's comparison, unchanged.

## 15. Trust comes from the kernel checker (2026-12-16, ledger S62)

*Same thread; full comparison in `trust-policy.md`.* Options: A, trust producers by formalized proofs and do not re-check (the S19 (2) policy); B, the kernel checker re-checks all producer output, on shared input, with formal proofs of producers as a confidence tool; C, B with producers promoted into the trusted base once proved. **Decision: B** (Anthony judged the external review's point 2 right, 2026-12-16). Evidence: the large results of the project were certified by re-checking shared output (Horiz3, `dag-certificates.md`), while the proof of the RC generator is still incomplete after weeks of producer changes; producers had real bugs (`catt.py`, 2026-11-25); the memory failures came from tree walks, which sharing removes. Sharing is the kernel's input format (hash-consed tables, named definitions as named nodes) and adds no definitional equality. Spec §0.5, §0.6, §4.4 restated.

## 16. Opacity by opaque definitions (2026-12-16, ledger S76)

*Thread "Add opaque definitions without postulates"; full comparison in `opaque-definitions.md`.*

**Options:**
- A, opaque heads in the kernel;
- B, opacity in the surface only, with the kernel checking unfolded terms;
- C, interfaces as context variables (sections);
- D, transparent definitions only.

**Decision: A.**

**Evidence:**
- The refactoring test: one client file checks unchanged over two implementations of ℕ addition. The same change to a transparent definition breaks vignette 05's proofs.
- `--seal-all` measures where existing proofs use unfoldings: 75 of 756 items, all in the BREP-built objects.
- B keeps kernel types dependent on bodies.
- C cannot state `add(m)` without currying, since a context variable has a fixed boundary.

**Justification:** An opaque head is an operation head (spec §1.1). It is eliminable by unfolding (conservativity, `CaTTExp.Opaque.Conservative`), so it is not a postulate and adds no definitional equality.

**Spec:** §1.5 and §1.6 restated, kernel summary §5.