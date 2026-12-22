# One sort of objects in chapter 8 (ledger S40)

*Thread "Decide colimit and free-object primitives" (T3), 2026-12-14. Source of the question: `archive/design-preference-audit.md` §2.3. Inputs: `spec/08`, `closed-structure.md` F.7.4 §2 and §4 (Lemma GB-ext), `design-decisions.md` §4 (GB-shape, options K0–K3), `unified-engine.md` §5 (U4), ledger C5.*

## 0. Summary

- **Where K3 fails.** Option K3 of `design-decisions.md` §4.3 (one sort) was rejected because "conservativity over L is lost". The precise failure is **step 4 of Lemma GB-ext**, the point-extension argument that no data rule enters a derivation of a pure judgment. Under one sort, two kinds of entries give a profile with a data input and a pure output: the evaluation e^ℓ_{A,⟦Θ⟧} : (A, A\⟦Θ⟧ ▸ ⟦Θ⟧), and context entries y : (A ▸ ⟦Θ⟧). The step is a **proof technique**. No counterexample to conservativity under one sort is known.
- **What the sort split protects.** It protects only the probe copy of the pasting shapes. Chapter 7's free objects ⟦Θ⟧♭ are data objects already, reached by every rule of chapters 6–9, and "the cells of ⟦Θ⟧♭ between L-terms are L-terms" is ledger C5, open in its weak half (C5a, blocked on E11) whatever chapter 8 does. Under one sort, §8.5's conservativity statement becomes C5 for the whole kernel (written C5⁺ below), with no further obligation. It also becomes the *stronger* form that K2 does not claim: pure judgments exactly CaTT's in the single hom 𝒦(⊤, ⟦Θ⟧), up to equivalence (§2; corrected 2026-12-22 from "exactly L's").
- **Two one-sort presentations.**
  - **S1:** one sort, and keep the multimap judgment. Probes are chapter 7's free objects. GB-shape becomes vacuous (ι_Θ = 1), the sort discipline disappears, and there is one ⊤ (S26m).
  - **S2:** no multimap judgment. This needs a primitive that turns elements of an internal hom into ambient cells functorially in every dimension. That is the lax-functor question S43, so S2 cannot be decided before S43.
- **Adopted 2026-12-14 (`design-decisions.md` §10), with amendment A1 (§7.3).** Earlier verdict: S1. Adoption waits on one proof: Response 2's exactness argument re-run without the sort split (§4, item S40(a)). Conservativity under S1 is C5⁺, which K2 needs anyway for ⟦Θ⟧♭.
- **S40(a) status (2026-12-14).** The independent check failed the §7 sketch: step 3′ misreads the construction and step 4′ is false as stated (§7.1). A repaired argument, with models under P and preservation proved by gluing for pure contexts, is in §7.2. **Its independent check passed (§7.3)**, with one amendment: the S1 model class must make the unit ⟦D⁰⟧ terminal (A1), which part 2 needs to match chapter 7's ⊤ and which parts 1 and 3 survive. S40(a) is closed for chapter 8, and S1 can be adopted (S40(b)).

## 1. The step that fails

Lemma GB-ext step 4 (`closed-structure.md` F.7.4 §4) says: in the free data model, a tree with pure output has only pure vertices, *because no profile has data inputs and a pure output*. The syntactic form is the sort discipline of spec §8.1: the output of a row and every object variable in an output position is non-representable, and a context entry with representable output has only representable inputs.

Under K3 (probes are data objects), two things break that hypothesis.
1. **Rows with a probe output.** The left evaluation row at C := ⟦Θ⟧ has vertex e^ℓ_{A,⟦Θ⟧} : (A, A\⟦Θ⟧ ▸ ⟦Θ⟧). Its input A\⟦Θ⟧ is data and its output is a probe. Example: for a pure t : (⟦Δ⟧, ⟦Φ⟧ ▸ ⟦Θ⟧), the derivation e^ℓ ∘ (1, c_{left,0}(t)) of a pure judgment passes through data rules. That one is harmless, since it is ε-equivalent to t. The point is only that the *argument* no longer excludes such derivations in general.
2. **Hypotheses into a probe.** y : (A ▸ ⟦Θ⟧) with A a data atom is a well-formed entry. With x : (⟦Δ⟧ ▸ A) it gives y ∘ x : (⟦Δ⟧ ▸ ⟦Θ⟧). This is a hypothetical pure judgment. Conservativity is about pure contexts, so this alone is not a failure, but it again defeats step 4's proof.

Neither item is a derivation of a pure judgment in a pure context that is not already one of L + p + pt up to equivalence. So K3's rejection rested on the loss of a proof, not on a known counterexample. Per standard 1, that calls for an attempt at a proof, which is §2.

## 2. Conservativity under one sort reduces to C5⁺

Write **C5⁺** for ledger C5 stated for the whole kernel (chapters 1–9): for every pasting context Θ, every cell of ⟦Θ⟧ (an element ⊤ → ⟦Θ⟧ or a cell between elements) is connected by an invertible cell to the image under η_Θ of a CaTT term over Θ, equivalently an L-term in the single hom 𝒦(⊤, ⟦Θ⟧), and no two distinct such cells are identified. *(Corrected 2026-12-22, following spec §8.5 and `reviews/kernel-soundness-2026-12-22.md` §7: the earlier "L-term over Θ" is false at Θ = D² ∨₀ D², where the reverse interchanger is a cell of ⟦Θ⟧.)*

**Proposition S40.1 [argument level].** Under S1, assume C5⁺. Then every pure judgment (⟦Δ₁⟧, …, ⟦Δₖ⟧ ▸ ⟦Θ⟧) derivable in a pure context is connected by an invertible cell to the image of a substitution σ of the suspended contexts in the single hom, Σ_oΘ ⊢ σ : Σ_o(Δ₁ ⊗ … ⊗ Δₖ), fixing o and the carrier. Such a σ is a CaTT substitution, since all its entries lie in one hom. The same holds for cells between such judgments. *(Corrected 2026-12-22 with C5⁺. The earlier conclusion, an L substitution Θ ⊢ σ : Δ₁ ⊗ … ⊗ Δₖ, is false: for k = 1 and Δ₁ = D², the reverse interchanger of D² ∨₀ D² is a map ⟦D²⟧ → ⟦D² ∨₀ D²⟧ and is not an L substitution Θ ⊢ σ : D². The proof below never used more than the corrected hypothesis gives.)*

*Argument.*
1. By the probe-pair and unit rows, (⟦Δ₁⟧, …, ⟦Δₖ⟧ ▸ ⟦Θ⟧) ≃ (⟦Δ₁ ⊗ … ⊗ Δₖ⟧ ▸ ⟦Θ⟧), an ordinary map between free objects (the empty tensor is ⟦D⁰⟧ = ⊤).
2. By LIFT₀ (= INIT-J1 for μ(Δ_Γ), spec §7.2), a map ⟦Γ⟧ → ⟦Θ⟧ is a Γ-shaped diagram of elements of ⟦Θ⟧ up to an invertible comparison. Here Γ = Δ₁ ⊗ … ⊗ Δₖ, a Gray context of pasting shapes (spec §5.3).
3. By C5⁺, each cell of that diagram is, up to an invertible cell, a CaTT term over Θ, that is, a term of Σ_oΘ in the hom from o to the carrier. Γ's entries sit in 𝒦(⊤, ⟦Θ⟧) by Δ_Γ's construction (Σ_o(Γ) with o := ⊤). Their declared boundaries are chapter 5's templates, read in that hom. So the diagram is a substitution Σ_oΘ ⊢ σ : Σ_oΓ fixing o and the carrier, with an invertible comparison assembled entry by entry. The comparisons compose because Γ's entries are ordered and each entry's type mentions only earlier ones. It is an L substitution Θ ⊢ σ : Γ only when its cells happen to be L-terms over Θ.
4. For cells, the same argument applies one level up through LIFT_n (Lemma U4.5 with B = ⊤). ∎

**Comparison with K2.** K2 proves syntactically that the pure judgments are those of L + p + pt, **with no equations**, and explicitly does not claim "exactly L's" (`closed-structure.md` F.7.4 §4 step 4). S1 with C5⁺ gives "exactly CaTT's in the single hom, up to equivalence" (corrected 2026-12-22; formerly "exactly L's"). K2 still needs C5⁺ for chapter 7's ⟦Θ⟧♭, because maps into ⟦Θ⟧♭ are unrestricted data maps in K2 too. So S1 adds no open obligation, and it turns a duplicate syntactic guarantee into the one semantic statement both options already depend on.

**Evidence for C5⁺.** The non-collapse half is proved under L in the strict Gray model 𝔖 (ledger C5, Prop. 5L, independently checked), and 𝔖 also interprets the biclosed kernel (Theorem S). The weak half reduces to a sound weak interpretation of L (C5a, blocked on E11).

## 3. The options

**S0 (K2, current).** Two sorts, the multimap judgment, GB-shape as a bridge rule, the sort discipline.
- Conservativity: syntactic, for the probe copy (L + p + pt, no equations).
- Exactness: Response 2 + Lemma GB-ext, independently checked.
- Cost: two representations of each pasting shape, a bridge rule per shape, two ⊤ heads in Agda (S26m), and a sort discipline on context entries.

**S1 (one sort, keep the multimap judgment).** ⟦Θ⟧ in a multimap type *is* chapter 7's free object, i.e. μ(Δ_Θ). The corollas, rows and cut templates are unchanged, and template matching recognises ⟦Θ⟧ as the FREE head applied to Θ.
- GB-shape: ι_Θ = 1, so the rule is vacuous and is deleted. The ⊤ instance (weakening) becomes the unit row at ⟦D⁰⟧ = ⊤.
- One ⊤: ⟦D⁰⟧ ≃ ⊤ = lim_ε (spec §6.6), which settles the design side of S26m.
- Restriction along an L substitution σ : Θ′ → Θ becomes precomposition with ⟦σ⟧ := ⟨σ[η]⟩ (spec §7.2). Composites agree up to the invertible cells of LIFT₁, not on the nose. That is CaTT's usual style (P2) rather than a cost.
- Conservativity: Proposition S40.1, from C5⁺ (shared with S0).
- Exactness: **not yet re-proved.** Response 2's theorem (3) is stated over a separate probe base, and GB-ext steps 3 and 4 use the split: "data-to-probe homs are empty" in the local objects. Under S1 those homs are maps into free objects. This is item S40(a).
- Decidability: Lemma GB-dec is unchanged. Templates are matched up to renaming, and ⟦Θ⟧ is a syntactically recognisable head.
- Soundness in Cat_ω: immediate, since probes and free objects are both Θ there (GB-shape's own soundness argument).

**S2 (no multimap judgment).** Multimaps become ordinary maps, and the corollas and rows become INIT/REP instances.
- ⊗ can be an INIT instance once \ exists: A ⊗ W := μ(X, m : W → A\X). The target A\X preserves limits in X (A ⊗ – ⊣ A\–), so the context is positive, and maps A ⊗ W → C are maps W → A\C by INIT-J1/J2 at every level. That is currying for every W.
- \ itself is the obstacle. Its universal property relates maps into A\C to *two-input* data, which needs ⊗ (circular) or the multimap judgment. The only one-input formulation found sends elements of A\C to ambient cells: a Θ-diagram of elements of A\C is a Θ-diagram in 𝒦(A, C). As heads, that is one head per dimension, ev_k, together with comparison cells relating ev on a composite to the composite of the ev's, in every dimension. That is a functor primitive with an infinite tower of functoriality cells, which is exactly the open question of ledger S43 (lax functors by two mechanisms, dcoh_S).
- So S2 depends on S43. The multimap judgment's planar substitution is what currently supplies that functoriality.

## 4. Worked examples

1. **An element as a point.** e : ⊤ → C as ( ▸ C).
   - S0: GB-shape's ⊤ row, then the unit row.
   - S1: ⊤ is ⟦D⁰⟧, so e is already (⟦D⁰⟧ ▸ C), and the unit row gives ( ▸ C).
   - S2: there are no points; e is the element.
2. **A composable pair as a probe diagram.** A map ⟦D¹ ∨ D¹⟧ → C.
   - S0: the shape row of GB-shape at Θ = D¹ ∨ D¹.
   - S1: it is already (⟦D¹ ∨ D¹⟧ ▸ C).
   - S2: a map out of the free object.
3. **A map into a pasting shape.** f : A → ⟦D¹⟧ for a data atom A, e.g. a "height function" to the walking arrow.
   - S0: f is a data map into ⟦D¹⟧♭. It cannot be used as an input of a pure judgment, and (A ▸ ⟦D¹⟧) with a probe output is not even well formed.
   - S1, S2: f is an ordinary map and composes with everything.
4. **Pure judgments.** (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹ ⊗ D¹⟧).
   - S0: p_{D¹,D¹}, plus terms such as p ∘ (σ, τ) with no equations relating them to (σ ⊗ τ) ∘ p.
   - S1: the same terms, now connected by invertible cells (both are maps ⟦D¹ ⊗ D¹⟧ → ⟦D¹ ⊗ D¹⟧ after the probe-pair row, and by Proposition S40.1 both are substitutions of the suspended contexts, in the single hom, up to equivalence).

## 5. Comparison

| | S0 (K2) | S1 | S2 |
|---|---|---|---|
| Sorts of objects | 2 | 1 | 1 |
| Multimap judgment | yes | yes | no |
| Bridge rule (GB-shape) | yes, one per Θ | none | none |
| ⊤ heads | two (S26m) | one | one |
| Conservativity over L | syntactic, L + p + pt with no equations | exactly CaTT's in the single hom 𝒦(⊤, ⟦Θ⟧) up to equivalence, from C5⁺ (corrected 2026-12-22) | as S1, if S43 gives the functor primitive |
| Exactness over the lax-grid model | proved (Response 2 + GB-ext) | open: re-run without the split, S40(a) | open |
| Decidable | yes | yes | depends on S43 |
| Sound in Cat_ω | yes | yes | yes |
| Open obligations it depends on | C5⁺ (for ⟦Θ⟧♭) | C5⁺, S40(a) | C5⁺, S43 |

## 6. Verdict and open items

**Adopted 2026-12-14** (`design-decisions.md` §10; spec chapters 6–9). The spec states A1 in chapter 8 §8.1.

**S1, on the evidence so far.** It removes a sort, a bridge rule and a duplicate ⊤ (P3, P5, P6). It keeps decidability and soundness. Its conservativity rests on C5⁺, which S0 also needs, and it yields the stronger "exactly L" form. Its one new obligation is S40(a).

**What would overturn this.**
- S40(a) failing: a reflection step that genuinely needs data-to-probe homs to be empty. S0 would then stay.
- A counterexample to C5⁺. That would hit S0's ⟦Θ⟧♭ too, and conservativity of S1 would then fail where S0's probe copy is protected.

**Open items (owner: this thread).**
- **S40(a)** Re-run Response 2's localisation and initiality argument (`closed-structure.md` F.7.4 §4, steps 1–5) with one sort, i.e. with data-to-probe maps allowed. Sketch in §7. **Checked 2026-12-14: the sketch fails (§7.1). Repaired argument in §7.2 (exactness for models under P; pure-probe preservation by gluing, for generators with outputs in 𝒜); independent check of §7.2 requested.** **Independent check 2026-12-14 (§7.3): passes with amendment A1 (terminal unit in the S1 model class, verified there). Closed for chapter 8.** Repair written by thread "Review the one-sort closed-structure argument"; check by thread "Check the repaired one-sort argument".
- **S40(c)** Pure-probe preservation for generators with outputs outside 𝒜 (e.g. ⊗-headed), §7.2. Not needed for Prop. S40.1. Owner: thread "Review the one-sort closed-structure argument".
- **S40(b)** Spec part **done 2026-12-14** (T3). Agda part open (T3). S40(a) holds (§7.3), so: the spec change, stating A1 (⟦D⁰⟧ is the unit and is ⊤) in chapter 8's model class, for chapter 8 (delete GB-shape and the sort discipline, read ⟦Θ⟧ as the free object), and the Agda change (`Gray/Biclosed` sort discipline, one ⊤).
- **S2** is recorded as dependent on S43 (lax functors), owned by the thread that has S43.

## 7. S40(a): the exactness argument with one sort [sketch, 2026-12-14; independent check requested]

Response 2 builds the free data model as a reflection L : Psh → Loc of a presheaf category of operation spaces at a set J of maps (grid Segal and completeness maps, and the table maps of the rows), over the probe base P (Gray maps between grids and globes in Cat_ω). Steps 1, 2 and 5 of GB-ext do not mention the sort split. Steps 3 and 4 do, and are replaced as follows.

- **Step 3′ (representables are local).** For a probe Θ, the representable y⟦Θ⟧ is J-local. For a grid Segal map j : S → G (S the spine of the grid G), Map(yG, y⟦Θ⟧) = Cat_ω(G, Θ) and Map(S, y⟦Θ⟧) = lim Cat_ω(pieces, Θ) = Cat_ω(colim pieces, Θ) = Cat_ω(G, Θ), because grids are the colimits of their spines in Cat_ω. Completeness maps go the same way, and the table maps are inverted because Cat_ω is itself a model (the rows are equivalences there). So L(y⟦Θ⟧) = y⟦Θ⟧. This replaces "data-to-probe homs are empty". Data-to-probe homs may be nonempty, and they are computed in Psh by mapping into the representable, so the reflection does not change them.
- **Step 4′ (pure homs).** For a signature Σ with no generator whose output is a probe, the free Σ-model's pure homs are maps between representables in Loc, hence P's homs by step 3′ and Yoneda. A generator y : (A ▸ ⟦Θ⟧) in Σ is a hypothesis. The free model then lives over the slice of y⟦Θ⟧ at A, which is again presentable, and the localisation of step 1 goes through in the slice. Pure homs can grow only through such hypotheses, which is the expected hypothetical reading.
- **Initiality (step 5)** is unchanged: formula (3) follows from the reflection and the free-corolla property, with Σ now allowed to contain generators with a probe output.

So, on this sketch, exactness holds under S1 with the same proof outline, and the sort discipline was used only to make step 4 syntactic. **What the check should look at:** whether the table maps of the rows with C := ⟦Θ⟧ (e.g. the left evaluation row into a representable) are among the maps J inverts. If so, the residual A\y⟦Θ⟧ must exist in Loc and be computed by the right adjoint, which holds because Loc is presentable and closed. Also whether adding generators with a probe output keeps the cellular description (5) of Response 2. They are compact.

**Status of the verdict.** *Superseded 2026-12-14: the check failed this sketch (§7.1); the repair in §7.2 takes its place.* If the independent check of this section passes, S1 is adopted (S40(b)). If it fails, S0 stays, and the failure goes into `design-decisions.md` §4 as the reason K3 is rejected.

### 7.1 Independent check of §7 [2026-12-14, thread "Review the one-sort closed-structure argument"]

**Verdict: §7 does not prove S40(a) as written.** Step 3′ misdescribes Response 2's construction, its last inference does not follow, and step 4′ is false as stated. Step 5 is fine. The defects are in the proof, not in the claim: §7.2 gives a repaired argument that does prove S40(a) at argument level, for a reformulated class of models and a stated class of signatures. Because this reviewer wrote §7.2, it needs its own independent check before S1 is adopted.

Sources checked: Response 2 (`conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`, "The free data model over lax grids" through the proof of Theorem (3)), `closed-structure.md` F.7.4 §2 and §4, and the D7c check record in `open-issues.md`.

**(A) Step 3′ localises the wrong objects.**
- Response 2 does not reflect a presheaf category on the probe base. It reflects the presentable ∞-category of planar multicategories in spaces *under U*. U is the probe multicategory P, extended by identities on the data colours, with the distinguished corollas marked. The objects being localised are whole models. The probes are colours of U, and their pure operation spaces are fixed by U ("with the probe part fixed").
- So "the representable y⟦Θ⟧ is J-local" is not a statement about anything Theorem (3) uses. The computation in step 3′ does show something true: the presheaf G ↦ Cat_ω(G, Θ) on grids passes the grid Segal and completeness tests. Its correct use is that the grid tests on one-hole homs with a pure word and probe output are already satisfied by U. It says nothing about the new spaces S1 creates, the mixed homs O(Γ; ⟦Θ⟧) with data in Γ.
- "The table maps are inverted because Cat_ω is itself a model" does not follow. Cat_ω being local says that the Cat_ω multicategory is local. It does not make any other object local.
- "Data-to-probe homs ... are computed in Psh by mapping into the representable, so the reflection does not change them" has no counterpart in the construction. In the free model, data-to-probe homs are whatever the generators and rows produce.

**(B) Step 4′ is false as stated.** It claims that for Σ with no generator whose output is a probe, the pure homs of 𝓕_Σ are P's. Counterexample: Σ = {x : (⟦D⁰⟧ ▸ ⟦D⁰⟧\⟦D¹⟧)}. Under S1, ⟦D⁰⟧\⟦D¹⟧ is a data formula and x is an element generator with data output. Then e^ℓ ∘ (1, x) : (⟦D⁰⟧, ⟦D⁰⟧ ▸ ⟦D¹⟧) is pure. By the probe-pair row it is a unary pure operation (⟦D⁰⟧ ▸ ⟦D¹⟧). Suppose it were connected to some p ∈ P(D⁰, D¹) = {s, t}. By (3), the two models in Cat_ω that send x to the source and to the target of D¹ would both send it to p, a contradiction. So 𝓕_Σ has a pure operation that is not in P. This is a hypothesis into a probe in disguise, since x curries to a pure generator, so it is harmless for conservativity. But the step's criterion ("no generator with probe output") is the wrong one.

**(C) Response 2's preservation argument genuinely fails under one sort.** Step 4′ does not re-prove preservation. It is worth recording why the original proof cannot simply be re-run.
- The original proof extends a pure multicategory Q by a point at every data-output profile and uses that a pure-output tree has only pure vertices. Under S1 a pure-output tree can contain data edges, for example e^ℓ ∘ (1, c(t)).
- Points at all profiles with a data input: the tree (⟦Δ⟧ ▸ A ▸ ⟦Θ⟧) must compose to an element c(Δ, Θ) ∈ Q(Δ; Θ) with σ ∘ c = c for every σ. In P at Θ = D¹, taking σ = const_s and σ = const_t forces c = s and c = t. So no such extension exists.
- Empty spaces at profiles with a data input and probe output: this is a multicategory, since every tree with such an output, or with a data edge and a pure root, has a vertex of that kind. It is not local: the left evaluation row at C = ⟦Θ⟧ maps the point O(Γ; A\⟦Θ⟧) to the empty O(A, Γ; ⟦Θ⟧).
- Equivalently, the right Kan extension along pure trees ⊂ all trees is not Segal, because the total-composite face brings Q(Δ; Θ) into a tree whose vertices are all points.

**(D) Missing table maps and tests.** §7 leaves "whether the table maps of the rows with C := ⟦Θ⟧ are among J" as a question. Under S1 they must be imposed, together with the pair row in every outer context including probe outputs, residuals A\C and C/A for every A and C including probes, and the grid tests on every one-hole hom including pure words with any output. Without these, the local objects are not one-sorted biclosed models.

**What holds.** Step 5 (formula (3) from the reflection and the free-corolla property) carries over. §7's conclusion that the sort discipline was used only to make step 4 syntactic is right, but the semantic step 4 also needs a new proof. §7.2 supplies it.

### 7.2 Repaired argument for S40(a) [argument level, 2026-12-14; independently checked 2026-12-14, passes with amendment A1 (§7.3)]

**Setting.** As in Response 2, but one-sorted:
- Profiles: every ordered list of colours with any output colour. Pure lists keep their operations from U.
- Tests: the Segal maps; the three rows and the unit instance in every outer context and for every A, C (probes included); the grid Segal and completeness tests on every one-hole hom G ↦ O(W(G); Z), with any word W and any output Z.
- **Data models under P.** A model is a local object under U. Its probe part is *not* fixed: it receives a strong monoidal functor from P, not necessarily fully faithful. (Response 2 fixes it. Under one sort, a hypothesis y : (A ▸ ⟦Θ⟧) composed with an element of A yields new pure maps, so the probe part cannot be fixed for every Σ.)

**Theorem S40(a)′.**
1. (Exactness.) For every signature Σ, 𝓕_Σ := L(∐_{f ∈ Σ} F(p_f)) exists, and formula (3) holds for every data model M under P.
2. (Probe colours are free objects.) In every data model, the image of ⟦Θ⟧ has the universal property of chapter 7's free object μ(Δ_Θ): maps out of it, to any colour, are Θ-shaped diagrams of cells of the target.
3. (Pure-probe preservation.) If every generator of Σ has an output in the class 𝒜 generated by: atoms, X\T and T/X with T ∈ 𝒜 and X arbitrary, then η : P → 𝓕_Σ is an equivalence on pure operation spaces. This covers Σ = ∅, all generators with an atomic output (element generators x : (⟦Φ⟧ ▸ T), data arrows between atoms), and hence every pure context.

*Proof of 1.* The category under U is presentable and the tests form a set, so L exists. The cellular description (5) holds because the test domains are still finite colimits of free corollas, which are compact. Formula (3) is the reflection and the free-corolla property, exactly as in Response 2. No preservation step enters, because the probe part is not fixed. The identification of local objects follows Response 2's paragraph "To identify the local objects": the pair and unit rows in every outer context make the operation spaces those of a monoidal ∞-category, with one sort and the unit ⟦D⁰⟧. The two evaluation rows give both residuals for all A, C. The grid tests make every one-hole hom an (∞,ω)-category. Cat_ω, with P → Cat_ω the inclusion, is such a model by Campion's biclosedness and the grid nerve theorem.

*Proof of 2.* Maps ⟦Θ⟧ → Z are the one-hole hom O(⟦Θ⟧; Z) at the grid or globe Θ. Its cells are O(⟦Dᵏ⟧; Z). The grid Segal test, now imposed for every output Z including probes, says that the first is the space of Θ-shaped diagrams in the second, because Θ is a retract of a grid (Response 2's retract remark). This is the universal property of μ(Δ_Θ) at every target. This is the correct form of §7's step 3′.

*Proof of 3 (gluing, after Hasegawa and item 31 of the r3 prompt).*
- **Nerve.** Let N : 𝓕 → Cat_ω send X to the presheaf G ↦ O_𝓕(⟦G⟧; X) on grids. It lies in Cat_ω by the grid tests at pure words, and it is lax monoidal: pairing O(G; X) × O(G′; Y) → O(G ⊗ G′; X ⊗ Y) induces a map out of the Day product, and that map factors through its reflection, the Gray product, since the target is local.
- **Glued model.** Gl has objects (S, X, s) with S ∈ Cat_ω, X ∈ 𝓕 and s : S → N X. Its operation spaces are the pullbacks Cat_ω(S₁ ⊗ … ⊗ Sₙ, S_Z) ×_{Cat_ω(⊗S, N Z)} O_𝓕(X₁, …, Xₙ; Z). Gl is monoidal, by gluing along a lax monoidal functor. It is biclosed, with (S, X, s)\(T, Y, t) = ((S\T) ×_{S\NY} N(X\Y), X\Y) and symmetrically for /. That uses only that Cat_ω is biclosed with pullbacks. One-hole homs of Gl are pullbacks of one-hole homs that pass the grid tests, so they pass them too. Gl is under P through Θ ↦ (Θ, ⟦Θ⟧, η), using Yoneda on grids for the comparison Θ → N⟦Θ⟧. The projection π : Gl → 𝓕 is a model map under P.
- **Interpretation.** Send each atom A to the *full* object (N A, A, id). Full objects are closed under T ↦ X\T and T/X for arbitrary X: in the formula above, t = id makes the pullback N(X\Y). So every formula in 𝒜 is interpreted by a full object. A generator f : (S₁, …, Sₙ ▸ T) with T ∈ 𝒜 then lifts as (the composite ⊗Sᵢ¹ → ⊗N Sᵢ → N(⊗Sᵢ) → N T, f). By (3) this gives a model map s : 𝓕_Σ → Gl under P, and π ∘ s ≃ id, since both are model maps 𝓕_Σ → 𝓕_Σ under P agreeing on the generators.
- **Fullness.** The Gl hom from (Δ, ⟦Δ⟧, η) to (Θ, ⟦Θ⟧, η) is Cat_ω(Δ, Θ) ×_{O(⟦Δ⟧; ⟦Θ⟧)} O(⟦Δ⟧; ⟦Θ⟧) ≃ P(Δ, Θ), and π acts on it as η. So η has the retraction induced by s (π ∘ s ≃ id), and s ∘ η ≃ id on P because s is under P. So η is an equivalence on unary pure homs. Multi-input pure homs reduce to unary ones by the probe-pair and unit rows. ∎

**What this does not cover.** Generators with an output outside 𝒜, for example x : (⟦Φ⟧ ▸ A ⊗ B), are not handled. The glued tensor of full objects is not full, so the lift of x fails. No counterexample is known, and a polarity argument suggests that pure maps grow only when a probe sits at the head of an output formula, as in (B). This is item **S40(c)**. Proposition S40.1 concerns pure contexts, where Σ = ∅, so S40(c) does not block S1. S0 covered such generators syntactically, so S1 currently proves preservation for a smaller class of signatures than S0 did.

**Points the independent check should look at.**
- The ∞-categorical gluing: a lax monoidal functor between monoidal ∞-categories gives a monoidal lax pullback, and the residual formula above gives its biclosedness, with coherences.
- That the reformulation to models *under* P (probe part not fixed) is harmless for the kernel's use of exactness. For signatures in 𝒜, part 3 shows 𝓕_Σ's probe part is P anyway, so 𝓕_Σ is also a model in Response 2's sense.
- That π ∘ s ≃ id follows from (3) for models under P with the atom interpretation fixed. The atoms go to A under π ∘ s, and the generators to themselves.

### 7.3 Independent check of §7.2 [2026-12-14, thread "Check the repaired one-sort argument"]

**Verdict: §7.2 passes at argument level, with one amendment (A1) that this check supplies and verifies.** S40(a) is closed for chapter 8 alone. Combined exactness with the other chapters stays outside, as it was under S0 (spec §7.5, "its exactness together with LIFT is outside that check"). This reviewer did not write §7 or §7.2.

Sources checked: Response 2 (`conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`, "The free data model over lax grids" through the proof of Theorem (3)), `closed-structure.md` F.7.4 §2 and §4, spec §7.2 and §7.5, and §3 (S1) of this note.

**Part 1 (exactness for models under P): holds.** Allowing every profile, imposing the rows, the unit instance and the grid and completeness tests at every profile, and not fixing the probe part, still gives a set of test maps between compact objects of a presentable undercategory. Response 2's reflection argument, its cellular description (5) and the derivation of (3) from the free-corolla property do not use the sort split. Response 2's "unary mixed homs are empty" disappears, and the identification of local objects otherwise goes through as stated. Not fixing the probe part is forced, as §7.2 says: a hypothesis y : (A ▸ ⟦Θ⟧) composed with an element of A gives new pure maps. Cat_ω with the inclusion of P is a model by Campion's biclosedness and the grid nerve theorem.

**Part 2 (probe colours are free objects): holds relative to the unit I; needs A1 for chapter 7's ⊤.** The grid test at the one-hole hom with W the bare hole and any output Z makes G ↦ O(⟦G⟧; Z) an object 𝒞_Z of Cat_ω. So O(⟦Θ⟧; Z) ≃ Cat_ω(Θ, 𝒞_Z) for grids, and for globes and tensor words by the retract remark. The cells of 𝒞_Z are O(⟦Dᵏ⟧; Z), i.e. elements I → Z and cells between them, using the unit row. Directed cells between maps out of ⟦Θ⟧ are O(⟦Dⁿ⟧, ⟦Θ⟧; Z) ≃ Cat_ω(Dⁿ ⊗ Θ, 𝒞_Z) by the probe-pair row, which is the cylinder shape of spec §7.2's LIFT_n. But chapter 7's μ(Δ_Θ) places Θ in 𝒦(⊤, X) with ⊤ = lim_ε terminal. §7.2's model class does not make I terminal, and in its free model it is not (O(A; I) is not contractible for a data atom A). So, as stated, part 2 gives the universal property relative to I, not chapter 7's.

**A1 (terminal unit).** Under S1, ⟦D⁰⟧ = μ(Δ_{D⁰}) ≃ ⊤ by Yoneda (both represent elements), and ⟦D⁰⟧ is the unit of chapter 8's unit row (§3, "One ⊤"). So the S1 model class must include the test *O(Γ; I) is contractible for every list Γ*. This is a contractibility condition on operation spaces, hence locality at a set of maps between compact objects. With it:
- Part 1 is unchanged: one more family of test maps.
- Part 2 now gives chapter 7's universal property, since I ≃ ⊤.
- Cat_ω satisfies it: the Gray unit is the terminal ω-category.
- Part 3 survives. In 𝓕, N I(G) = O(⟦G⟧; I) ≃ pt, so N I ≃ D⁰. Gl's unit is (D⁰, I, u), and O_Gl(X₁, …, Xₙ; (D⁰, I, u)) = Cat_ω(⊗Sᵢ, D⁰) ×_{Cat_ω(⊗Sᵢ, N I)} O_𝓕(X⃗; I) ≃ pt ×_pt pt ≃ pt. So Gl satisfies the new test, s exists, and the rest of part 3 is unchanged.
- Side benefit: since N I ≃ D⁰, the unit (D⁰, I, u) is *full*, so 𝒜 may also be generated from I as well as the atoms. Generators with output I were harmless anyway, since the hom into Gl's unit is contractible.

**Part 3 (pure-probe preservation by gluing): holds.** Each point §7.2 asked about:
1. *Nerve.* N X(G) = O_𝓕(⟦G⟧; X), with 𝓕 = 𝓕_Σ. N is the restricted Yoneda functor along the strong monoidal η : P → 𝓕. The Yoneda embedding of a monoidal ∞-category into Day convolution is strong monoidal (Glasman, "Day convolution for ∞-categories"). Restriction η^* is lax monoidal as the right adjoint of the strong monoidal η_! (Lurie, HA 7.3.2.7). And N lands in Cat_ω ⊂ PSh(grids), whose Gray product is the reflected Day product (Keidar–Neuhauser Cor. 4.16), so N is lax monoidal into Cat_ω with all coherences. This is the coherent form of §7.2's pairing argument.
2. *Gluing.* Take Gl^⊗ := Cat_ω^⊗ ×_{Cat_ω^⊗} Fun(Δ¹, Cat_ω)^⊗ ×_{Cat_ω^⊗} 𝓕^⊗, a pullback of ∞-operads along ev₀ and N ∘ ev₁, with pointwise Gray structure on Fun(Δ¹, Cat_ω). Its multimorphism spaces are the pullbacks displayed in §7.2. It is representable: the tensor (S ⊗ S′, X ⊗ X′, μ ∘ (s ⊗ s′)) represents, because the equivalence O_𝓕(X⊗X′; Z) ≃ O_𝓕(X, X′; Z) is compatible with the maps to Cat_ω(S ⊗ S′, N Z), as N(g ∘ m) ≃ N g ∘ μ. So Gl is a monoidal ∞-category.
3. *Residual formula.* A map (W, V, w) → ((S\T) ×_{S\NY} N(X\Y), X\Y, pr) is: φ : S ⊗ W → T, f : X ⊗ V → Y, and one homotopy t ∘ φ ≃ N f ∘ μ ∘ (s ⊗ w). The second component of the map into the pullback is forced by g = curry f, up to contractible choice. The homotopy transposes correctly because the adjunct of κ ∘ N g ∘ w (κ : N(X\Y) → S\NY the transpose of N(e) ∘ μ ∘ (s ⊗ 1)) is N(e ∘ (1 ⊗ g)) ∘ μ ∘ (s ⊗ w) = N f ∘ μ ∘ (s ⊗ w). That is exactly a map (S, X, s) ⊗ (W, V, w) → (T, Y, t), naturally in (W, V, w). The right residual is symmetric. Biclosed monoidal gives the evaluation rows in every context by representing Γ.
4. *Grid tests in Gl.* Each one-hole hom is a pullback of G ↦ Cat_ω(P ⊗ G ⊗ Q, T) = Map(G, two-sided hom), of the corresponding presheaf for N Z, and of 𝓕's one-hole hom. All three are univalent grid sheaves, and limits of local objects are local.
5. *π ∘ s ≃ id.* Both are maps under U from 𝓕_Σ to a local object. Both send each atom A to A (π(N A, A, id) = A) and each generator f to f (the fibre of O_Gl over f is contractible, because the target is full). Formula (3) makes that space of maps contractible, and a homotopy under U fixes the probe colours, so it restricts to the homs between them.
6. *Fullness.* O_𝓕(⟦Δ⟧; ⟦Θ⟧) → Cat_ω(Δ, N⟦Θ⟧), f ↦ N f ∘ η_Δ, is the Yoneda equivalence (it sends f to f applied to id_{⟦Δ⟧}). So the Gl hom is ≃ Cat_ω(Δ, Θ) = P(Δ, Θ), and π acts on it as η. Then ρ := s on that hom satisfies η ∘ ρ ≃ id (from step 5) and ρ ∘ η ≃ id (s is under P).

Sanity checks: the counterexample of §7.1 (B) has output ⟦D⁰⟧\⟦D¹⟧ with a probe at the head, which is not in 𝒜, so it is correctly excluded. Element generators x : ( ▸ A) with A an atom only add, through A → I → ⟦Θ⟧ under A1, constant maps already in P.

**Corrections to §7.2's text (wording, no change to the argument).**
- The last "point to check" says that for Σ in 𝒜, 𝓕_Σ "is also a model in Response 2's sense". It is not. A one-sorted model has nullary data operations (O( ; A\A) ≃ O(A; A) ∋ 1) and nonempty data-to-probe homs (e^ℓ ∘ (pt, 1) ∈ O(I\⟦Θ⟧; ⟦Θ⟧)), and Response 2's profiles exclude both. What part 3 shows is that 𝓕_Σ's *probe part* is P, which is the property Response 2's "probe part fixed" asks for.
- In part 3, the 𝓕 of the nerve is 𝓕_Σ itself.

**Open items after this check.**
- S40(a): **closed** for chapter 8, with A1 part of the S1 model class.
- S40(c) (preservation for generators with an output outside 𝒜, e.g. ⊗-headed): still open, not needed for Prop. S40.1. Owner unchanged: thread "Review the one-sort closed-structure argument".
- S40(b) (spec and Agda change) is now unblocked on the exactness side. Owner: T3 "Decide colimit and free-object primitives". The spec change should state A1 (⟦D⁰⟧ is the unit and is ⊤) explicitly as part of chapter 8's model class.
- Combined exactness of chapter 8 with chapters 6, 7 and 9 in one model was outside the S0 checks too (spec §7.5). Under S1, gluing extends to the limit and INIT rules only if Gl has them. That is not checked here and is not claimed by §7.2. It is not a new obligation created by S1: S0 left the same question open for GB-shape with LIFT, and the S13 check recorded it as a precision outside GB-ext's scope, as for every non-biclosed chapter. Under S1 one piece of it is settled: LIFT at the probe colours holds in every chapter 8 model, by part 2 with A1.

### 7.4 S40(c): generators with outputs outside 𝒜 [2026-12-14, thread "Take over orphaned invertibility and colimit items"]

**Result.** As posed, S40(c) is false: preservation fails for some ⊗-headed outputs, and the failure is correct semantically. Two things hold for every signature: P is a retract of every pure hom, and the remaining question is surjectivity. That question is restated as Conjecture S40(c)′ below, with a polarity condition.

Conventions as in §7.2 and §7.3: models are local objects under P, with A1 (the unit I = ⟦D⁰⟧ is terminal), and 𝒜 is generated from the data atoms and I by X\T and T/X. Call an occurrence of a colour in a formula *positive* if it sits in a factor of a tensor, or in T of X\T or T/X, recursively through positive positions. Occurrences inside an X of X\T or T/X are *negative*.

**Proposition S40.2 (no collapse, every Σ) [argument level].** For every signature Σ and all pasting shapes Δ⃗, Θ, η : P(Δ⃗; Θ) → O_{𝓕_Σ}(⟦Δ⃗⟧; ⟦Θ⟧) has a left inverse up to homotopy.

*Proof.* Cat_ω, with P → Cat_ω the inclusion, is a model under P satisfying A1 (§7.2 part 1, §7.3). Send every data atom to D⁰. Every formula then goes to a nonempty ω-category, because Gray tensors of nonempty ω-categories are nonempty and Hom_lax(S, T) is nonempty when T is (constant maps). So every generator x : (Γ ▸ F) can be sent to some map ⊗e(Γ) → e(F), for example a constant one. By formula (3) this gives a model map e : 𝓕_Σ → Cat_ω under P. On pure homs e ∘ η is the inclusion P(Δ⃗; Θ) = Cat_ω(⊗Δ⃗, Θ) → Cat_ω(⊗Δ⃗, Θ), the identity. ∎

So distinct maps of P are never identified, and P's pure homs are retracts of 𝓕_Σ's for every Σ. Preservation (§7.2 part 3) is the extra claim that η is also essentially surjective.

**Counterexample to S40(c) as posed.** Let Σ = {x : ( ▸ ⟦D¹⟧ ⊗ A)} with A a data atom. By A1 there is ! : (A ▸ I). The pair and unit rows give z := ρ ∘ (1 ⊗ !) ∘ x : ( ▸ ⟦D¹⟧), with ρ : ⟦D¹⟧ ⊗ I ≃ ⟦D¹⟧. P( ; D¹) = Cat_ω(D⁰, D¹) = {0, 1}. Take the Cat_ω models with A ↦ D⁰ and x ↦ (0, ∗) or x ↦ (1, ∗). They send z to 0 and to 1 respectively. If z were equivalent to η(i), every model under P would send z to i. So z is a new element, and η is not surjective on O( ; ⟦D¹⟧).
- This is the hypothetical reading of §7.1 (B) again. In Cat_ω a point of D¹ ⊗ A projects to a point of D¹, so the new element is correct, not a defect.
- Under S0 the same Σ preserved P only because data-to-probe homs were empty, so ! did not exist. S0's model class excluded the Cat_ω interpretation that makes z a new element, so S0 was not stronger here, only different.
- §7.1 (B) already refutes the unrestricted claim, since ⟦D⁰⟧\⟦D¹⟧ ∉ 𝒜 (𝒜 is generated from data atoms and I, not probes). The example above shows that ⊗-headed outputs, the case S40(c) named, fail too.
- The output has a probe ⟦D¹⟧ in a positive position. That is the common feature of this example and §7.1 (B).

**Conjecture S40(c)′ (polarity).** If no generator output of Σ has a positive occurrence of a probe ⟦Θ⟧ with Θ ≠ D⁰, then η is an equivalence on pure homs.
- This contains §7.2 part 3: formulas of 𝒜 have only data atoms and I in positive positions.
- The new cases are tensors, for example x : (⟦Φ⟧ ▸ A ⊗ B), and residuals into them, for example (A ⊗ B)\C.
- The model e of Proposition S40.2 explains the condition. For such outputs e(F) is terminal (D⁰ ⊗ D⁰ = D⁰ and Hom_lax(S, D⁰) = D⁰), so generators carry no choice in e. A positive non-D⁰ probe is exactly what lets a generator carry a choice of a point of a shape.
- *Why §7.2's gluing does not extend directly.* A full object is (N A, A, id). N is only lax monoidal, so N A ⊗ N B → N(A ⊗ B) is not an equivalence and the glued tensor of full objects is not full. A lift of x : (⟦Φ⟧ ▸ A ⊗ B) needs ⊗Φ → N(A ⊗ B) to factor through N A ⊗ N B. Interpreting atoms with S-part ∅ makes every generator with an atom-headed input lift trivially, but not generators like x whose inputs are all probes. Interpreting atoms with S-part D⁰ needs elements I → A, which 𝓕_Σ does not have.

**Status.** Proposition S40.2 and the counterexample settle the part of S40(c) that §7.2 left open about *whether* ⊗-headed outputs preserve P: in general they do not. S40(c)′ is the remaining question. It concerns hypothetical contexts only. Proposition S40.1 (pure contexts, Σ = ∅) is unaffected. Owner: thread "Take over orphaned invertibility and colimit items"; in-house attempt continues. Posed in general (shape-to-shape spaces of 𝓕_Σ for every Σ, polarity as Q2) in `conjectures/answered/biclosed-extension-conservativity-2026-12-14.md` (standards 11, 12); answered and verified, see §7.5.

**Independent check of §7.4 (2026-12-14, thread "Review cocone unitality and S40(c) results") [passes].** This reviewer did not write §7.4.
- *Proposition S40.2.* Correct. Every chapter 8 formula goes to a nonempty ω-category under atoms ↦ D⁰ (probes go to nonempty shapes, Gray tensors and Hom_lax into a nonempty target are nonempty, I ↦ D⁰), so (3) gives a model map e under P. Being under P makes e ∘ η ≃ the inclusion P(Δ⃗; Θ) = Cat_ω(⊗Δ⃗, Θ), so e is a left inverse on pure homs. Cat_ω satisfies A1. The proposition is about chapter 8's formulas only; formulas built with chapters 6, 7, 9 formers are outside it, as is combined exactness (§7.3).
- *Counterexample.* Correct. z is well formed: 1 ⊗ ! comes from the pair row applied to (1, !), and ρ from the unit row. P( ; D¹) = Cat_ω(D⁰, D¹) is the discrete set {0, 1}, and the two Cat_ω models send z to 0 and 1, while any model under P sends η(i) to i. So z is not equivalent to either η(i).
- *Conjecture S40(c)′.* Its polarity notion counts an occurrence inside an X of X\T as negative however deeply nested, so a doubly negative ⟦D¹⟧, as in (⟦D¹⟧\A)\B, counts as negative. This matches the explanation through e: e(F) depends only on positive positions, since Hom_lax(S, D⁰) = D⁰ for every S. No counterexample found in a short search (maps into a probe arise only from P, the evaluations at X\⟦Θ⟧ or ⟦Θ⟧/X, and generators with ⟦Θ⟧ positive). Not proved here. The outbox prompt `conjectures/answered/biclosed-extension-conservativity-2026-12-14.md` is self-contained and leads with the general question (Q1, Q2), per standards 2 and 11.
- *Wording.* Added that §7.1 (B) already refuted the unrestricted claim, and reworded "S0 was incomplete".


### 7.5 S40(c)′ proved, with an exact criterion [researcher, verified 2026-12-14, `conjectures/answered/biclosed-extension-conservativity-2026-12-14.md`]

The general prompt was answered in full.

**Theorem B (polarity) proves Conjecture S40(c)′.** If every generator output lies in T ::= I | A | T ⊗ T | X\T | T/X, with X arbitrary and shapes equivalent to I allowed in place of I, then η : P → 𝓕_Σ is fully faithful on P. The notion of positive position is the one §7.4 used: a path may go through tensor factors and residual codomains, and never into a residual domain. So a doubly negative ⟦D¹⟧, as in (⟦D¹⟧\A)\B, is allowed. The theorem holds for any small monoidal ∞-category with terminal unit (amendment A1), with the contextual grid-sheaf conditions, and in the strict ω-categorical variant. The proof is §7.2's gluing with one change. §7.4 noted that the glued tensor of full objects is not full, because N is only lax monoidal. The proof replaces the nerve by a comma category whose comparison functor is strong monoidal.

**Theorem A (exact criterion, Gray shapes).** Erase every shape to I and write U_Σ(F) for derivability of ⇒ F° from Σ° in the Lambek calculus with unit and weakening (no exchange, no contraction). Put E_Σ(⟦Θ⟧) = [Θ ≄ I], E_Σ(I) = E_Σ(A) = false, E(F ⊗ G) = E(F) ∨ E(G), and E(X\T) = E(T/X) = U(X) ∧ E(T). Then the following are equivalent:
1. η is fully faithful on all shape spaces.
2. π₀ P(I, D¹) → π₀ 𝓕_Σ(I, ⟦D¹⟧) is surjective.
3. Every generator x : (F₁, …, F_k ▸ F) with all U(F_i) has ¬E(F).

So every failure shows up as a new point I → ⟦D¹⟧. No failure is confined to higher homotopy. When condition 3 holds, 𝓕_Σ(⟦Δ₁⟧, …, ⟦Δ_k⟧; ⟦Θ⟧) ≃ P(Δ₁ ⊗ ⋯ ⊗ Δ_k, Θ). The criterion is decidable for finite Σ by finite-antichain saturation, and an executable checker exists (`tools/researcher-checks/biclosed-extension-conservativity-evidence.zip`).

**Consequences.**
- §7.4's counterexample x : ( ▸ ⟦D¹⟧ ⊗ A) fails condition 3. §7.1 (B)'s ⟦D⁰⟧\⟦D¹⟧ fails it too, since U(I) holds.
- A positive probe is harmless when its generator has an uninhabited input, or when a residual domain on its path is uninhabited. Example: x : ( ▸ A\⟦D¹⟧) is conservative unless A gets an element.
- For chapter 8 this settles S40(c): the hypothetical contexts in which pure-shape homs are unchanged are exactly those passing condition 3, and S40(c)′'s syntactic class is a sufficient subclass. The scope is chapter 8's formulas, as for Proposition S40.2. Formulas built with the formers of chapters 6, 7 and 9 are outside it.

**Status.** S40(c) is closed. A spec remark, that the criterion holds for chapter 8 hypothetical contexts, is optional. It is left to the owner (ORPH), together with S26m (3).
