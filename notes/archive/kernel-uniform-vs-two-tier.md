# Uniform L or two-tier L as the proof-assistant kernel

**Archived 2026-12-22.** The comparison is finished: two-tier L is the kernel. Outcome and reason: `design-decisions.md` §17. Proposition 1 below is still cited.

**Decision (Anthony, 2026-12-16): two-tier L is the kernel.** He had accepted uniform L on the understanding that 𝒦 forced it. It does not: 𝒦's homs Fun^lax(B, C) are ordinary ω-categories, so its theory is two-tier, and uniform L only adds models outside 𝒦 (§9). The spec was restated accordingly, and uniform L is archived in `archive/uniform-l-alternative.md`. The analysis below was written before the decision and is kept as its record.

*Comparison requested 2026-12-16 (thread "Compare uniform L and two-tier L as the kernel"), from recommendation 1 of an external review. The review proposed treating S49(g) and S58 as an architectural fork, with two-tier L as the kernel of the proof assistant and uniform L kept as a theoretical generalization. This note sets out what each option can and cannot do, with a worked example for every point the review raised. Statuses follow the spec's tags.*

## 0. Summary

1. **The options are not two kernels. One is a fragment of the other.** Two-tier L is uniform L in which every object is `ord` (Proposition 1 below, which assembles S16(b), (COH-ord), Proposition 6.1 of `design-decisions.md` and Theorem 6.4 of `lax-sc-completeness.md`). Put another way, "two-tier L as the kernel" means "uniform L plus one global axiom, *every object is `ord`*". Every two-tier derivation is a uniform derivation over a context whose object variables are marked `ord`, and the converse holds up to the translation of partial heads.
2. **Every cost the review lists sits at heads with a non-`ord` object, or is shared by both options.** Table 2 checks each one. Undecidable or semi-decidable `inv`, incomplete coherence insertion, the support criterion for dcoh_S, mixed-`ord` heads (E15(a)), soundness in the wider model class (S59(b)), V's canonicity (S49(g)) and the missing F_V checker (S3a) never arise when every object of the head is `ord`. DJ and its consequences (S58), lax cylinder cells in DESC (S59(a)), and coTr_n beyond one-cut contexts (S37(e′)) fail or stay open in two-tier L exactly as in uniform L, because they concern interchange *across* objects, which is directed in both.
3. **So the review's practical goal does not need a fork** (this holds for what developments can do; TCB size is a real difference, §8.1). A checker that decides all-`ord` heads in 𝔉 is already a checker for the uniform kernel on that fragment, and the certified two-tier checker (`Gray/Typing`, `Gray/Fast`) does exactly that. `inv` is decided there exactly, and conversion problems there are those of CaTT_G. The V machinery is reached only by declarations that leave an object unmarked.
4. **What would still separate "uniform L with every variable `ord`" from "two-tier L"** is whether `ord` is *derivable* for every object the kernel can form from `ord` inputs. Two-tier L gets that for free from its global axiom. In uniform L it holds for limits, homs and initial models (proved), and for the internal homs `\`, `/` (§4, argued here). It is open for the Gray tensor `⊗` and for the DESC total spaces `glue^μ_Γ` (new item S61). Where it fails, uniform L would correctly refuse a two-tier theorem that is false in some model with a non-`ord` tensor or total space.
5. **What two-tier L gives up.** Every model in which an object's own composition interchanges directedly: free V-algebras, the E13 loop model, and any future weak class answering S49(g) Q1. It also gives up principle §0.4's rule against global modes, since `ord` would be an axiom and not a hypothesis. It gains nothing that the uniform kernel lacks on its `ord` fragment, except that `ord` becomes automatic for `⊗` and `glue` (point 4).

## 1. The relation between the two

**Proposition 1 (two-tier L is the `ord` fragment).** Let U_ord be uniform L with the extra object rule (O-all): every object term is `ord`. Then U_ord and two-tier L derive the same types, the same `inv`/`ps` judgments and the same object marks, with terms related by the translation of Theorem 6.4 (`lax-sc-completeness.md`). Their models are the same.

*Proof (assembly of proved pieces).*
- *Heads.* Under (O-all), every head has all its objects a₁, …, aₙ `ord`, so (COH-ord) accepts it exactly on SC_𝔉, which is the two-tier side condition (spec §3.6; `archive/ord-recovers-two-tier.md` Corollary 3.2, **on paper**; Boolean form **Agda-checked**, `Uniform/OrdCoh.agda` `recovers`, `conservative`). The V-row rule is still available, but it adds no type. A V-accepted head either projects to a two-tier head, or it is a partial head such as the join h, which two-tier L inhabits by a composite (Theorem 6.4; `OrdCoh.Rules′` `beyond`: every extra head is partial).
- *Marks.* For heads read through 𝔉, the two-tier clauses plus (PART-ord) decide `inv` exactly (`design-decisions.md` Proposition 6.1, from the verified r2 answer). A V-row clause ((INV-fac_V), (COH-cert), …) that makes a head `inv` makes its projection invertible in 𝔉, so the exact two-tier test accepts the projected (translated) head. The two mark relations therefore agree up to translation.
- *Models.* A model of U_ord is an admissible algebra in which every inner letter is trivial. Its map out of each F_{V+S}(Γ) factors through 𝔉(Γ) (requirement 4; path level **Agda-checked**, `OrdCoh.Erase.factor`), so it is a two-tier model. Conversely every two-tier model is a uniform model (Theorem 6.4) whose objects are `ord`, in the saturated sense of spec §3.6.

With (O-all) in place, S60(c)'s degenerate heads cause no trouble, since a₀ is `ord` as well. The S60 thread is closing S60(c) in both kernels anyway, by a collapse lemma (thread "Close Lemma 9.0 and non-ord lax functor gaps").

**What (O-all) is.** It is a global axiom. It cannot be a hypothesis in context, because it constrains object *formers* as well as variables (§4). That is the precise sense in which choosing two-tier L as the kernel is a global mode in the sense of principle §0.4.

## 2. The review's points, one at a time

Each row gives what two-tier L does, what uniform L does at an unmarked object, and what uniform L does when the objects are `ord`. The last column is the point of the table.

| Point (ledger) | Two-tier L | Uniform L, unmarked objects | Uniform L, `ord` objects |
|---|---|---|---|
| `inv` decidable (E15(a), S37(a)) | decided by the top-row test, exact (Prop. 6.1) | sound clause list, provably incomplete (h(A, B)·e₁); completed by (COH-cert), semi-decidable; decidability open | as two-tier L (Prop. 6.1) |
| Coherence insertion (S19) | local insertion complete at pasting contexts; in arbitrary contexts, solvable problems computable (non-elementary bound) | local insertion closes equal-image gaps at pasting contexts (Prop. 5.4), not directed inner gaps; deciding solvability in arbitrary contexts is r.e.-complete (V, V + R from degree 5) | as two-tier L |
| coTr_n and colimit heads (S37(e′)) | holds for 1-dimensional Γ; open for Γ with 2-cells (mixed contexts) | additionally needs `ord` on the apex c (E13) | as two-tier L |
| dcoh_S and the support criterion (S60(a), (a′)) | support criterion verbatim | fails from n = 2 (A = [4]); exact criterion open (S60(a′)) | support criterion verbatim |
| DJ, G₁-tot, encode–decode (S58) | **fails as written** (cross-object interchange; three Agda-checked lax counterexamples) | fails as written | fails as written |
| Model classes (S59) | (a) Gray cylinders: same open identification; (b) Cat_ω, strict Gray-enriched, oriented (∞,ω) | (a) the same; (b) also non-`ord` algebras, where ch 9 soundness is not claimed | (a) the same; (b) as two-tier L |
| Canonicity of the device (S49(g)) | 𝔉 is the free Gray-enriched category; its weak models are in the literature (Gepner–Heine, Campion, Chanavat) | V least among admissible theories on the T₁₂ signature; weak model class undefined (outbox) | device is 𝔉; question does not arise |
| Mixed `ord` heads (E15(a)) | do not exist | — | arise only if some objects are unmarked |
| Checker (S3) | certified, `fastSide ≡ graySide`, ≈ n⁶ | F_V layers in all degrees not built (S3a) | the certified two-tier checker |

### 2.1 Invertibility

*Worked example (from the r2 answer).* On a 3-dimensional pasting diagram, the cell h(A, B)·e₁ of F_{V+S} is invertible, but every path representing it contains the non-invertible letter h(A, B). So no letter-by-letter rule decides `inv` over V. The kernel's answer is (COH-cert): the user or the elaborator supplies a path u and finite derivations of c ∗ u = 1 and u ∗ c = 1, which the kernel checks. Finding u is a bounded search.

In two-tier L, or in uniform L at `ord` objects, the same question is answered by reading the top row of the image in 𝔉: is every whiskered Gray generator `inv` by (INV-fac)/(PS-fac)? That is a finite syntactic test, and it is exact.

*Practical difference.* A user working in an `ord` fragment never writes a certificate. A user working at an unmarked object may need one, but only for coherences whose invertibility depends on letters other than their top letters.

### 2.2 Coherence insertion

The review's "Σ₁-complete" is the Q2 answer of `conjectures/answered/coherence-insertion-algorithm-2026-12-14.md`. It is about *deciding whether a strict-associativity-and-unit conversion has a kernel witness* in an arbitrary finite context. Its reduction context Γ_{R,s,t} encodes a word problem in non-invertible inner squares. In two-tier L, Q1 gives a terminating search with a total recursive bound that is not elementary. So neither kernel offers *practical* complete insertion in arbitrary contexts. Both use the constructive local route the surface adopted (`surface-conservativity.md` §5.5: guaranteed core, bounded search, then an error).

*Worked example: one gap that differs.* Let a, b : 1_x ⇒ 1_x be 2-cells of the hom 𝒦(X, C). Suppose the user writes a ∗ b where b ∗ a was expected.
- **Two-tier L:** the two composites have equal images in 𝔉, so the gap is an equal-image gap. Insertion closes it with one invertible coherence-case head (Eckmann–Hilton).
- **Uniform L, C unmarked:** the gap is directed. EH₁ : b ∗ a ⇛ a ∗ b exists and EH₂ goes the other way, but they are not inverse. If the expected direction is b ∗ a ⇛ a ∗ b, insertion may use EH₁. As an equation, there is nothing to insert, and the error is correct, because the free V-algebra separates the two composites.
- **Uniform L, C `ord`:** (COH-ord) makes it the two-tier head, and the result is as in two-tier L.

*Worked example: a gap that does not differ.* An associator gap (f ; g) ; h versus f ; (g ; h) at any object is an equal-image gap in every row. Proposition 5.4 closes it with one coherence-case head in both kernels.

### 2.3 coTr_n and colimit heads

`unified-engine.md` §5.3 (review of Lemma U4.6) gives the cross-object counterexample on Cocone(Γ₀; X), Γ₀ = (α : g ⇒ g′ : w → x, f : x → y). The two orders of γα against q_f differ by a one-way mixed cell. (Update: PR 888 derives coTr_n in two-tier L for every pasting Γ and n, conditional on the pending review of E5 r5 §3, so the "open for Γ with 2-cells" below predates it.) That cell is cross-object, so it is directed in two-tier L too, and it is why (e′) needs the relative-coherence answer (EL and FULL hold on one-cut strong-Steiner computads, `conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md`). The only uniform-specific part is that V + S also needs `ord` on the apex c, because E13 rules out existence without it. With c `ord`, the two kernels agree.

### 2.4 dcoh_S at non-`ord` targets

*Worked example (`reviews/ch9-uniform-L-2026-12-16.md` §3).* A = [4] has 2-simplices 012 and 234, composable along the vertex 2. The layerings λ = (012 ▷ f₂₃f₃₄) ; (f₀₂ ◁ 234) and λ′ = (f₀₁f₁₂ ◁ 234) ; (012 ▷ f₂₄) have the same support. For a lax functor into B:
- **Two-tier L** (and uniform L with B `ord`): λ and λ′ name the same cell, and dcoh_∅(λ, λ′) and dcoh_∅(λ′, λ) both exist. A 0/1 linear system decides existence (§9.8).
- **Uniform L, B unmarked:** λ and λ′ are distinct cells. dcoh_∅ exists in the direction of the elementary inner interchanger, and in the reverse direction only if B is `iord`. The exact criterion is S60(a′), an inhabitation question on A^lax.

### 2.5 DJ and encode–decode (S58): not a differentiator

The review groups S58 with uniform-L costs, but it is not one. DJ-sec's failing step is the middle-four interchange hτ · χ_φ = χ_φ · e!τ of a non-invertible cocartesian lift χ_φ with a cell τ into a ↓ C. That is interchange of cells *between maps*, across objects, and it is directed in two-tier L as in uniform L. The S58 thread reports (2026-12-16, `notes/dj-over-l.md`, PR 925) three Agda-checked counterexamples in 2-Cat with lax transformations (`Descent/DJLaxCounterexamples.agda`). There every object is a strict 2-category, so these are models of two-tier L too:
1. spec §9.2's cocartesian fibrations admit two non-isomorphic lift structures;
2. "every cell of a ↓ C is cocartesian" (DJ-cocart) fails in the lax slice;
3. uniqueness among lax cells (DJ-uni) fails.

The repair (CF-L, with a marked comma/cotensor clause) uses interchange only where a factor is `inv`, in both cores. Only P, or groupoid homs in C, restores the P statements. Choosing two-tier L would not reopen any of these.

### 2.6 Model classes (S59)

- *S59(a)*, the identification of Fib(S)'s Gray-cylinder cells with Gepner–Heine's morphisms of classified families, concerns lax cells between maps. It is open in the same form in both kernels.
- *S59(b)*: two-tier L's models are exactly the ones every chapter 9 soundness claim is about (Cat_ω and other oriented (∞,ω)-categories, strict Gray-enriched categories). Uniform L also has algebras with non-`ord` objects. In those, DESC, BREP/INIT, T-init and T-hom⁻ are not proved sound, because nobody has tried. Two-tier L removes the obligation by removing the models. Uniform L can remove it for a given development by stating the chapter 9 lemmas over `ord` objects.

*Concrete model that separates them.* Take the free V-algebra on Σ(ΣD¹ ∨ ΣD¹), suspended into a hom 𝒦(X, C). It models uniform L with C unmarked. It does not model two-tier L, because two-tier L derives an invertible Eckmann–Hilton coherence that this algebra does not have.

### 2.7 Canonicity of the device (S49(g))

In two-tier L the device 𝔉(Γ) is the free strict Gray-enriched category on Γ, and its weak models are established (Gepner–Heine's oriented (∞,ω)-categories, with hypotheses discharged by Campion and Chanavat; spec §2.5). In uniform L, V is least only among admissible theories on the T₁₂ signature, and the literature has no weak notion with directed inner interchange (search of 2026-12-15, `archive/vestigial-review.md` §4.3). The question is posed generally in `archive/conjectures/retired/weak-models-directed-interchange-every-level.md` and owned by the thread "Remove vestigial design elements". By Proposition 1 it bears only on non-`ord` objects. Whatever the answer, the `ord` fragment is two-tier L, and its device is canonical.

Per standard 1, this open question counts against neither option. What it does affect is how much the *extra* generality of uniform L is worth today: the models it adds are strict algebras, with no weak class defined yet.

## 3. What each option can and cannot do

| | Two-tier L kernel | Uniform L kernel |
|---|---|---|
| State and use a lemma over an object whose composition interchanges directedly (free V-algebras, E13 loop model) | **cannot**: every object is `ord` | can: leave C unmarked |
| Prove EH invertible inside an object | always (no hypothesis) | with C `iord` or `ord` (or `split` plus an `inv` input) |
| A lemma proved with no `ord` hypothesis holds in non-`ord` models | — | yes |
| Decide `inv` syntactically | always | at `ord` objects; elsewhere by certificate |
| Complete coherence insertion | computable (non-elementary) in arbitrary contexts; local insertion complete at pasting contexts | the same at `ord` objects; elsewhere only equal-image gaps are guaranteed |
| Run on an existing certified checker | yes | yes, on the `ord` fragment (same checker); non-`ord` heads need S3a |
| DJ / encode–decode as in P | no (S58) | no (S58) |
| Get `ord` for `A ⊗ B`, `glue^μ_Γ` without a rule | yes (axiom) | open (S61, §4) |
| Satisfy principle §0.4 (no global modes) | no: (O-all) is global | yes |

*Worked example: one development, both ways.* A development about ℕ and ℤ (spec §9.3–9.5) uses only objects that are `trunc ≤ 1`, so they are `ord` (spec §9.1). It reads the same in both kernels and is checked by the same 𝔉 checker. A development that wants a lemma about an arbitrary object C, such as "conjugation by a 2-cell is invertible", proves it in two-tier L with no hypothesis. In uniform L it proves it with `(C : ⋆)^iord`, or a weaker version for unmarked C, and the weaker version also applies in free V-algebras.

## 4. Closure of `ord` under the kernel's object formers (new item S61)

Proposition 1 needs (O-all) as an axiom. The question that separates "uniform L with `ord` on every variable" from two-tier L is which formers preserve `ord` *derivably*. Where they all do, an `ord`-by-default development in uniform L is two-tier L with no global axiom. The formers are those of spec §1.6.

| Former | `ord` derivable from `ord` inputs? | Source |
|---|---|---|
| object variables | declared | (T-var) |
| finite lax limits, Hom_C(a, b), cotensors | **yes** | (T-lim), the transfor entry lemma (`vestigial-review.md` §8.2); (T-hom) |
| μΔ, ⟦Γ⟧ := μ(Δ_Γ), colim := μ(Cocone) | **yes, with X declared `ord` in Δ** | (BREP-mark) / (O-init): ∀Δ.X carries X's marks. This is the initial model among `ord` objects. In 𝒦 and in every two-tier model it is the initial model. |
| `trunc n`, n ≤ 1 | **yes** | spec §9.1 (`trunc n ⇒ ord`) |
| general ∀Δ.Φ, Φ ≠ X | expected yes | sketch: under the target condition Φ is built from the X_i by limit-preserving operations, so ∀Δ.Φ should be Φ evaluated at the initial model, a finite limit of `ord` objects. Not checked. |
| internal homs B\A, A/B, \ᵐ | **yes for `ord` codomain (argued, below)** | this note |
| Gray tensor A ⊗ B | **open** | — |
| DESC total space glue^μ_Γ | **open** | — |

**Proposition 2 (argued).** If B is `ord`, so is each internal hom of chapter 8 with codomain B.

*Argument.* B `ord` means that for every object X′, every inner letter in the hom 𝒦(X′, B) is trivial (saturated reading, spec §3.6). Biclosedness makes 𝒦(X, [A, B]) and 𝒦(X ⊗ A, B) isomorphic, for the left or right hom as appropriate, *as hom ω-categories*. The chapter 8 multimap correspondence (X, A ▸ B) is natural in cells of every dimension, so it preserves composition inside the hom, and hence its inner interchangers. An inner letter landing in [A, B] in the hom from X therefore corresponds to an inner letter of 𝒦(X ⊗ A, B), which is trivial because B is `ord` (take X′ = X ⊗ A). The weak form transfers along the equivalence, since the saturated reading is invariant under equivalence of homs. *Gap:* the step "the correspondence is an isomorphism of hom ω-categories compatible with inner composition" is read off chapter 8's semantics in 𝒦 and in strict Gray-enriched models. In the kernel's wider model class it is part of what a model of chapter 8 must satisfy, and that class is not defined (S59(b), S49(g)).

**Open (S61).** (a) Is `A ⊗ B` `ord` when A and B are? (b) Is glue^μ_Γ[γ] `ord` when the diagram's objects are? (c) Check the ∀Δ.Φ sketch. In 𝒦 and every two-tier model all three hold trivially, since every object is `ord`. The question is whether they hold in every model of the kernel. If they do, add them as mark clauses (they are of (T-lim)'s kind). If one fails in some admissible algebra, then two-tier L proves a statement that is false there, and uniform L is right to refuse it. That would be the first concrete theorem that separates the two kernels on closed objects. Maps into A ⊗ B have no adjoint description, unlike maps into [A, B], so (a) needs a different argument.

## 5. What the evidence says

- The review's concern is the cost of uniform L. Every cost it lists is either confined to non-`ord` heads (§2) or shared with two-tier L (S58, S59(a), coTr_n beyond one-cut contexts). In the `ord` fragment, uniform L *is* two-tier L, including its certified checker, its exact `inv` test and its insertion behaviour (Proposition 1).
- Making two-tier L the kernel would add one global axiom. It would remove the non-`ord` models and the work they generate (S49(g), S59(b), S60(a′), E15(a), S3a), and it would make `ord` automatic for ⊗ and glue (S61). It would not repair DJ.
- Keeping uniform L costs nothing in the fragment every current example uses, as long as developments mark their objects `ord`. How those marks get written is the existing surface question Q3.3 (spec §3.8: per-declaration marks, inference of the weakest marks a proof needs, or sections). Under inference (Option B there), a proof that uses two-tier reasoning at C gets `C ord` inferred and stated, and one that does not stays more general. Once the marks are in place, the only remaining difference from two-tier L is S61.
- For the checker build (thread "Build a runnable kernel checker and dogfood proofs"), the consequence is direct. A v0.1 that runs heads with all objects `ord` on the certified 𝔉 checker is a correct implementation of the uniform kernel on that fragment, and it rejects, or defers to a later F_V stage, any head with an unmarked object. No fork is needed to start dogfooding.

## 6. Open items and owners

| Item | Owner |
|---|---|
| S61 (new): `ord` closure for ⊗, glue^μ_Γ, and the general ∀Δ.Φ sketch; Proposition 2's gap | unowned; new thread requested from the coordinator |
| S58: DJ over L | thread "Re-derive DJ and its consequences over uniform L" |
| S59, S60(c), S60(a′) | thread "Close Lemma 9.0 and non-ord lax functor gaps" |
| S49(g): weak model class, V's leastness | thread "Remove vestigial design elements"; outbox prompt ready |
| E15(a), S37(a), S37(e′) | ORPH (thread "Take over orphaned invertibility and colimit items") |
| S3a: F_V checker in all degrees | KERN, with thread "Build a runnable kernel checker and dogfood proofs" |
| How `ord` marks are supplied (default, inference, sections; Option E added, §7) | spec walkthrough, Q3.3 (existing) |
| Opt-in strict associators and units at `ord` objects (§7.2) | spec walkthrough, Q0.3 (Anthony's answer stands; fact recorded) |

## 7. Second review: "the default is backwards" (2026-12-16)

A second set of review notes (shared by Anthony, who thinks they are right) raises the same point more sharply. Uniform L charges a large tax in kernel complexity, algorithms and usability to support objects with directed internal interchange. Those objects do not occur in 𝒦. If every normal user has to tag objects `ord` to do ordinary category theory, the default is backwards. The notes also observe that Q0.3 (no semistrict surface) was driven by uniform L, and would reopen under two-tier L.

### 7.1 Where the default lives

Every item of the tax is confined to heads with an unmarked object (§2), so the argument is about **which objects are unmarked by default**. That is a surface question, not a kernel one. There are three arrangements, all on the same kernel judgments.

- **A. Two-tier kernel.** Uniform L plus (O-all) (Proposition 1). Every object is `ord`, and there is no way to say otherwise.
- **B′. Uniform kernel, unmarked by default.** The current spec, with Q3.3's inference (Option B there) adding the weakest marks a proof needs. The elaborator works in F_V and has to decide, while elaborating, whether an object must be assumed `ord`. Insertion and `inv` then run in the semi-decidable regime until it does.
- **E. Uniform kernel, `ord` by default, generalize afterwards.** The surface writes `^ord` on every object binder unless the user writes `^lax` (or `^iord`, `^split`). Elaboration, insertion and `inv` run entirely in the two-tier fragment: the certified 𝔉 checker, the exact top-row test, and insertion that is complete where two-tier's is. An optional, non-blocking pass then tries to drop each `ord` mark the finished term does not use, by re-checking the term in the kernel with that mark removed. That is inference (Option B) run as a downward search *after* elaboration, not during it.

*Worked example 1, an ordinary lemma.* Let C be a monoidal object and a, b : 1 ⇒ 1. Lemma: a ∗ b ≅ b ∗ a (Eckmann–Hilton).
- A: no annotation, proved by one coherence.
- E: no annotation. The elaborated statement reads `(C : ⋆)^ord`. The generalization pass tries to drop the mark, finds that EH₂ ∘ EH₁ needs inverses, tries `iord`, succeeds, and reports the lemma at `(C : ⋆)^iord`.
- B′: no annotation, but the elaborator must discover during insertion that the gap is directed and that `iord` closes it.

*Worked example 2, a lemma about a lax object.* Functors into a lax 𝒦 (spec Q0.3's example: (F₂ ; F₃) ; H against F₂ ; (F₃ ; H) with H : F → 𝒦).
- A: cannot be stated about a non-`ord` 𝒦.
- E: the user writes `(𝒦 : ⋆)^lax`. The associator is an equal-image gap, inserted in every row (Prop. 5.4).
- B′: no annotation.

*Worked example 3, ℕ and ℤ.* These are `trunc ≤ 1`, so they are `ord` in every arrangement, with no annotation and no difference.

**What separates A from E.** Exactly two things. (i) S61: under E, objects formed by ⊗ or glue from `ord` inputs are `ord` only once S61 supplies the clauses. Until then, heads at such objects drop to the F_V path (or are refused by a v0.1 that implements only the fragment). Under A they are `ord` by axiom. (ii) Under A, the generalization pass and the `^lax` escape do not exist, and theorems hold only in two-tier models.

**What separates E from B′.** Statements end up the same, since both report the weakest marks the proof uses. The difference is the order. E elaborates in the decidable fragment and generalizes afterwards with kernel re-checks, each a plain kernel call. B′ elaborates in F_V and specializes when it gets stuck, which puts the semi-decidable searches (COH-cert, directed insertion) on the critical path of every ordinary proof.

So the evidence does support the review's practical claim: an unmarked default makes the proof assistant pay the F_V costs on ordinary mathematics. Point 1 of §0 still holds, though: fixing the default does not require a kernel change. Under E, users see exactly A's behaviour, except that ⊗ and glue wait on S61, plus an opt-in escape to lax objects. I have added E to spec §3.8 Q3.3 as an option with this comparison.

### 7.2 Semistrict surface (Q0.3)

The notes say Q0.3 would reopen under two-tier L. The relevant fact holds already, in either kernel. ≈_{A,U} is conservative over the Gray kernel 𝔉 in every finite context and degree (R1.222, `conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md` §2). It fails only over V and the partial Gray quotients (degrees 5–6; `Surface/SemistrictCounterexampleA.agda`). A context whose objects are all `ord` is, by Proposition 1, a two-tier context. So strict associators and units are conservative there, and spec Q0.3 already lists this ("strict associators and units only where every object is `ord`"). Anthony's answer to Q0.3 (insertion, no definitional strictness) was made knowing that, and it is a preference, not a consequence of the kernel. What changes under arrangement E or A is the *reach* of the option: with `ord` as the default, "where every object is `ord`" means every development that does not write `^lax`. One case is still open in both kernels: a context mixing `ord` and lax objects, with strictness applied only at heads whose objects are all `ord`. Conservativity there needs E15(a)'s mixed quotient and is not covered by R1.222. I've added this fact to Q0.3 without changing Anthony's answer.

### 7.3 Points 4 and 3 of the second notes, as they bear on this comparison

- *split_F (point 4).* `split_F` is a uniform-L device: it constrains inner crossings at non-`ord` objects, and `ord` implies every `split_F`. Under A it disappears. Under E it is reachable only through `^split`, so ordinary users never see it. Whether the kernel should expose the parametric family or a single `split` is a separate design question, not settled here. *[Settled 2026-12-16 (ledger S63, `archive/split-kernel-form.md`): a single kernel mark `split`; the selections are theorems about the kernel.]*
- *Term size (point 3)* is the same in both kernels on the `ord` fragment, since the terms are the same (Proposition 1). It belongs to the checker and sharing work (E9, thread "Build a runnable kernel checker and dogfood proofs").

## 8. Third round: three places the reviewer says uniform L still leaks (2026-12-16)

The reviewer accepted that S58, S59(a) and coTr_n do not separate the kernels. They then named three places where uniform L still costs something on `ord` developments. Each is checked below.

**8.1 TCB size: correct, and it is the real difference between A and E.** Under arrangement E, the trusted kernel still contains the F_V rule in every dimension (S3a, unimplemented), the simple-witness forced-lift check, (COH-cert), the mixed device V + S(Δ) (until E15(a)), and the `iord`/`split`/`ord` family (a single `split` since S63). None of it runs on an `ord` development, but all of it has to be specified, formalized and trusted. Under A none of it exists. §0 point 3 ("no fork needed") is about what developments can do and how they are checked. It does not hold for TCB size, and this note should have said so. One mitigation is a staged kernel: the trusted core is the 𝔉 rule plus the (COH-ord) gate, and a head with a non-`ord` object is *refused*, not decided, until the F_V extension is built and verified. A v0.1 kernel of this kind has exactly two-tier L's TCB plus the gate. It is a sub-kernel of uniform L, sound for every uniform model, so nothing proved in it has to be redone if the F_V extension is added later.

**8.2 Leaks out of the `ord` fragment: one of three is real.**
- *S61:* real. The new thread is to own it (requested 2026-12-16). Until it closes, ⊗ and glue objects are outside the fragment under E.
- *S60(c):* already being closed in both kernels without marking W. The S60 thread's collapse lemma replaces each head that sends summands to identity-like data at an unmarked object by the head over the context with those summands removed. The type is the same after the collapse, and every remaining hom-target is the target of a non-collapsed summand, so (COH-ord) accepts it. That weakens Lemma 9.0's hypothesis (thread "Close Lemma 9.0 and non-ord lax functor gaps"; write-up pending). So generic domains W need no `^ord`.
- *Annotation tax and silent drops:* not a consequence of §0.1. §0.1 forbids *per-file* settings and defaults. A language-wide elaboration convention, the same in every file and writing the mark into the kernel context, is allowed (it is Q3.3 Option E). Under E nobody writes `^ord`, so nobody can forget it. A head that does drop to the mixed device stays sound, since that device is a sound sub-procedure, and the elaborator can report the drop instead of hiding it.

**8.3 Q0.3: the history is different from the reviewer's account.** Strict associators and units were not rejected everywhere because they fail at non-`ord` objects. Q0.3 records that Anthony was offered switches "each allowed exactly where its conservativity theorem holds", including "strict associators and units only where every object is `ord`". He chose insertion as a preference. The uniform-L failure narrowed where a switch could apply. It did not force the global choice. The reviewer is right that under an unmarked default, the switch's reach was small. Under E or A it covers every development that does not write `^lax` (§7.2).

**8.4 The reviewer's synthesis, item by item.**
1. *S61 and S60(c) as must-haves:* agreed. S60(c) is owned and closing. S61 is requested.
2. *S49(g) as the gate:* consistent with §0.4. A concrete negative answer would be a recorded reason to specialize. Two refinements. (a) Per standard 1, an open S49(g) is not by itself a reason to drop uniform L. (b) A negative answer, meaning V is a T₁₂ artifact and not the sound profile of the weak class, points first to *replacing V* with that class's profile, which would still be a uniform device. It points to two-tier L only if the weak class itself fails to exist or makes inner interchange invertible. The outbox prompt asks exactly this (Q1: the sound acceptance profile, "or prove that it is not V's").
3. *The `ord` fragment first, for the runnable checker:* agreed, and already sent to that thread. With 8.1's staged kernel, that checker is also the v0.1 trusted kernel.

**Updated summary.** On what developments can do and how they are checked, the two options coincide on the `ord` fragment, except for S61. On TCB size, A is strictly smaller until the F_V extension is built, and 8.1's staging gives E the same TCB in the meantime. What the option of uniform L buys is that statements stay valid in non-`ord` models, plus a decision rule: keep the V layer if S49(g) confirms it and S61 holds, and replace it as point 2(b) says if not.

## 9. What uniform L's extra expressiveness buys (answer to Anthony, 2026-12-16)

- *Models:* strict algebras whose objects interchange directedly (free V-algebras, the E13 loop model). None of them is 𝒦, and no weak class of this kind is defined.
- *The spec's stated payoff* (old §2.3, "What uniform L adds"): objects that are themselves oriented categories. Those are not objects of 𝒦, and asking for "the category of oriented categories" as an object would be universe-like.
- *Expressible statements:* directed Eckmann–Hilton, split marks, layering-sensitive lax functors. All are about non-`ord` objects, and no chapter 6–9 construction or planned development uses them. Lax-interchange structures such as duoidal categories are explicit data in either kernel.
- *Theorems:* uniform L proves nothing that two-tier L does not, and two-tier L loses nothing true in 𝒦.

On that evidence Anthony chose two-tier L.
