# One sort of objects in chapter 8 (ledger S40)

*Thread "Decide colimit and free-object primitives" (T3), 2026-12-14. Source of the question: `design-preference-audit.md` §2.3. Inputs: `spec/08`, `closed-structure.md` F.7.4 §2 and §4 (Lemma GB-ext), `design-decisions.md` §4 (GB-shape, options K0–K3), `unified-engine.md` §5 (U4), ledger C5.*

## 0. Summary

- **Where K3 fails.** Option K3 of `design-decisions.md` §4.3 (one sort) was rejected because "conservativity over L is lost". The precise failure is **step 4 of Lemma GB-ext**, the point-extension argument that no data rule enters a derivation of a pure judgment. Under one sort, two kinds of entries give a profile with a data input and a pure output: the evaluation e^ℓ_{A,⟦Θ⟧} : (A, A\⟦Θ⟧ ▸ ⟦Θ⟧), and context entries y : (A ▸ ⟦Θ⟧). The step is a **proof technique**. No counterexample to conservativity under one sort is known.
- **What the sort split protects.** It protects only the probe copy of the pasting shapes. Chapter 7's free objects ⟦Θ⟧♭ are data objects already, reached by every rule of chapters 6–9, and "the cells of ⟦Θ⟧♭ between L-terms are L-terms" is ledger C5, open in its weak half (C5a, blocked on E11) whatever chapter 8 does. Under one sort, §8.5's conservativity statement becomes C5 for the whole kernel (written C5⁺ below), with no further obligation. It also becomes the *stronger* form that K2 does not claim: pure judgments exactly L's, up to equivalence (§2).
- **Two one-sort presentations.**
  - **S1:** one sort, and keep the multimap judgment. Probes are chapter 7's free objects. GB-shape becomes vacuous (ι_Θ = 1), the sort discipline disappears, and there is one ⊤ (S26m).
  - **S2:** no multimap judgment. This needs a primitive that turns elements of an internal hom into ambient cells functorially in every dimension. That is the lax-functor question S43, so S2 cannot be decided before S43.
- **Verdict on the evidence so far: S1.** Adoption waits on one proof: Response 2's exactness argument re-run without the sort split (§4, item S40(a)). Conservativity under S1 is C5⁺, which K2 needs anyway for ⟦Θ⟧♭.

## 1. The step that fails

Lemma GB-ext step 4 (`closed-structure.md` F.7.4 §4) says: in the free data model, a tree with pure output has only pure vertices, *because no profile has data inputs and a pure output*. The syntactic form is the sort discipline of spec §8.1: the output of a row and every object variable in an output position is non-representable, and a context entry with representable output has only representable inputs.

Under K3 (probes are data objects), two things break that hypothesis.
1. **Rows with a probe output.** The left evaluation row at C := ⟦Θ⟧ has vertex e^ℓ_{A,⟦Θ⟧} : (A, A\⟦Θ⟧ ▸ ⟦Θ⟧). Its input A\⟦Θ⟧ is data and its output is a probe. Example: for a pure t : (⟦Δ⟧, ⟦Φ⟧ ▸ ⟦Θ⟧), the derivation e^ℓ ∘ (1, c_{left,0}(t)) of a pure judgment passes through data rules. That one is harmless, since it is ε-equivalent to t. The point is only that the *argument* no longer excludes such derivations in general.
2. **Hypotheses into a probe.** y : (A ▸ ⟦Θ⟧) with A a data atom is a well-formed entry. With x : (⟦Δ⟧ ▸ A) it gives y ∘ x : (⟦Δ⟧ ▸ ⟦Θ⟧). This is a hypothetical pure judgment. Conservativity is about pure contexts, so this alone is not a failure, but it again defeats step 4's proof.

Neither item is a derivation of a pure judgment in a pure context that is not already one of L + p + pt up to equivalence. So K3's rejection rested on the loss of a proof, not on a known counterexample. Per standard 1, that calls for an attempt at a proof, which is §2.

## 2. Conservativity under one sort reduces to C5⁺

Write **C5⁺** for ledger C5 stated for the whole kernel (chapters 1–9): for every pasting context Θ, every cell of ⟦Θ⟧ (an element ⊤ → ⟦Θ⟧ or a cell between elements) is connected by an invertible cell to the image under η_Θ of an L-term over Θ, and no two distinct L-cells are identified.

**Proposition S40.1 [argument level].** Under S1, assume C5⁺. Then every pure judgment (⟦Δ₁⟧, …, ⟦Δₖ⟧ ▸ ⟦Θ⟧) derivable in a pure context is connected by an invertible cell to the image of an L substitution Θ ⊢ σ : Δ₁ ⊗ … ⊗ Δₖ. The same holds for cells between such judgments.

*Argument.*
1. By the probe-pair and unit rows, (⟦Δ₁⟧, …, ⟦Δₖ⟧ ▸ ⟦Θ⟧) ≃ (⟦Δ₁ ⊗ … ⊗ Δₖ⟧ ▸ ⟦Θ⟧), an ordinary map between free objects (the empty tensor is ⟦D⁰⟧ = ⊤).
2. By LIFT₀ (= INIT-J1 for μ(Δ_Γ), spec §7.2), a map ⟦Γ⟧ → ⟦Θ⟧ is a Γ-shaped diagram of elements of ⟦Θ⟧ up to an invertible comparison. Here Γ = Δ₁ ⊗ … ⊗ Δₖ, a Gray context of pasting shapes (spec §5.3).
3. By C5⁺, each cell of that diagram is an L-term over Θ up to an invertible cell. The diagram is then an L substitution Θ ⊢ σ : Γ, with an invertible comparison assembled entry by entry (the comparisons compose because Γ's entries are ordered and each entry's type mentions only earlier ones).
4. For cells, the same argument applies one level up through LIFT_n (Lemma U4.5 with B = ⊤). ∎

**Comparison with K2.** K2 proves syntactically that the pure judgments are those of L + p + pt, **with no equations**, and explicitly does not claim "exactly L's" (`closed-structure.md` F.7.4 §4 step 4). S1 with C5⁺ gives "exactly L's, up to equivalence". K2 still needs C5⁺ for chapter 7's ⟦Θ⟧♭, because maps into ⟦Θ⟧♭ are unrestricted data maps in K2 too. So S1 adds no open obligation, and it turns a duplicate syntactic guarantee into the one semantic statement both options already depend on.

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
   - S1: the same terms, now connected by invertible cells (both are maps ⟦D¹ ⊗ D¹⟧ → ⟦D¹ ⊗ D¹⟧ after the probe-pair row, and by Proposition S40.1 both are L substitutions up to equivalence).

## 5. Comparison

| | S0 (K2) | S1 | S2 |
|---|---|---|---|
| Sorts of objects | 2 | 1 | 1 |
| Multimap judgment | yes | yes | no |
| Bridge rule (GB-shape) | yes, one per Θ | none | none |
| ⊤ heads | two (S26m) | one | one |
| Conservativity over L | syntactic, L + p + pt with no equations | exactly L up to equivalence, from C5⁺ | as S1, if S43 gives the functor primitive |
| Exactness over the lax-grid model | proved (Response 2 + GB-ext) | open: re-run without the split, S40(a) | open |
| Decidable | yes | yes | depends on S43 |
| Sound in Cat_ω | yes | yes | yes |
| Open obligations it depends on | C5⁺ (for ⟦Θ⟧♭) | C5⁺, S40(a) | C5⁺, S43 |

## 6. Verdict and open items

**S1, on the evidence so far.** It removes a sort, a bridge rule and a duplicate ⊤ (P3, P5, P6). It keeps decidability and soundness. Its conservativity rests on C5⁺, which S0 also needs, and it yields the stronger "exactly L" form. Its one new obligation is S40(a).

**What would overturn this.**
- S40(a) failing: a reflection step that genuinely needs data-to-probe homs to be empty. S0 would then stay.
- A counterexample to C5⁺. That would hit S0's ⟦Θ⟧♭ too, and conservativity of S1 would then fail where S0's probe copy is protected.

**Open items (owner: this thread).**
- **S40(a)** Re-run Response 2's localisation and initiality argument (`closed-structure.md` F.7.4 §4, steps 1–5) with one sort, i.e. with data-to-probe maps allowed. Sketch in §7; independent check requested.
- **S40(b)** If S40(a) holds: the spec change for chapter 8 (delete GB-shape and the sort discipline, read ⟦Θ⟧ as the free object), and the Agda change (`Gray/Biclosed` sort discipline, one ⊤).
- **S2** is recorded as dependent on S43 (lax functors), owned by the thread that has S43.

## 7. S40(a): the exactness argument with one sort [sketch, 2026-12-14; independent check requested]

Response 2 builds the free data model as a reflection L : Psh → Loc of a presheaf category of operation spaces at a set J of maps (grid Segal and completeness maps, and the table maps of the rows), over the probe base P (Gray maps between grids and globes in Cat_ω). Steps 1, 2 and 5 of GB-ext do not mention the sort split. Steps 3 and 4 do, and are replaced as follows.

- **Step 3′ (representables are local).** For a probe Θ, the representable y⟦Θ⟧ is J-local. For a grid Segal map j : S → G (S the spine of the grid G), Map(yG, y⟦Θ⟧) = Cat_ω(G, Θ) and Map(S, y⟦Θ⟧) = lim Cat_ω(pieces, Θ) = Cat_ω(colim pieces, Θ) = Cat_ω(G, Θ), because grids are the colimits of their spines in Cat_ω. Completeness maps go the same way, and the table maps are inverted because Cat_ω is itself a model (the rows are equivalences there). So L(y⟦Θ⟧) = y⟦Θ⟧. This replaces "data-to-probe homs are empty". Data-to-probe homs may be nonempty, and they are computed in Psh by mapping into the representable, so the reflection does not change them.
- **Step 4′ (pure homs).** For a signature Σ with no generator whose output is a probe, the free Σ-model's pure homs are maps between representables in Loc, hence P's homs by step 3′ and Yoneda. A generator y : (A ▸ ⟦Θ⟧) in Σ is a hypothesis. The free model then lives over the slice of y⟦Θ⟧ at A, which is again presentable, and the localisation of step 1 goes through in the slice. Pure homs can grow only through such hypotheses, which is the expected hypothetical reading.
- **Initiality (step 5)** is unchanged: formula (3) follows from the reflection and the free-corolla property, with Σ now allowed to contain generators with a probe output.

So, on this sketch, exactness holds under S1 with the same proof outline, and the sort discipline was used only to make step 4 syntactic. **What the check should look at:** whether the table maps of the rows with C := ⟦Θ⟧ (e.g. the left evaluation row into a representable) are among the maps J inverts. If so, the residual A\y⟦Θ⟧ must exist in Loc and be computed by the right adjoint, which holds because Loc is presentable and closed. Also whether adding generators with a probe output keeps the cellular description (5) of Response 2. They are compact.

**Status of the verdict.** If the independent check of this section passes, S1 is adopted (S40(b)). If it fails, S0 stays, and the failure goes into `design-decisions.md` §4 as the reason K3 is rejected.
