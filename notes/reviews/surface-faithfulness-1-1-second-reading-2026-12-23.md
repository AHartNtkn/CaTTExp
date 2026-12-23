# Second reading of `surface-faithfulness.md` §1.1: indexes in normal form

*2026-12-23, thread "Settle what the surface may identify", second reader, at the coordinator's request: try to break §1.1. Level: argument. The first reading is the addendum of `surface-faithfulness-s3-reading-2026-12-23.md`.*

## Verdict

**No counterexample found. Lemma N and the surface convention hold, with four repairs to the statement (R1–R4).** None of the repairs changes the conclusion, that (F1), (F2), (CL), (LF), (LF-χ) and T-1 serve only Theorem G and can go from spec §5.4.2. Two points are not repairs. R5 is a dependency, and R6 is the confirmation the coordinator asked for.

## The three questions

**1. Are indexes closed everywhere they occur? Yes, with R1 and R2.**
- There are no universes, so there are no index variables. An index is always a context written out in the term, never a parameter of a definition, scheme or binder.
- Inside a named definition the index is part of the body. Definitions are unfolded first (§1), and the index is literally the same after unfolding.
- In a scheme's template, an index can mention only its own variables. Instantiating the telescope substitutes the parameters, not the index.
- **R1. "Built from its own variables by coherences" is too narrow.** Spec ch. 6 §6.1 takes Γ to be **any finite context** of the kernel. So an index boundary can contain non-pure subterms: a former applied to index variables (a product or cotensor of an object variable), or a projection t⁻ˡ of an `inv`-marked variable. (P) is stated for pure computads, so Lemma N's proof does not cover such boundaries as written.
  - *Repair:* extend the clause on planar substitutions to every **maximal non-pure subterm** of a boundary. Its arguments are normalised first, by recursion on the nesting (a nested index included), and then it is an atom, with one variable of D for each ≈-class of atoms.
  - The proof then goes through, because V_∞ treats atoms as generators. This also covers marks: marks are forgotten in D and restored, as in the collapse lemma.
- **R2. What is not an index.** BREP's signature Δ, the telescope Π of a universal clause, and FULL's binder are **not closed**, since they may mention parameters. So §1.1 must not be applied to them.
  - Δ is covered by point 2 of §1, (BREP-cone).
  - Π is covered by displayed premises (point 4; the r7 cure (D)).
  - §1.1 should say this in one sentence, because "index" is used loosely elsewhere.

**2. Are normal forms stable under substitution and unfolding? Yes.**
- Θ and its table are closed, so a substitution in the ambient context does not reach them, and unfolding is literal.
- **R3. Lemma N's hypothesis.** Since §1, ≈ compares an index **literally**. So "Θ ≈ Θ′ implies nf Θ = nf Θ′" is trivial as written. The intended hypothesis is the boundarywise relation: corresponding boundaries are ≈, with (i′). The lemma should say so.
- **R4. Computed indexes and signatures.** Some rules build a new index or signature from an index, for example colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), cone and cylinder shapes, and cotensors [Dⁿ, –].
  - The convention should say that nf is applied to the **written** Γ before such a construction. The derived object is then compared literally, and for a signature by point 2.
  - Otherwise Cocone(Γ; X) and Cocone(Γ′; X) for Γ, Γ′ with the same nf would not be literally equal. That would be harmless for soundness, but it would defeat the purpose.

**3. Is the normal form reached by kernel cells, or only by a surface choice? By a choice, joined by a kernel term.**
- nf Θ is an index of T, and Θ ⇝ nf Θ is a weak identity whose comparison lim_Θ[θ] ≃ lim_{nf Θ}[θ] is a term of T (`r222-full-kernel.md` §4.8). So the kernel can always reach it.
- The choice of the lifts L, one per value, is the elaborator's. The kernel never needs to know that nf Θ is normal: it type-checks the index as written.
- **R5. A dependency, not a repair.** The elaborator must decide equality of values in V_∞, to pick one lift per value and to type the diagram θ against nf Θ. That needs (i′) to be decidable, or at least the part the elaborator uses. If it decides less, a user's diagram whose entry types match only by (i′) is refused. That is a loss of completeness, not of soundness. It is item 5 of §6, owned by this thread.

## R6: what I tried that did not break it

- *Index maps.* nf is not functorial: for γ : Γ → Γ′, γ(L(w)) and L(γ w) can differ by a pure cell. But no rule of the spec takes a map **between two indexes** as an index premise. Diagrams, R_μ and restrictions along legs are arguments, where ≈ applies by congruence. So no coherence of chosen comparisons for composite index maps is needed.
  - If such a rule is added later, this has to be looked at again.
- *Loops at scalars.* The old loops p_κ ; q⁻¹ came from index conversions κ. With literal indexes these do not arise. Word conversions inside diagram values are arguments, and §3 handles them.
- *Entries typed by (i′).* By §1.2 an entry is checked against P(w)[c] by ≈. At the generic shape, P(w) and P(w′) for boundaries with the same value have the same value, so they are ≈ by (i′), and by stability also at c. No inserted cell depends on the route, so Theorem G is not needed.

## Owners

| Item | Owner |
|---|---|
| R1–R4 into §1.1 | the author of `surface-faithfulness.md` |
| R5: a decision procedure for value equality, the normal form of closed pure words | "Settle what the surface may identify" (item 5 of §6) |
| The spec change, once both readings are in: Q0.3 and ch. 5 §5.4 | "Settle what the surface may identify" |
