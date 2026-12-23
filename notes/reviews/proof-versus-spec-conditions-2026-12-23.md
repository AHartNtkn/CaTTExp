# Conditions in the soundness proofs, against the rules in the spec

*2026-12-23, by "Review the Rocq port", at the coordinator's request. By hand, argument level. Occasion: (S-coh₁) was unsound as written, because the spec had lost a condition that its proof uses. This note compares every primitive rule of the spec and of the kernel sheet with the statement that its soundness proof proves (the places are in `kernel-coverage.md`). It does not check the proofs again. Derived rules are compared only where the table says so.*

## 1. Result

Four more rules were unsound as written. In each case the proof is right, and the rule had lost one of its conditions. All conditions are restored in the spec and on the sheet, and `kernel-coverage.md` has a column for the comparison.

| # | Rule | Lost condition | Where it was missing | Effect |
|---|---|---|---|---|
| F1 | Gap marks, (source) | **every** input of one block is `grpd_1`, not some input | spec §8.1, sheet §8 | **unsound**: every interchanger would be `inv` |
| F2 | (PROP) | every scheme that marks an ∃-clause, or is concluded by a ∀-clause, is itself a property | spec §3.9, sheet §4 | **unsound**: FULL would accept a proof-relevant scheme |
| F3 | Certificates | no ∀-clause of the conclusion Q has parameters; a parameter-free mark clause needs a member | spec §3.9, sheet §4 | **unsound**: every cell would be `inv` |
| F4 | Certificates | guardedness: an instance of a template being defined is only ever a member itself | sheet §4 (the spec has it under (CYL-ind)) | the sheet's rule was too liberal |
| F5 | (O-init-g) | every capped sort that X depends on carries `grpd_k` | spec §9.1 | **unsound** with several sorts |
| F6 | (O-colim) | the cocone cell of every positive-dimensional variable of Γ is `inv` | spec §9.1, wording | false on one reading |
| F7 | `rel`; (GRPD-intro-rel); (S-intro) | hd(t) ≥ k; S, T, p do not mention the generic variables; P has no ∀-clause with parameters | sheet; sheet; the spec's bullet | the spec, resp. the sheet, had it |
| F8 | Gap marks, (closure) | a nullary cut that would empty a block concludes nothing | spec §8.1 | wording: blocks are nonempty |
| F9 | (SLOT-coh), (SLOT-coh⊗) | the `inv` cells over one hom form a pasting context; the type has only allowed heads; Π is least | the first on the sheet; the second in both; the third in the spec | the sheet's rule identified two parallel `inv` cells |
| F10 | (coh) with destructors | the entries of the context carry no marks | spec §1.4, sheet §2 | implicit |

F4, F7 and F9 (first part) are gaps of the sheet only. The spec had the condition.

## 2. The unsound ones

**F1. (source).** The proof is `vestigial-review.md` Prop. 9.3: κ_{A,W} is an equivalence when A **or** W is an ∞-groupoid. A and W are the whole blocks ⊗P and ⊗Q. The clause asked for "some input of P, or of Q".
- Let n : (A, W ▸ A ⊗ W) be the universal multimap, and u : (⊤, A ▸ A) the unit law, which exists by (A1).
- t := n ∘ (u, 1) : (⊤, A, W ▸ A ⊗ W). By the old clause t mix(⊤ A | W), since ⊤ is `grpd_1`.
- Cut the point of ⊤ into the first slot. By (closure) the result has mix(A | W), and it is joined to n by an `inv` cell. By `conj`, n mix(A | W).
- By (C1′) every multimap out of (A, W) then factors through A × W, so every interchanger is `inv`, and two-tier L collapses to P.

For singleton blocks the old and the new clause agree. Every use in the notes that I found is at a singleton block, so nothing else changes: `k-core-inputs.md`, `groupoid-core.md`, `truncation-of-initial-models.md` §2, `reviews/globe-test-gt-check`, spec §§9.0, 9.6. The attribution "derives the source clause" of (MIX-intro) (spec §8.1) is also for a block that is a groupoid as a whole.
The sent prompt `conjectures/outbox/semistrict-surface-heads-r7.md` states the old clause in its list of rules. It has been answered, so it is left as sent. The four r7 answers on file do not mention the clause, `grpd_1` or gap marks (text search), so none rests on the false form.

**F2. (PROP).** `property-certificates.md` has the conditions (PC-mark) and (PC-∀). The spec's rule asked only for the cells ζᵢ over the ∃-clauses. Let P(t) := "t carries R", one parameter-free mark clause, with R proof-relevant, for example LAdj. P has no ∃-clause, so the recipe is empty and P passes. But P-evidence is R-evidence, which is not unique. FULL at P then has an ι that is not fully faithful in any model, while (FULL-lift) says that it is.

**F3. Certificates.** `mark-schemes.md` §9.2 and Theorem 9.5′ item 6′ (S3) restrict certificates to conclusions Q without ∀-parameters. The spec's recipe asks for "terms for Q's ∃-clauses, and a member for each clause mark" and did not say what happens at a ∀-clause. Let P(t) := ∀ z. z Inv. The template with conclusion "t carries P" has an empty recipe, and (S-∀) then gives z `inv` for every z. This is the same example that broke (S-coh₁).

**F5. (O-init-g).** The proof (`object-marks.md` §7.2) is for one unmarked sort. The clause is read at "Δ as in T-init", which allows several sorts, some of them capped. Take Y : ⋆^{≤1} with p : ⊤ → Y and l : p ⇒ p, and X with one constructor c : Y → X. Then Y = Bℕ, and X = Bℕ is not `grpd_1`, although X is unmarked and there are no fixed objects. (T-init) already has the corresponding condition for its own object marks. The native checker is not affected: it has no (O-init-g) clause.

## 3. F6

If "marked by μ" and "declared `inv` in Γ" are read as two separate ways to pass, the second leaves the cocone cell of an `inv` variable unmarked. The colimit of ⊤ → ⊤ along an `inv` arrow is then ⟦D¹⟧, not a groupoid. Chapter 6 §6.1 gives such a variable an `inv` cocone cell, so the clause is right, and it now says so. `object-marks.md` §7.2 gave a wrong reason (the unit and composition laws of a lax transformation, which a finite cocone context does not have). It is corrected there.

## 4. Checkers

No checker accepts a false instance through F1, F2, F3 or F5: none implements the (source) clause at blocks, certificates, (PROP), or (O-init-g) with several sorts. So nothing machine-checked depends on the lost conditions. By standard 9 the Rocq encodings should take the repaired form from the start, with the three collapses above as refused examples.

| Item | Owner |
|---|---|
| Rocq: certificates and (PROP) with F2, F3, F4 and the refused examples | "Settle the kernel mark judgment" |
| Rocq: (source) with F1 and the refused example | "Settle chapter 8's multimap judgment" |
