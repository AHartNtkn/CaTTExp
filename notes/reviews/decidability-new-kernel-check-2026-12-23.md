# Check of `decidability-new-kernel.md`

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", at the coordinator's request. It covers P1, P2 and the planar side condition (§2, §4.1, §4.2 of the note), against the rules as they now stand in the spec. P3–P6 were only compared with the sheet, where the repairs are in place. Argument level, except the examples marked "run", which were evaluated with `rocq/Core/Contract.v`.*

## Verdict

**Checking is decidable and types are unique for these rules. The note needs three corrections, and none of them changes that conclusion.**

| Claim | Result |
|---|---|
| P1: the order of contraction decides acceptance | holds, run |
| P1, repair by displaying the list with its ends | holds, and it is harmless (Proposition 1 below) |
| P1, other repair, "always remove the variable declared later" | **fails**, run (C1) |
| P2: the type program is not total with opaque definitions | **not true with the binder**, nor with (nat). True only for a first-or-last form without naturality (C2) |
| The planar test reduces to chapter 2's test by currying | holds for the values, but **vertices without cells cannot be dropped in nested coherences** (C3) |

## P1. The order of contraction

*The example holds.* Take Θ = (x, z, f : x → z, y, c : y ≡ x) with the type y → z. Removing y is accepted. Removing x leaves (z, f : y → z, y), which is refused, because f stands before its source. The context and the type are well typed, so the refusal comes from the choice (run).

**C1. The canonical choice does not work.** The note offers "always remove the variable declared later", if Θ₀ ⊢ps does not depend on the choice whenever some choice succeeds. It does depend on it:

    Θ = (x, z, y, f : x → y, z′, g : y → z′, c : z ≡ z′),   type x → z

- Removing z′, the later one, leaves (x, z, y, f, g : y → z). This is a context, but z stands too early for a pasting context. Refused (run).
- Removing z, the earlier one, leaves (x, y, f, z′, g : y → z′). Accepted (run).

So, in the inherited order, the list has to be displayed, as the sheet and chapter 3 now say. `labels_for` in `Contract.v` makes the canonical choice, so in the inherited order it finds no term here. It only proposes labels, and the rule reads the displayed ones, so this is a gap of the elaborator and not of the rule.

**The choice from left to right does not work either, in any order of what is left (run, 2026-12-23).** Take x, y, p : x ≡ y, q : x ≡ y, d : (p⁻¹)⁻¹ ≡ q, f : p ≡ q, e : W(f) ≡ d, with W(f) : (p⁻¹)⁻¹ ≡ q the coherence over (x, y, p, q, f), and the type y ≡ x. From left to right, y := x and p := refl, then q := (refl⁻¹)⁻¹ and d := refl. Now f : refl ≡ (refl⁻¹)⁻¹ has no variable end, and it stays. If f and e are contracted instead of d, all is well: q := p, d := W(refl). Exactly four of the 243 lists are accepted. So a kernel or an elaborator that computes the list has to go from the highest dimension down, or to search.

> **Proposition 1.** Let two lists contract all cells of type ≡ of Θ, and let both results be pasting contexts. Then the results are the same context up to the names of the variables, and the two substitutions κ agree under that renaming. So the two lists accept the same types A₀, with the same values. (In Rocq: `runs_unique` for Γ₀ and κ, for any two lists that contract to a pasting context. `contraction_unique` states it for two accepted terms over the same A.)

*Proof.* Each κ is a most general solution of the equations u = y, c = refl_u, one pair for each cell c of Θ (see the correction below: one pair for each cell *that the list contracts*). Two most general solutions differ by a renaming. So the two results have the same entries, up to names and order. A pasting context is determined, with its order, by its entries: CaTT's order of the variables is read off the sources and targets. ∎

*Correction (machine-checked, `contraction_unique` in `rocq/Core/ContractOrder.v`).* The proposition holds, but the first sentence of the proof is not right. A cell of type ≡ can also be removed as the variable end of a higher cell: in (…, y : a ≡ b, c : α ≡ y) with α an associator, y goes to α and not to refl. So the two lists can contract different cells, and they solve different equations. The missing step is that both κ send the same cells to refl. By induction from the highest dimension down: let the first list send y to refl, and let the second remove y as an end. Then y is joined, by cells that the second list contracts, to a cell that it contracts or to a term s that is not a variable. Those joining cells are one dimension up, so both κ solve them. In the first case the second κ sends y to refl. In the second case s goes to refl under the first κ, so s is itself a refl, and it stays one under the second. After this step each κ solves the equations of the other, and the proof goes on as above.

So a display chooses nothing that matters. Two terms that differ only in the list are joined by a cell of type ≡, by one coherence over Θ, since both have the value of the contraction. (On paper this is clear when CaTT's coherence case accepts them. In the operation case the coherence between them has to use every variable of Θ₀, which needs an argument about top cells and boundaries. It is not needed if the term does not display the list at all, see the next paragraph.) Types stay unique, since the type A₀[σ] does not mention the list.

*For Δ,* the demand that Γ₀ is well formed in the inherited order loses nothing. The arguments of a term list all faces, so if u does not mention y, no variable of u has y in its type. So Δ can be written with the variables of u before y, for one cell after the other, and then Γ₀ is well formed.

*A better repair (added after the first version).* `Contract.v` lets the index list what is left **in any order**, and displays that order. Then both choices are accepted in both examples (run: x → y, z in the first, and x, y, f, z, g in the second). With Proposition 1, all complete lists accept the same types, so P1 disappears instead of being displayed away. The checker still finds nothing. There is a second reason: the dual of a pasting context is a pasting context only after reordering, so a rule that keeps the inherited order is not stable under duality. The spec and the sheet still ask for the inherited order, for Δ and for Θ. I recommend the displayed order there. The demand that Γ₀ is well formed stays, in the displayed order.

*Texts that still omit the list of Θ:* the sheet's §1 (raw syntax), chapter 1 §1.2 (the sentence after the grammar and the table of displayed boundaries), and chapter 3's paragraph "Decidability". Corrected with this review.

## P2. The type program

**C2. An opaque definition is no obstacle, with the binder or with (nat).** The note says that BREP-β gives the naturality cell "only for a term whose body the checker can see". That is not so. Lemma N (`brep-without-higher-cells.md` §6) uses the term t : S → T only through its values t[ρ] at models ρ. For an opaque h[–] the value at ρ is h[ρ], by substitution, and the cone W → T(ρ) given by s ; h[ρ] is an ordinary cone. Its β at σ and at τ is all that the proof takes. With (nat), the cell is one instance of the rule with the term displayed. So neither repair (i) nor (ii) is needed, and (i) would forbid useful signatures for no reason.

*What is true:* in a first-or-last form **without** a naturality clause, the cell for an opaque term cannot be built. This is an argument for (nat) in that form, not for a restriction on terms.

*Termination.* Let T_d be the target of the entry number d, and u : S → K an end of an arrow in the limit T_d. Lemma N uses the signature Δ_{<d} with one more entry s : W → S. Its length is d again, and not smaller. So "recursion on the length of Δ" alone is not enough. The pair (d, size of T_d) decreases lexicographically, since S is a part of T_d. The ends of the arrows inside S and K are again over Δ_{<d}. So the program stops. With (nat) the measure is the same pair, and simpler, since no entry is added.

*What the binder form still owes.* That T(h) is well typed uses T(f) ; T(h) ≡ T(f ; h) at every level (`lemma-n-check-2026-12-23.md`, N1). There it is shown that these cells exist and that the induction ends. A formula for them at every level has not been written. So "the type program is a total function" is argued for the binder form, and immediate for (nat).

## The planar side condition

*The unit.* The note's step "delete ⊤ inputs" and its last item are out of date. The spec keeps (A1) as an operation, and SC mentions no limit.

*Shapes that do not stand together.* Refusing is right in the coherence case too. A cell of a type in gap g uses only shapes that stand in gap g of the word, by induction on the term. So if s uses every variable, all shapes stand in one gap, that is, together.

*Without cells.* A tree T without cells has one value of type (X⃗ ▸ Z), since each vertex must be used once. So every typed s ≡ t of that type passes, and there is no test in 𝔉.

*With cells.* Let the shapes stand together. A multimap (X⃗ ▸ Z) over T is T with a choice of a 0-cell in each Θ_v. So it is an object of the hom of 𝔉(ΣΘ₁ ∨ … ∨ ΣΘ_m) between the two outer objects, and a cell over it is a cell of that hom, the Gray tensor of the shapes in the order of the word. So SC over T is chapter 2's comparison there. I checked the order for an inner vertex with cells in the last gap, and for two vertices with cells in gap 0. In the second case the outer vertex comes first in the word, and in the chain of curried maps as well.

**C3. The reduction is not a translation of contexts alone.** Proposition 1 of `one-pasting-rule.md` composes the subtrees without cells into their vertex first. That is right at the outermost tree. A checker also has to compute the value of a coherence *inside* s and t, whose own tree T′ is filled by a substitution ρ. A vertex of T′ without cells can be filled by a vertex of T with cells. Example:

    T  :  f, f′ : (x, w ▸ z),  α : f →₂ f′,     k, k′ : (z ▸ u),  β : k →₁ k′
    s  :=  k ∘ f →₂ k′ ∘ f,   the coherence over T′ = (h : (a, b ▸ c);  m, m′ : (c ▸ d), β′ : m →₁ m′)  at h := f, β′ := β

The value of s is the cell (f, β) of ⟦Θ_f⟧ ⊗ ⟦Θ_k⟧. If h is composed into its vertex before the value is taken, T′ has the one shape of β′, and the value has lost the first factor f. An interchanger over T, whose ends are built from such whiskerings, could then not be tested.

*Repair, for an implementation.* Keep every vertex of T′. A vertex without cells gets the point as its shape. Its gap is free in T′, and it is given by ρ: the gap in which the shapes of ρ(h) stand among the inputs of h. They stand together there, since they do in T. Or compute values in the tensor directly, vertex by vertex, and use chapter 2 only for the final comparison. Both are total. So decidability holds, and the sentence "chapter 2's test after currying" needs this addition.

*A point for chapter 8.* "The tree is read off the list of entries, as chapter 1 reads a pasting context off a list" does not say which orders of the list are allowed. Chapter 1 allows one order for each pasting context. For a tree with several inputs no order is distinguished, and `slot_side` in `rocq/Core/Multimap.v` allows every well-formed one. Allowing every well-formed order is sound, and I recommend it. Then "with one input it is the ordinary rule, literally" holds up to the order of the list, and the example in C1 is accepted with both choices when it is read as a tree.

## What to machine-check in `rocq/Core`

The checker of `Core` is sound and complete for every table of rows, and a row is a function of the index. So for each new rule the statement needed is that its row is a total function that reads only the index. In order of use:

1. The two examples of P1 and C1, accepted and refused, in `ContractExamples.v`.
2. Proposition 1: two complete lists with pasting results give the same context and κ up to renaming.
3. The planar row at every dimension: values of nested coherences as in C3, with the example there as a test, and with a proof that with one input it is `gray_side`.
4. An accepted type in gap g has all shapes together, so the test "together" can come first.
5. The type program of model morphisms as a function by recursion on (position, size), with the naturality cell as a former. That is the (nat) form. For the binder form, the cells T(f) ; T(h) ≡ T(f ; h) first.

## Items

| Item | Owner |
|---|---|
| C1–C3 and the unit in `decidability-new-kernel.md` | "Check kernel derivations and decidability" |
| C3 in `one-pasting-rule.md` §1 ("Decidable"), and the order of the list in chapter 8 | "Settle chapter 8's multimap judgment" |
| The displayed order in chapter 3, §3.2, and the sheet, §4 | "Make the kernel uniform in CaTT style" |
| Machine check 1 | **done** (`rocq/Core/ContractExamples.v`) |
| Machine check 2 | **done** by "Move the formalization to Rocq" (`rocq/Core/ContractOrder.v`) |
| Machine checks 3–5 | "Move the formalization to Rocq" |
