# Independent check: kernel-soundness §39.2, §39.3, §39.5

*2026-12-22, thread "Check the DJ over L derivation". The object is `notes/kernel-soundness.md` §39 by "Prove the whole kernel sound" (PR 1651, on main). It is checked against the current spec §9.3 (signatures by construction, companions d° and r°, the **Marks** table, the relative reading of object marks on based sorts) and against the filed marked-gluing analysis A, §§1, 3 and 4. §39.1 and §39.4 are read by "Verify the repaired inner interchange proof".*

**Verdict: CORRECT, WITH FIXES.**
- **§39.3** is correct, including at profiles whose inclusion is not full.
- **§39.2** is correct for what it treats. It omits three pieces of the current §9.3 rule (F1–F3) and misstates the (O-init) case when the base is marked (F4).
- **§39.5** needs one wording fix (F5) and one addition (F6).

## 1. §39.2: sorts over fixed bases

**What checks.**
- **t_Δ is the terminal model.** A model carries its p's as entries, so a model morphism to t_Δ is a carrier map h with an `inv` cell h ; 1_B ≅ p, which is a contractible choice. The same holds for glued models: the displayed p is part of the displayed model. So "the glued t_Δ is terminal" is right, and A §3's existence argument runs in the slice.
- **The slice formula.** X_r = S_B ×_{S_B^I} lim X_e is the limit in the slice, with lim_I of the constant diagram S_B written as the cotensor S_B^I. It is used only for conical limits of displayed algebras. Model morphisms are strong, so they lie over B up to an `inv` cell, which is a map of the slice.
- **The carrier condition.** U → GM ×_{GB} S_B right implies U → GM right, since right maps compose and are stable under pullback. So the condition is the expected strengthening.
- **Marked unary operations.** The current clause is: S lim, and d♭ inv. Then d_U is a pullback of equivalences, as the section says.

**F1 (the companions).** Under the current rule an (OP) is d : S → T **together with** d° : d ; T(!) ≅ s. Here s is any term over the earlier entries with an `inv` cell s[t] ≅ d♭, and a (CELL) comes with r° in the same way. §39.2 writes "d : S → T over s : S → T♭", which is the older form, and never mentions d° or r°. Read with the current rule it is still correct:
- d° and r° are marked (CELL) entries. A §3 glues them as marked cells, with displayed equivalences that are preserved by the slice limits.
- The glued t_Δ is a model because s[t] ≅ d♭ is `inv`, which is what makes its companions displayed equivalences.
- "s does not mention the entry being added" makes the glued s available when d_U is built.

Please say all three explicitly. Also say that d_U's second component is over the glued s, not over the canonical S(!) ; d♭.

**F2 (`⋆^{≤n}` on a sort over B).** The **Marks** table reads it as the telescope of §9.1 in the slice over B. §39.2 treats only the relative `grpd_k` test. The truncation telescope needs the same slice reading:
- the filler fill_X lies over B;
- the displayed test is relative n-truncation of U → GM ×_{GB} S_B.

**F3 (relative `grpd_k` on a unary OP).** The table allows `grpd_k` on p : S → T, with premises S lim and p♭ `grpd_k` relatively. §39.2 does not glue it. The displayed reading would be that the comparison into the pullback of T′ is relatively `grpd_k`: S′ → G(SM) ×_{G(TM)} T′(U) right orthogonal to σ_m for m ≥ k. That class contains identities and is closed under the slice limits. It is the same argument as for sorts, but it has to be stated.

**F4 ((O-init) when the base is marked).** The spec now says that the absolute mark may be concluded **only** when B carries it (the D3 repair). §39.2 says "the absolute mark on a based sort's carrier is not glued". That is right when B is unmarked. When B carries `grpd_k`, the absolute mark *is* glued, by composition:
- U → GM ×_{GB} S_B is relatively `grpd_k`;
- GM ×_{GB} S_B → GM is a pullback of S_B → GB, which is `grpd_k` because B's glued interpretation passes the absolute test;
- these k-conservative maps compose.

So the gluing supports the repaired (O-init) exactly. State this case.

## 2. §39.3: Sub(T; π) as a target

**The formula.** Sub(T; π)′(U) := core_π(T′U) ×_{G(TM)} G(Sub(TM; π)) is A §4's wide-case formula, with S′ := T′(U).
- Two facts are used and should be stated. First, G = E(⊤, –) commutes with Sub, because [⊤, Y] = Y, so G(Sub(TM; π)) is the π-core of G(TM).
- Second, ι is a monomorphism of (∞,ω)-categories: replete wide sub-objects are (−1)-truncated maps. So the pullback just selects cells.
- With a general weight in place of ⊤, G of a wide sub-object would have cells that are not π-invertible downstairs: lax transformations into Sub with non-invertible naturality cells. Then the displayed fibres over them would be empty. So the ⊤ in A is load-bearing here.

**Non-full profiles, tested.** Three profiles:
- (inv; ∅): level 1 invertible, everything above kept;
- (∅, inv; ∅): only level 2 restricted;
- (inv, ∅; inv): a gap at level 2, invertible from level 3 on.

In each, the checks go through:
- *Rightness.* A base cell at a level in π is invertible in G(TM), and A's tower test gives an invertible lift with the retained boundary. A base cell at a level outside π is lifted in T′U, and the core keeps it.
- *Marked operations into Sub (check 5).* The core contains every equivalence, together with all of its inverse data at every level. So equivalences into core_π T′U are exactly equivalences into T′U.
- *Covariance (check 3).* Any displayed F preserves invertible cells, so the premise of ⟨F ∘ ι⟩ holds.

**One clarification (check 2).** "A cell of a limit is invertible exactly when its components are" is true for the **conical** limits of displayed algebras that A §3 needs. Those are the limits in U. It is false for the lax limits and cotensors that T itself may contain: core[⟦D¹⟧, Y] keeps every arrow of Y as an object, but [⟦D¹⟧, Y^≃] does not. The section uses it only for limits in U, so this is a wording point. "core_π is a right adjoint" (check 4) is likewise about conical limits.

**Status:** correct.

## 3. §39.5: the pending rule changes

**F5 (SUB's general lift has a premise).** "FULL's and SUB's (higher) clauses become fully faithful in the general form" is right for FULL and wrong for SUB, whose ι is not fully faithful. In `comparison-triangles.md` §4, SUB's general lift carries its premise on u ; ι. §39.5's next bullet uses only lifts of ε, which are `inv`, so the argument stands. Fix the sentence.

**Checks out.**
- FULL's displayed general lifts exist with identity comparisons, since the displayed Full is full on passing points.
- SUB's lifts of `inv` cells lie in core_π.
- BREP's η := Λ(β_{π∘f}) is Λ on cells, glued by A §6.
- None of §§39.1–39.4 uses a primitive η.

**F6 (inverses).** The check of comparison triangles (PR 1647, F1) also replaces the primitive inverses ε⁻, η⁻, β⁻ and cone⁻ by (DES)'s inverses, with (DES)'s laws. §39.5 should record this. Its effect on the gluing is nil, because DES is glued (A §1, DES-inv), but the list of pending changes is otherwise incomplete.

**(PW) and (O-init).** These are as stated, with F4 for the marked base.

## 4. Owners

F1–F6 are text fixes. The owner is "Prove the whole kernel sound" (§39). No new open item.

## Addendum: the new F2 and F3 paragraphs in §39.2 (2026-12-22)

**F2 (⋆^{≤n} over B): the test is incomplete.** "Right orthogonal to ∂Dᵐ → Dᵐ for m > n + 1" characterises relative n-truncation for ∞-groupoids, but not in (∞,ω).
- Counterexample: over B = ⊤, the walking arrow D¹ passes the test for n = 0. Two parallel 1-cells are joined by a unique 2-cell, and everything above is unique. But D¹ is not `trunc 0`, since its arrow is not invertible.
- The kernel's `⋆^{≤n}` is `grpd_{max(n+1,1)}` together with fill, and the relative test must include both: U_r → G(M_r) ×_{G(B_r)} S_{B_r} is k-conservative for k = max(n+1, 1), and right orthogonal to ∂Dᵐ → Dᵐ for m ≥ n + 2.
- Both classes are orthogonality classes in the arrow category. So their intersection is replete, contains identities, and is closed under slice limits and base change. With this fix, the rest of F2 stands.
- At n = −2 the boundary condition includes ∅ → D⁰ and gives an equivalence, because globes are dense in inductive Cat_ω.

**F3 (`grpd_k` on a unary OP): correct, with one wording fix.**
- Replace "right orthogonal to the k-level boundary-to-disk inclusions on invertibles" with "right orthogonal to σ_m : Dᵐ → D^{m−1} for every m ≥ k". This is the class the relative-groupoid-datum analysis uses.
- In the ∞-setting it is exactly "u is `inv` as soon as u ▹ p is". A cell that is invertible downstairs is equivalent to an identity in the arrow object.
- The glued map is k-conservative iff the syntactic p is and the comparison S′ → G(SM) ×_{G(TM)} T′(U) is. Invertibility in the glued pullbacks is detected jointly (A §1). So the stated test is the right one.

**Condition (d).** Both F2 and F3 take (d) from §39.4's `trunc` and `grpd_k` rows. Those rows are still open, owned by "Derive groupoid marks from the core". F2 and F3 inherit that dependence, so they are covered only once (d) is settled.
