# Check of `canonicity-one-coherence-rule.md`: the counterexample, (coh-β), and one statement for both

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. Object: the note of PR 2826, against `invertible-cells-by-coherence.md` (C) as of PR 2813: (E) only, with (eqv) as an operation.*

## 0. Verdict

1. **The counterexample is right.** Proposition 1 and the circle loop ℓ both hold. The translation T is a well-defined endomorphism of derivations (§1). The defect occurs exactly when the contracted context Γ₀ is not a pasting context.
2. **(coh-β) is sound in C, D and Gl.** In the models it is comp. **It is enough:** it makes the syntactic restriction along κ an equivalence, which is what step 3 of the canonicity row uses (§2).
3. **One statement can cover both** (§3). Widen the literal premise A[κ] = A₀[ρ] by one decidable reading: *a general coherence at a substitution that factors through its own κ is read as its pattern.* Then β is a single instance of (coh) at a refl pattern, comp is one too, and the rule stays one rule. I recommend this over a second conclusion.

## 1. The counterexample

**T is well defined.** T replaces coh_{Δ,A} (this one index, Θ = (u : ⋆), A₀ = u ≡ u, ρ = u ↦ x) by w · c. It does so compositionally, so T(q[σ]) = (w · c)[Tσ], and T commutes with substitution and with κ.
- *Premises of other instances of (coh).* The patterns A₀ are pure, and q's index contracts to (x, w), which is not a pasting context. So q is not in any A₀. q can occur in ρ, in Δ′, or in the contracted terms u. In each place T acts by substitution, so literal equalities are preserved.
- *(E)'s dependency condition.* This is preserved, because w · c and q have the same support {x, w, y, c}. The transitive reading of the other check's S2 is preserved for the same reason.
- *SC's values.* These are preserved, since q and w · c both have an identity as their value (Lemma V of my check of C).
- *(eqv), and the other formers.* They do not mention q.

**The conclusion.** w · refl ≡ refl gives w ≡ refl by a unit coherence, and that is false in the space model at the generator of S¹. For ℓ, both translations q ↦ c and q ↦ ω · c are valid, since their types agree. If ℓ ≡ ωⁿ were provable, then refl ≡ ωⁿ and ω ≡ ωⁿ, so ω ≡ refl, which is false. **Confirmed.**

**Where it bites.**
- The plain form, where Γ₀ is a pasting context, is unaffected. coh[κ] and coh_{Γ₀, A[κ]} are two plain coherences with the same value, so the plain form joins them.
- At free shapes, the translation trick needs a non-trivial closed loop, and a point has none. So whether Theorem 5 of K fails there stays open, as the note says. It is moot with the repair.
- **The undetermined terms are exactly the general instances whose Γ₀ has ≡-entries that cannot be contracted further, such as loops.**

## 2. (coh-β): sound and enough

**Soundness.** In C, D and Gl, the model's coh_{Δ,A} is defined as the extension of the section coh_{Θ,A₀}[ρ] along the equivalence ⟦Δ⟧ ≃ ⟦Γ₀⟧, which contracts the based path spaces. Restricting the extension along κ gives back the section up to a canonical path. β is that path. In Gl the same holds, because Gl's based path spaces are contractible (pairs of paths in E_D and in 𝒱 over them), so this is the (coh) row of my earlier check (§6). Sound.

**Enough.**
- Proposition 2 is right. Δ = (Γ, d, y, c), the pattern is the unary composite on the disk with ρ = (ends, d), and β followed by the unit coherence gives comp.
- Proposition 3 is right, in both directions.
- For canonicity, step 3 of the row needs more than a value over coh_{Δ,A}[κ]. It needs the *syntactic* side of κ to be an equivalence on terms: if t[κ] ≡ t′[κ] then t ≡ t′, coherently. That is ind at the motive t ≡ t′, which Proposition 2 provides, with comp from β. So "the same holds on the syntactic side" in step 1 of §3 is justified by Proposition 2 and (coh-β), and the note should cite them there. With that, the row is complete.
- **Translation test.** T no longer preserves derivations, because β at q gives w · refl ≡ refl. The same holds for every translation of the kind in Proposition 1, since β fixes each general instance at refl. So the obstruction is removed in general, not only in the example.

**Lemma 4 and the answer to C §6** are right. The free model on a pasting context has sets of cells: Θ-shapes are gaunt, and this is the "no non-identity invertible cells" of the other check's S1 and of my Lemma V. So the ≡-arguments are constant there, and a mixed coherence has the value of its contraction.

**§4 (the normalization).** Right. The (ind) section reduces to Lemma OTS, the open-term square (Q1 of my second reading), and Q2 becomes (coh-β) as an atom. This removes §10.9, and with it the need for an exact form of N2.

**§5** (descent with finite transport data) is correctly flagged as open, with "Settle the kernel mark judgment".

## 3. One statement for the rule and its comparison

**The literal premise, widened.** In (coh), replace "A[κ] = A₀[ρ] literally" by "literally, **up to the reading R**", where R is a syntactic reading defined as follows:

> R: a subterm coh_{Δ′,A′}[τ], whose τ sends each contracted entry (y, c) of Δ′ to (u[τ], refl_{u[τ]}) literally (that is, τ = κ′ ∘ τ₀), is read as coh_{Θ′,A′₀}[ρ′ ∘ τ₀].

R is applied bottom-up and terminates, because it removes a contraction layer each time. Whether τ factors through κ′ is a literal check, since refl is a defined coherence. So R is decidable. It is a reading in the side condition, of the same kind as SC's value convention, and not a definitional equality: nothing in the kernel's ≡ computes.

**Then β and comp are single instances.**
- β : coh_{Δ,A}[κ] ≡ coh_{Θ,A₀}[ρ] over Γ₀ is read by R as p ≡ p, where p = coh_{Θ,A₀}[ρ]. That is an instance of the pattern (z ⊢ z ≡ z) at z := p. So it is an instance of (coh), namely refl at p.
- comp(d) is read as unary(d) ≡ d, a plain coherence.

**Soundness of R.** An instance accepted only via R is sound exactly when β is: the reading replaces a term by one that is joined to it by β in every model (§2). So R adds nothing beyond (coh-β), and Proposition 3 is unchanged.

**Why I prefer it to a second conclusion.**
- The rule stays one clause.
- R also covers *nested* β: a general coherence at refl inside the index of another one. With a separate (coh-β) that would need β plus congruence, that is, the open-term square.
- The examples' checker gets one function, R, in its literal comparison.

*The cost.* R must be stated carefully for multimap types: at a slot, the refl is taken in its gap, and that is again literal. Also, the term displays the contracted entries, so the factoring check reads them off the index.

*The alternative,* "same premises, second conclusion", is the pattern of the other formers (BREP-β and the rest). It is also sound and enough. Choose it if the kernel's style requires every reading in the side condition to be about values rather than terms.

## 4. To write in

| Item | Owner |
|---|---|
| R (or (coh-β)) into C §2 and the checker | "Make the kernel uniform in CaTT style" / "Rebuild invertible cells in CaTT style" |
| In the note §3 step 1, cite Proposition 2 with β for the syntactic equivalence | "Find unbiased rules for the kernel" |
| §10 normalization: drop §10.9 in favour of Lemma OTS and β as an atom | "Build comparison cells for closed binders" (as the note lists) |
