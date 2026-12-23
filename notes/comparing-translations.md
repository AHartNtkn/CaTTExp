# Comparing two translations of the kernel up to ≡

*2026-12-23, thread "Move the formalization to Rocq". Argument level, not read by another thread. For ledger S116 (e), and for the images left open in S129. The steps marked (R) are machine-checked at examples in `rocq/Core/ComparisonExamples.v`.*

## 1. The question

Let m and n be two maps from the terms of the kernel to its terms that commute with substitution and send typed terms to typed terms, as D does (`kernel_dual_ok`, `rocq/Core/ContractDuality.v`). When are mt and nt joined by a cell for every typed t?

Two cases are wanted.
- **D twice.** m = D ∘ D and n the identity. The two differ literally. D sends refl_u to refl_(Du), whose context lists the cells of a sphere in the standard order, so going there and back can exchange two parallel cells of the context (`ContractDualityExamples.v`, `twice`).
- **D on structures** (S129). D of a row's result and the result of the row at the dual index are two readings of one type, whose components are written with different ends (`structures-duality-d.md` §2).

mt and nt have types mA and nA, which are not literally equal, over the contexts mΓ and nΓ. So the comparison has to transport.

## 2. The comparison of contexts, types and terms

For a context Γ, define Γ̂ over mΓ. For each entry x : A of Γ it has three entries:

> x : mA,  x′ : nA′,  x̂ : T_A(x) ≡ x′.

Here nA′ is nA with each variable y replaced by y′. T_A takes a cell of type mA to one of type nA′:
- T_⋆(x) = x.
- For A = (t → u) over B, the ends of A have comparisons t̂ : T_B(mt) ≡ nt′ and û : T_B(mu) ≡ nu′. T_A(x) is T_B(x) composed with the inverse of t̂ in front and with û behind. The same for A = (t ≡ u).

As a term, T_A is one coherence of the first form for each shape of type. Its context is two spheres, the comparisons between them and a cell x in the first. Contraction of the comparisons leaves the disk with x on top. (R, for cells of dimension 1 and 2, and for ≡ in place of the top arrow.)

A comparison of t : A in Γ is a term t̂ : T_A(mt) ≡ nt′ over Γ̂. For a variable it is x̂. For a term F[s] it is F̂[ŝ], where F̂ is the comparison of F at its variables and ŝ consists of the ms, ns′ and the comparisons of the terms of s. So t̂ is defined by recursion on t, and it commutes with substitution on the nose. This is the shape of a parametricity translation, with ≡ as the relation. No uniqueness of the cells x̂ is used, because every term has one derivation up to the choice of premises, and no two comparisons of one term have to be matched.

What is left is F̂, for each head F with arity Δ and result R:

> F̂ : T_R(mF) ≡ nF′ over Δ̂.

## 3. One coherence for each head

Contract all entries x̂ of Δ̂. Each x̂ : T_A(x) ≡ x′ has a variable at its right end that occurs in later entries only. So the contraction exists, it leaves mΔ, and its substitution κ sends x′ to T_A(x) and x̂ to refl. Call κ the diagonal.

By (coh′), with the generic cell of type ≡ as pattern, a term over mΔ

> F° : (T_R(mF) ≡ nF′)[κ]

gives F̂ over Δ̂. The value F° may be any term, since it is an argument of the pattern. (R: `former_ok`, for H : (X, h : F X → X) ⊢ F X → X, where the comparison of the entry h contains the comparison of the former F.)

**Theorem (argument level).** If every row of the table has a value F° at the diagonal, then mt and nt are joined by t̂ : T_A(mt) ≡ nt′ over Γ̂, for every typed Γ ⊢ t : A.

*Proof.* Induction on the derivation, as in §2. The entries of Γ̂ are typed because the comparisons of the ends of A come from smaller derivations. ∎

A row may use the comparisons of its premises when it gives F°, since they are smaller derivations too. This is needed for rows whose index contains terms.

## 4. The values for the rule for ≡

- **(coh) at contexts and types built from variables and coherences.** F° is a cell of type ≡ between two coherences over mΔ. Contraction of the entries of type ≡ of mΔ leaves a pasting context, on which both sides are pure and parallel, and there a cell ≡ between them is again a coherence (`pure_eqv_ok`). (R: `composite_ok`, which is even over all of Δ̂ at once.) For contexts with multimaps the same is expected, but the planar condition on the two sides has to be checked.
- **(coh′).** Contract the same cells in mΔ. By (coh-β) each side is then its pattern at arguments that are compared by the premises, and patterns are coherences, so the previous case applies.
- **(eqv).** Let c be the transported mF and c′ the reading nF′ at the diagonal, both of type t ≡ u, with the cells of the row's second name b : |c| ≡ t (transported) and b′ : |c′| ≡ t. Put q := b ; b′⁻¹ : |c| ≡ |c′|. The map from c ≡ c′ to |c| ≡ |c′| has an inverse on both sides (`Core/ArrowInverse.v`). Take F° to be the inverse image of q, so that |F°| ≡ q. That is the value for the first name. For the second name the two readings are b and b′, and T moves b along F°, which gives |F°|⁻¹ ; b ≡ q⁻¹ ; b ≡ b′. So the choice of F° through q is what makes the second value exist.

## 5. Heads that both maps keep

If m and n send F to F, over the same index, F° is not refl: at the diagonal, x′ is T_A(x) at comparisons that are refl, which is joined to x but not equal to it. So one more statement is proved beside the theorem. For m = n, over Γ alone, there are comparisons x̃ : T_A(x) ≡ x for each entry x : A, such that t̂ at x′ := x, x̂ := x̃ is joined to a cell η_t : T_A(t) ≡ t of the same kind.
- The cell x̃ exists by the statement for the ends of A. If the comparisons p, q of the ends are joined to refl, transport along p and q is joined to the identity, by one coherence. (R: `unit_joined`.)
- For a former F the statement for F̂ is (coh-β) at each step of the contraction. Here the entries have to be contracted one after another: after x is contracted, the comparison of the next entry h is T(h) ≡ h′ with T at refl. It is replaced by the composite of T(h) ≡ h with a cell k : h ≡ h′, moved along the coherence that joins the two, and then k is contracted.

This is the induction on the depth of the components that `structures-duality-d.md` §3 finds at its examples, where the move for (unit) is dependent on the one for (nat). It isn't checked in Rocq beyond those examples.

## 6. The two cases

**D twice.** For a context Γ whose types are built from variables, DDΓ = Γ literally, and the cells x̃ of §5 give T_A(DDt) ≡ t over Γ, where T_A is joined to the identity. If the type A contains only variables too, this gives DDt ≡ t. For the other contexts and types DDA and A differ in general, and the statement is the one with T_A. The statement "DDt ≡ t for every typed t" in S116 (e) is therefore not typed as it stands. The theorem is its correct form. For the kernel with the rule for ≡ alone it needs §4. For the structure heads it needs the values at the diagonal, which wait for the images of S129, since D ∘ D is defined only where D is.

**The images of S129.** Here the theorem is used before D is defined on the head. Let F be a row with arity Δ and result R, and let F′ be the row at the dual index, with arity Δ′ and result R′. DΔ and Δ′ list the same entries, and corresponding types differ by comparisons of smaller terms. So T gives a substitution e : DΔ → Δ′ (each entry transported), and the image of F is F′[e] transported back along the comparison of the types DR and R′. The choices in the examples (invert a component, invert the result, move it) are T for the types that occur there. What has to be shown for each kind of row is only that DR and R′ are compared, that is, that the heads inside R have comparisons, and these are at smaller indexes.
