# Signatures by construction: one soundness theorem for INIT and BREP

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger E11. Replaces rule (BASE) and its repairs in spec §9.3. Also reads `init-base-rule-check-2026-12-22.md` (PR 1527) and settles its two open items. Argument level; an independent check is requested.*

## 0. Result

1. **PR 1527 is right.** Both of its gaps are real, and its counterexamples hold. Theorem 2.2 of the r4 check was false as stated.
2. **The grammar can be restated so that these collapses cannot be written.** A signature is built together with its base model t_Δ. Two judgments, `acc` and `lim`, say what may be a source and a target. A mark is allowed only through a clause, and the base part of the entry must carry it. A new former or mark needs its own clause.
3. **Bases that depend on earlier sorts are not needed.** Every use found is an ordinary operation. Dropping them removes the notion "tame" and the recursion in `kernel-soundness.md` §34.10.
4. **Fixed bases are needed**, by the uses in §4. I know no encoding of them by descent, and the kernel has no slice former.
5. **(PW)** is unchanged for fixed bases, but one of its escapes was too wide (§5).

What "by construction" means here: soundness follows by one induction, with one lemma per clause. It is still a theorem about the clauses, not a definitional fact.

## 1. The theorem

𝒱 is presentable. Mod(Δ) has strong morphisms. The rules are those of spec §9.3.

**Theorem.** For every signature Δ over Γ, Mod(Δ) is accessible and has all limits, and t_Δ is its terminal object. So it has an initial object.

*Induction hypothesis,* besides the statement: for F `acc`, F : Mod(Δ) → 𝒱 is an accessible functor. For F `lim`, F : Mod(Δ) → 𝒱/F[t] preserves all limits. Equivalently, F preserves limits over D^▷ with t at the cone point.

*Clauses of `lim`.* A fixed object A goes to (A, 1_A), the terminal object of 𝒱/A, for every model. A sort X goes to X → B, and limits of models are computed there (see (SORT)). Limits of diagrams of terms, homs at points and cotensors commute with limits over D^▷. A partially lax limit is a limit of cotensors and of their subobjects of invertible cells, and invertibility in a limit is componentwise.

*Clauses of `acc`.* Each former is accessible in its covariant arguments. Hom_F(x, y) is a finite limit of cotensors.

*Entries.*
- **(SORT).** Mod(Δ, X/B) = Mod(Δ) × 𝒱/B. Everything is clear, and this is where a fixed base helps.
- **(OP).** By naturality of s along !, s ≅ S(!) ; d♭. So a structure d on M is a point of Map_{/T[t]}(S(M), T(M)). Let M = lim M_a. As T is `lim`, this is lim_a Map_{/T[t]}(S(M), T(M_a)), and the composites S(M) → S(M_a) → T(M_a) give exactly one point compatible with the projections. So limits lift uniquely. At t the space is Map_{/T[t]}(S[t], T[t]) ≃ ⊤, with point d♭.
- **(CELL).** The same, with S ⊗ Dᵏ relative to S ⊗ ∂Dᵏ.
- **(M1), marks that are factorisations.** Let i_S : S′ → S″ be a localisation at a set of cells, natural in S. Here S′ is the entry's source shape. The marked entry is a d : S′ → T that factors through i_S, which is a property of d. For M = lim M_a over D^▷, d_M is given by the components S′(M) → S′(M_a) → T(M_a). Each factors through i_{S(M)}, by naturality and the hypothesis at M_a, and at t because d♭ is marked. A map into a limit inverts a cell when all components do. So d_M is marked. Instances:

| Mark | S′ | S″ |
|---|---|---|
| `inv` on a k-cell | S ⊗ Dᵏ | the top cells x ⊗ Dᵏ, for all cells x of S, inverted |
| `ps` on a k-cell | S ⊗ Dᵏ | the mixed cells x ⊗ Dᵏ with dim x ≥ 1 inverted |
| mix(P\|Q) | ⊗L ⊗ ⊗P ⊗ ⊗Q ⊗ ⊗R | ⊗L ⊗ (⊗P × ⊗Q) ⊗ ⊗R |

- **(M2), `inv` on an operation.** S and T are `lim`, so d_M is the limit over D^▷ of the equivalences d_{M_a} and d♭.
- **(M3), object marks.** Maps right orthogonal to a set of maps of fixed objects are closed under limits in 𝒱/B and contain 1_B. The relative `grpd_k` is orthogonality to Dᵐ → Dᵐ⁻¹ for m ≥ k. The filler of ⋆^{≤n} is a (CELL).
- **Accessibility.** Each step is a pullback along accessible functors, or an accessible full subcategory (HTT 5.4.6.6). ∎

**Stability.** t_Δ, d♭ and their marks are terms and judgments over Γ, so all conditions are stable under substitution in Γ.

**Cone targets.** ∀Δ.Φ is the limit of Φ over Mod(Δ), which is its value at the initial model.

## 2. A cross-check: marked operations without marks

An operation d : S → T `inv` is the same, up to contractible choice, as d together with e, e′ : T → S and `inv` cells d ; e ≅ 1_S and e′ ; d ≅ 1_T. Now write that signature with (OP) and (CELL) only. The entries e, e′ have target S, so S must be `lim`. They need base parts T[t] → S[t], and the two cells need `inv` base parts. That is exactly inverse data for d♭. So the clause for `inv` operations is not an extra condition. It is what the unmarked rules already ask.

## 3. The day's collapses against the new rule

| Context | Rejected because |
|---|---|
| (A → X)^inv, fixed A | A → ⊤ is not `inv` |
| (X → Y)^inv, X over B, Y unbased | B → ⊤ is not `inv` |
| absolute `grpd` or `trunc` on X over B | the mark is relative |
| marked cell of X over an unmarked cell of B | β♭ is not `inv` |
| ⊤ → [⊤, X] without a base part | T[t] = [⊤, B] is not ⊤ |
| X over the pushout J(Z) (PR 1527, §2) | J(Z) is not over Γ, and X → J(Z) is not an (OP), since J(Z) is not `lim` |
| mix or `ps` over an unmarked base part (PR 1527, §3) | the base part must carry the mark |
| a cell into X ⊔ X | X ⊔ X is not `lim` |

I also tried: fixed objects in targets (an operation into a fixed A is determined by its base part, so it adds nothing); limits over diagrams of earlier operations between sorts with different bases (the diagram has a value at t_Δ, because t_Δ is a model); marked limits whose marking uses an earlier `inv` entry (its base part is `inv`). None collapses.

*PR 1527's repair itself.* Its tameness condition is right for the marked steps. One point stayed unclear there: T♭ replaces sorts by their bases, but in a limit over f : X → Y the arrow f need not descend to the bases when these depend on models. With fixed bases, T[t] is a substitution and the question does not arise.

## 4. Uses of bases (question 2)

Found by a text search of spec and notes for sorts over a base:

| Use | Base |
|---|---|
| Im_B(v), and every inv profile of SUB through it | fixed B |
| R-U over Θ₀ | fixed Θ₀ |
| path families of §9.4 | fixed set V |
| fibrewise truncations (`universe-classifiers-higher.md`) | fixed B |
| μΔ over a parameter span (`parametricity.md` §6.4) | fixed μ⁻ × μ⁺ |
| inductive-inductive R → X × X | `lim` in X: an (OP) with R unbased |

**Dependent bases by operations.** Let B(M) be `lim`. A sort R over B(M) is a sort over the fixed object B[t], with an operation p : R → B(M) over 1_{B[t]}. An operation c : S → R over s : S → B(M) is an (OP) into R with an `inv` (CELL) c ; p ≅ s. The models are the same. So nothing `lim` is lost. This form is even more permissive for marks: (d : R → Y)^inv with R over X × X and all sorts unbased is accepted, as it should be.

**What is lost:** a sort over an object that is not `lim` in earlier sorts, for example over a suspension or pushout of them. It is sound without marks (PR 1527, §1). No use was found. It can be added as a fourth entry form if one appears.

**Alternatives to fixed bases.** Descent builds families over colimits of known pieces, not families freely generated over B, so it does not give Im_B or R-U directly. A slice former would be a new kernel former. (SORT) with p is smaller than either.

## 5. (PW)

- **Fixed base B.** Use A^k := [⟦Dᵏ⟧, A] ×_{[⟦Dᵏ⟧, B]} B. For d : S → T with S and T right-strong, S(A^k) → [⟦Dᵏ⟧, S(A)] → [⟦Dᵏ⟧, T(A)] lies over constants: over the base it is S(!) followed by d♭ on S[t], and the strength of S is natural along ! and constant at t. So the pointwise operation exists. (PW) is unchanged.
- **Dependent bases** are now operations and `inv` cells, so (PW) applies to them as entries. For R → X × X it holds, since R and X × X are right-strong. This settles PR 1527's second item.
- **Correction to an escape.** (PW) let every `inv` operation pass. The argument given for it (second reading, §2) is about `inv` *cells*, whose naturality cells are then invertible. For a map d : [K, X] → X `inv`, the pointwise version needs a map [K, [Dᵏ, A]] → [Dᵏ, A], and the obstacle is the order of K and Dᵏ in the source. The mark on d does not change that. The escape is now for cells only. I have no model that shows the failure, so this is a withdrawn proof, not a counterexample. No use of the wider escape was found. Im_B uses an `inv` cell.

## 6. Not done

- Nothing here was run. The native checker has one unbased sort and accepts operations into it only. For those signatures the new rule and PR 1483's agree, except for `ps` and gap marks, which hold at ⊤.
- Citations as in spec §9.3; the papers were not reopened.
