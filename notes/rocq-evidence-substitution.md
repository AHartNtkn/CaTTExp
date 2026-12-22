# Evidence under substitution in the Rocq kernel

Owner: "Settle the kernel mark judgment" (T1M), agreed with "Move the formalization to Rocq". Checked on a model syntax in `rocq/Schemes/EvidenceSubstModel.v`.

## The question

A head application stores no evidence slot of its own. When a substitution entry meets a mark only by evidence, two things go wrong:

- **DES heads.** In λ_t's result type, the inverse head t⁻ˡ is applied to the marked variable t. After t ↦ u, where u is `inv` only by evidence, plain substitution gives the head applied at u with no evidence.
- **The `!` judgment.** A composite that is `!` because x is marked is no longer `!` once x ↦ u.

Whatever substitution does to evidence has to meet two conditions:

- it commutes with composition of substitutions;
- it needs no typing information.

## The design

1. **One new term node, `ev u m e`.** It means "u, with evidence e that u carries mark m". A list of marks is written as nested nodes.
   - A substitution entry is just a term, and `Sub` is unchanged. An argument that meets a mark only by evidence is written as `ev u m e`.
   - On terms, substitution is plain: `x[σ] = σ_x` and `(ev u m e)[σ] = ev u[σ] m e[σ]`.
   - When every mark is met by the judgment, no evidence appears anywhere.
2. **Evidence leaves.** The only leaf is `!` (the judgment). There is no leaf that names a variable's mark, because `!` reads it at the occurrence. So substitution on evidence is purely structural (`![σ] = !`).
3. **The mark judgment reads `ev` nodes.** marks(ev u m e) = marks(u) ∪ {m}, when e checks for m at u.
   - A composite that was `!` because x is marked stays `!` after x ↦ ev u m e, because the judgment reads e at that occurrence.
   - Nothing turns into `can`. The lemma this needs is monotonicity of the judgment in the marks at occurrences.
4. **DES at evidence is the ordinary DES head.** Substituting t ↦ ev u m e into λ_t's type gives t⁻ˡ applied to ev u m e.
5. **Projections of a proof-relevant scheme are the one computing step.** `πₘ(u)` is formed by `piS`:
   - if u's evidence for m, read through its ev nodes, is `intro s _`, then `piS` returns the recipe's cell s;
   - otherwise it returns the head.

   Substitution calls `piS`, so a π head at intro evidence is never formed. This is spec §3.9's definition of πᵢ on evidence forms. No definitional equality between two well-formed terms is added. For property schemes (Inv), nothing computes. Certificates (named closed data, with membership by syntactic equality after substitution) behave in the same way.

## Machine-checked (model syntax)

`rocq/Schemes/EvidenceSubstModel.v` checks the model with no axioms:

- `sub_comp`: t[σ][ρ] = t[σ;ρ] and e[σ][ρ] = e[σ;ρ];
- `sub_id`: t[id] = t on normal terms;
- `no_redex`: substitution preserves the invariant that no π head stands at intro evidence.

The model is untyped and leaves out the mark judgment and `check_ev`.

## (EV-cmp): the comparison cell `ev u m e ≅ u`

`ev u m e` and u are different terms. So λ at evidence has type (ev u m e)⁻ˡ ; (ev u m e) → 1, which mentions ev u m e and not u. A user holding cells out of u cannot compose with it.

**Nothing in the current evidence rules gives a cell between them.**

- (COH) relates terms built from one substitution σ, so `id[x ↦ ev u m e]` is an endo-cell of ev u m e.
- §3.7's "two evidences give terms joined by an `inv` cell" compares two inverse heads, not a term with its wrapped form.

So a rule is needed. It follows chapter 0's principle 0.4: a comparison is a cell, not a conversion.

**(EV-cmp).** If Γ ⊢ u : A and e checks for m at u, then

    Γ ⊢ evc(u; m, e) : ev u m e →_A u,   and evc(u; m, e) is inv.

- **Ends.** Both ends are syntactic, and ev u m e has the same type A as u.
- **Inverse.** The inverse comes from (DES) at the judgment. The mark is `!`, by a clause of the mark judgment that makes evc `inv`.
- **Substitution.** It is structural: evc(u; m, e)[σ] = evc(u[σ]; m, e[σ]). The model checks this along with `sub_comp`.

**Meaning in the model.** ⟦ev u m e⟧ = ⟦u⟧, because evidence does not change the cell. Then ⟦evc(u; m, e)⟧ is the identity of ⟦u⟧, which is invertible in every model. So the rule is sound wherever the evidence layer is.

**Coherence side conditions.** evc and ev are binder-like formers. As spec §1's operation-free condition requires, they do not occur in the type of a coherence.

**Ledger:** S35, items (ev) and (EV-cmp). Rocq encoding is owned by T1M, after R1.
