# Two writings of one structure are joined by a canonical ≡ (S79, today's rules)

*2026-12-23, "Build comparison cells for closed binders", ledger S79. Read in `reviews/structure-writings-agree-check-2026-12-23.md`; its repairs W-1, W-2, T-1 to T-4 are written in. Today's kernel, without marks: the first-or-last rule with (form), (lift), (unit), (nat), (nat-β) (spec/kernel-summary.md §6), and objects joined by (eqv) with two inverses. Argument level, read once. It replaces the marks-era treatment in `conjectures/closed-binder-declaration-choice.md`.*

## Question

A first or last structure is written as a closed index I, over a parameter context P, applied to arguments ρ : Γ → P. One signature Δ over Γ can be split as I[ρ] in several ways. For example, ∀(X, g : A → X, k : A → X) can be the index over (A, B) at (A, A), or the index over (A) at A. The elaborator has to choose one. Are the objects ∀_I[ρ] and ∀_{I′}[ρ′] always joined by a canonical ≡, and is that ≡ stable under substitution and coherent across three writings?

## Answer

**Yes.** The ≡ is derived, so no new rule is needed. Its comparison maps are the lifts of the two generic structures, and its cells come from (unit) and (nat). Write U := ∀_I[ρ] and U′ := ∀_{I′}[ρ′], and suppose that I[ρ] = I′[ρ′] = Δ as open signatures over Γ. This is what "one structure written two ways" means.

1. **The comparison maps.** The generic structure υ of U is a Δ-structure on U, since its type is Δ with X := U. Δ is also the signature of U′, so υ is a structure of U′'s signature. Take the first case, where U and U′ are first structures:
   ```
   a := [υ]_{U′} : U′ → U        b := [υ′]_U : U → U′
   ```
   For last structures the lifts go the other way: a := [υ′] : U′ → U.
2. **The composites are ≡ to identities.** b ; a : U → U is ≡ to [a_*υ′] by one instance of (nat) at [–]_U, and a_*υ′ is υ again. So b ; a ≡ [υ] ≡ 1 by (unit). The other composite works the same way at U′. *(Repaired after W-1 of `reviews/structure-writings-agree-check-2026-12-23.md`: the determination lemma is not needed.)*
3. **The ≡.** (eqv) with s = s′ := b and the two cells of step 2 gives e : U ≡ U′. It is canonical, because each component is the lift of a generic structure, and nothing in it is chosen.
4. **Three writings.** For U, U′, U″, both e′ ∘ e and e″ are equivalences U → U″ whose maps carry structure morphisms from υ to υ″. **The type of structure morphisms υ → υ″ is contractible**: by (lift) and (unit) it is the type of maps U → U″ together with the nat cells, and it is equivalent to the point [υ″]. So the two are joined by a ≡ that is unique up to the next ≡, and the comparisons form a coherent system, a contractible choice in the sense of (O8). *(W-2: cells between the bare maps are not unique, as S¹ shows. The contractibility is that of structure morphisms.)*
5. **Substitution.** For τ : Γ′ → Γ, the lifts commute with substitution syntactically, because indices are closed and only ρ is substituted. So e[τ] is the e of the two writings at ρ ∘ τ and ρ′ ∘ τ. The cells of (nat) and (unit) are instances of rules, so they are stable as well.

**What (nat) does here.** In the marks-era version the comparison needed the morphism to be a *strong* model morphism, a mark. Today (nat) applies to every term along every morphism h, and its cells are of type ≡ by the rule. So step 2 needs no premise.

## Consequences for the elaborator

- **Canonical closing** (`conjectures/closed-binder-declaration-choice.md`, cl) still gives the same index for the same open signature (its L1 and L2, which do not use marks). So elaborated terms never need e.
- **A hand-written declaration** that differs from cl's choice, like `other_declaration` there, is joined to cl's choice by e. The elaborator can insert e as a coherence-like step, since it is a derived term.
- The marks part of that note's L3 is moot. Its typing part (the pattern is typed at the instance) is needed only for cl's translation theorem, not for the existence of e.

## Limits

- **The assumption I[ρ] = I′[ρ′] syntactically.** The case where the parameters are only joined by ≡ is the next section.
- **Structures with both readings,** first in one writing and last in another, are not one structure, and they are excluded.

## Transport along an equivalence of parameters

*Added the same day, at the coordinator's request. Argued, unread.*

### What the user supplies

Fix a closed index I over P = (p₁, …, pₙ), and two argument lists ρ, ρ′ : Γ → P. An **equivalence of parameters** e : ρ ≡ ρ′ is one cell for each entry, taken in order. Entry i's cell lies in the type of p_i at ρ′, after its value at ρ has been moved along the earlier cells:
```
e_i  :  mv_{e<i}(ρ_i)  ≡  ρ′_i
```
mv is transport by (ind), and the user never writes it: the checker shows each e_i's expected type in the familiar form below, and inserts the (ind) cell that turns that form into mv.

| Parameter | What the user gives | Its familiar form |
|---|---|---|
| an object A | a : A ≡ A′ | an equivalence of objects |
| a map f : A → B | c_f : f′ ≡ \|a⁻¹\| ; f ; \|b\| | equivalently f ; \|b\| ≡ \|a\| ; f′, an invertible square |
| a cell α : f → g | c_α : α′ ≡ the conjugate of α by a and b, moved along c_f and c_g | an invertible cube |
| an entry of type ≡ | the same, of type ≡ | a cell between cells of type ≡ |

*Entries that do not change* take refl, and the matching row is skipped. In the common case only some objects change, and then the user gives just the a's, with f′ := |a⁻¹| ; f ; |b| by default.

### The result

**Theorem (transport of structures).** There is a derived term
```
T_I(e)  :  ∀_I[ρ]  ≡  ∀_I[ρ′]
```
It is natural in e, it is ≡ to refl at e = refl, and it takes composites of equivalences to composites. The same holds for last structures.

**Construction.** By induction on the number of entries after the first changed one *(repaired after T-1 of the reading)*.
- *The motive at step i* is E_i(y, c) := ∀_I[ρ′_{<i}, ρ_i, …] ≡ ∀_I[ρ′_{<i}, y, mv_c(ρ_{>i})], over y : P_i[ρ′_{<i}] and c : mv(ρ_i) ≡ y. This is a type of cells (≡ at objects), so (ind) applies.
- *Its value at y := mv(ρ_i), c := refl* is a ≡ between ∀_I[…, ρ_i, ρ_{>i}] and ∀_I[…, ρ_i, mv_refl(ρ_{>i})]. **This is the theorem itself for the entries after i**, along the comp cells mv_refl(x) ≡ x, which form an equivalence of parameters of those entries. So it is obtained by recursion on their number. With one later entry it is one congruence cell, the (coh′) instance with pattern refl that the evaluator already builds (`canon_ap` in `checker/src/canon/`). With two or more, a single congruence does not type, because the second later entry lives over the first.
- *T_I(e)* is the composite of the n steps, by transitivity.

**One (coh′) suffices once w is given** *(T-2 of the reading; this replaces a wrong claim that one coherence is impossible)*. Take the pattern context (x, x′, w : x ≡ x′) with type x ≡ x′, with w the cell just built. Then T_I(e) is one (coh′) instance over the contexts of the parameters. The iterated (ind) above is how w is produced, and it is not a limit of the rule.

**The check by the universal property.** The data e move the generic structure υ of ∀_I[ρ] to a structure e_*υ of signature I[ρ′], by moving each entry along e. Then:
- [e_*υ] and [(e⁻¹)_*υ′] are maps each way;
- their composites are ≡ to the identities, by the determination lemma as in step 2 above, and by the round trip of transport (e⁻¹)_* e_* ≡ 1, which is (ind);
- these maps are T_I(e) and its inverse, up to ≡. To see this, apply (ind) along e: at e = refl both are ≡ to the identity, by (unit) and comp. *(T-3: "both carry structure morphisms from υ to e_*υ" did not type, since the two signatures differ.)*

### What does not transport

- **Directed changes of parameters.** For an arrow h : A → A′ in place of a : A ≡ A′, there is in general no map between the structures. There is one where the parameter has one variance throughout. *Example (T-4):* a last structure with A only in targets of its entries, or a first structure with A only in sources. Then the lift of the moved generic structure gives a map between the two structures, with no inverse. This is ordinary functoriality, and no ≡ is claimed.
- **Signatures that differ in shape,** e.g. one entry against two, are not an equivalence of parameters. They need an equivalence of signatures, a map of indices, which is a separate question and not treated here.

### For the elaborator

A user writes `transport I along (a, b, c_f, …)`. The elaborator:
- checks each supplied cell against its familiar form;
- inserts the (ind) and comp cells that turn the familiar forms into mv, all derived;
- emits T_I(e).

Nothing here is a new rule.
