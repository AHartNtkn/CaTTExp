# Two writings of one structure are joined by a canonical ≡ (S79, today's rules)

*2026-12-23, "Build comparison cells for closed binders", ledger S79. Today's kernel, without marks: the first-or-last rule with (form), (lift), (unit), (nat), (nat-β) (spec/kernel-summary.md §6), and objects joined by (eqv) with two inverses. Argument level, unread. It replaces the marks-era treatment in `conjectures/closed-binder-declaration-choice.md`.*

## Question

A first or last structure is written as a closed index I, over a parameter context P, applied to arguments ρ : Γ → P. One signature Δ over Γ can be split as I[ρ] in several ways. For example, ∀(X, g : A → X, k : A → X) can be the index over (A, B) at (A, A), or the index over (A) at A. The elaborator has to choose one. Are the objects ∀_I[ρ] and ∀_{I′}[ρ′] always joined by a canonical ≡, and is that ≡ stable under substitution and coherent across three writings?

## Answer

**Yes.** The ≡ is derived, so no new rule is needed. Its comparison maps are the lifts of the two generic structures, and its cells come from (unit) and (nat). Write U := ∀_I[ρ] and U′ := ∀_{I′}[ρ′], and suppose that I[ρ] = I′[ρ′] = Δ as open signatures over Γ. This is what "one structure written two ways" means.

1. **The comparison maps.** The generic structure υ of U is a Δ-structure on U, since its type is Δ with X := U. Δ is also the signature of U′, so υ is a structure of U′'s signature. Take the first case, where U and U′ are first structures:
   ```
   a := [υ]_{U′} : U′ → U        b := [υ′]_U : U → U′
   ```
   For last structures the lifts go the other way: a := [υ′] : U′ → U.
2. **The composites are ≡ to identities.** b ; a : U → U carries a structure morphism from υ to υ, whose cells are the nat cells of b and of a, pasted. By the determination lemma (`canonicity-new-kernel-assembled.md` §10.2, Yoneda in the coslice), a map out of a first structure that carries a structure morphism from υ to a structure σ is ≡ to [σ], by (nat) and (nat-β). With σ := υ, and (unit) [υ] ≡ 1, this gives b ; a ≡ 1. The other composite works the same way at U′.
3. **The ≡.** (eqv) with s = s′ := b and the two cells of step 2 gives e : U ≡ U′. It is canonical, because each component is the lift of a generic structure, and nothing in it is chosen.
4. **Three writings.** For U, U′, U″, both e′ ∘ e and e″ are equivalences U → U″ whose maps carry structure morphisms from υ to υ″. By step 2's determination they are ≡, and the cells that join them are unique up to the next ≡, as in step 2 one dimension up. So the comparisons form a coherent system: a contractible choice, in the sense of (O8).
5. **Substitution.** For τ : Γ′ → Γ, the lifts commute with substitution syntactically, because indices are closed and only ρ is substituted. So e[τ] is the e of the two writings at ρ ∘ τ and ρ′ ∘ τ. The cells of (nat) and (unit) are instances of rules, so they are stable as well.

**What (nat) does here.** In the marks-era version the comparison needed the morphism to be a *strong* model morphism, a mark. Today (nat) applies to every term along every morphism h, and its cells are of type ≡ by the rule. So step 2 needs no premise.

## Consequences for the elaborator

- **Canonical closing** (`conjectures/closed-binder-declaration-choice.md`, cl) still gives the same index for the same open signature (its L1 and L2, which do not use marks). So elaborated terms never need e.
- **A hand-written declaration** that differs from cl's choice, like `other_declaration` there, is joined to cl's choice by e. The elaborator can insert e as a coherence-like step, since it is a derived term.
- The marks part of that note's L3 is moot. Its typing part (the pattern is typed at the instance) is needed only for cl's translation theorem, not for the existence of e.

## Limits

- **The assumption I[ρ] = I′[ρ′] syntactically.** Two writings whose signatures are only ≡, not equal, are a different question: a signature equivalence, which moves structures along cells. That case needs the structure transport of `fibrations-from-cells.md`, and it is not treated here.
- **Structures with both readings,** first in one writing and last in another, are not one structure, and they are excluded.
