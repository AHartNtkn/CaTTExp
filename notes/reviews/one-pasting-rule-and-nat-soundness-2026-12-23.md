# Soundness of the one pasting rule, and of (nat) and (nat-β), with finite depth and coinductive objects

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. Objects: `one-pasting-rule.md` §§1–5, and `ad-hoc-primitives.md` §2.3 ("The rule: the first or last structure, and naturality", and "Coinductive objects"). Rows for `kernel-soundness.md` §60 are at the end.*

## 0. Verdict

1. **The one pasting rule is sound** in the Gray-monoidal (∞,ω)-model, in both of its cases, and in the unit case as decided: (A1) stays an operation, and the unit of the Gray tensor is the point. The ban on c : X ≡ Y between objects in contexts can go, as §5 says. The only in-house inputs are the ones that Proposition 1 already names: (higher) and (shape) without directed instances, and Lemma 2.
2. **(nat) and (nat-β) are sound.** (nat-β) is the unit law of a natural transformation.
3. **But (nat-β) determines nat_c(h) only for first structures (N1).** The note's argument works there syntactically, through (nat) at the signature of morphisms, whose first structure is 1_υ. For **last** structures, 1_υ is *terminal* among morphisms, and the same argument shows only that T([h]) kills the difference loop, not that the loop is trivial. So the canonicity claim "with (nat-β) every nat_c(h) is determined" is argued for first structures only. For last structures it is open. **Answered the same day:** the lemma of `ad-hoc-primitives.md` §2.3 ("Why (nat-β) is needed, at every structure") uses structures under σ in place of 1_υ. It holds for both directions, with (nat-β) at every 1_σ and (nat) for every covariant signature. Read twice, last in `first-or-last-structure-check-2026-12-23.md` §7.
4. **Finite depth and coinductive objects do not collide, as the kernel stands (N2).** No rule turns a stream of inverse data into a cell of type ≡. K1 rests on the completeness of G S, which streams do not change. They would collide exactly if such a rule were added, since that rule is false in the inductive C. Canonicity with last structures was said to need **K2: G preserves last structures**. *K2 is false, and canonicity does not need it (§3, withdrawn).*

## 1. The one pasting rule

**The operation case.** τ_T is the composite of the vertices, read as a multimap from the input word to the root. In the model a multimap is a map out of the Gray tensor of its inputs, in their order, and composition of trees is the monoidal structure. When the shapes stand together in gap g, their tensor ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θ_m⟧ is one object, and τ_T is a cell in gap g, which is a map L ⊗ ⟦D^K⟧ ⊗ R → Z. Its existence needs the **total cell** ⟦D^K⟧ → ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θ_m⟧, with the boundary ∂^± of the word's order.
- *Published.* For loop-free Steiner complexes the tensor of free ω-categories is free on the tensor complex, with cells x ⊗ y for cells x and y (Steiner 1993). In C the Gray tensor of these shapes is the strict one (Campion, arXiv:2311.00205, the input (L1) of S103). So the total cell exists, with that boundary.
- *Composition in an inner gap* is composition in the hom of maps out of L ⊗ – ⊗ R. It is sound.

**The coherence case.** s and t have equal values and use every variable of T.
- *Trees without cells.* The types are multimaps, and the instances are the associativity and unit laws of composition along the tree. In a monoidal (∞,1)-category, and so in the Gray-monoidal C, composites along a tree form a contractible space. This is the ∞-operad of a monoidal ∞-category (Lurie, *Higher Algebra* §2.1), with the Gray tensor's monoidal structure from Campion. **Published.**
- *Trees with cells.* Proposition 1 derives them by currying from ordinary CaTT coherences, (higher), (shape), the rows, and induction with (coh-β). Soundness therefore reduces to the ordinary rule (published, as in §60) and to those rows. The rows are ours: (higher) is derived in `brep-without-higher-cells.md` §2, which is unchecked, and Lemma 2 rests on (shape). These are the in-house inputs, as the note itself lists in its weakest points (a)–(c).
- *Refusals.* Exchange of inputs, an oplax cell followed by a lax one, and the reverse interchanger are all refused. Each would be unsound in the Gray model, so refusing them is necessary as well as harmless.

**The unit.** As decided, (A1) stays an operation. It is sound because the unit of the Gray tensor is the point (Campion). §4's alternative unit case would be sound for the same reason. Its gap, with tt₀ in place of the limit's point, is repaired in the note as clause (b).

**c : X ≡ Y between objects in a context.** Sound. Σ_Y (X ≡ Y) over the core of objects is contractible, and multimap types are invariant under it, since every type is homotopy invariant in the model. For canonicity it is the (E) step of the (coh) row with B = ⋆. It uses Gl's based path spaces of objects, which are contractible because Gl is a comma of complete categories. **No new condition.** Signatures and cones stay without such entries, as the note says.

## 2. (nat) and (nat-β)

**Soundness.** Structures and their morphisms form an (∞,ω)-category Str_Σ. A term c : S ▸ T over (Γ, Σ) is interpreted as a natural transformation S ∘ U ⇒ T ∘ U between functors Str_Σ → C, where U forgets to the carrier. This is the parametricity that Theorem R proves for the binder, and the note cites the same argument for the new formers. nat_c(h) is its naturality cell. It is invertible because morphisms are pseudo, so it has type ≡. "One level up for cells" is naturality in 2-cells of Str_Σ.

**(nat-β) is sound.** The naturality cell of a natural transformation at an identity is the identity, coherently. That is part of the data of an ∞-natural transformation. With (unit), [υ] ≡ 1, so nat_c([υ]) is that identity transported along (unit), which is the cell that (unit) gives. **Sound, in first and in last structures alike.**

**N1: does it determine nat_c(h)?** The note says that two candidates differ by a loop ℓ over a morphism, and that ℓ is natural, so it is determined by its value at the first such structure.
- *For first structures this is right, and it is syntactic.* Let Σ_mor be the signature of a morphism (two structures and h). Its first structure is (υ, υ, 1_υ), since 1_υ is initial among morphisms. ℓ is a term over a variable Σ_mor-structure, so (nat) at the morphism (υ, υ, 1) → (σ, τ, h) carries ℓ(1_υ) to ℓ(h), and (nat-β) makes ℓ(1_υ) trivial. **Right.**
- *For last structures it does not run.* 1_υ is then *terminal* among morphisms, and (nat) at [h] : h → 1_υ gives ℓ(h) ; T([h]) ≡ S([h]) ; ℓ(1_υ). So T([h]) sends ℓ(h) to a trivial loop. That does not make ℓ(h) trivial unless T([h]) is faithful on those loops. Semantically, sections over a category with a terminal object are not determined by their value there.
- *What to do.* Either find a determination argument for last structures, for example through the uniqueness of maps into υ applied at the level of nat-cells, or run the translation test of `canonicity-one-coherence-rule.md` Prop. 1 on a last structure to see whether a closed nat-term is left undetermined. Until then, canonicity with (nat) at last structures is **open**. Item 2 of the note's checks should say "first structures only".

## 3. Finite depth and coinductive objects (N2)

**The point it could collide with.** K1 (`canonicity-new-kernel-assembled.md` §5.3) uses that invertibility in the inductive C has finite depth, so a closed cell of G S that is invertible in C has closed ≡-data, by (eqv) applied from the top of the tower down.

**What coinductive objects add.** One can form Inv^∞(Y), the last structure of "a cell with a two-sided inverse whose l and r again lie in Inv^∞". In the inductive C it is the object of *coinductively* invertible cells, which in general strictly contains the invertible ones. That difference is what separates C from D.
- *No conflict in soundness.* No rule turns an element of Inv^∞ into a cell of type ≡. (eqv) asks for l and r of type ≡, as the note says. So C interprets Inv^∞ correctly, and nothing claims that coinductive invertibility is invertibility.
- *No conflict in K1.* K1's direction is "invertible in C ⇒ closed ≡-data". It rests on G S being complete: its finite-depth invertible cells are its ≡-cells, by (eqv) and O8. A closed stream of inverse data is not finite-depth data, and it does not enter.
- *Where they would collide.* A rule that gives c ≡ from an element of Inv^∞(c) would be false in C. It would force the model to D, and over D, K1 has no reason to hold, so canonicity with (img), (gen) and the core would lose its proof. **So the kernel must keep coinductive invertibility and ≡ apart.** I recommend that the sheet say so in one line.

**K2 (new): canonicity rows for last structures.** A last structure in Gl is componentwise iff G preserves it.
- G = E_D(⊤, –) preserves limits.
- A last structure for linear sources is the terminal coalgebra of an accessible functor F. G commutes with F on linear expressions, since G preserves the lax cotensor and limits (D2).
- G has a left adjoint (the copower by ⊤, where E_D is tensored), and it lifts to coalgebras. Right adjoints preserve terminal objects, so G sends U_S to the terminal coalgebra of F in C.

*[Withdrawn 2026-12-23: K2 is false, by streams over ⟦D¹⟧ (countable against uncountable). The step "G is a right adjoint" fails, because G is defined on the syntactic category, which has only finite limits. Canonicity does not need K2: `canonicity-new-kernel-assembled.md` §10.4, checked in `canonicity-first-last-structures-check-2026-12-23.md` §§1–2.]* ~~K2 holds, argued.~~ It is the coinductive mirror of K1, and it needs the same reader. The step "G's left adjoint lifts to coalgebras" needs F to commute with the copower, and that should be checked on the linear grammar.

## 4. Rows for §60

| Rule | Published | Ours |
|---|---|---|
| One pasting rule, operation case | Steiner's tensor of loop-free complexes, and Campion's strict Gray tensor of shapes in C | — |
| One pasting rule, coherence case without cells | *Higher Algebra* §2.1 (composites in the ∞-operad of a monoidal ∞-category are contractible), with Campion's monoidal Gray tensor | — |
| One pasting rule, coherence case with cells | the ordinary rule | Proposition 1 with Lemma 2, (higher) and (shape) (`brep-without-higher-cells.md` §2, unchecked) |
| c : X ≡ Y between objects in contexts | completeness of C | — |
| (nat), (nat-β) | ∞-natural transformations have unit laws | parametricity of terms over a variable structure (Theorem R's argument, for the new formers) |

## 5. Should these rules exist? (standard 14)

- **One pasting rule.** Yes. It is not an addition. It replaces the former f ∘ ⟪L, g, R⟫, slot actions, (SLOT-coh) with (P1)–(P4), and the last-gap restriction of (eqv) by CaTT's one rule over a wider class of contexts. Proposition 1 shows it is conservative over the old rules. It is the general case of which the old clauses were instances, which is the direction standard 14 asks for.
- **(nat) and (nat-β).** Yes, on results wanted. (nat) gives the left fold as reverse then right fold, cells for opaque definitions, and the Yoneda use of generalised elements (§2.3, items 1–3). None of these needs a nonstandard model. (nat-β) is needed for canonicity: without it the circle example leaves a loop undetermined. It is the same repair as (coh-β), so it is not a new kind of clause. N1 is a gap in an argument, not in the rule.
- **The first/last direction.** Coinductive objects are wanted by the default to the most general version, and they come from the same rule. A rule identifying coinductive invertibility with ≡ (§3) should *not* exist. It would be false in C, and nothing wanted needs it.
