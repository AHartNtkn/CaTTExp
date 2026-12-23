# Invertible cells by one coherence rule

*2026-12-23, thread "Rebuild invertible cells in CaTT style". In the spec since 2026-12-23: chapter 3, §§3.2–3.3, and §4 of the kernel sheet. **Third version.** The rule (§2), the induction rule (§4) and soundness (§6) are checked by other threads, and their repairs are in the text. The comparison cell (coh-β) (§2) is confirmed by both canonicity readings. Programs: `tools/contractible-contexts/`.*

*Checks:* `reviews/invertible-cells-by-coherence-s2-s4-check-2026-12-23.md` (the rule and induction), `…-s6-check-…` (soundness), `…-planar-check-…` (multimaps), `…-check-…` and `canonicity-one-coherence-rule.md` (canonicity).

*Changes.* Second version: the contraction of inverse data left the rule, and (eqv) does its work. Third version: (coh-β); (eqv) takes two inverses; a disk in an inner gap is accepted; the conditions of the reviews are written out.

## 0. Result

The kernel now has seven pieces for invertible cells: refl, ind, comp, path, path°, and a list of five witnesses. All of them can be replaced by **one rule, CaTT's coherence rule, with contexts that may contain invertible cells**, and one operation, which says that a cell with an inverse is invertible.

> A context with invertible cells is *contracted*: for c : u ≡ y, replace y by u and c by the identity. If CaTT's rule accepts the type after contraction, it is inhabited before.

- With no invertible cells this is CaTT's rule. With only invertible cells it is Brunerie's rule for ω-groupoids. So one rule covers both.
- The induction rule is derived from it, with its comparison cell (§4).
- The other formers give their comparison cells as invertible cells directly, so no witness is needed (§5).

## 1. Where it comes from

- **Brunerie** (thesis, [arXiv:1606.05916](https://arxiv.org/abs/1606.05916), Appendix A) has one kind of cell u ≃ v and one rule: over a *contractible context*, every type has a term. A contractible context starts with a point and grows by a pair (y : T, z : u ≃ y), with u any term. There is no side condition.
- **Finster–Mimram** ([arXiv:1706.02866](https://arxiv.org/abs/1706.02866), §IV) keep the rule, and make cells directed by restricting the contexts to pasting contexts and the types by a condition on variables. They note that without the condition one gets ω-groupoids again.
- **ICaTT** ([arXiv:2602.16602](https://arxiv.org/abs/2602.16602)) and **computads with invertible generators** ([arXiv:2606.30254](https://arxiv.org/abs/2606.30254)) add invertibility to CaTT as an infinite tower of inverses. ICaTT's rule `can` says that a coherence with invertible top cells is invertible. Here that is a case of the one rule.

I found no published rule over mixed contexts. The rule below is Brunerie's extension applied on top of a pasting context.

## 2. The rules

```
A, B ::= ⋆ | t →_A u | t ≡_B u          for →, A is ⋆ or an arrow type; for ≡, B is any type (multimap types included)
```

**Contraction.** Let Δ be a context. Some of its entries are contracted, in order. Each step substitutes, and what is left is a context Γ₀ with a substitution κ from Γ₀ to Δ.
```
c : u ≡_B y   or   c : y ≡_B u,   y a variable on which u does not depend:        y := u,   c := refl_u
```
This is Brunerie's extension, and the only one. Entries may be permuted when no dependency is broken.

**When it may be done.** "u does not depend on y" is read transitively: no variable in the support of u or of B depends on y, and c does not occur in u or B. y and c are variables. Γ₀ must be a context.

**The rule.**
```
Δ contracts to a pasting context Δ₀ by κ       Δ ⊢ A,  A a cell type       A[κ] satisfies SC over Δ₀       Γ ⊢ σ : Δ
────────────────────────────────────────────────────────────────────────────────────────────────────────────────────── (coh)
                                             Γ ⊢ coh_{Δ,A}[σ] : A[σ]
```
Δ and A are built from variables and coherences whose own indices are of this kind. Such a pair (Δ, A) is called a *pattern*. For a type t ≡ u only the coherence case of SC counts.
Between objects the coherence case says that Δ₀ is one point and that t and u are that point, since the only objects of a pattern are its variables. It covers x ≡ x and x → x.

**The value of a term in SC.** Every term of type ≡, and every arrow |c|, has the value of an identity in 𝔉(Δ₀). A coherence over a mixed context has the value of its contraction. This is no convention:

> **Lemma V.** 𝔉(Δ₀) has no invertible cells but identities. *Proof.* It is the free ω-category on a loop-free complex. The top chain of a cell has coefficients ≥ 0. If x and y compose to an identity, their top chains add to zero, so both are zero. ∎

**Types with other formers in them.** The condition is asked only of a pattern, of which the contracted type is an instance.
```
Δ contracts to Γ₀ by κ       Δ ⊢ A,  A a cell type       (Θ, A₀) a pattern,  Γ₀ ⊢ ρ : Θ,  A[κ] = A₀[ρ] literally
⟹   coh_{Δ,A}[σ] : A[σ]   for Γ ⊢ σ : Δ,          and   (coh-β)   coh_{Δ,A}[κ] ≡ coh_{Θ,A₀}[ρ]   over Γ₀
```
In words: what is given when the invertible cells are identities, is given in general, and at identities it is what was given. The term displays Δ, the list of contracted cells, A, Θ, A₀ and ρ. The list matters: in induction at p ≡ q with q a variable, d : p ≡ q could be contracted too, and then the comparison would speak of refl and not of d. A listed cell that cannot be contracted is an error. In a pattern every cell of type ≡ is contracted. The rule (coh) is the case Δ = Θ.

*Why (coh-β).* Every other former has such a comparison cell, and this is the only one here. For patterns it is derivable, as both sides have the same value. For types with other formers it is not. Over x, w : x ≡ x, y, c : x ≡ y the rule gives q : x ≡ y, and nothing says that q is refl at y := x, c := refl. It could be w · c. In the circle that is a closed loop joined to no power of the generator (`canonicity-one-coherence-rule.md` Proposition 1). It also makes induction a single instance (§4), and that is a reason for it apart from canonicity. It adds no strength to the present kernel, since it is comp, stated once for all contexts.

**In a slot of a multimap** (`…-planar-check-…`). Δ₀ is a planar pasting context and SC is that of (SLOT-coh). The heads allowed in a pattern are those of spec §8.1.
- *Contraction.* c : g ≡ g′ between nodes contracts in any slot. At a composite, c : f ∘ ⟪g⟫ ≡ h contracts for h a node. That is more than the label `inv` gave. A cell between two composites does not contract, so the rewriting form stays out. No entry ≡ between objects is allowed.
- *Invertible cells are not directed.* Terms of type ≡ and arrows |c| have identity values, so the conditions on directed cells do not see them.
- *Directed cells.* One condition: after contraction, a directed cell may sit only at a vertex with no input of the composite to its right. Linearity is part of it, since only a linear forest has a composite.
- *Inner gaps.* Δ₀ may also be a **disk** in one gap g: the inputs X⃗ and the output Z, then parallel cells m₀^±, m₁^±, … of (X⃗ ▸ Z) up to one top cell mₙ, n ≥ 0, all in gap g. A is a type of cells in the same gap over it: the type of mₙ (the composite of one cell), mₙ → mₙ or mₙ ≡ mₙ. There is one vertex, so nothing is interchanged. No composite of two cells is added in an inner gap: that case is had by currying into the last gap. This gives 1_a and |c| in every gap, and lets induction move an arrow in an inner gap.

**Definitions.** None of these is a rule.
```
refl_a   :=  coh over the generic cell x of the shape of B, at  x ≡ x
|c|      :=  coh over (x, y, c : x ≡ y), at  x → y
Inv(t)   :=  (c : a ≡ b,  d : |c| ≡ t)
```
At a multimap type, |c| is taken in the gap in which it is used.

### 2.1 The one operation

```
(eqv)   arity:   x, y : B,   t : x → y,   s, s′ : y → x,   l : s ; t ≡ 1_y,   r : t ; s′ ≡ 1_x
        type:    eqv : x ≡ y,      eqv° : |eqv| ≡ t
```
B is ⋆, an arrow type, or a multimap type with t in the last gap. A user with one inverse gives it twice.

*What it is for.* A user proves that t : A → B is an equivalence, by giving s, l and r. Then t can be used wherever an invertible cell is asked for: a structure on A moves to B by §4, t can label a cocone, and lifts of t are invertible. Without (eqv) a user's equivalence and a cell of type ≡ are two different notions, and every rule has to say which one it takes. That is the wanted result, and I know no other reason for the rule.

*Why it is not derived.* Contraction starts at a cell of type ≡ and never at an arrow. For the bare core, read ≡ as equality in strict ω-categories: every coherence holds, and two isomorphic objects are not equal.

*Why it is not a contraction step.* The first version contracted the group t, s, l, s′, r. That is sound only with two inverses, makes the rule harder to state, and is not needed: as an operation, (eqv) leaves (coh) as CaTT and Brunerie have it.

*Why two inverses.* Then the data for a given t is a property, and Lemma E needs that. With one inverse r is not determined by the rest.

*Nothing is lost.* From (eqv) one gets |eqv⁻¹| ≡ s and |eqv⁻¹| ≡ s′. For c with d : |c| ≡ t, the pair (s, l) is joined to a standard pair (s₀, l₀) that depends on c and d only. The same holds for (s′, r). ✓ All steps are run by `completeness.py`, on both sides.

**Decidable.** κ is computed. The rest is a syntactic comparison and SC. Nothing is searched for, and nothing computes.

## 3. Examples

Lines marked ✓ are run by `tools/contractible-contexts/examples.py`. That checker uses CaTT's condition on variables. This agrees with the kernel's condition when at most one hom has cells of dimension ≥ 2, since then nothing can be interchanged. It refuses to decide any other context, so no line marked ✓ rests on the difference.

| What | Context Δ | Type | After contraction | |
|---|---|---|---|---|
| inverse | x, y, c : x ≡ y | y ≡ x | x ≡ x over a point | ✓ |
| composite | x, y, c : x ≡ y, z, d : y ≡ z | x ≡ z | x ≡ x | ✓ |
| **inverse of a composite** | the same | (c · d)⁻¹ ≡ d⁻¹ · c⁻¹ | both sides are cells over a point | ✓ |
| use as an arrow | x, y, c | x → y | x → x | ✓ |
| **whiskering** | f, f′ : x → y, c : f ≡ f′, g : y → z | f ; g ≡ f′ ; g | f ; g ≡ f ; g over (f, g) | ✓ |
| **moving a cell along c** | f : x → z, y, c : x ≡ y | y → z | x → z over f, CaTT's operation case | ✓ |
| … agrees with \|c⁻¹\| ; f | the same | moved f ≡ \|c⁻¹\| ; f | f ≡ 1 ; f up to units | ✓ |
| associator | f, g, h | (f ; g) ; h ≡ f ; (g ; h) | CaTT's own | ✓ |
| t ≡ t′, t invertible, so t′ is | x, y, c, t, d : \|c\| ≡ t, t′, q : t ≡ t′ | x ≡ y, with its arrow ≡ t′ | three steps (E) | ✓ |
| the inverse of (eqv) is the given one | s : z → x, y, c, t, d, j, s ; t ≡ j | j ; \|c⁻¹\| ≡ s | (s ; 1) ; 1 ≡ s | ✓ `completeness.py` |
| interchange with one invertible factor | c : f ≡ f′, β : g → g′ | (\|c\| ◁ g) ; (f′ ▷ β) ≡ (f ▷ β) ; (\|c\| ◁ g′) | f ▷ β on both sides, up to units | by hand |

**These are refused, as they should be** (✓): the inverse of a plain arrow; x ≡ y from a plain arrow; c ≡ refl for a loop c : x ≡ x; c ≡ d for two cells x ≡ y; x ≡ y from an adjunction, where l and r are arrows; and x ≡ y from inverse data by (coh) alone. By hand: the reverse interchanger of two directed cells, since its two sides differ in 𝔉.

**Five test cases** of `invertible-coherence-test-cases.md` (`testcases.py`). *whisker* and *along* are single coherences: in |c| ≡ t the end t is a variable, and that is all the contraction needs. *cancel* takes two. *Lemma R*: with the composites named by variables, s ; d ≡ j and d ; r ≡ k give j ; r ≡ s ; k by one coherence. The case is its instance at identities, followed by unit laws. So composite ends are no obstacle: name the end by a variable, use the rule, then instantiate. *use_1* is not run. It uses ind and path only, so §4 and (eqv) cover it.

**One term where there were many.** The composite of n invertible cells, or a whiskered composite with several invertible cells in it, is one coherence. The present rules need one ind per cell, which gave terms of 10⁵ nodes in the checker's audit.

## 4. The induction rule is one instance

> **Proposition.** Let Γ, y : B, c : a ≡_B y ⊢ A be a cell type, with any formers in it, and let d : A[a, refl]. Then ind(d) : A is one instance of the rule, and comp(d) : ind(d)[a, refl] ≡ d is (coh-β) followed by one coherence.

*Proof.* Take Δ := Γ, d : A[a, refl], y, c. Contracted, A is A[a, refl], the type of d. It is an instance of the pattern "a disk, with the type of its top cell", which is accepted: the term is the composite of one cell. So ρ is d with its ends. By (coh-β), ind(d)[a, refl] is the composite of the one cell d, and that is ≡ d by a coherence. ∎

✓ `canonical.py` runs this for ends that are unknown heads, in dimensions 1 to 3.

*Consequence.* The rule is equivalent to (coh) for patterns together with ind and comp, by contracting one entry at a time. So everything proved from the present rules stays proved.

*Without (coh-β)* a good ind can still be built, by recursion on the dimension of A, correcting each step by the inverse of its own value at refl. `any_dimension.py` runs this for dimensions 1 to 6. It is not needed now, and it leaves the uncorrected terms undetermined.

**Requirements.** Against `/mnt/project-files/invertible-cells-catt-style/requirements.md`: O1–O5, O7 and C5 are single instances. O6 is (eqv). O9 is the proposition, at multimap types too, since a disk in one gap is accepted. O8 (|c| ≡ |c′| gives c ≡ c′) is Lemma E below. N1 and N4 are refused examples, and do not concern signatures: a contraction needs a variable at one end of c, and (eqv) needs l and r of type ≡. N2 is the condition on signatures below. N3 holds since a context is finite. O10, moving fibration structures, is not covered: see §6.

> **Lemma E.** For c, c′ : a ≡ b, a cell |c| ≡ |c′| gives c ≡ c′.

*Proof.* "(eqv) at the identity" means (eqv) at t = |refl_a| with the inverse data D_{refl_a} that refl_a gives. It does not mean 1_a with units, which is another term and would leave two unrelated loops. It is a loop, not visibly refl. Let ê(t, D) be (eqv) for t with inverse data D = (s, l, s′, r), composed with the inverse of that loop.
1. c ≡ ê(|c|, D_c), for D_c the inverse data that c gives. Contracted this is refl ≡ e⁻¹ · e. ✓
2. Any two data D, D′ for one t are joined. Put c := ê(t, D). By §2.1, (s, l) and (s′, r) are joined to the standard pairs of c, and so are the pairs of D′. ✓ (the four joins to the standard pairs)
3. So |c| ≡ |c′| joins (|c|, D_c) to (|c′|, D_{c′}), and induction moves ê along this. With step 1 at both ends, c ≡ c′. ∎

By (coh) alone this fails, since c and c′ are two unrelated cells. It is a consequence of (eqv), as in type theory (univalence from a section).

> **Lemma E⁺** [checked, `reviews/pushout-homs-s6-and-lemma0-check-2026-12-23.md` L2; Rocq, `rocq/Core/ArrowProperty.v`, by a different choice of loop]. Given q : |c| ≡ |c′|, the pair (c′, q) is joined to (c, refl). So c ≡ c′ can be chosen with q as its image, and any two elements of Inv(t), each with its comparison, are joined.

*Proof.* Carry the comparison through the proof above. Let ℓ be the loop (eqv) at (|refl_a|, D_{refl_a}), with d₀ : |ℓ| ≡ |refl_a| from eqv°, and write 1 for |refl_a|, to which 1_a is joined by a coherence. Then ê(t, D) = ℓ⁻¹ · eqv(t, D) has a comparison ê° : |ê| ≡ t, from eqv° and d₀. The only new point is step 1, that at t = 1 this comparison is the cancellation b : |ℓ⁻¹ · ℓ| ≡ 1.

It is one coherence, but the ends must be named by variables first, since the loop ℓ itself cannot be contracted. Take

    p, x,   h : p → x,   g : x → x,  d₀ : g ≡ 1_x,   k : p → x,  a : k ≡ h ; g,   w : p → x,  b : k ≡ w.

Contracting g, k and w leaves h : p → x, a pasting context. From d₀, a and b one gets β : h ≡ w, through h ≡ h ; 1 ≡ h ; g ≡ k ≡ w. The claim is that the composite k ≡ h ; g ≡ w ; 1 ≡ w, by a, then β and d₀, then the unit, is joined to b. After contraction both sides have the value of an identity on h, so this is accepted. Now put p := x, h := |ℓ⁻¹|, g := |ℓ|, k := |ℓ⁻¹ · ℓ| and w := 1. ∎

*Every level* [Rocq, `rocq/Core/ArrowInverse.v` and `PropertyEvery.v`]. The map p ↦ |p| from the type c ≡ c′ to the type |c| ≡ |c′|, for a variable c′, has an inverse on both sides. Let g₀(c′, q) be the term that Lemma E⁺ gives over the variables c′ and q, with |g₀(c′, q)| ≡ q. Put e := g₀(c, |refl|) and g(c′, q) := e⁻¹ · g₀(c′, q). Then |g(c′, q)| ≡ |e|⁻¹ · q ≡ q, since |e| ≡ |refl| ≡ refl. And g(c′, |p|) ≡ p by induction on p, since at p = refl it is e⁻¹ · e. The joins of (c, h) and (c′, h′) are the pairs of p : c ≡ c′ and |p|⁻¹ · h ≡ h′, that is, the elements over h′ of the map p ↦ |p|⁻¹ · h. This map has an inverse on both sides, since |·| on c ≡ c′ has one. And if f has an inverse on both sides, so does its action on cells of type ≡. So the same holds for the joins of joins, and at every level any two are joined: Inv(t) is a property.

> **Corollary** [checked, `reviews/pushout-homs-s6-and-lemma0-check-2026-12-23.md` L2]. The constant map Y → [⟦D¹⟧, Y] is monic. The proof uses neither (CONN) nor a test at points.

*Proof.* Work with maps a, b : W → Y for any W. A cell of type ≡ between the constant arrows on a and b is, by the rule for the limit [⟦D¹⟧, Y], a pair c₀, c₁ : a ≡ b with a filler, which is a cell |c₀| ≡ |c₁| up to units. By Lemma E⁺ the pair (c₁, filler) is joined to (c₀, refl). What is left is one cell c₀ : a ≡ b, and it is sent to the constant one. So cells a ≡ b and cells between the constant arrows correspond, naturally in W, and the diagonal Y → Y ×_{[⟦D¹⟧, Y]} Y is invertible. ∎

### Entries of type ≡ in signatures

The spec says that no entry of a signature has type ≡. The reason given concerns only an entry S ≡ T between *objects*: with X ≡ A and X ≡ B it would give A ≡ B for any two objects. Entries between *maps* need no new condition, since the present one covers them:

> **An entry r : u ≡ v is allowed in a signature under the condition for r : u → v.** u and v are parallel maps S → T, or parallel cells between such maps, with T `lim` over the sorts. There is no entry S ≡ T between objects.

- *Why this is the right condition.* An initial model exists because models are closed under limits, and for that every target must be made from the sorts by limits. A cell u ≡ v into such a T is a condition of the same kind as an arrow u → v. An entry S ≡ T contains a map from the sort X into a fixed object A, which has a target of the wrong kind. The spec refuses t : ⊤ → ⊤ ⊔ ⊤ for the same reason.
- *An equivalence S ≡ T with S and T both* `lim` *is still expressible,* by d, s, s′ and two cells of type ≡ (`signatures-reduced.md` §2).
- *The entries in use pass.* In Img(g), d and its inverse have targets made from X by limits. A groupoid has c_f : x ≡ y and r_f : |c_f| ≡ f over the generic arrow f of X. Here x and y are the two maps [⟦D¹⟧, X] → X.
- *Linear is a different condition.* It is needed only when an initial model S(W) is the source of a cone entry (`core-and-points-operations.md` §2C), because then S must preserve colimits. A signature used only for its initial model need not be linear.

## 5. What the other rules change

- **Comparison cells have type ≡.** (BREP-β) gives β_σ : π_σ ∘ Λ_Δ c ≡ c, and so for ε_h, E_α, β_t, cone_h, and the comparisons of descent. As an arrow it is |β_σ|. The witness `cmp` goes.
- **(LIFT) has two forms, → and ≡.** From θ : R u → R u′ it gives an arrow, and from θ : R u ≡ R u′ a cell of type ≡, each with its comparison. The witness `lift` goes. The two agree: R sends |lift θ| and lift |θ| to |θ| up to ≡, so (LIFT) one dimension up joins them.
- **(A1), (C1′)** are operations whose results are the two entries of Inv(t). The witness `const` goes. **(CONN)** goes too: no proof that survives uses it (`core-and-points-operations.md` §3).
- **The label `inv` in planar contexts goes.** An invertible cell in a slot is an entry c : x ≡ y, and it is contracted.

## 6. What it costs, and what is not covered

- **Trial on the whole corpus** (2026-12-23, by "Build a runnable kernel checker and dogfood proofs", with the kernel's own Gray side condition; pattern case Θ = Δ only). For each `inv` mark on a cell t the native checker tried to build c : S ≡ T and d : |c| ≡ t.
  - *Built:* 2266 of 2506 marks, of which 623 are comparison cells, lifts and chosen inverses whose element is given directly. Without vignette 41, which the old rules could not finish for lack of memory, it is 1478 of 1678, against 1461 with refl, ind and path.
  - *Not built:* 240. They are Λ on cells, opaque heads, objects with `grpd_k`, `ps` factors and evidence nodes. No mark is built by the old rules only. (An earlier version of this line named 3. Two of them fail under both rules, and one was an error of the trial, now fixed.)
  - *Size:* final terms are about a third smaller. No mark reached the node limit, where about 50 did before.
  - *Interchange:* with one invertible factor it is a coherence of type ≡. With two directed factors the ≡ form is refused, and the → form is accepted in one direction only.
  - *Not tried:* (coh-β), Θ ≠ Δ, the planar case, (eqv).
- **What `tools/contractible-contexts/` does not cover.** It is the globular core, and contexts where two homs have cells of dimension ≥ 2 are refused, not decided (§3). (eqv) is run for objects only.
- **(eqv) is an assumption** (completeness), kept for the reason in §2.1.
- **Fibration structures.** The present (ind) also moves elements of Cocart, Cart, Dist, DistPres and CC. (coh) has no counterpart, since they are not cell types. So the change goes in together with the end of those types.
- **Conditions that name ind** carry over to coherences whose type contains formers. They may occur in the substitution of a pattern and not in its type, and in a positive context they may not mention a sort.
- **Soundness** (checked, argument level). It is claimed for complete models only. A model that is used for a counterexample must be complete, or (eqv) must be left out.
  1. *Contraction.* For c : u ≡ y, the pairs (y, c) form a based path space, which is contractible. So Δ → Γ₀ is an equivalence, and a term of A[κ] over Γ₀ extends to one of A over Δ, uniquely up to a contractible choice. (coh-β) holds by this choice. This uses that every former acts on paths of its parameters.
  2. *Terms of a pattern are cells of the free model W(Δ₀).* A coherence over a mixed context is interpreted by the extension of step 1, which is natural in maps of models. So it is the image of a cell of W(Δ₀), with the value that SC gives it, by Lemma V.
  3. *Parallel cells of W(Δ₀) with equal values are joined.* This is a statement about all cells of the free model (`pseudo-vs-gray.md` Theorem 2), the one that the present (coh) uses. No new coherence theorem is needed.
- **Canonicity.** Rows for the rule with (coh-β) and for (eqv): `canonicity-one-coherence-rule.md` §3, and `reviews/invertible-cells-by-coherence-check-2026-12-23.md` §6. Both agree that (coh-β) is needed and enough. The other option, a checker that reads a coherence at identities as its pattern, is a definitional equality in all but name, and is not used (spec §0.3).

## 7. The rest of the kernel

*First pass, by the same test: a context, a decidable condition, a coherence or an operation, no computation, and nothing that is there only so that another rule can mention it.*

| Part | Now | Proposal | State |
|---|---|---|---|
| (coh), (SLOT-coh), refl, ind, comp, path, path°, five witnesses | ten or so rules | one rule, (coh) of §2, over globular or planar contexts | this note |
| comparison cells | arrows with a separate reason | operations of type ≡ | §5 |
| (A1), (C1′) | constants with a witness | operations of fixed arity with result Inv(t) | §5 |
| (CONN) | a constant with a witness | goes. Nothing that is wanted uses it | `core-and-points-operations.md` §3 |
| BREP with a binder and a diagram together, its cells u and w | a rule | derived from limits and initial models | `signatures-reduced.md` §1, checked with repairs |
| labels on the entries of signatures and cones, filler tables of limits | labels that compute further entries | signatures and cones are contexts whose entries may be cells of type ≡ (never S ≡ T between objects) | `uniform-kernel-from-literature.md` §2, unchecked; first part `signatures-reduced.md` §2, checked |
| (G-abs) | a binding former | goes. Statements at a generic point are made over the core: (gen) | `core-and-points-operations.md` §2A |
| five fibration types, (proj), (inst), (fib), certificates, stages | a second type system | finite transport data, an ordinary context | "Settle the kernel mark judgment" |
| (LIFT) | a schema with five rows | keep. It is the one form of a universal property. Row (G-abs) goes with (G-abs), row tr may go with the fibration types | |
| limits, initial models | formers with a closed index and a substitution | keep. They have the shape of CaTT's coh_{Δ,A}[σ], and limits are in this form in [arXiv:2412.13310](https://arxiv.org/abs/2412.13310) | |
| (DESC₀), (DESC_{k+1}) | operations whose arity is computed from Γ | keep the form. Simpler if the fibration types go | |
| FULL | a former whose premise is at a generic point | the full image, an initial model, with the operations (img) and (gen). Nothing is bound | `full-by-image.md` |

## 8. Order of work

1. ~~A check of §§2, 4 and 6 by another thread.~~ Done, (coh-β) included (PRs 2838, 2841).
2. The rule in the Rocq kernel in place of refl, ind and path, and in the native checker on its corpus. In `rocq/Core/Side.v` the coherence case is false between objects. refl at an object needs it.
3. Then the spec: chapter 1 (types, the rule), chapter 2, chapter 3, sheet §4. The end of the fibration types and of (G-abs) goes into the same change.
