# Invertible cells by one coherence rule

*2026-12-23, thread "Rebuild invertible cells in CaTT style". Proposed replacement for §4 of the kernel sheet. **Argument level, not yet checked by another thread. The spec is unchanged.** The examples of §3 and the derivation of §4 in dimensions 1 and 2 are run by a small checker, `tools/contractible-contexts/`. **Second version, same day:** the contraction of inverse data, called (B) in the first version, has left the rule. One operation, (eqv), does its work (§2.1).*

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

**The rule.**
```
Δ contracts to Γ₀ by κ       Δ ⊢ A,  A a cell type       A[κ] = A₀[ρ]  literally,  ρ : Γ₀ → Θ       (Θ, A₀) is accepted       Γ ⊢ σ : Δ
──────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────── (coh)
                                             Γ ⊢ coh_{Δ,A}[σ] : A[σ]
```
**(Θ, A₀) is accepted** if Θ contracts to a pasting context Θ₀, A₀ is built from variables and coherences whose own indices are pure in this sense, and A₀ after contraction satisfies the present side condition SC over Θ₀. For a type t ≡ u only the coherence case of SC counts. In a slot of a multimap, Θ₀ is a planar pasting context and SC is that of (SLOT-coh).

The usual case is Γ₀ = Θ and ρ the identity: Δ itself contracts to a pasting context. The general case allows types with other formers in them, because CaTT's condition is only asked of the pattern A₀. The term displays Δ, the contracted entries, A, Θ, A₀ and ρ.

**Definitions.** None of these is a rule.
```
refl_a   :=  coh over the generic cell x of the shape of B, at  x ≡ x
|c|      :=  coh over (x, y, c : x ≡ y), at  x → y
Inv(t)   :=  (c : a ≡ b,  d : |c| ≡ t)
```
At a multimap type, |c| is taken in the gap in which it is used.

### 2.1 The one operation

```
(eqv)   arity:   x, y : B,   t : x → y,   s : y → x,   l : s ; t ≡ 1_y,   r : t ; s ≡ 1_x          (B is ⋆ or an arrow type)
        type:    eqv : x ≡ y,      eqv° : |eqv| ≡ t
```
*What it is for.* A user proves that t : A → B is an equivalence, by giving s, l and r. Then t can be used wherever an invertible cell is asked for: a structure on A moves to B by §4, t can label a cocone, and lifts of t are invertible. Without (eqv) a user's equivalence and a cell of type ≡ are two different notions, and every rule has to say which one it takes. That is the wanted result, and I know no other reason for the rule.

*Why it is not derived.* Contraction starts at a cell of type ≡ and never at an arrow. For the bare core, read ≡ as equality in strict ω-categories: every coherence holds, and two isomorphic objects are not equal.

*Why it is not a contraction step.* The first version contracted the group t, s, s′, l, r. That works only with two inverses. With one inverse the group is not contractible, and the rule would be unsound. As an operation, (eqv) says nothing about contractibility, so one inverse is enough, and (coh) stays CaTT and Brunerie.

*Nothing is lost.* From (eqv) one gets |eqv⁻¹| ≡ s. The context with t, s, s′, l, r is a retract, up to ≡, of one with c, d : |c| ≡ t and cells |c⁻¹| ≡ s, |c⁻¹| ≡ s′, which contracts. So each instance of the old group is an instance of (coh), moved along this retraction. The step |eqv⁻¹| ≡ s and the round trip are run by `completeness.py`, for s and l.

**Decidable.** κ is computed. The rest is a syntactic comparison and SC. In SC, a term of type ≡ and an arrow |c| have the value of an identity in 𝔉(Θ₀), and a coherence over a mixed context has the value of its contraction. Nothing is searched for, and nothing computes.

## 3. Examples

Lines marked ✓ are run by `tools/contractible-contexts/examples.py`. That checker uses CaTT's condition on variables, so it does not see the direction of interchange.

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

## 4. The induction rule is derived

> **Proposition.** Let Γ, y : B, c : a ≡_B y ⊢ A be a cell type, with any formers in it, and let d : A[a, refl]. There are ind(d) : A, and comp(d) : ind(d)[a, refl] ≡ d. Both are coherences.

*Proof.* Write p₀ for p[a, refl]. The context Γ, y, c contracts to Γ by one step (E). By recursion on dimension, each end p of A gets a cell e_p from p₀, moved to the type of p, to p.
1. *Dimension 0.* p₀ ≡ p is a type over Γ, y, c. Contracted it is p₀ ≡ p₀, literally an instance of x ≡ x. So the rule gives e_p. Nothing is asked about the formers in p.
2. *Normalise.* At y := a, e_p is some loop on p₀, not visibly refl. Replace e_p by (e_p[a, refl])⁻¹ · e_p. At y := a this is a loop composed with its inverse, so it is joined to refl by a coherence.
3. *Next dimension.* For a cell a₁ : p → q, conjugate its value at the start by e_p and e_q. Contracted, "the conjugate of a₁ is a₁" is an instance of a coherence over a mixed context, by step 2. So the rule gives e at a₁. Normalise it against that coherence, and go on.
4. *The result.* ind(d) is d conjugated by the cells e at the two ends of A. comp(d) says that conjugation by normalised cells gives back d. It is a coherence with d as a variable. ∎

*Machine check.* `tools/contractible-contexts/induction.py` builds these terms for ends that are arbitrary unknown heads, and types them, comp included. It covers A = (p → q), (p ≡ q), and (a → b), (a ≡ b) for a, b : p → q. From dimension 3 on it is the recursion above, not run. Motives at multimap types use the planar case, not run.

*Consequence.* Everything proved from (ind) at cell and multimap types stays proved. The converse holds too for the globular core: contract one entry at a time by (ind). For types that contain earlier instances over mixed contexts, the new rule may be stronger. This is the clause that `kernel-without-marks-rules.md` §4 leaves open for (SLOT-coh), and here it needs no clause.

**Requirements.** Against `/mnt/project-files/invertible-cells-catt-style/requirements.md`: O1–O5, O7 and C5 are single instances. O6 is (eqv). O9 is the proposition. O8 (|c| ≡ |c′| gives c ≡ c′) is Lemma E below. N1, N2 and N4 are the refused examples, together with the present condition that a signature has no entry of type ≡. N3 holds since a context is finite. O10, moving fibration structures, is not covered: see §6.

> **Lemma E.** For c, c′ : a ≡ b, a cell |c| ≡ |c′| gives c ≡ c′.

*Proof.* (eqv) at the identity is a loop, not visibly refl. Let ê(t, D) be (eqv) for t with inverse data D, composed with the inverse of that loop. Then |ê(t, D)| ≡ t, since the loop has arrow ≡ 1.
1. c ≡ ê(|c|, D_c), for D_c the inverse data that c gives. Contracted this is refl ≡ e⁻¹ · e. ✓ `completeness.py`
2. Read D with two inverses, s with l and s′ with r. Any two data D, D′ for one t are joined: by the round trip of §2.1, with c := ê(t, D), both (s, l) and the pair from D′ are joined to the one made from |c⁻¹|, and the same for (s′, r).
3. So |c| ≡ |c′| joins (|c|, D_c) to (|c′|, D_{c′}), and §4 moves ê along this. With step 1 at both ends, c ≡ c′. ∎

By (coh) alone this fails, since c and c′ are two unrelated cells. It is a consequence of (eqv), as in type theory (univalence from a section).

## 5. What the other rules change

- **Comparison cells have type ≡.** (BREP-β) gives β_σ : π_σ ∘ Λ_Δ c ≡ c, and so for ε_h, E_α, β_t, cone_h, and the comparisons of descent. As an arrow it is |β_σ|. The witness `cmp` goes.
- **(LIFT) has two forms, → and ≡.** From θ : R u → R u′ it gives an arrow, and from θ : R u ≡ R u′ a cell of type ≡, each with its comparison. The witness `lift` goes. The two agree: R sends |lift θ| and lift |θ| to |θ| up to ≡, so (LIFT) one dimension up joins them.
- **(A1), (C1′), (CONN)** are operations whose results are the two entries of Inv(t). The witness `const` goes.
- **The label `inv` in planar contexts goes.** An invertible cell in a slot is an entry c : x ≡ y, and it is contracted.

## 6. What it costs, and what is not covered

- **What the checker does not cover.** It is the globular core with CaTT's condition on variables, not SC. (eqv) is run for objects only.
- **(eqv) is an assumption** (completeness), kept for the reason in §2.1.
- **Fibration structures.** The present (ind) also moves elements of Cocart, Cart, Dist, DistPres and CC. (coh) has no counterpart for them, since they are not cell types. "Settle the kernel mark judgment" is replacing them by finite transport data, an ordinary context. Then moving them is §4.
- **Soundness [argued].** In a model, Δ → Γ₀ is an equivalence: each step adds a contractible space, the cells c : u ≡ y out of a fixed u. (eqv) is completeness of the model. So a term of A over Δ is the same as one of A[κ] over Γ₀, and coh_{Θ,A₀}[ρ] is one. This uses that every former acts on paths of its parameters, which the soundness of (ind) uses already. For (Θ, A₀) with mixed indices in A₀, it uses that parallel cells of the free model on a pasting context with equal values are joined, as for the present (coh), and that this holds for the wider class of terms. **That last step is the one to check first.**
- **Canonicity.** The row of ind is replaced by the row of (coh) over contracted contexts. Not worked out.

## 7. The rest of the kernel

*First pass, by the same test: a context, a decidable condition, a coherence or an operation, no computation, and nothing that is there only so that another rule can mention it.*

| Part | Now | Proposal | State |
|---|---|---|---|
| (coh), (SLOT-coh), refl, ind, comp, path, path°, five witnesses | ten or so rules | one rule, (coh) of §2, over globular or planar contexts | this note |
| comparison cells | arrows with a separate reason | operations of type ≡ | §5 |
| (A1), (C1′), (CONN) | constants with a witness | operations of fixed arity with result Inv(t). For (CONN) a derivation is waiting for a check | §5, `derive-connections.md` |
| BREP with a binder and a diagram together, its cells u and w | a rule | derived from limits and initial models | `signatures-reduced.md` §1, checked with repairs |
| labels on the entries of signatures and cones, filler tables of limits | labels that compute further entries | signatures and cones are contexts whose entries may be cells of type ≡ (never S ≡ T between objects) | `uniform-kernel-from-literature.md` §2, unchecked; first part `signatures-reduced.md` §2, checked |
| (G-abs) | a binding former | one operation of fixed arity, (wh) | `g-abs-uses.md` §9 |
| five fibration types, (proj), (inst), (fib), certificates, stages | a second type system | finite transport data, an ordinary context | "Settle the kernel mark judgment" |
| (LIFT) | a schema with five rows | keep. It is the one form of a universal property. Row (G-abs) goes with (G-abs), row tr may go with the fibration types | |
| limits, initial models | formers with a closed index and a substitution | keep. They have the shape of CaTT's coh_{Δ,A}[σ], and limits are in this form in [arXiv:2412.13310](https://arxiv.org/abs/2412.13310) | |
| (DESC₀), (DESC_{k+1}) | operations whose arity is computed from Γ | keep the form. Simpler if the fibration types go | |
| FULL | a former whose premise is at a generic point | **does not fit yet.** Its introduction binds a point w of W. Next step below | open |

*FULL.* The premise "Π holds at a generic point w : ⊤ → W" is a judgment in a longer context, which no CaTT operation has. If Π is Inv of a cell, one can try the premise on W as a whole, Inv(c ▹ h), and Full as the limit that classifies cells with an inverse. That gives the sub-object on invertible *families*, which has fewer directed cells than FULL. So the question is whether the uses need the cells that FULL adds. The other way is to make FULL an instance of BREP, with a cone entry that asks for a property at a generic point (`uniform-kernel-from-literature.md` §2). I take this comparison next.

## 8. Order of work

1. A check of §§2, 4 and 6 by another thread.
2. The rule in the Rocq kernel in place of refl, ind and path, and in the native checker on its corpus.
3. Then the spec: chapter 1 (types, the rule), chapter 2, chapter 3, sheet §4. (wh) and the end of (G-abs) go into the same change.
