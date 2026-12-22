# Check of the reduction of conservativity to (GC), and of R1, R3, R4 on BREP's higher forms

*Thread "Check the strict inner interchange proof", 2026-12-22, at the coordinator's request. Subjects: `conservativity-reduction.md` (PR 1771), and R1, R3, R4 of `archive/reviews/brep-higher-forms-recheck-2026-12-22.md` (PR 1761). By hand, argument level. Nothing was run. The author of this check wrote the current cone rule (u, w), which R3 uses.*

## 0. Verdict

| Item | Verdict |
|---|---|
| (GC) as stated | **False**, by two counterexamples (§1). One is the self-braiding ℓ that `r222-full-kernel.md` §4.6 already has |
| Proposition L | **False as stated**, already for the word α ; α. Its proof also fails at steps 1 and 2 (§2) |
| Theorem R | **Says nothing as stated**, because its hypothesis is false. §4 states the hypothesis it needs |
| The list U1–U5 | **Not complete**: four additions (§3) |
| The corollary for U1 and U2 | Not proved by Proposition L. A different sufficient condition covers most of it (§5) |
| R1 | **Holds**, with one addition for directed cells |
| R3 | **Holds, with a different proof of ν.** The cited one uses a bound context that the current rules do not admit (§6) |
| R4 | **Holds**, with one sentence missing at diagram cells of dimension ≥ 2 (§6) |

**Conservativity is not refuted.** What fails is the statement that the proof was reduced to.

## 1. (GC) is false

(GC) says that 𝒞(u, u′), whose cells are all `inv` cylinders built from coherences and coherence inverses, is contractible for ≈-related pure u, u′ over any finite Θ with pure boundary terms.

**Counterexample 1 (no marks).** Θ = (X, C : ⋆, f : X → C, α : 1_f → 1_f). Its boundary terms are variables and identities. Put A := α ▹ 1_f, B := 1_f ◃ α and u := A ; B. The raw 4-cell ℓ : u → u is the interchange coherence A ; B → B ; A followed by unit coherences B ; A → A ; B. It is built from coherences and is `inv`. So ℓ and 1_u are parallel 0-cells of 𝒞(u, u). In the model with hom(X, C) = S² and α a generator of π₂(S²), ℓ is the Hopf class in π₃(S²), so no cell joins ℓ to 1_u. This is item 5 of the r6 prompt, and `kcheck` accepts ℓ (`r222-further-steps-check-2026-12-22.md` §1).

**Counterexample 2 (with an `inv` variable).** Θ = (x : ⋆, α : 1_x → 1_x, α `inv`) and u := 1_x. Let d(α) be the unary composite of α, the operation-case coherence on the 2-disc. It is `inv` by (OP-inv), since its argument is. So d(α) and the identity on 1_x are parallel in 𝒞(u, u). They are not joined: take α a generator of π₂(S²).

Counterexample 2 goes away if "coherence" means the coherence case only. Counterexample 1 does not: every head of ℓ is in the coherence case. Restricting to cells with identity 𝔉-image does not help either, since ℓ has identity image.

## 2. Proposition L

**The statement fails on a word.** α ; α is a word over the Θ of counterexample 1. Conjugating ℓ by the unit coherences gives a loop on α ; α, and it is not joined to the identity. Repeating a variable is what matters. The pasting scheme of α ; α has two different variables ᾱ₁ ; ᾱ₂, and there the braiding ᾱ₁ ; ᾱ₂ → ᾱ₂ ; ᾱ₁ is not a loop, nor even well typed.

**Where the proof goes wrong, first place (step 3).** It shows that the cells of 𝒞(w̄, w̄′) over Δ_w are joined, and substitutes. That says nothing about the cells of 𝒞(w, w′) over Θ that are not substitution instances of cells over Δ_w. ℓ is one of these.

**Second place (steps 1 and 2).** Suppose (GC) is weakened to cylinders that come from ≈-steps. The proof still fails. Take α, β : 1_f → 1_f over Θ and

  w := (α ▹ 1_f) ; (1_f ◃ β),   w′ := α ; β.

Both are words, both are well typed, and w ≈ w′ by U.
- In w, the middle boundary is 1_f ; 1_f, read as t(α) ; 1_f on one side and as 1_f ; s(β) on the other. If w̄ keeps both written identities, its middle boundary is b ; 1 = 1 ; c, which forces b = c = 1. Then ᾱ has an identity in its boundary, and Δ_w is not a pasting context.
- So the pasting scheme of w has variables in the places of the written identities, and σ_w sends them to 1_f. Then "an A, U or D₀ step never matches the identity of a variable" is false: the U step to w′ deletes them, and it is not an instance of a step over Δ_w.
- Deleting them one at a time passes through α ; (1_f ◃ β), which is not raw-typed.

In this example the comparison still exists and is unique enough. The two unit comparisons 1_f ; 1_f → 1_f that meet in the middle are joined over the 1-disc. But that is a gluing along a boundary that is a term and not a variable, which §3 of the note calls (W2) and says does not occur for words. So Rice's scalar example, α ∗₀ 1_x, is a word too.

**The other tests.**
- *Different words with the same scheme:* no problem by itself. σ_w depends on w, and paths from w and paths from another word are not compared.
- *Loops in dimension 1:* no problem. If Θ has only objects and 1-cells, the homs of the free model are discrete up to equivalence, so all parallel cells are joined (argued, not written out).
- *`inv` variables:* only through counterexample 2.
- *D₀:* its right side (f ∗ a) ; (f ∗ b) uses f twice, so "each occurrence is a distinct variable" must allow shared boundary variables. Harmless.

## 3. The list U1–U5

I went through the formers of 𝒦 (DES, Cone and Tr, BREP, FULL, SUB, the pseudo cotensor, Fib and DESC) and looked for places where two comparisons of one expression must be joined.

- **Missing, A: contexts whose boundary terms contain heads.** (GC) is stated for Θ with *pure* boundary terms. U3 and U4 use it in the ambient context, where a variable may have a type such as rec_σ ; g → k. The reduction "every pair is a pair in some 𝒞(u, u′) over a context with pure boundaries" needs a step that abstracts the head terms as variables. After that, h[σ] and h[σ′] with σ ≈ σ′ are two variables joined by an action cell. So a loop can mix coherences and action cells. (C3) and (C4) should reduce it, in the order given in `r222-further-steps-check-2026-12-22.md` §2, but DES's action is a composite and not one cell. This step is the real content of the theorem beyond (GC), and the outline does not have it.
- **Missing, B: bodies.** The body c of Λ lives over Γ, Δ, the body of FULL over Γ, x, and FULL's premise over Γ, w. Congruence compares cylinders there. U5 covers only the boundary terms of Δ itself.
- **Missing, C: computed shapes.** At Θ ≈ Θ′ the types of the legs change from P(u) to P(u′). These are pure but **not** ≈-related, so (GC) does not speak about them, and the comparison P(Ξ) is built from the chosen terms Π, not from coherences of Θ. The same holds for Tr_n and for the terms chosen on Q ⊗ D¹ in Desc^μ. It should be enough that P applies literally to a join Ξ over Θ, but a conversion in the ambient context can also move these terms by other cells. To state.
- **Missing, D: the model argument of the legs.** π_σ, β_σ and cone_h take σ and h as arguments. §1 lists changes of θ, body, Θ and Δ, but not of σ. The action is there: an `inv` cylinder σ ⇒ σ′ gives a strong model morphism m, and cone_m is the comparison. Its coherence is the derived law for composites. Only the list needs the line.
- **Not a use of (GC), but missing from the outline: mark premises.** The translation of an `inv` cell must be accepted where `inv` is asked. That is evidence by conjugation. (DES) in the r6 prompt applies to `inv` terms only, while the spec now has linv(e). The outline should say which one it uses.

## 4. What Theorem R needs

Contractibility of *all* cells built from coherences is false, and the proof does not need it. It needs comparisons that it may choose:

> **(GC\*)** There is, for all ≈-related pure u, u′ over each Θ, a set 𝒮(u, u′) ⊆ 𝒞(u, u′) that is non-empty and contractible in every dimension, contains the reflexivities, and is closed under composition, inverses, substitution, and the naturality cells of coherences at cylinders in 𝒮.

- *It is not refuted by ℓ,* as long as ℓ is not in 𝒮(u, u).
- *Two natural choices fail.* Cells with identity 𝔉-image contain ℓ. Cells ≈ 1 are too few: d(a) ≈ d(b) has no such comparison (§4.6 there).
- *The candidate* is the set of cells with identity label for L* of `r222-full-kernel.md` §4.6. For it, (GC\*) is condition 3 of that section on pure terms, which is Rice's open question for a Gray kernel with D₀. So the note reduces conservativity to a problem the project already had. That is still useful: with A–D it says what else is needed.
- *One level is free.* If c₁ ≈ c₂ are parallel raw cells, then 1 has type c₁ → c₂ in T_≈, so the head-free case (H0) gives a raw cell c₁ → c₂. This does not give (GC\*), because the comparisons are not ≈ to each other in general, and because the cell from (H0) may be the wrong one: changing it by a loop like ℓ gives another cell of the same type.

**Attempt to refute (GC\*) for L\*, cheaply.** I looked for a loop of L*-labelled cells that is a non-trivial braiding.
- Such a loop on α ; β must exchange the two factors. A, U, D₀ and (ii) keep the order of top-dimensional occurrences along each cut, and L*'s own clause applies on pasting contexts, where the ends of the interchange have different labels. So none of the generating steps exchanges factors.
- In a Gray groupoid (a model of 3-types), associativity, units and whisker distribution are strict and interchange is weak. Coherences with label-equal ends can be read as identities there. So every L*-loop is an identity, and no 3-type refutes (GC\*).
- That is evidence in low dimensions only. A refutation would have to come from a level where units, associativity and D₀ cannot be made strict together. I found none.

## 5. What survives for U1 and U2

**Proposition.** (GC) holds, with "coherence" meaning the coherence case, for every Θ that is homwise strong Steiner in the sense of Theorem HSS (`unified-engine.md`).
*Proof.* Let c₁, c₂ be parallel cells of 𝒞(u, u′). The coherence-case heads have identity image, and u, u′ have equal image, so c₁ and c₂ have the same image in 𝔉(Θ). ELid(Θ) joins them. The joining cell has identity image, so it is `inv` by the argument recorded in `r222-full-kernel.md` §4.5 (F1–F4 there, positivity of content). For it to lie in 𝒞 again, 𝒞 has to be read with the cells that ELid gives. The same applies in each dimension. ∎

This covers index and diagram contexts without cells on identities and with an acyclic endpoint graph: spans, squares, simplices, and their composites. It is a condition on Θ and not on the words in it, so it replaces the corollary of §3. It does not cover a diagram context with a variable such as α : 1_x → 1_x, and there the choice of weak identity is really open.

**The fallback in §4 (W2)** proposes to let ≈ rewrite only inside words and says that Proposition L then covers every use. It does not, by §2.

**A route for words.** The example of §2 suggests an induction on dimension: build 𝒮 for a composite as a pullback of the 𝒮's of its factors over 𝒮 of the shared boundary term. If the latter is contractible at every level, so is the pullback. The shared boundary has lower dimension. What has to be shown is that the result does not depend on the way the word is cut. This is a proof attempt for (GC\*) on words, not a proof.

## 6. R1, R3 and R4

**R1 holds.** ρ_Θ is a fibration because A(Θ) → A(Cone(Θ; c)) is a cofibration and every algebra is fibrant. T is given by a map φ under A(Θ) that lifts the end-1 inclusion through the weak equivalence r, and such lifts form a contractible space. That is fibre transport.
- *Uniform choice.* To get terms that are stable under substitution, take X to be the algebra of the generic stack, and not only the terms over one Γ, Δ. The text allows it.
- *Addition.* Λ on cells also takes directed k-transfors. For them, use A(Θ) → A(Tr_k(Θ; c)) in place of the cone. The same argument applies, since only the cylinders on θ are `inv`.
- *What it does not say.* The base is a space with loops. Transport along two different cylinders with the same ends agrees only when they are joined. On a θ with a scalar cell, ℓ gives a loop whose transport can be non-trivial. That is the open choice of σ in §4.8, and R1 does not touch it.

**R3 holds, with another proof of ν.** R3 takes ν from (N_Δ) of `archive/reviews/brep-bound-context-2026-12-22.md` §4. That proof adds to Δ an operation w : Y → S(X) with Y a new object variable.
- Under the current rule for positive contexts, an operation needs a base part w♭ : Y → S[t] over Γ. For S with fixed objects in it there is none, and the r6 prompt's condition (T pure) also excludes it. So the context Δ⁺ is not admissible.
- R3 needs ν only along rec_X : G → X, and for that no Δ⁺ is needed. Let t : S(X) → S′(X) be a component of C, with S, S′ `lim`. The apex S(G) is over Γ alone. Put L := Λ_Δ(t[X] ∘ S(rec_X)) : S(G) → ∀Δ.S′, and let u, w be the cells of the cone rule at Φ = S′. Then
  - t[X] ∘ S(rec_X) ≅ π_X ∘ L, by β at X;
  - π_X ∘ L ≅ S′(rec_X) ∘ π_G ∘ L, by u;
  - j : π_G ∘ L ≅ t[G] ∘ S(rec_G) ≅ t[G], by β at G and S(κ).

  The composite is ν_t : S′(rec_X) ∘ t[G] ≅ t[X] ∘ S(rec_X). For a cell between such maps, use Λ on cells with the same apex. ∎
- *No circle.* The rule at Φ = S′ is given, and S′(rec_X) is computed from smaller diagrams.

**Step 2 of R3.** "They are cells of cones natural in the model morphism, by the derived (C3)" is not enough by itself, because w is chosen data. The fact needed is that ν_t at G, followed by t[G] ∘ S(κ), is S′(κ) ∘ t[G]. With the formula above:
- ν_t at G is S′(rec_G) ∘ j⁻¹, then u[G] ∘ L, then β at G;
- β at G followed by t[G] ∘ S(κ) is j;
- w replaces u[G] by S′(κ) ∘ π_G, and interchange of S′(κ) with j gives S′(κ) ∘ t[G].

So it is w at Φ = S′ that makes the transported w fit. Step 3, the contractibility of the space of pairs, is `chosen-cells.md` §3.2 and is used correctly.

**R4 holds.** Restriction along Cone(σ) is a map of fibrations over σ*, and maps of fibrations commute with transport, coherently. This supplies what §4.8 step 5 lacked. The added condition for (C4), that the paths to θ are joined over the path σ* ~ σ̃*, is right and necessary.
- *Missing sentence.* The last bullet says that Cone(σ) commutes with Φ(h) literally on objects and arrows. At a variable v of Θ of dimension ≥ 2, σ(v) is a lid K ; v′ ; K′, and Φ(h) at a composite is only joined to the composite of its values. The comparison is the naturality of the coherences K, K′ along h, whose cells at arrows are `inv`. One has to say that this comparison exists and is compatible with the fillers. Both are statements about one coherence K over a pasting context at a time, so I expect no obstruction. R3 then applies.

## 7. Owners

- (GC\*), the abstraction step (A), and B–D: "Settle what the surface may identify".
- The sentence in R4 and the new proof of ν in R3: applied to `archive/reviews/brep-higher-forms-recheck-2026-12-22.md` as notes in the same PR. Its author may fold them in.
- The outbox prompt r6 is not affected. It states ℓ (item 5) and does not use (GC).
