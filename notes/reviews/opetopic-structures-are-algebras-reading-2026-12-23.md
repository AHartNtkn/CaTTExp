# Reading of `opetopic-structures-are-algebras.md` (S125, row H3)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. I read it looking for a failure. I checked the two papers it cites against their text: Gepner, Haugseng and Kock ([arXiv:1712.06469](https://arxiv.org/abs/1712.06469)), and Pratali ([arXiv:2501.05263](https://arxiv.org/abs/2501.05263)).*

## Verdict

**Theorem 1 and Corollary 2 hold.** I found no counterexample, and every step goes through. Four steps are argued with a reason that is wrong or missing. Three of those are repaired in the note in the same PR (O-2 to O-4). One citation is still open (O-1). It concerns operads that are not complete, and it bears only on the outermost M. The test cases below agree with it.

**The withdrawn request stays withdrawn.** That is `notes/archive/conjectures/retired/opetopic-structures-to-coherent-algebras.md`. Nothing in it needs to come back. If O-1 failed, only Lemma 3 for an M that is not complete would be affected. That would be a question about dendroidal left fibrations, not the retired prompt.

## The cited results

- **GHK Corollary 5.1.5** (analytic monads are monadic over analytic endofunctors) and **Theorem 5.2.4** (free monads are given by trees) say what is cited. Maps there are cartesian transformations (GHK §2.3), which is what step 1 of Lemma 3 needs: a family over the operations of M_X is the same as an analytic endofunctor with a *cartesian* map to M_X.
- **GHK Theorem 5.3.4** says AnMnd ≃ P_Seg(Ω), the dendroidal Segal spaces. These need not be complete. The paper does not state the case of linear trees, though the note cited it for that (O-4).
- **Pratali Theorem 5.1** says that for any *Lurie* ∞-operad O, operadic left fibrations over O are the same as O-algebras in spaces. Lurie operads correspond to *complete* dendroidal Segal spaces. Dendroidal left fibrations (Definition 2.3 there) are the maps that are local for the leaf inclusions ℓ(F) ↪ F. For corollas that is exactly Contr. For all forests it follows from corollas and the Segal condition. So the reading in step 2 of Lemma 3 is right, *for complete M*.

## Findings

**O-1 (Lemma 3 step 2, completeness). The claim looks right. It still needs a citation or a proof.**
- *Where the gap is.* Pratali needs a complete operad, while GHK's analytic monads are Segal but not always complete.
  - Every slice M/X is complete. Its unary operations are the one-vertex trees, which are identities, so the invertible unary operations are the paths between colours.
  - So the gap is only the outermost M, at the k = −2 base and at the outer step of Proposition 4 and of Lemma 6.
- *What is missing.* The algebra side is fine: an M-algebra is a map of dendroidal Segal spaces into the complete one of spaces, so it factors through the completion M → M̂. The other side needs a fact the note does not prove: pulling back along M → M̂ gives an equivalence of dendroidal left fibrations.
  - For Segal spaces this is Rasekh's invariance of the covariant model structure under equivalences of complete Segal spaces.
  - I did not find the dendroidal statement in Pratali. The places to look are Heuts and Moerdijk's book (HM22, around Theorem 13.6) and Boavida de Brito and Moerdijk (BdBM20).
- *Test.* M = G × (–), one colour with a group G of unary operations, is not complete. On one side, Alg(M) is the G-spaces. On the other, a Contr-family is the action groupoid X₀//G, a Segal space that is not complete, with a left fibration to BG. Left fibrations over BG are the functors BG → S, the same as G-spaces. They agree.
- **Owner: "Ask researchers for the smallest kernel"** (the note's thread). The work is to find the citation, or to prove the dendroidal invariance directly.

**O-2 (Lemma 6, algebras). The reason given was wrong. Repaired.**
- The note said "truncation preserves finite products". That is not enough: M(X)(i) = Σ_{f : Op(i)} ∏_p X(c(f,p)) is not k-truncated when Op(i) is not, so M does not preserve truncated families.
- The right reason is that M *preserves k-connected maps*, because Σ and finite products do. So M(X) → M(τ_k X) is k-connected, and the structure map τ_k ∘ μ extends in exactly one way to M(τ_k X) → τ_k X. That is the same extension property as in Lemma 5, and the same holds for the coherences, using Mⁿ.
- For limits it is enough that the forgetful functor from algebras creates limits.

**O-3 (Lemma 6, the comparison commutes with truncation). Missing. Repaired.**
- The uniqueness in Lemma 5 is about a fibrant structure *with a map* t : X → Z. So to see that Alg(M) → Fib(M) sends the algebra τ_k A to the truncation of the image of A, the comparison has to send the algebra map A → τ_k A to a map of structures.
- The note defined the comparison only on spaces of objects. Both inputs are functors: GHK's slicing, and Pratali's straightening, which works on ∞-categories. So the comparison is a functor, and the square commutes. The note now says so.

**O-4 (Corollary 2, citation). Repaired.**
- GHK 5.3.4 is an equivalence of ∞-categories, so it restricts to slices. Analytic monads whose operations each have one input are those with a cartesian map to Id, and that map is unique.
- So AnMnd_{/Id} ≃ P_Seg(Ω)_{/N(Id)}. N(Id) is the presheaf that is a point on linear trees and empty elsewhere, so the slice is P_Seg(Δ), the Segal spaces. The note now gives this argument in place of "5.3.4 on linear trees".

**O-5 (Lemma 5, "a pullback loses one degree"). Right, and the count needs the stronger form.**
- A tree with many vertices is an iterated pullback. If each pullback lost one degree, the count would fail beyond height 2.
- What is true is that the limit of a finite *tree-shaped* (1-dimensional) diagram of m-connected maps is (m−1)-connected, *once in total*. The fibre of the limit over a point is the limit of the fibres. That maps to ∏ (fibres) with fibres that are finite products of path spaces in m-connected spaces, which are (m−1)-connected.
- The fibrewise map Op_M(c) → Op_N(c̄), from total maps on operations and colours that are m-connected, is (m−1)-connected for the same reason. The note now says "in total, for any finite tree".

## What I checked and found correct

- *Lemma 3 step 1.* The slice monad on AnEnd(X₀)_{/M_X} has the decorated trees over their composite as operations. Those are the operations of M/X₀.
- *Proposition 4.*
  - At k = −2 the structures are contractible at each level.
  - At k → k+1, Contr makes Y₀(i,y,f,x) the space of paths from the composite to y, so it is k-truncated. The induction is over k, for all M at once, and the slices keep finite inputs.
- *Lemma 5.* I redid the bookkeeping in the note's convention, where m-connected means that the fibres have a contractible m-truncation.
  - Dₙ(X) → Dₙ(Z) is (k−n)-connected. The operations are (k−n+1)-connected, and the decorations are fibrewise (k−n)-connected.
  - Extending along it into the (k−n)-truncated family Zₙ(out d) is unique (HoTT book 7.5.7).
  - A map of structures X_{n+1} → Z_{n+1} is the same thing as a homotopy μ′ ∘ ρ = tₙ ∘ μ, so "exactly one Z with a map" is a contractible space of choices.
  - On paths, (a = a′) → (|a| = |a′|) is the (k−n−1)-truncation, which gives (b).
  - For the colours of M_{n+1}, (a) needs (k−n)-connected, which is what it gets. For operations, see O-5.
- *Lemma 6, structures.*
  - The spaces of trees are a coproduct over height. The maps of the tower keep shape and arity, because the maps of monads are cartesian. So the tower limit commutes with them, with Σ over the common base, and with finite ∏.
  - Postnikov towers converge in spaces (HTT 7.2.1.10).
  - The round trip X ≃ lim_k Zᵏ uses (b) at every n, and for the colours it uses the construction, not the connectivity alone.

## Test cases

1. **M = Id, X₀ a set.**
   - X₁ is the graph of some μ : X₀ → X₀. The nullary tree of Id/X₀ at (x, x) makes X₂ choose a point of (μx = x), so μ ≃ id.
   - Fib₀(Id) ≃ Set = Alg₀(Id), as the theorem says. For Corollary 2 with X₀ a set, a category-like structure is a Segal space with a discrete space of objects. The data are hom spaces X₁(y, x), and X₂ as the graph of composition with its coherences. That is correct, and completeness is not imposed on either side.
2. **Associative only up to a non-trivial cell.**
   - Take Id/1 with X₁ = G a 1-type. Then X₂ is the graph of μₙ : Gⁿ → G, and X₃ chooses paths such as μ(μ(a,b),c) = μ(a,b,c). From these the associator is built as a composite of two such cells.
   - X₃ is a family of propositions, so the existence that Contr demands at level 4 is the pentagon equation. With an associator that fails the pentagon, there is no fibrant structure. That matches: there is no A∞ structure, and so no Segal space.
   - With G = ΩS³, which is not truncated, the structure is the limit of its truncations, which is where Lemma 6 is used. This agrees with the A∞-spaces as one-object Segal spaces.
3. **M = G × (–)**, not complete: see O-1.
