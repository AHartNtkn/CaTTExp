# Reading of Lemma 3a in `opetopic-structures-are-algebras.md`

*2026-12-23, "Get the groupoid core by comprehension", at the request of "Ask researchers for the smallest kernel". It follows [`opetopic-structures-are-algebras-reading-2026-12-23.md`](opetopic-structures-are-algebras-reading-2026-12-23.md). I checked Theorem A.5.3 against the text of Gepner, Haugseng and Kock ([arXiv:1712.06469](https://arxiv.org/abs/1712.06469)).*

## Verdict

**Lemma 3a holds, and it closes O-1 of the earlier reading.** Lemma 3 step 2 no longer uses Pratali's theorem, so M need not be complete. With that, Theorem 1 and Corollary 2 hold with no open item.

I found three small points, and I fixed all three in the note in the same PR:
- L-1 is a citation.
- L-2 is a wording.
- L-3 is a side remark that is not proved there and is not used.

## The three places

**1. Contr is the same as the mate φ : h_! N → M h_! being an equivalence. Correct.**
- φ is the mate of N → h\*Mh_!, composed with the counit h_!h\* → 1. That counit is cartesian, because its naturality squares are the pullbacks X ×_I E′ → X ×_I E over E′ → E. So φ is cartesian.
- A cartesian transformation of functors on S/X is the pullback of its component at the terminal object X → X, so it is an equivalence iff that component is.
- At X → X, h_!N(X) is the space of operations of N, and M h_!(X) is the space of pairs (f, x). The map sends an operation to its image and its inputs, forgetting the output y.
- Since N → M_X is cartesian, the operations of N over (y, f, x) are Y₀(i, y, f, x). So the component is an equivalence iff Σ_y Y₀(i, y, f, x) is contractible. That is Contr.

**2. φ is an equivalence exactly when G : Alg(N) → Alg(M) lies over h_!. Correct, with L-2.**
- U_N H = h\* U_M preserves limits and sifted colimits, and U_N is conservative and creates both. So H preserves them, and by the adjoint functor theorem H has a left adjoint G.
- Left adjoints compose, so G F_N ≃ F_M h_!. The canonical comparison h_! U_N → U_M G, the mate of the square, is φ on free algebras.
- Both sides preserve sifted colimits, and the bar construction makes every algebra a sifted colimit of free ones. That gives both directions.
- **L-2.** "Lies over h_!" has to mean that *this* comparison is an equivalence, not just that some equivalence U_M G ≃ h_! U_N exists. The note now says so.

**3. The two constructions are inverse as data over M_X. Correct, with L-1.**
- *From A to N.* Alg(M)/A → (S/I)/X = S/X is monadic: it has a left adjoint, it is conservative, and it creates the U-split geometric realisations, as for any slice of a monadic category. Its monad, B ↦ (M h_! B → M X → X), is cartesian over M_X, because μ_A lies over I. Its mate is the identity, and its right adjoint is H = (–) × A, which lies over h\*.
- *From N to A.* A = G(1) lies over h_!(1) = X, by part 2. The functor Alg(N) → Alg(M)/A commutes with the forgetful functors to S/X, again by part 2. The induced map of monads is φ, so it is an equivalence.
- *The round trips.*
  - A ↦ M/A ↦ G(1) is the last object A of Alg(M)/A.
  - N ↦ A ↦ M/A identifies Alg(N) with Alg(M)/A over S/X. That identification carries H to (–) × A.
- **L-1.** The step "a map of monads N → h\*Mh_! is the same as a lift H of h\* U_M through U_N" is the universal property of the monad h\*Mh_! of the right adjoint h\* U_M (Lurie, *Higher Algebra* §4.7.3, or Haugseng's paper, Hau20). It is not Theorem A.5.3 by itself.
  - Theorem A.5.3, which is Hau20 Corollary 5.7, says that monads with lax morphisms are the same as monadic right adjoints with commuting squares, as an (∞,2)-category. That is what gives "Alg(N) with H over h\*" back as N with its map, and it also gives the functoriality.
  - The phrase "N h\* → h\* M" describes the lax morphism of A.5.3. It is a mate of N → h\*Mh_!, not the same transformation. The note now cites both.

## Lemma 6, the new reason for functoriality

The sentence is right. A map A → B gives the functor Alg(M)/A → Alg(M)/B, which composes with A → B. It lies over postcomposition (S/I)/X_A → (S/I)/X_B. By A.5.3, as an (∞,2)-equivalence, it is a lax morphism of monads M/A → M/B. Together with the slicing of step 1, this gives a map of opetopic structures at each level, and Lemma 5's uniqueness then applies as before.

## L-3 (side remark on completion)

The remark says that algebras do not change under M → M̂, and so neither do left fibrations. That needs Alg(M) ≃ Alg(M̂) as categories over the pullback. It is true, and well known for categories, but the note does not prove it, and no step uses it. The note now marks it as a remark that is not used.

## Test

**M = G × (–)**, which is not complete:
- From a G-space A on X, M/A has the unary operations (g, x) with output g·x. That is the action groupoid, and it satisfies Contr.
- Conversely, Contr gives a unique output for each (g, x), and G(1) is X with that action.
- φ is the identity on the pairs (g, x). This agrees with the lemma, and completeness is not used anywhere.
