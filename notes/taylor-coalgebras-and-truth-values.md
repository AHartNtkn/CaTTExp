# Taylor's well-founded coalgebras and the missing truth values (S125-R)

*2026-12-23, written for Anthony's question whether [Paul Taylor's work on ordinals](https://www.paultaylor.eu/ordinals/) helps with 0 ≢ 1 in the reals. **Read** (`reviews/taylor-and-second-prompt-reading-2026-12-23.md`): Propositions 1 to 4 hold, and what is said of Taylor's papers agrees with them. The points T-1 to T-5 there are written in. The background is `truth-values-without-a-universe.md`.*

## 1. Answer

**It gives the right language, and no proof.** In his terms the missing object is a *greatest extensional well-founded coalgebra* of one particular functor. His proposed axiom says that each well-founded coalgebra has an extensional reflection. For this functor the kernel already proves that, and it is not enough: it extends any chain that is given, and does not say that some chain is long enough.

| His tool | Here |
|---|---|
| Well-founded coalgebras, extensional reflection | works for our functor, from effective quotients (Proposition 1) |
| The initial algebra exists iff there is a set of all extensional well-founded coalgebras | holds here in the form "iff there is a greatest one", and this is exactly what is missing (Proposition 2) |
| The axiom, with covers and monos | derivable for our functor, so it adds nothing |
| The axiom, for a coarser factorisation system | can be made equivalent to the wanted statement, but then his assumption on the functor fails (Proposition 3) |
| Pataraia's fixed point theorem | needs a poset with all directed joins. A nontrivial one already classifies the ¬¬-stable propositions (Proposition 4) |

What I read: *Transfinite iteration of functors* (9 September 2026), §§1 to 4; *Replacement as an adjoint functor theorem* (19 October 2026), all; *Well founded coalgebras and recursion* (13 December 2026), parts of §7; *Ordinals as coalgebras* (26 June 2024), the introduction. By their own description the first is an incomplete draft, the second a discussion document, and the last work in progress.

His setting is an elementary topos, where the wanted poset exists because of Ω. He says himself that versions with polynomial functors in place of powersets "will need to take account of possibly different forms of induction and recursion". So nothing below contradicts him.

## 2. The functor

Work with pairs (A, U) of a set and a subset ("true"). A map f : A → B is *strict* if a is true exactly when f(a) is. Call A *separated* if two elements with the same truth are equal. In a topos the separated pairs are the subsets of Ω.

For a pair A let **T(A)** be the set of formal joins, 1 + 1 + A^ℕ for ⊥, ⊤ and ⋁, divided by "has the same truth", where ⋁ s is true iff some s_n is. The quotient is effective, so T(A) is separated.
- T is a functor on strict maps, and T(f) is always mono, since f reflects truth.
- Two strict maps into a separated pair are equal. So a T-coalgebra structure on A is unique, and it exists: send a to the class of the constant sequence.
- *Well-founded,* in his sense: a subset V ⊂ A is all of A if it contains every a that has the truth of ⊥, of ⊤, or of ⋁ s with s in V^ℕ. In words, **A is generated from ⊥ and ⊤ by countable joins of truth.** The least such V is an inductive family over A, so this is one internal statement.
- *Extensional,* for covers and monos: A → T(A) is mono, so A is separated.

Following him, an *ensemble* is an extensional well-founded coalgebra. The trees over ⊥, ⊤ with countable ⋁ are well-founded. The stages X_i of the first answers are ensembles.

Any other list of symbols, with ∀ too, can replace ⋁ here. The coalgebra structure then exists only if each a has the truth of some symbol at a tuple in A. The identities that hold for predicates hold in every separated algebra.

## 3. Reflections exist, a greatest one is missing

**Proposition 1.** Every well-founded coalgebra A has an extensional reflection. It is A/∼, where a ∼ b if they have the same truth. Joins of ensembles over any index object exist.

*Proof.* A/∼ is separated. If V ⊂ A/∼ is closed as in §2, so is its preimage in A, which is then all of A. So A/∼ is well-founded. A strict map from A to a separated pair factors through A/∼, uniquely. For a family A_k over an object K, the sum Σ_k A_k is well-founded, because each summand is. Its reflection is the join. ∎

**Proposition 2.** These are equivalent: (a) there is a greatest ensemble; (b) T has an initial algebra; (c) there is a separated pair with ⊥, ⊤ and countable ⋁ that compute truth, which is (∗).

(a) ⟺ (b) is his: a greatest ensemble is the initial algebra, if either exists, and T has an initial algebra iff there is a set of all ensembles (*Well founded coalgebras and recursion,* Theorems 7.9 and 7.22 (f)). What is added here is (c), and that no fixed point theorem is needed.

*Proof.*
- *(a) ⇒ (c).* If E is an ensemble, so is T(E). It is separated. A subset of T(E) that is closed contains the image of E, since its preimage in E is closed, and so contains every class of a sequence in E. If E is greatest, T(E) embeds in E strictly. So every sequence in E has a join of truth in E.
- *(c) ⇒ (a), (b).* Let V' be the least subset of the given V that contains ⊥, ⊤ and is closed under ⋁. It is an ensemble. For another ensemble A, the a that have the truth of some v in V' form a closed subset: for a sequence each v_n is unique, so no choice is needed. So A embeds in V'. For an algebra θ : T(X) → X take the least relation G on V' × X that contains (⋁ s, θ[⋁ t]) whenever G(s_n, t_n) for all n, and likewise for ⊥ and ⊤. Related elements have the same truth, so θ[⋁ t] depends only on the truth of ⋁ s, and G is a function on V'. It is the only map of algebras.
- *(b) ⇒ (c).* By Lambek's lemma the initial algebra X is isomorphic to T(X), so it is separated and closed. ∎

*Where the trees stand.* By Proposition 1 the reflection of the trees is the set of trees modulo truth. It is closed under ⋁ if sequences of classes lift to trees. The converse is false (the finite-fibre model of `reviews/truth-values-sequences-reading-2026-12-23.md`). It is always the first quotient D₁: a tree is true iff some finite path in it ends at ⊤, which is a countable ∃ of decidable conditions on the tree. In one of the two models read there D₁ is not closed. The union of the stages along the trees is a larger ensemble, and by the note on length not always the greatest either.

*Where Σ stands.* Every ensemble A has one map v to Σ with: v(a) ≤ z iff (a true implies z = ⊤). It is built along the generation of A. Under (∗) Σ is the greatest ensemble. If its joins compute the truth "x = ⊤", and ⊥ ≠ ⊤, then (∗) holds.

*T may fail to preserve covers.* This does no harm to Proposition 1. It is exactly why the reflection of the trees need not be closed.

## 4. His axiom

With covers and monos the axiom is Proposition 1, so **the kernel implies it for T.** By Propositions 1 and 2 it gives joins of families over a *given* object, and the family of all ensembles is not given. His own theorem on initial algebras has the same condition: the ensembles have to form a set.

His axiom gets its strength from other factorisation systems, where the left class is far from surjective.

**Proposition 3.** Let M be the strict monos X → Y whose image contains each y that has the truth of ⊥, ⊤ or a ⋁ of a sequence in X. Let E be the strict maps X → Q for which Q is generated in this way by the image. Then (E, M) is a factorisation system. A coalgebra is M-extensional iff it satisfies (∗). So "∅ has an M-extensional reflection" is equivalent to (∗).

*Proof.* Factor a map through the closure of its image, an inductively defined subset. For orthogonality, the q that land in X form a closed subset. If A → T(A) is in M, its image contains every ⋁ of a sequence in A, so A ≅ T(A). The least algebra V' of Proposition 2 is the reflection of ∅. ∎

This is (∗) said again, and not a use of his theory. He requires that M contains every map ∅ → X (*Transfinite iteration,* Assumption 2.1 (c)), and here ∅ → X is in M only if no element of X has the truth of ⊥ or ⊤. He also requires that T preserves M (Assumption 2.3 (b)), and here it need not: a join of joins is one join only if sequences of classes lift. **What is open:** whether an instance that meets his assumptions, for a functor the kernel has, implies (∗). It would have to produce a greatest ensemble from given data.

*As a rule.* I do not propose one. For T the axiom is either derivable or the wanted statement itself (standard 14).

## 5. Pataraia

His theorem composes inflationary monotone maps, and so avoids ordinals. The kernel has the set of these maps for any poset X. But their join at a point is a directed join over that whole set.

**Proposition 4.** Let P be a poset with ⊥ ≠ ⊤ and joins of all directed families, over any object. Then there is a set that classifies the ¬¬-stable propositions.

*Proof.* For a proposition φ let δ(φ) be the join of the directed family consisting of ⊥, and of ⊤ if φ holds. If φ then δ(φ) = ⊤. If δ(φ) = ⊤ then ¬¬φ. So a stable φ holds iff δ(φ) = ⊤. Take the x in P for which "x = ⊤" is stable, modulo having the same truth. ∎

This is a small case of the theorem of de Jong and Escardó on small complete posets (arXiv:2102.08812). They also show that Pataraia's lemma itself implies a form of resizing. Such a P would give the kernel classical second-order arithmetic through ¬¬. I expect that to be more than the kernel has, but have not proved it. So Pataraia's theorem cannot be applied to an object we can expect to have. Joins of sequences alone are too few for it, as there are more endomaps than sequences.

*What survives of the idea.* Theorem 3 of `truth-values-without-a-universe.md` already uses it: endomaps are joined by composing them, and this gives a set-level poset from any category with colimits of sequences.

## 6. A by-product: hereditarily countable sets

Let K(X) be the set of countable subsets of X with a given enumeration forgotten: X^ℕ modulo "same image", plus the empty set. A K-algebra is the same as an algebra for a signature with a constant, an operation X^ℕ → X, and the equation op(s) = op(t) for s and t with the same image. "Same image" is a premise, so this is not one of the flat equations of the prompt. It is written with an auxiliary sort N over X^ℕ × X, a proposition generated by N(s, s_n), and premises N(t, s_n) and N(s, t_n) for all n. This is the usual form of the cumulative hierarchy as a higher inductive type. So K has an initial algebra HC. By Lambek's lemma HC ≅ K(HC). So **the kernel has a set of hereditarily countable sets, where two sets are equal iff they have the same elements,** with no universe. No clause for truth is asked of it, so it is outside the question.

It gives canonical codes for the first quotient: the class of a binary sequence d goes to the set {0, d₀, d₁, …}, which depends only on whether d has a 1. So sequences in D₁ do lift to HC, although they do not lift to binary sequences. At the next quotient the same trick fails. A countable set of members of D₁ is not determined by its join, and the set of all members below the join is not countable. So this is a change of the leaves in the lifting criterion, and not a proof.

## 6a. A bound on observations and a test of the proposal

*New arguments, pending independent reading.* The [bound on partial constructions](conjectures/outbox/truth-values-from-initial-algebras-taylor-bounds.md) gives a criterion for rat 0 ≢ rat 1 directly. Take generated families of rounded rational lower cuts under the rational constants and limits of Cauchy approximations. One family of predicates must represent all their rational lower tests, even just up to double negation. A rational margin recovers the exact cut. Inside the object of represented cuts take the least relatively closed part C. Its one-step extension is generated too, so the same bound represents every new limit. This makes C complete. Conversely if rat 0 ≢ rat 1, the rational tests on R give the bound. This uses only the initial premetric structure.

The [reflection argument](conjectures/outbox/truth-values-from-initial-algebras-taylor-reflection.md) distinguishes the three conditions on M listed in question 2 from Taylor's full assumptions. For the three conditions, one fibred instance is equivalent to (∗), and its metric version to (∗∗). The instance fails Assumption 2.1(f) of *Transfinite Iteration* even over sets. Thus the question about the full assumptions in §4 remains open. No additional kernel rule is used.

## 6b. How large must a bound be?

*New, pending independent reading.* The [collapse example](conjectures/outbox/truth-values-from-initial-algebras-cauchy-collapse.md) is a locally cartesian closed pretopos with effective quotients, ℕ, W-types and stable initial Σ and R. Both initial objects are singletons. Every individual countable stage of the Cauchy construction exists, but no object represents the lower tests of all generated fragments even up to double negation. This answers a **weakening** of the question. Section 6 of that analysis exhibits a finite signature indexed by the countable ordinals for which there is no initial algebra.

The proof starts in [sheaf models with real coordinates of different ranks](conjectures/outbox/truth-values-from-initial-algebras-cauchy-ranks.md). For every external ordinal θ there is a model where θ+1 steps of taking Cauchy limits give a new value. At θ+2 even local tests coded by the θ-th family fail. The [closure estimates](conjectures/outbox/truth-values-from-initial-algebras-cauchy-constructions.md) also exclude a fixed construction from discrete sets by limits, function objects, dependent products, ordinary W-types and effective quotients in any fixed order. A quotient of a recursively generated sort is outside that argument.

In the other direction, with the full initiality hypothesis a [small generating family and one sufficiently large copower of 1](conjectures/outbox/truth-values-from-initial-algebras-cauchy-generators.md) imply (∗) and (∗∗). Only a set of observations on the generators is needed to bound the stages externally. This explains the particular failure of indexed initiality in the collapse example.

## 7. Items

| Item | Owner |
|---|---|
| Reading of this note | done, `reviews/taylor-and-second-prompt-reading-2026-12-23.md` |
| Whether an instance of his axiom that meets his assumptions gives (∗) (§4) | "List wanted results from the literature"; it is also in question 2 of the second prompt |
| ¬D and (∗) themselves | S125-R, same owner |
