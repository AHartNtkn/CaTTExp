# From opetopic structures to homotopy-coherent algebras

## Setting

"Space" means homotopy type (∞-groupoid). Everything below may be read in homotopy type theory or in spaces.

**Polynomial monads.** A polynomial monad M on a space I of colours has
- for each i in I a space Op(i) of operations with output i;
- for each operation f a finite set Ar(f) of inputs, and a colour c(f, p) in I for each input p;
- a unit operation η_i in Op(i), with one input, of colour i;
- for f in Op(i) and operations g_p in Op(c(f, p)) for all p, a composite μ(f, g) in Op(i), with Ar(μ(f, g)) ≃ Σ_p Ar(g_p), compatible with colours. This is associative and unital with all higher coherence, that is, M is a cartesian monad.

*Examples.* Id has one colour and only the unit. List has one colour, one operation for each natural number n, with n inputs, and concatenation.

**The slice.** Let X be a family of spaces over I. The slice monad M/X (Baez and Dolan) has as colours the tuples
(i, y, f, x): i in I, y in X(i), f in Op(i), and x(p) in X(c(f, p)) for each input p.
Its operations with output (i, y, f, x) are the finite trees made of operations of M, with the edges decorated by elements of X, whose composite in M is f, whose root is decorated by y and whose leaves are decorated by x. The inputs of such an operation are the nodes of the tree. The unit is the tree with one node, and the composite substitutes trees for nodes.

**Opetopic structures.** An opetopic structure over M is, coinductively,
- a family X₀ of spaces over the colours of M,
- an opetopic structure over M/X₀, whose first family is called X₁, and so on.

It is **fibrant** if, coinductively,
- for every i, every f in Op(i) and every x, the space Σ_{y : X₀(i)} X₁(i, y, f, x) is contractible (each x has a unique composite along f), and
- the opetopic structure over M/X₀ is fibrant.

It is a **category-like** structure if only the opetopic structure over M/X₀ is asked to be fibrant. For M = Id the data X₀, X₁ are then objects and arrows, X₂ gives composites of finite chains of arrows, and the rest gives the coherence.

## What is known

- Allioux, Finster and Sozeau, *Types are internal ∞-groupoids* (<https://arxiv.org/abs/2105.00024>): in a type theory extended with a universe of polynomial monads, for M = Id the fibrant opetopic structures are equivalent to types. They define pre-∞-categories as the category-like structures over Id, and note that completeness is a further axiom. They call fibrant structures over M their definition of infinitely coherent M-algebras. I found no comparison there with Segal spaces, or with another definition of coherent algebras.
- Gepner, Haugseng and Kock, *∞-Operads as analytic monads* (<https://arxiv.org/abs/1712.06469>): ∞-operads as analytic monads, and an equivalence of these with dendroidal Segal spaces.
- Realising a Segal space as a category is understood, so it is enough to reach a Segal space.

## Questions

**Q1.** Let M be any polynomial monad. Prove or refute: the space of fibrant opetopic structures over M is equivalent to the space of homotopy-coherent M-algebras, with X₀ going to the underlying family of the algebra and X₁ to the graph of its structure map. Homotopy-coherent algebras are taken in any form that is known to be correct, for example as Segal presheaves on the category of the free M-algebras on finite families.

**Q2.** Deduce, or prove directly: the category-like opetopic structures over Id are equivalent to Segal spaces (not necessarily complete), with the same objects and the same spaces of arrows. If this fails, which further condition is missing?

**Q3.** Can the passage from opetopic structures to Segal spaces be given by a construction that is defined once for a variable simplex [n], using only recursion on natural numbers and finite trees, coinduction, pullbacks and colimits of families of spaces? The difficulty is to choose the n-simplices, with all faces and degeneracies and their coherence, as one functor on the opposite of the simplex category and not one n at a time. A colimit indexed by the category of elements of the opetopic structure, in place of simplices, would be just as good if the spaces of arrows of the resulting category can be computed.

A full answer to Q1 with a construction as in Q3 would settle everything. Partial answers that help: Q2 alone, or a proof that no such uniform construction exists in homotopy type theory without extra structure.
