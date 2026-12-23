# Families over initial algebras with infinitary operations and equations, without a universe

## Setting

Let 𝓔 be a category with the following structure (a "ΠW-pretopos with quotient inductive types"):

1. 𝓔 is a pretopos: finite limits, disjoint finite coproducts stable under pullback, and effective quotients of equivalence relations, stable under pullback. So propositional truncation (image factorisation) exists.
2. 𝓔 is locally cartesian closed and has a natural numbers object ℕ.
3. In every slice, every finitary signature with infinitary arities and equations has an initial algebra. Precisely: a signature is a finite list of sorts, operations, and equations. The domain of an operation is built from the sorts, objects of the slice, and maps of earlier sorts by finite limits, dependent sums and dependent products over objects of the slice. The value of an operation lies in a sort. An equation identifies two terms of one sort. Domains of later operations may mention earlier operations and terms. In particular W-types, set quotients, and quotient inductive-inductive types exist, with their recursion and induction principles **into objects of 𝓔**.

No subobject classifier is assumed, no universe, no form of choice, and no recursion into "the class of objects" or "the class of subobjects".

*What works.* For an initial algebra W of a signature *without equations*, the structure map is an isomorphism. So operations are injective and disjoint, and a family of subobjects of W given by clauses on the operations exists: take the initial algebra W′ over W whose operations are the clauses. By inversion on W it has exactly the fibres that the clauses ask for. For signatures *with equations* the usual proof defines the family by recursion into a universe, or into a subobject classifier Ω, and checks that the equations are sent to equalities of propositions.

## The two basic examples

**Σ, the free set of truth values with countable joins.** Σ is the initial algebra with constants ⊤, ⊥, an operation ⋁ : Σ^ℕ → Σ, and the equations of a poset with least element ⊥, largest element ⊤ and countable joins (order given by s ≤ t :⟺ ⋁(s, t, t, …) = t). With Ω one defines T : Σ → Ω by T(⊤) = 1, T(⊥) = 0, T(⋁ s) = ∃n T(s_n), and gets

  (∗)  ⋁ s = ⊤ ⟹ ∃n (s_n = ⊤),   and   ⊥ ≠ ⊤.

**R, the free Cauchy complete premetric space on ℚ.** R is a set with relations u ∼_ε v for rational ε > 0 that are symmetric, satisfy the triangle inequality (u ∼_ε v and v ∼_δ w give u ∼_{ε+δ} w), and are separated (u ∼_ε v for all ε gives u = v). It has a map rat : ℚ → R with |q − r| < ε ⟹ rat q ∼_ε rat r, and a map lim from the x : ℚ₊ → R with x_δ ∼_{δ+η} x_η for all δ, η, with x_δ ∼_{δ+θ} lim x for all δ, θ. The initial such structure is an algebra as in 3, with ∼ as a second sort. One can prove without Ω that R is a complete Archimedean lattice-ordered ring in which u ∼_ε v iff |u − v| < ε, except for

  (∗∗)  rat 0 ≠ rat 1.

(∗∗) holds iff some complete premetric space separates 0 and 1. It follows from the existence of any set Σ′ with a subobject of "true" elements that is extensional (s = t if s is true iff t is true) and closed under countable joins in the sense of (∗): use upper cuts ℚ → Σ′.

## What is known

- (∗) and (∗∗) hold if 𝓔 has a subobject classifier, or a universe that contains ℕ and is closed under Σ and quotients.
- They hold under countable choice, with Σ′ the quotient of {0, 1}^ℕ by "both or neither have a value 1".
- More generally they hold if ℕ has a set of covers that refine all others: surjections C_i → ℕ, i in an object I, such that every surjection Y → ℕ is refined by some C_i (the case of ℕ of the axiom WISC). *Proof.* Let W be the W-type with ⊤, ⊥ and sup(i, w) for w : C_i → W. It has no equations, so it has a subobject T with T(⊤), not T(⊥), and T(sup(i, w)) ⟺ ∃c T(w_c). Let Σ′ be the quotient of W by "T(a) ⟺ T(b)". For s : ℕ → Σ′ the object {(n, a) : a represents s_n} covers ℕ, so it is refined by some C_i. This gives w : C_i → W, and the class of sup(i, w) is the join of s. By extensionality it does not depend on the choices.
- The same argument, with covers of every arity B of the operations and of every object B that ∃ and ∀ range over in the clauses (in the slices where they live), gives a positive answer to question 1 below for signatures whose operations have domains of the form A^B: use codes for ⊤, ⊥, ∧, ∨ and for ∃ and ∀ over the covers of B, take the quotient Σ′ by equivalence, and then the algebra A × Σ′ with the clauses on the second factor. For an operation whose arity B(d) depends on d in an object D, covers in the slice over D are needed. If the domain is cut out by conditions, as that of lim is by ∼, the conditions may mention only the sorts of A and not Σ′. So the positive case known is: domains of this kind, and enough covers in the slices.
- For a given family of propositions P → K there is a set classifying the propositions that are *merely* equal to a member (the quotient of K). It is closed under countable joins only if members can be chosen for a sequence.
- Fiore, Pitts and Steenkamp, *Quotients, inductive types, and quotient inductive types* (arXiv:2101.02994), construct such initial algebras from W-types, quotients and universes with a weak choice principle (WISC). That is about existence, which is assumed here.
- The constructions of R in the literature (HoTT book §11.3; Gilbert, arXiv:1610.05072; Booij, arXiv:1706.05956) use recursion into propositions.
- J. M. Smith (*The independence of Peano's fourth axiom from Martin-Löf's type theory without universes*, 1988) shows 0 ≠ 1 in ℕ to be independent there. Here disjoint coproducts give it for ℕ, and the question is about infinitary operations with equations.

## Questions

1. **General.** Let A be an initial algebra as in 3, with equations. Let 𝒫 be a system of clauses, one for each operation, that give the value of a proposition at op(a) from its values at the arguments, using ∧, ∨, ∃ and ∀ over objects of 𝓔, and that respect the equations of A (each equation is sent to a provable logical equivalence, for arbitrary subobjects at the arguments). Is there always a subobject of A that satisfies the clauses as equivalences? Prove it from 1 to 3, or give a category 𝓔 with 1 to 3 in which it fails.
2. A set of covers for each arity is enough for the class of signatures above, and a subobject classifier is enough too, although a topos need not have such sets of covers (D. M. Roberts, *The weak choice principle WISC may fail in the category of sets*, arXiv:1311.3074; it fails there already for covers of ℕ). So a counterexample to question 1 must have neither. In particular it does not satisfy countable choice, which excludes setoid models over type theory and the usual realizability models. Is there a proof that uses neither, only the initial algebras of 3? If not, what is the weakest natural hypothesis that both imply? Is it, for example, equivalent to the existence of extensional objects of truth values closed under given joins and meets?
3. The same question one level up: for clauses that give *objects* and isomorphisms between them in place of propositions and equivalences, in a locally cartesian closed (∞,1)-category with the same initial algebras and descent for finite colimits.

*Fallback, only if the general question resists:* do (∗) and (∗∗) hold in every such 𝓔?
