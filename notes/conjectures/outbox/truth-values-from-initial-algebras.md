# Can initial algebras compute truth values, without a universe or choice?

## Setting

Let 𝓔 be a locally cartesian closed pretopos with a natural numbers object ℕ, in which every slice has initial algebras for all finite signatures with infinitary operations and equations. Precisely: a signature has finitely many sorts, operations and equations. The domain of an operation is built from the sorts, objects of the slice and maps of earlier sorts by finite limits, dependent sums, and dependent products over objects of the slice. Its value lies in a sort. An equation identifies two terms of one sort. So W-types, set quotients, propositional truncation and quotient inductive-inductive types exist, with recursion and induction into objects of 𝓔.

No subobject classifier, no universe and no choice is assumed. All statements are internal. A quantifier over subobjects is a scheme.

## The question

Fix a finite vocabulary of logical symbols: ⊤, ⊥, ∧, ∨, and ∃ and ∀ along finitely many given maps B → I (a symbol for each, with an argument i in I and a tuple indexed by B_i). Fix a finite list of identities between formulas in this vocabulary that hold for all predicates. A **truth algebra** for these data is an object V with a subobject U ("true") and an operation on V for each symbol, such that U computes the meaning of each symbol, and the listed identities hold as equalities in V.

**1. General question.** Does every 𝓔 as above have a truth algebra for every such vocabulary and list? Prove it from the initial algebras, or describe an 𝓔 where it fails.

**2.** If it fails, what is the weakest natural hypothesis that gives them all and mentions neither a universe nor a subobject classifier? Two sufficient ones are known and neither implies the other in general: a subobject classifier; and, in each slice, a set of covers of each B_i that refines all other covers.

**3. The homotopy version.** The same for a locally cartesian closed (∞,1)-category with descent for finite colimits and the corresponding initial algebras, where V may be any object, or a category object. Does the larger supply of initial algebras help? (For the smallest case below, objects of any height give the same condition as posets: Known, 6.)

*The smallest case that is not known, as a fallback:* must there be a poset with suprema of increasing sequences and elements x ≤ y with x ≠ y? Here the suprema are an operation, and ⋁ x_n need not be true for a reason: no clause for ⋁ in terms of ∃ is asked. Equivalently, are ⊥ and ⊤ different in the initial poset Σ with bounds and countable joins?

## Why the general question has this form

A family of propositions over an initial algebra A, given by clauses for the operations that respect the equations, exists for all signatures whose operations take independent tuples iff all truth algebras exist. (Necessity: take A to be the initial algebra on the symbols and the identities, with each symbol's meaning as its clause. Sufficiency: decorate A by V and use the section A → A × V.) So 1 asks for recursion into propositions over initial algebras with equations.

## Known

1. **Without equations** truth algebras exist: use trees, and inversion.
2. **Flat equations.** Suppose each side of each equation applies exactly one operation to variables and parameters. Then the family exists, for arities of any size. *Proof.* Let H be the signature functor, a : H(A) → A the structure, and l, r : E(A) ⇉ H(A) the two sides without their outer operation. Then a is the coequalizer of l and r: if q : H(A) → B is the coequalizer and p q = a, then b := q H(p) is a structure on B, p is a homomorphism, and the initial map i satisfies i a = b H(i) = q. Let P be the least subobject of A closed under the clauses, and C(P) the clauses read at P, a subobject of H(A). P solves the clauses iff C(P) is saturated for a, so iff l\*C(P) = r\*C(P), and for flat equations this is the given compatibility. ∎
3. **Nested equations** are open. For the law ⋁(x, x, x, …) = x in Σ the test of 2 becomes the statement to be proved: ⋁ s = ⊤ implies ∃n s_n = ⊤.
4. **Order from initiality.** For the initial homomorphism h : Σ → L into a poset with bounds and countable joins, h(x) ≤ a iff (x = ⊤ implies a = ⊤). So x ≤ y in Σ iff (x = ⊤ implies y = ⊤), with no hypothesis. If ⊥ = ⊤ in Σ, then every poset with suprema of increasing sequences is discrete. (For x ≤ y in X take the poset L of the idempotents that commute with all inflationary, monotone, supremum-preserving endomaps of the interval [x, y]. Composition is the join. Its bounds are the identity and the constant map at y.)
5. **An application.** Let R be the initial set with a map from ℚ, a premetric (relations u ∼_ε v that are symmetric, satisfy the triangle inequality, and are separated) and limits of Cauchy approximations. If ⊥ ≠ ⊤ in Σ, then 0 ≠ 1 in R: use the maps U : ℚ → Σ with U(q) = ⋁_{r<q} U(r). With this R is a complete Archimedean ordered field.
6. **Categories instead of posets.** ⊥ = ⊤ in Σ iff every (∞,1)-category object, complete in the sense of Rezk, with colimits of sequences as an operation is a groupoid. So a single one with a map that is not invertible, of any height and with no other colimits, settles the smallest case. *Proof.* Let C have colimits of sequences. The endofunctors L of C that keep them, with η : 1 → L such that ηL and Lη are invertible, form a poset with suprema of increasing sequences, because colim_n L_n L_n ≃ (colim L_n)(colim L_n). If C has a terminal object t, the constant functor at t is one of them. If all such posets are discrete, 1 ≃ const_t, so C is trivial. In general apply this to the slices C_{/x}. ∎
7. **What a counterexample must look like.** If ⊥ = ⊤ in Σ, then LPO is false, countable choice fails, there is no subobject classifier, and ℕ has no set of covers that refines all covers. This excludes setoid models over type theory and the usual realizability models. Constant objects in group actions, or in sheaves on a locally connected site, over a base with a nontrivial Σ keep it nontrivial, since the constant-object functor preserves exponentials.
8. **Constructions that fail.** The quotient of {0, 1}^ℕ by "both or neither have a value 1", the quotient of the delay monad by weak bisimilarity, and the quotient of trees by equivalence of truth all lack the join of a sequence, because the sequence cannot be lifted to representatives.

*Literature.* Fiore, Pitts and Steenkamp, arXiv:2101.02994 (existence of such initial algebras from a weak choice principle). Roberts, arXiv:1311.3074 (a topos where ℕ has no set of covers that refines all others). De Jong and Escardó, arXiv:2102.08812 (a nontrivial small poset with suprema of *all* families indexed by types of a universe, of the kind they study, gives a resizing principle; suprema of sequences are not treated). Escardó's development *QuasiDecidable* in TypeTopology proves the facts about Σ by recursion into a universe of propositions.
