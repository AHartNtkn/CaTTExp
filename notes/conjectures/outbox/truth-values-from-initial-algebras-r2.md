# Do effective quotients and initial algebras give truth values, without a universe or choice?

## Setting

Let 𝓔 be a locally cartesian closed pretopos with a natural numbers object ℕ, in which every slice has initial algebras, stable under pullback, for all finite signatures with infinitary operations and equations. Precisely: a signature has finitely many sorts, operations and equations. The domain of an operation is built by finite limits, dependent sums, and dependent products over objects of the slice. The ingredients are objects of the slice, the earlier sorts, and maps given by terms in the earlier operations. The value of an operation lies in a sort. An equation identifies two terms of one sort. So W-types, set quotients, propositional truncation and quotient inductive-inductive types exist, with recursion and induction into objects of 𝓔. **In a pretopos equivalence relations are effective.** This will matter.

No subobject classifier, no universe and no choice is assumed. All statements are internal. A quantifier over subobjects is a scheme.

## The question

Fix a finite vocabulary of logical symbols: ⊤, ⊥, ∧, ∨, and ∃ and ∀ along finitely many given maps B → I (a symbol for each, with an argument i in I and a tuple indexed by B_i). Fix a finite list of identities between formulas in this vocabulary that hold for all predicates. A **truth algebra** for these data is an object V with a subobject U ("true") and an operation on V for each symbol, such that U computes the meaning of each symbol, and the listed identities hold as equalities in V.

**1. General question.** Does every 𝓔 as above have a truth algebra for every such vocabulary and list? Prove it, or describe a nondegenerate 𝓔 where it fails. By Known 5 a proof must use that some equivalence relation is effective. By Known 6 a counterexample has no small sums, or no small set of generators.

**2. Length.** Every known proof in a stronger setting iterates "add the values of all symbols at tuples of the values so far, and identify values with the same truth" until it stops. The iteration can be carried out in 𝓔 along any given object I with a well-founded transitive relation (Known 4). Is there, for each vocabulary, an I in 𝓔 for which it stops, so that every tuple of values lies in one stage? If not always, what is the weakest hypothesis on 𝓔 that gives such an I and mentions neither a universe, a subobject classifier nor covers?

**3. The homotopy version.** Question 1 for a locally cartesian closed (∞,1)-category with descent for finite colimits and the corresponding initial algebras, where V may be any object.

*The smallest open case, as a fallback:* must there be a poset with an operation giving suprema of increasing sequences, and elements x ≤ y with x ≠ y? Equivalently, are ⊥ and ⊤ different in the initial poset Σ with bounds and countable joins?

## Known

1. **Why truth algebras.** A family of propositions over an initial algebra, given by clauses that respect the equations, exists for all signatures whose operations take independent tuples iff all truth algebras exist.
2. **Order in Σ.** x ≤ y iff (x = ⊤ implies y = ⊤). If ⊥ = ⊤ in Σ, then every poset with suprema of increasing sequences is discrete. (For x ≤ y take the inflationary monotone endomaps of [x, y] that keep these suprema, and among them the idempotents that commute with all the others. Composition is the binary join, so they form a poset with bounds and countable joins. Its bounds are the identity and the constant map at y.) In the setting of question 3, if category objects have functor categories, then ⊥ = ⊤ in Σ iff every (∞,1)-category object with colimits of sequences as an operation is a groupoid. So categories of any height give no more than posets.
3. **Identities that are settled.** Truth algebras exist in each of these cases.
   - *Flat equations:* each side applies exactly one operation to variables. The structure map of the initial algebra is then the coequalizer of the two sides, and the least closed predicate satisfies its clauses exactly.
   - *Infinitary symbols applied only to variables,* inside any finite context of ∧ and ∨. With them the laws of bounded distributive lattices and f_b ≤ ∃f may be asked. (Open up only the finitary arguments into trees, take the quotient by the generated congruence, and feed infinitary arguments through the map back to the initial algebra. No infinite tuple is lifted.)
   - *For ∃ over objects B with a given element:* ∃(const x) = x, ∃(x ∧ f) = x ∧ ∃f, ∃(f ∨ g) = ∃f ∨ ∃g, and exchange of two ∃, together. (Monotone maps from finite samples to {0, 1}, true if 1 somewhere.) Here f_b ≤ ∃f fails.
   - *What is missing* is the laws that make ∃f the **least** upper bound of f on one object V.
4. **Stages.** For an object I with a transitive well-founded relation ≺ there is one family X_i of posets, in which x ≤ y iff (x true implies y true), with truth-preserving embeddings X_j → X_i and joins J : X_j^ℕ → X_i for j ≺ i, true iff a member is. It is an initial algebra, and no choice is used. A join on the union U of the stages exists if Σ_i U_i^ℕ → U^ℕ is a cover. For I = ℕ this is not known.
5. **Effective quotients are needed.** There is a nondegenerate category 𝓝 with all of the setting except effectiveness, where ⊥ = ⊤ in Σ. It is regular and locally cartesian closed, with stable disjoint finite sums, ℕ, and stable initial algebras for all signatures. *Construction.* In the topos of sheaves on the Cantor space WLPO is false. Let W be the initial poset with suprema of increasing sequences on two points 0 ≤ 1. Let 𝓝 be the objects X for which all maps W → X are constant, internally.
   - ℕ and {0, 1} are in 𝓝: a map f : W → {0, 1} with f(0) ≠ f(1) decides, at the suprema of sequences of 0s and 1s, whether a binary sequence is constantly 0.
   - 𝓝 is closed under limits, dependent products, subobjects, and sums over a base in 𝓝. Add to a signature the operation X^W → X that evaluates constant maps. Its initial algebra in the topos is the one in 𝓝.
   - A poset in 𝓝 with these suprema is discrete, since x ≤ y gives a map W → X.

   The quotient of {0, 1}^ℕ by "both or neither has a value 1" is not effective in 𝓝.
6. **Small sums and generators suffice.** A pretopos with small sums, disjoint and stable, and a small set of generators is a Grothendieck topos, so it has a subobject classifier Ω. More generally let 𝓔 be a nondegenerate Grothendieck topos, or a full subcategory of one that contains 1 and is closed under small sums, images and X ↦ X^ℕ. Then ⊥ ≠ ⊤ in Σ. *Proof.* Let V₀ ⊂ Ω be the image of {⊥, ⊤}, V_{i+1} the image of V_i^ℕ under ∃, with unions at limits. This increasing chain of subobjects of Ω stops at some ordinal, without choice, and there it is closed under countable joins. ∎
7. **Other sufficient hypotheses.** A subobject classifier; or a set of covers of each B_i that refines all other covers. In particular countable choice suffices for ℕ. If ⊥ = ⊤ in Σ and 𝓔 is nondegenerate, then WLPO and countable choice fail.
8. **An exact criterion.** Let W be the object of trees built from the symbols and from leaves in an object K with a predicate. A truth algebra exists iff for some K there is a congruence R on W, for infinite tuples, that contains the listed identities, respects truth, and for which W^{B_i} → (W/R)^{B_i} is a cover, in families over I and for the variables of the identities.
9. **An application that needs less.** Let R be the initial set with a map from ℚ, a separated premetric and limits of Cauchy approximations. If ⊥ ≠ ⊤ in Σ then 0 ≠ 1 in R. Moreover 0 ≠ 1 in R iff there are a rational vector space G, a symmetric convex B ⊂ G, an element e ≠ 0 of B, and a map M : B^ℕ → B with 2M(x) = x₀ + M(x₁, x₂, …) and M(x/2) = M(x)/2. It is not known whether 0 ≠ 1 in R implies ⊥ ≠ ⊤ in Σ. In 𝓝 of item 5, with a similar second condition, 0 = 1 in R.

*Literature.* Fiore, Pitts and Steenkamp, arXiv:2101.02994 (such initial algebras from a weak choice principle). Roberts, arXiv:1311.3074 (a topos where ℕ has no set of covers that refines all others). De Jong and Escardó, arXiv:2102.08812 (nontrivial small posets with suprema of all families indexed by types of a universe, and resizing). Lubarsky, arXiv:1510.00639 (the quotient of Cauchy sequences need not be Cauchy complete).
