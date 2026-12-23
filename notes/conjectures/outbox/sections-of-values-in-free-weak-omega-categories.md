# Literal representatives of contexts typed up to the values of a free weak ω-category

## Setting

**CaTT.** We work in the type theory CaTT of Finster and Mimram (*A type-theoretical definition of weak ω-categories*, LICS 2017). Its terms are variables and coherences coh_{Q, A}[σ].
- Q is a pasting context, that is, a globular pasting scheme read as a context.
- A = (u → v) is a type over Q that satisfies the usual fullness conditions.
- σ is a substitution from Q into the ambient context.

A **context** D is a finite list of typed variables, each a cell between two parallel terms over the earlier variables. So D is a finite computad, and the faces of a variable may be composite terms, such as g : (p·q)·k ⇒ r. A **raw term** over D is a term typed in CaTT, with faces that match literally.

**Words.** A word is a term built from variables by the binary composites comp_k (along dimension k) and identities, as CaTT coherences. Whiskering is comp_k with a factor of lower dimension. An unbiased composite over a *linear* pasting context is also a word, equal to any bracketing of binary composites. A pasting context is linear if every composite along dimension d in it has at most one factor above dimension d + 1. The horizontal composite of two 2-cells, interchangers, and all other coherences are *heads*, not words.

**The theory V.** Let ≃ be the least congruence on terms over D, typed up to ≃ (conversion-typed), that contains the following.
- **(A), (U), (D₀):** associativity and units of every comp_k, and distribution of a 1-cell whisker over a composite: f ∗₀ (a ∗ₖ b) ≃ (f ∗₀ a) ∗ₖ (f ∗₀ b) and (a ∗ₖ b) ∗₀ g ≃ (a ∗₀ g) ∗ₖ (b ∗₀ g) for 1-cells f, g and k ≥ 1. These are imposed between words over the variables of any context, at every substitution.
- **(ii):** coh_{Q, u → v}[σ] ≃ 1_{u[σ]} whenever u ≃ v over Q.

The **value** of a term is its ≃-class. V(D) is the resulting free algebra. Its elements are normal words over two kinds of atom:
- the generators of D;
- *head atoms* (Q, A, v₁, …, vₙ), where coh_{Q,A} is a coherence that is neither a word nor trivial by (ii), A is taken up to ≃ over Q, and the vᵢ are the values of the arguments.

Head atoms are not reduced when some arguments are identities.

A **cell of value 1** is a raw term whose value is an identity. Such a term is a composite, by word operations, of instances of coherences that are trivial by (ii).

**Indexes.** An *index up to ≃* is a context Θ = (τ₁ : A₁, …, τₙ : Aₙ) in which each type Aᵢ = (wᵢ → wᵢ′) is formed from terms over the earlier variables that are parallel only up to ≃. A *literal index* is a context in the ordinary sense. Two indexes Θ, Θ′ with the same variables are **equivalent**, Θ ∼ Θ′, if their corresponding boundaries have the same values. Values over Θ and over Θ′ are compared by the identity on variables, which is well defined because V(Θ) depends only on the values of the boundaries.

## What is known

1. **Parallel cells of one value need not be joined by a cell of value 1** (unpublished; argument sketched).
   - *Setting.* Let D have:
     - points x, y, z, w, w′;
     - arrows p : x → y, q : y → z, k : z → w, r, r′ : x → w, and e, e′ : w → w′;
     - 2-cells g : (p·q)·k ⇒ r, g₂ : r ⇒ r′ and ε : e ⇒ e′.
   - *The two cells.* Let α : p·(q·k) ⇒ (p·q)·k be the associator. Let α′ = β₁ ∗₁ β₂ be another 2-cell of value 1 with the same ends, where β₁ : p·(q·k) ⇒ (p·(q·k))·1 and β₂ : (p·(q·k))·1 ⇒ (p·q)·k are coherences of value 1. Let ⊙ be the horizontal composite of two 2-cells, a head. Put u = ⊙[α ∗₁ g ∗₁ g₂, ε] and u′ = ⊙[α′ ∗₁ g ∗₁ g₂, ε]. They are raw, parallel and have one value.
   - *Sketch: no 3-cell of value 1 joins them.* A step inside ⊙ must come from one pasting context. Such a context cannot contain p, q, k as separate arrows together with a 2-cell variable for g, whose source is a composite. So the coherences over the path (p, q, k) inside ⊙'s first argument are invariant, and they are α in one cell and α′ in the other.
   - *Outside a head the cells are joined.* A 3-cell γ : α ⇛ α′ of value 1 exists, and γ ∗₁ g joins α ∗₁ g and α′ ∗₁ g. Inside ⊙ the only raw 3-cell is ⊙ applied to γ. Its value is a head atom at an identity, which is not 1.
2. **A natural recursive choice fails** (unpublished). Choose a representative L(v) for each value v, by recursion on the normal word: at a head atom, the head is applied to the L of its arguments, with its type normalised. This choice need not have the literal boundary L(source v) → L(target v). That happens when an end of the head's type is itself a head with a word inside. An example uses the associators at (p, q, k) and at (p, q, k·e).
3. **The positive case** (unpublished). If every end of the type of every head that occurs is a word over the variables of its pasting context, the recursive choice of 2 works.
4. **A finer relation** (unpublished).
   - *Definition.* Two raw parallel m-cells are J-related if they are joined by a zigzag of raw (m+1)-cells of value 1. Two raw m-cells that are not parallel are J-related if their faces are J-related and, after composing one of them at its faces with cells of value 1 that realise those relations, one dimension down at a time from dimension 0, they are J-related as parallel cells.
   - J is an equivalence relation and a congruence for word operations.
   - Choosing one representative in each J-class, by recursion on dimension, gives a literal index for every index whose faces meet up to J.
5. **Invariance is free.** Equality of values is decidable, since values have computable normal forms, and so is literal typing. So if some ∼-class has a literal member, the least one in a fixed enumeration is a choice that depends only on the class. The question is therefore existence.
6. **Attempts at a counterexample.** One could try to force incompatible choices with heads whose types put coherences at different places. Every such attempt we made was undone, either by retyping a head within its ≃-class, or by wrapping an argument, for example α ∗₁ g in place of g.

## Questions

1. **General.** Does every index up to ≃ have a literal index with the same variables and with boundaries of the same values? Answer for all dimensions and all contexts. Otherwise, give an index up to ≃ with no such literal index, and describe the indexes that have one.
2. *Fallback.* Question 1 for contexts of dimension at most 3, or for indexes in which every head is applied only to arguments whose faces are variables.
