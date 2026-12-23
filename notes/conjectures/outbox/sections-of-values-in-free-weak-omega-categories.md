# Choosing representatives of values in a free weak ω-category, coherently

## Setting

**CaTT.** We work in the type theory CaTT of Finster and Mimram (*A type-theoretical definition of weak ω-categories*, LICS 2017). Its terms are variables and coherences coh_{Q, A}[σ].
- Q is a pasting context, that is, a globular pasting scheme read as a context.
- A = (u → v) is a type over Q that satisfies the usual fullness conditions.
- σ is a substitution from Q into the ambient context.

A **context** D is a finite list of typed variables, each a cell between two parallel terms over the earlier variables. So D is a finite computad, and the faces of a variable may be composite terms, such as g : (p·q)·k ⇒ r. A **raw term** over D is a term typed in CaTT, with faces that match literally.

**Words.** A word is a term built from variables by the binary composites comp_k (along dimension k) and identities, as CaTT coherences. Whiskering is comp_k with a factor of lower dimension. An unbiased composite over a *linear* pasting context is also a word, equal to any bracketing of binary composites. A pasting context is linear if every composite along dimension d in it has at most one factor above dimension d + 1. The horizontal composite of two 2-cells, interchangers, and all other coherences are *heads*, not words.

**The theory V.** Let ≃ be the least congruence on terms over D, typed up to ≃ (conversion-typed), that contains the following.
- **(A), (U), (D₀):** associativity and units of every comp_k, and distribution of a 1-cell whisker over a composite. These are imposed between words over the variables of any context, at every substitution.
- **(ii):** coh_{Q, u → v}[σ] ≃ 1_{u[σ]} whenever u ≃ v over Q.

The **value** of a term is its ≃-class. V(D) is the resulting free algebra: its elements are normal words over generators of D and over *head atoms* H(v₁, …, vₙ), where H is a coherence that is neither a word nor trivial by (ii), and the vᵢ are values. A **cell of value 1** is a raw term whose value is an identity. Such a term is a composite, by word operations, of instances of coherences that are trivial by (ii).

**Indexes.** An *index up to ≃* is a context Θ = (τ₁ : A₁, …, τₙ : Aₙ) in which each type Aᵢ = (wᵢ → wᵢ′) is formed from terms over the earlier variables that are parallel only up to ≃. A *literal index* is a context in the ordinary sense. Two indexes Θ, Θ′ with the same variables are **equivalent**, Θ ∼ Θ′, if their corresponding boundaries have the same values. Values over Θ and over Θ′ are compared by the identity on variables, which is well defined because V(Θ) depends only on the values of the boundaries.

## What is known

1. **Parallel cells of one value need not be joined by a cell of value 1.**
   - *Setting.* Let D have:
     - points x, y, z, w;
     - arrows p : x → y, q : y → z, k : z → w, and r, r′ : x → w;
     - 2-cells g : (p·q)·k ⇒ r and g₂ : r ⇒ r′, and ε : e ⇒ e′ on an arrow e out of w.
   - *The two cells.* Let α : p·(q·k) ⇒ (p·q)·k be the associator, and α′ = β₂ ∘ β₁ another trivial coherence with the same ends, passing through (p·(q·k))·1. Let ⊙ be the horizontal composite of two 2-cells, a head. Put u = ⊙[α ∗₁ g ∗₁ g₂, ε] and u′ = ⊙[α′ ∗₁ g ∗₁ g₂, ε]. They are raw, parallel and have one value.
   - *No 3-cell of value 1 joins them.* A step inside ⊙ must come from one pasting context. Such a context cannot contain p, q, k as separate arrows together with a 2-cell variable for g, whose source is a composite. So the coherences over the path (p, q, k) inside ⊙'s first argument are invariant, and they are α in one cell and α′ in the other.
   - The raw 3-cell u ⇛ u′ that does exist is ⊙ applied to a 3-cell α ⇛ α′. Its value is a head atom at an identity, which is not 1.
2. **A natural choice fails.** Choose a representative L(v) for each value v, by recursion on the normal word: at a head atom, the head applied to the L of its arguments, with the type of the head normalised. This choice fails to have literal boundaries L(source v) → L(target v) when an end of the head's type is itself a head with a word inside. An example uses the associators at (p, q, k) and at (p, q, k·w).
3. **The positive case.** If every end of the type of every head that occurs is a word over the variables of its pasting context, the recursive choice of 2 works. Then each boundary of an equivalence class of indexes has a canonical literal representative.
4. **The finer relation.** Call raw cells *J-related* if they are joined by a chain of cells of value 1, after fitting their faces by cells of value 1.
   - J is an equivalence relation, and a congruence for word operations.
   - Choosing one representative per J-class, by recursion on dimension, gives literal indexes that are equal for J-equivalent indexes.
   - So the question below is whether J can be replaced by "same value".

## Questions

1. **General.** Is there, for every index Θ up to ≃, a literal index nf Θ with the same variables and boundaries of the same values, such that Θ ∼ Θ′ implies that nf Θ and nf Θ′ are literally equal? Equivalently: is there a choice of a literal context in each ∼-class that is realised by some literal context? Answer for all dimensions and all contexts, or give an index up to ≃ that has no literal index with the same values, or two classes that force incompatible choices.
2. **Existence alone.** Does every index up to ≃ have *some* literal index with the same values, with no invariance asked? For example: do there exist heads H₁, H₂ and raw instances with one source value such that every raw instance of the first has its source in a J-class different from every raw instance of the second?
3. **If 1 fails.** What is the largest relation between ∼ and J-equivalence for which 1 holds? In particular, does it hold for ∼ restricted to indexes in which every head is applied only to arguments whose faces are variables of D?
4. *Fallback.* Questions 1 and 2 for contexts D of dimension at most 3.
