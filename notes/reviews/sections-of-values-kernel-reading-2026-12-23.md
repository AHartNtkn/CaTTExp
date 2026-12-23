# Independent reading of §4 of `sections-of-values-answer-check-2026-12-23.md` (literal members of indexes in T)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 4008). By hand, argument level, against the sheet's rule SC (`spec/kernel-summary.md`, *operation* and *coherence*, with ⟦–⟧ in 𝔉(Δ)), `rocq/Core/UnbiasedExamples.v`, and the CaTT argument of `conjectures/outbox/sections-of-values-analysis.md` and `sections-of-values-criterion.md`. The aim was to break K-1 to K-4.*

## 0. Verdict

**Both claims survive.**
- K-2: every index of T whose variables have dimension ≤ 4 has a literal member.
- K-3: an index with one variable of dimension 5 has none.

I found no counterexample to either. The sketch needs four points written in (P-1 to P-4). The most useful is P-1. For pure terms T is a sub-theory of CaTT, so T has no heads that CaTT lacks. The checks against "T's side condition and T's extra 3-heads" then reduce to two facts:
- the terms of the obstruction are accepted by T;
- the suspended CaTT count holds.

## 1. K-1: no pure 2-dimensional head

- *Operations.* SC accepts s → t over a shape when ⟦s⟧ = ∂⁻τ and ⟦t⟧ = ∂⁺τ, with τ the total cell.
  - If the context has 2-cells in two different columns, the hom of 𝔉 between the end objects contains a Gray tensor of two factors of dimension ≥ 1. So τ has dimension ≥ 3, and no 2-dimensional operation has these ends.
  - If all 2-cells are in one column, the context is linear, and the operation is a word (S135).

  So the Rocq example `horizontal_refused` is one instance of a general fact. The sketch should say it in this general form (P-3).
- *Coherences.* Both ends must use every variable. A 1-cell term can use only variables of dimension ≤ 1, so the context is a path, and equal strict values are equal paths. So the coherence is trivial by (ii).

K-1 holds.

## 2. K-2: dimension ≤ 4

The argument: a 4-variable z : b → d needs b and d to have literally equal 2-faces. Composing b along dimension 2 with 3-cells of value 1 changes its 2-faces to any raw 2-cells of the same values. It does not change its value, and it never looks inside b's 3-heads (interchangers, horizontal composites of 3-cells). So it is enough that any two raw 2-cells of one value are joined by a zigzag of 3-cells of value 1.

I checked this. The key fact the sketch should state is that **every 2-cell of value 1 has only arrows as letters.** Its trivial coherences have path contexts, by the fullness clause above. Given that, the moves are as follows:
1. *Associativity, units and distribution* between generator occurrences. Each is a trivial coherence over a context in which the generators are variables whose faces are variables, sent by σ to their compound faces. Stacks in one column, and a whiskering arrow in a neighbouring column, are pasting contexts.
2. *Changing a cell of value 1 in the same column*, as in α ∗₁ g against α′ ∗₁ g. This is the whiskered γ ∗₁ g, with γ over the path of α's letters.
3. *Moving a cell τ of value 1 past a generator ε in another column*, as in (τ ∗₀ e) ; (m′ ∗₀ ε) against (m ∗₀ ε) ; (τ ∗₀ e′). This is a coherence over the context made of τ's letters in one column and ε, with variable faces, in the next. Its ends have equal Gray values, since τ has value 1, so T accepts it, and it is trivial by (ii).

Non-pure atoms and earlier index variables act as variables. T's acceptance agrees with V on words, because the word laws hold in 𝔉 and interchange holds in neither.

K-2 holds. *Write in (P-3):* the fact about letters of value-1 2-cells, the general K-1, and the three kinds of moves. As the sketch says, the result gives a member of each class. nf is still the least member, which K-4 uses.

## 3. K-3: dimension 5

**P-1. T ⊆ CaTT for pure terms.** SC's coherence clause asks that both ends use every variable, which is CaTT fullness, and in addition that ⟦s⟧ = ⟦t⟧. Its operation clause asks for ⟦s⟧ = ∂⁻τ, which forces s to use exactly the source boundary of the context, as CaTT's operation rule does. So every pure T-term over a literal prefix is a CaTT term. There are no "extra 3-heads": T's heads are a subset of CaTT's. So the CaTT count, whose induction covers *all* heads by the substitution lemma, applies to every T-raw 4-cell, and nothing about T's side condition can create a new representative. What has to be checked is only:
- *The obstruction's terms are T-terms.*
  - ΣO, the horizontal composite of two 3-cells along an arrow, is an operation of T (`horizontal_typed`, value a filler).
  - ΣB, ΣL and ΣR are coherences of T. Their contexts are suspensions, so the hom 𝔉(N, S) is a single factor ν(λΘ), a strict ω-category, and there ⟦ΣO(x, a)⟧ = ⟦ΣW(x, a)⟧ by strict interchange.
  - They are not trivial by (ii), since ΣO is a head atom of V (`horizontal_filler`).
  - Both ends use every variable.

  So b and d suspend.
- *The suspended count.* See P-2.

**P-2. The suspended count holds. The sketch should add three facts.**
1. *Cells over identities carry no generator.* ΣD′ has no arrow S → N, so a term whose 0-faces are N, N (or S, S) has no subterm in Hom(N, S). So in a pasting context P mapping into ΣD′, exactly one column lies over N → S, and the others carry generator-free cells. Some of those may be head atoms at identity arguments. These are whiskered onto the main column, and they contribute 0 to I. They cannot occur in any representative of [Σb] or [Σd], by survival of top atoms.
2. *Units become cells of value 1.* In D a unit is an identity arrow with an empty path. In Hom(N, S), the analogues are the 2-cells of value 1 between raw arrows of one value x_i, and raw arrows such as 1_N · x_i. The test c(m) on a 2-cell m of value ΣpΣqΣk still works. Leaves of value 1 are ignored, subtrees are nested or disjoint, and subterms of value pq and qk exclude each other.
3. *"Weakly forward" becomes a statement about values.* The arrows of the main column of P map to raw arrows of values x_i, in weakly increasing order. Every raw 2-cell of ΣD′ goes from x_i to x_j with i ≤ j, since its generators do and the cells of value 1 keep the value. So the lemma's "no object maps to 1" reads "no arrow of the column maps to a value x₁", and the rest of the substitution lemma is as in CaTT.

With these, Δ(T) = N([T]) holds for raw T-cells of dimension 5 whose top atoms are of the classes Σb, Σl and Σh. Then N([Σb]) = 0 ≠ 1 = N([Σd]). K-3 holds.

**A remark.** P-1 also explains why dimension 4 is safe in T and not in CaTT. The only CaTT head that T removes in low dimension is the 2-dimensional horizontal composite, and the CaTT obstruction needs exactly that head. By suspension, the first head that T keeps of this kind is ΣO, in dimension 3, so the first failure is in dimension 5. Dimension 5 is therefore sharp, given K-2.

## 4. K-4

This holds:
- The criterion applies to T, by S-2 and P-1.
- K-2 gives a member through dimension 4, and nf is then the least member (F-1 of `sections-of-values-prompt-reading-2026-12-23.md`).
- Above dimension 4, the search starts from a member when one is known, for example from Lemma N_J.

## 5. Items

| Item | Owner |
|---|---|
| P-1: state T ⊆ CaTT for pure terms, and that this reduces K-3 to the acceptance of ΣO, ΣB, ΣL, ΣR and the suspended count | "Settle what the surface may identify" |
| P-2: the three facts for the suspended count (cells over identities, units as cells of value 1, forwardness by values) | the same |
| P-3: K-1 in general form (two columns of 2-cells give a total cell of dimension ≥ 3); in K-2, the letters of value-1 2-cells and the three moves | the same |
| P-4: none beyond these; §4 can be marked read once they are written in | the same |
