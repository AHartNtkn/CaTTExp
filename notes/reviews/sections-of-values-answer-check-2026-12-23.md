# Reading: the answer on literal representatives of indexes, and what it gives for the kernel

*2026-12-23, thread "Settle what the surface may identify". This reads `conjectures/outbox/sections-of-values-analysis.md`, `sections-of-values-criterion.md` and `sections-of-values-check.py` (commit 39c7afab), on paper, and runs the script. §4 is new work. It was read independently, and it holds with precisions P-1 to P-3, which are written in below (`sections-of-values-kernel-reading-2026-12-23.md`).*

## 1. The obstruction in plain CaTT: holds

The index has one 4-variable z : b → d. Its faces b and d are raw 3-cells whose 2-sources have one value, O(X, E) ; O(Y, H), and whose 2-targets have one value, W(X, E) ; W(Y, H).

The invariant is the count I on raw 2-cells: +c(t U) at an exposed O(U, V) of values (X, E), and −c(s U) at one of values (Y, H). Then Δ(T) = I(s T) − I(t T) equals N([T]), the number of L-atoms in the value. I checked each step:
- **The counts are 0 for b and 1 for d.** The faces of b meet at p·(q·k), so I(s b) = c(p·(q·k)) − c(p·(q·k)) = 0. In d the tested arrows are (p·q)·k and p·(q·k), so I(s d) = 1. Both targets contain only W, so they count 0.
- **The substitution lemma.** Over one pasting context P, an exposed F or G lies in the image of a 2-variable of P. Arrows of D′ go weakly forward, so no point of P lies over 1 (for F) or over 2 (for G). The tested arrows are therefore trees around the same substituted arrow list, and the tests agree. This is the right form of the "one pasting context" argument of the two earlier readings of Lemma N.
- **The induction for Δ = N.** It covers trivial coherences, word operations (computed through a binary bracketing and the lemma), heads B, L, R even when retyped, and arbitrary wrappings of arguments.
- **Precision S-1.** The restriction to raw T "whose only top atoms are of the classes b, l, h" is justified for every representative of [b] or [d] by the survival of top-dimensional occurrences, proved in the criterion note §1. Cite it there.

## 2. The criterion and dimension three: hold

- **Exactness of R_v.** It is a direct induction both ways. The closure rule uses no n-dimensional raw term as input, by the arity bound, which is argued correctly.
- **The weight bound.** At most 2k − 1 nodes. It is right, and it uses the same survival fact.
- **Through dimension three.** Every 2-value has a raw representative at any prescribed raw arrow faces, because any two raw arrows of one value are joined by a 2-cell of value 1, by (ii) over the path of their letters. That gives the result.
- **Precision S-2.** The criterion is stated for CaTT fullness. Its proofs use the coherence rule only through "a pasting context P with parallel ends a, b that the rule accepts". So the criterion holds for any coherence rule over pasting contexts, and in particular for the side condition of T.

## 3. The script

`python3 notes/conjectures/outbox/sections-of-values-check.py` prints:

> CaTT typing, both boundary values, literal seams and differences 0 and 1 verified.

I read it first. It builds D, α, X, Y and the three comparison heads with `tools/catt.py`, and checks their typing. It also checks that the faces of b and d have equal types and equal lists of exposed atoms, that b's seams are literally equal while d's are (p·q)·k and p·(q·k), and that the differences are 0 and 1. So it checks the displayed instances. The universal claim rests on §1.

## 4. The kernel T (read)

- **P-1. Pure terms of T are CaTT terms, and T has no head that CaTT lacks.** The coherence clause of the side condition is CaTT fullness plus ⟦s⟧ = ⟦t⟧. The operation clause ⟦s⟧ = ∂⁻τ forces s onto the source boundary, as CaTT's operation rule does. So the count of §1 covers every head of T, and no extra head of T can create a representative. K-3 then reduces to two checks: that ΣO, ΣB, ΣL and ΣR are terms of T, and that the suspended count holds. It also shows that dimension 5 is sharp. T drops only the horizontal 2-head, and ΣO is the first head of that kind that it keeps.

- **K-1. T has no pure 2-dimensional head.**
  - *Operations.* A 2-dimensional operation needs a top cell of dimension 2 in the free Gray-enriched category. When the context has 2-cells in two columns, the total cell of their Gray tensor has dimension at least 3. So the operation is refused, and `horizontal_refused` in `rocq/Core/UnbiasedExamples.v` is one instance. Otherwise the context is linear, and the operation is a word (S135).
  - *Coherences.* A 2-dimensional coherence has 1-cell ends with equal strict values. These are paths over its context, so it is trivial by (ii).
- **K-2. Every index of T whose variables have dimension at most 4 has a literal member.**
  - The dimension-three argument of §2 goes one level up. It needs any two pure raw 2-cells of one value to be joined by a 3-cell of value 1.
  - By K-1, such 2-cells are words over generators and cells of value 1. A cell of value 1 has only arrows as letters, since its trivial coherences have path contexts. Three kinds of move join two such words:
    1. word laws, over contexts in which compound faces are variables, whiskered by the rest of the word;
    2. changes in one column, carried by whiskers, as γ ∗₁ g joins α ∗₁ g and α′ ∗₁ g;
    3. moving a cell τ of value 1 past a generator in another column. This is a coherence over a context with τ's letters in one column and the generator, with its compound faces as variables, in the next. There its ends have one value, so it is trivial by (ii). T accepts it, since the strict values agree.
  - The obstruction of reading 1 of Lemma N needs a 2-head, and T has none.
- **K-3. In dimension 5 it fails.**
  - Suspend the obstruction of §1. D becomes ΣD with two objects N and S. O becomes the composite of two 3-cells side by side along an arrow, which T accepts and which is a head (`horizontal_filler`).
  - B, L, R become coherences at equal values in the strict hom 𝔉(N, S), so T accepts them, and they are not trivial by (ii).
  - B, L, R suspended have the single-factor strict hom ν(λΘ) as decision device, so ⟦ΣO⟧ = ⟦ΣW⟧ there.
  - The count I moves up one dimension (P-2):
    1. ΣD′ has no arrow S → N, so cells over 1_N or 1_S have no generators. Only one column of a pasting context lies over N → S. Head atoms at identities in the other columns count 0, and they cannot survive into a representative of [Σb] or [Σd].
    2. Units become 2-cells of value 1 and arrows such as 1_N · xᵢ. The count c(m) still works: those leaves are ignored, and subtrees are nested or disjoint.
    3. "Weakly forward" now holds by the values xᵢ. So "no object of P maps to 1" becomes "no arrow of the column has value x₁".
  - So no index of T with a 5-variable z : Σb → Σd has a literal member.
- **K-4. The criterion applies to T** by S-2. Through dimension 4 the construction of K-2 computes nf Θ directly. Above dimension 4 the elaborator searches the relations of the criterion, starting from the member that Lemma N_J gives.

## 5. What this changes for a user of the surface

- **Every index with variables of dimension at most 4 is put in normal form.** Equivalent indexes then get one limit, with nothing to write. This covers all indexes in the chapters so far.
- *Corrected 2026-12-30: such an index is not refused. The elaborator falls back to insertion through F≡ (`spec/10-surface.md` §10.2). What follows describes where that happens.* **From dimension 5 an index can lack a normal form.** This happens only when a boundary needs a comparison inside a non-linear 3-head, such as two 3-cells side by side along an arrow, next to a cell with a compound face. The user then writes that comparison cell, which is the head applied to the cell between its arguments.
- The refusal is sound, and it names the head.
