# Check of the answer to the rotation prompt, question 1 (S125, D33)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request. By hand, argument level, with the finite checks run. Read: `conjectures/answered/rotation-in-iterated-segal-en-analysis-2026-12-23.md` (here "Analysis") and `-braids.md` (here "Braids"), against the prompt `rotation-in-iterated-segal-en.md` and its Known facts as read in `lemma-delta-and-rotation-prompt-check-2026-12-23.md`. The adjoints note (question 2) is not part of this reading. The places to press were:*
- *the equivalence (1) between product representations of the order operad P and reduced m-fold Segal objects;*
- *the sign lemma;*
- *contractibility of the rank choices for a whole simplex;*
- *the coherence of putting in units and of cutting components;*
- *whether the version with varying frames gives a coherent action of SO(m).*

## 0. Verdict

- **Question 1 is answered, at argument level, and I found no error.**
  - The single equivalences w^*X ≃ X for w in W_m^+ come from a finite change of linear tests (§3 of Analysis). Their only inputs are restrictions of X to grids and slices, products, units and Segal maps.
  - The coherent form is an action of a simplicial group model of SO(m) (§4).
- **(1) holds at the level given.** It is a combinatorial form of Dunn–Lurie additivity, with P in place of the little cubes. Two independent cross-checks agree:
  - the Euler characteristics of the nerves of P(n) agree with those of configuration spaces, by my own computation (§5);
  - the form of P in Braids §1 is the sign-vector model of the complement of a real subspace arrangement, which is known to have the homotopy type of the complement (C-1).
- **The sign lemma holds.** So does the contractibility of the rank choices for a whole simplex.
- **The coherence of units and cuts is described, not proved in every detail.** The rules given are consistent, and I found no square that fails to commute. It is a long verification that is only sketched (G-1).
- **The coherent action holds as an argument,** but it is not combinatorial in the sense the prompt asked for. It uses continuous real rows, piecewise rational matrices with positivity tested on the real simplex, and hypersheaves on simplices (G-2). The single turns in §3, which question 2 needs, do not use any of this.
- **It agrees with every Known fact.** Each quarter turn moves P(2) ≃ S¹ by exactly a quarter, the same for every pair (the script). So four turns are one full loop, the full twist of Known 5, and nothing fills it, as Known 5 requires. Quarter turns generate W_m^+ (Known 6). For m = 2, Braids gives the asphericity of the arity spaces asked for in Known 7.
- **The check script passes**: "Binary turn, tensor comparison, both actions through six pairs, 5316 block refinements passed."

## 1. The order operad and (1)

**P is an operad.**
- Substitution uses the inner orders within a fibre and the outer orders between fibres. It is transitive in each axis: a <_k b across fibres and b <_k c inside one gives f(a) <_k f(b) = f(c). It separates every pair and is associative.
- P(2) is the poset of non-zero sign vectors in {+, −, 0}^m, ordered by refining zeros. That is the face poset of the boundary of the cross-polytope, so P(2) ≃ S^{m−1}.

**From representations to Segal objects.** X on a grid is the product of the letters over its cells. An active map of grids sends cells to blocks of cells.
- The direct strict rank comparisons **contain** the substituted ones: a strict comparison between two blocks holds between all their members. Where substitution gives no comparison, because the outer letters tie in that axis, the direct ranks may still compare.
- P is read through groupoid completion, so these inclusions are invertible.
- The interval resolution makes this strict. Its retraction (substitute the successive steps) is a functor in each degree, with a natural inequality to the identity. So the inclusion of the ordinary nerve is a degreewise equivalence.

This holds.

**From Segal objects to representations (§2).** An operation is evaluated by choosing ranks, which embed its letters in a grid, then taking X of the active map with units in the unoccupied cells.
- In each axis the choices are total preorders that strictly extend the given order. Distinct cells are automatic, since every pair is strictly separated in some axis.
- A coarsening is legal only if the required comparisons stay strict. It changes the evaluation by unit laws only, so it is invertible.
- For composites, the children of all parents with the same k-rank share one block. The rule "order by the rank of the parent, then extend the union of the sibling orders" gives exactly the legal choices.
- Children of different parents land in different cells, because their parents are strictly separated in some axis.
- The two composites are identified with the identity naturally: by the inverse rectangles on one side, and on the other by inclusion of the specified orders into the direct ones, which is monotone under substitution.

**The rank map.** A map d of edge ordinals corresponds to the active vertex map j ↦ #{e | d(e) ≤ j}. It sends 0 to 0 and n to the number of edges, so it is active. Empty blocks give the units. This is right, and the distinction between zero edges and one edge is respected.

**Reduced.** P(∅) and P(1) are points, and units go into unoccupied cells. This matches X(…, [0], …) ≃ ⊤.

## 2. The sign lemma and the rank choices

**Sign lemma.** The feasible full sign records of a finite list of homogeneous linear tests, with some strict signs required and some equalities imposed, are the cells of the arrangement of the test hyperplanes inside a convex region: an open cone intersected with a linear subspace. Their poset has a contractible nerve.

The inductive proof given is right. The step "fill every zero where w has a sign with that sign" is the record at p + εw for a small ε, so it is feasible and monotone.

- **C-1.** A shorter proof: the poset is the face poset of the decomposition of a convex set into the relatively open cells of a hyperplane arrangement, so its nerve is the convex set up to homotopy. For the form of P in Braids §1, pairs (or m-tuples) of total preorders with no simultaneous tie, the nerve is the sign-vector model of the complement of the subspace arrangement {p_a = p_b} in (ℝ^m)^n. That this model has the homotopy type of the complement is Björner–Ziegler, *Combinatorial stratification of complex arrangements*, J. AMS 5 (1992), which treats these real s^{(d)}-arrangements. So P(n) ≃ Conf_n(ℝ^m), which is what (1) and additivity together predict. The answer does not need this, but the note may cite it as a check.

**A whole simplex at once (§2).** Choices are made from the root backwards.
- *Transport.* Coarsening the later ranks keeps every earlier choice legal: a composite of a weakly monotone map with a surjection of occupied ranks is weakly monotone. So forgetting the first level is a cocartesian fibration.
- *Fibres.* Each fibre is a product of posets of total preorders that strictly extend a finite strict order. These are contractible by the sign lemma, applied to differences of formal scalars.
- *Varying orders.* When the successive orders vary, the transport goes the other way, by relaxing requirements.

Quillen A then gives the degreewise equivalence, also with isomorphisms of strings. This holds.

## 3. Units and cuts

**Units.** The rule indexes by pairs (time, output cell). For each cell it uses the string of its inverse rectangles, empty ones included. Products assemble the strings, and Segal maps compare each rectangle with the product. All the comparisons are restrictions along inclusions of rectangles, which compose literally, so they form a strict diagram of equivalences. I found no case where they fail to compose.

**Cuts.** At a cut, the inverse rectangles of the new roots partition each earlier grid. Inside each rectangle the compressed grid is inserted by the increasing injections of the occupied ranks.
- The answer notes that projection need not commute on spare ranks when ranks coarsen. It repairs this by pulling back the root rectangles of the **last** grid along the whole chain. These are disjoint, contain the occupied ranks, and inverse images are transitive, so projections commute on whole rectangles.
- Nested and skipped cuts agree by transitivity of inverse image.

**G-1, a sketch.** This is a description of a strict diagram, and checking it in full means checking every face and degeneracy of every flag. The rules are consistent, but the full check is left to the reader. Nothing in it depends on X: it is a statement about the indexing category alone. So it is the kind of claim a finite computation can test on small grids, for example all strings of length ≤ 3 on grids up to 3 × 3, and that would be a useful addition to the script.

## 4. The turns and the coherent action

**One quarter turn (§3).** Q is the operad of sets of signed tests in the bases (x, y), (x+y, y), (x+y, −x), (y, −x). Each test set is consistent and separates every pair in each basis. Each reading π_i : Q → P, in the coordinates of basis i, is an equivalence, by full sign records, the sign lemma and Quillen A twice.

The point the answer makes, that a span of equivalences alone could be any automorphism, is answered as follows:
- π₃ = r ∘ π₀ **literally**, because reading by y and by −x is the swap with one reversal. So a homotopy π₀ ≃ π₃ gives id ≃ r on P.
- That homotopy is the composite of three inequality zigzags. Between consecutive bases the unchanged test, together with the two changing tests where they agree, gives the coordinatewise intersection of the two readings. This is separating, transitive and operadic.
- The suboperad on which the intersection separates contains every full record. On a pair tied in the unchanged test, the two changing tests differ by that test, so they have the same sign.

This holds. The script confirms on all sign records of one pair that each step stays in P(2) ≃ the 8-cycle and that the turn is −2 steps of 8, a quarter, for every direction.

**The full twist.** Four translates give −8 steps, one loop of P(2) ≃ S¹. On a binary operation this is the full twist β^{±2}, and it is not filled, as Known 5 says it must not be. The half turn acts on k-ary operations as the rotation by π of the cells of Braids §1, which on the pure braid group is conjugation by the half twist. This matches Known 7. Braids §3 fixes its sign by a stated convention.

**The coherent action (§4).**
- The simplicial group of piecewise rational matrices of positive determinant is a model of GL⁺(m) ≃ SO(m). The approximation argument with collars is standard and right.
- Qvar is the presheaf of continuous test systems. On germs it maps by an equivalence to constant Q, through the join with the evaluation at a point, which is legal because strictness is an open condition.
- After hypersheafification on each simplex, its sections are constant Q, since a simplex is contractible and locally contractible. The matrix group acts levelwise, and realisation gives an action of |G| ≃ SO(m) on Q ≃ P, so on representations, and by (1) on Segal objects. The constant signed permutations act as W_m^+. The paths along the three elementary changes project to the quarter turn.

This holds as an argument.

- **G-2, scope.** The prompt asked for "a combinatorial model of the group SO(m)". §4 uses real parameters: continuous rows, positivity on the real simplex, and hypersheaves of spaces on simplices. That is legitimate mathematics and gives the coherent action. It is not a construction internal to (Δ^op)^m, and it is not the kind of thing the kernel can state. For the project, the single turns of §3 are what Proposition H₁ (adjoints) needs: r² = ρ_{1,2}. They are internal, apart from contractible choices on the indexing side. Whether the coherent form can be made combinatorial is a follow-up question. It should be asked only if the coherent form is needed, and it is low priority.

## 5. Independent checks

- `rotation-in-iterated-segal-en-check.py` passes (output above).
- **The Euler characteristic of the nerve of P(n), computed from the definition** (m strict partial orders, jointly separating, ordered by inclusion), with a throwaway script:

  | n, m | elements | χ(nerve P(n)) | χ(Conf_n(ℝ^m)) |
  |---|---|---|---|
  | 2, 2 | 8 | 0 | 0 |
  | 2, 3 | 26 | 2 | 2 |
  | 3, 2 | 240 | 0 | 0 |
  | 3, 3 | 5910 | 6 | 6 |

  The last column is ∏_{j<n} (1 + j(−1)^{m−1}). This agrees with P(n) ≃ Conf_n(ℝ^m) (C-1). As P(2) ≃ S^{m−1} shows, a wrong definition of P, for example one asking every axis to separate, would already fail at n = 2.

## 6. Open items

None is new. The adjoints note (question 2) is still to be read, as is G-1 as a finite test if wanted. The owner is "Extend classifiers and fibration colimits".
