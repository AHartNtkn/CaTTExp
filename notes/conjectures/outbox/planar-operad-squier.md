# Homotopical Squier theorem for planar ∞-operads

## Setting and notation

All operads below are **planar**: non-symmetric, coloured and single-output. An operation has a list of input colours x₁ … xₙ, with n ≥ 0, and one output colour y.

- **Planar ∞-operads.** Use any standard model, for example dendroidal sets over planar trees, or algebras over the planar-tree monad in spaces. Write O(x⃗; y) for the space of operations.
- **Free planar ∞-operad.** A *signature* is a set of colours together with, for each arity (x⃗; y), a space G(x⃗; y) of generators. The free planar ∞-operad F(G) has operations
  F(G)(x⃗; y) ≃ ∐_{T} ∏_{v ∈ T} G(in(v); out(v)),
  where the coproduct runs over planar trees T with leaves x⃗ and root y. There are no homotopy quotients, since planar trees have no non-trivial automorphisms. In particular, if G is discrete then F(G) is discrete, and its operations are planar trees labelled by generators.
- **Adjoining a path.** Let O be a planar ∞-operad and a, b ∈ O(x⃗; y). *Adjoining a path from a to b* is the homotopy pushout of planar ∞-operads
  O ←[a,b]− F(two parallel generators) −→ F(one generator).
  Iterating, one may also adjoin a path between two parallel paths, and so on. This is attaching invertible cells of every dimension.
- **Presentation.** A *presentation* is a list of generators. These are the 1-generators, with colours, and then invertible k-generators for k ≥ 2, each attached along a parallel pair of (k−1)-cells of what has been built so far. It is the planar-operad analogue of an (ω,1)-polygraph. It presents a planar ∞-operad O⟨Π⟩.
- **Rewriting.** Suppose the 2-generators are all between operations of F(1-generators), with each one oriented as a rule l → r between planar trees. The leaves of l and of r match by position, so the rules are linear. Then the usual notions of planar (linear, non-symmetric) term rewriting apply:
  - termination;
  - critical branchings, meaning overlaps of left sides;
  - confluence;
  - Squier's homotopy basis. Its (k+1)-cells correspond to critical k-branchings, as in Kobayashi's and Guiraud–Malbos's polygraphic resolutions.

Known results to cite or adapt:
- Squier's theorem and its higher-dimensional forms for string rewriting and for (ω,1)-polygraphs: Guiraud–Malbos, *Higher-dimensional normalisation strategies for acyclicity*, Adv. Math. 231 (2012).
- Cartesian term rewriting: Malbos–Mimram, *Homological computations for term rewriting systems*, FSCD 2016.
- For monoids, the asphericity of the Squier complex for convergent presentations: Squier, Otto and Kobayashi; Pride; Lafont.

## Questions

**Q1 (main).** Let Π be a presentation of a planar ∞-operad, in the sense above, with invertible generators of all dimensions. Prove that O⟨Π⟩ has discrete operation spaces if and only if the strict free planar (ω,1)-operad on Π is *acyclic*. Acyclic means that each of its spaces of operations is a disjoint union of contractible strict ω-groupoids. Equivalently, every parallel pair of k-cells, for k ≥ 1, is joined by a (k+1)-cell. If the equivalence fails, give the correct comparison between the homotopy-coherent presentation and the strict one, with a counterexample.

**Q2.** As a consequence of Q1, or directly: suppose the 2-generators form a terminating, confluent linear planar rewriting system, and the k-generators for k ≥ 3 are exactly one filler for each critical (k−1)-branching. The fillers are taken in the sense of the polygraphic resolution, so they are critical pairs, then triples, and so on. Prove that O⟨Π⟩ is discrete, with components the normal forms. The most important special case is a system with no critical branchings and no generators of dimension ≥ 3: an orthogonal, terminating linear system.

**Q3 (fallback, only if Q1 and Q2 resist).** Prove Q2 for orthogonal, terminating linear systems.

Here is a suggested route. For each component, consider the cubical set whose vertices are the trees and whose k-cubes are sets of k pairwise disjoint redexes. Show that:
- (a) it computes the operation space of the homotopy pushout;
- (b) it collapses to the normal form along the innermost-leftmost normalisation strategy.
