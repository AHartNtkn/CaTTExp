# Homotopical Squier theorem for planar ∞-operads

## Setting and notation

All operads below are **planar**: non-symmetric, coloured and single-output. An operation has a list of input colours x₁ … xₙ, with n ≥ 0, and one output colour y.

- **Planar ∞-operads.** Use any standard model, for example dendroidal sets over planar trees, or algebras over the planar-tree monad in spaces. Write O(x⃗; y) for the space of operations.
- **Free planar ∞-operad.** A *signature* is a set of colours together with, for each arity (x⃗; y), a space G(x⃗; y) of generators. The free planar ∞-operad F(G) has operations
  F(G)(x⃗; y) ≃ ∐_{T} ∏_{v ∈ T} G(in(v); out(v)),
  where the coproduct runs over planar trees T with leaves x⃗ and root y. There are no homotopy quotients, since planar trees have no non-trivial automorphisms. In particular, if G is discrete then F(G) is discrete, and its operations are planar trees labelled by generators.
- **Attaching cells.** Let O be a planar ∞-operad. *Attaching an invertible k-cell* at arity (x⃗; y), along a map of the sphere S^{k−1} into O(x⃗; y), is the homotopy pushout along F(S^{k−1}) → F(D^k), where both are concentrated at that arity. For k = 1 this adjoins a path between two operations.
- **Presentation.** A *presentation* Π is syntactic: 1-generators (operations with colours), and then invertible k-generators for k ≥ 2. Each k-generator has a boundary given by a pair of parallel *formal* (k−1)-composites of earlier generators, built with operadic composition, vertical composition, whiskering and units. It is the planar-operad analogue of an (ω,1)-polygraph (Kobayashi, JPAA 65 (1990); Guiraud–Malbos). The formal composites have a coherent interpretation in any planar ∞-operad, unique up to contractible choice. So Π presents a planar ∞-operad O⟨Π⟩, by iterated cell attachment.
- **Rewriting.** Suppose the 2-generators are all between operations of F(1-generators), with each one oriented as a rule l → r between planar trees. The leaves of l and of r match by position, so the rules are linear. Then the usual notions of planar (linear, non-symmetric) term rewriting apply:
  - termination;
  - critical branchings, meaning overlaps of left sides;
  - confluence;
  - Squier's homotopy basis. Its (k+1)-cells correspond to critical k-branchings, as in Kobayashi's and Guiraud–Malbos's polygraphic resolutions.

Known results to cite or adapt:
- Squier's theorem and its higher-dimensional forms for string rewriting and for (ω,1)-polygraphs: Guiraud–Malbos, *Higher-dimensional normalisation strategies for acyclicity*, Adv. Math. 231 (2012).
- Cartesian term rewriting: Malbos–Mimram, *Homological computations for term rewriting systems*, FSCD 2016.
- For monoids, the asphericity of the Squier complex for convergent presentations: Squier, Otto and Kobayashi; Pride; Lafont.
- **The category case in the ∞-setting.** arXiv:2608.02529 (*Rewriting and presentations of quasicategories*) shows the following. If a category C has a presentation by a convergent rewrite system, then the (∞,1)-category it presents, as a homotopy-coherent presentation, has an Anick–Groves–Squier presentation whose generators are some of the critical branchings. The proof reads K. Brown's simplicial argument in the Joyal model structure. With no critical branchings, it gives that the presented (∞,1)-category is C, which is discrete. The questions below ask for the planar-operad version, where rules apply inside trees and disjoint rewrites commute through operadic composition instead of through composition in a category.

## Questions

**Q1 (main).** Let Π be a presentation as above, with invertible generators of all dimensions. Call the strict free planar (ω,1)-operad on Π *acyclic* if every parallel pair of k-cells, for k ≥ 2, is joined by a (k+1)-cell. Equivalently, its operation ω-groupoids are disjoint unions of contractible ones.

Prove: if it is acyclic, then O⟨Π⟩ has discrete operation spaces, with the same π₀. Prove the converse too, or give a counterexample.

Hint: for ω-groupoid presentations the analogous equivalence holds even though strict ω-groupoids do not model all homotopy types. Free strict ω-groupoids are free crossed complexes (Brown–Higgins), which compute π₁ and the chains of the universal cover, and these detect contractibility by Whitehead's theorem. The open part is the operadic (directed, level-1) case, where group-completion shortcuts fail: by McDuff, every connected space is BM for some discrete monoid M.

**Q2.** As a consequence of Q1, or directly: suppose the 2-generators form a terminating, confluent linear planar rewriting system, and the k-generators for k ≥ 3 are exactly one filler for each critical (k−1)-branching. The fillers are taken in the sense of the polygraphic resolution, so they are critical pairs, then triples, and so on. Prove that O⟨Π⟩ is discrete, with components the normal forms. The most important special case is a system with no critical branchings and no generators of dimension ≥ 3: an orthogonal, terminating linear system.

**Q3 (fallback, only if Q1 and Q2 resist).** Prove Q2 for orthogonal, terminating linear systems.

Here is a suggested route. For each component, consider the cubical set whose vertices are the trees and whose k-cubes are sets of k pairwise disjoint redexes. Show that:
- (a) it computes the operation space of the homotopy pushout;
- (b) it collapses to the normal form along the innermost-leftmost normalisation strategy.
