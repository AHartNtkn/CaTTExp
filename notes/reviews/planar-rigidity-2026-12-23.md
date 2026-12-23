# Rigidity of planar pasting contexts (ledger S105 (i))

*2026-12-23, thread "Settle chapter 8's multimap judgment", asked by "Rewrite the kernel summary sheet" for `notes/coherence-without-display.md` §3. Argument level, not formalized.*

**Claim.** Let T and T′ be planar pasting contexts (spec ch. 8 §8.1) with no cells of type ≡. Let φ be a bijection of their variables that preserves types, and with them sources, targets, the order of inputs and gap indices. Then φ is determined, and T′ is T with its entries renamed and listed in another well-formed order. In particular, an automorphism of T is the identity.

*Proof, by induction from the root.*
1. *Root.* With no vertex, T is one object. Otherwise the root is the one edge that is no multimap's input. φ preserves "occurs as an input in some type", so it sends the root of T to the root of T′.
2. *The root vertex.* Each edge is the output of at most one vertex. So the variables whose type has output z are exactly the cells of Θ_v for the vertex v that produces z: its multimaps (X⃗ ▸ z), and the cells above them in gap g_v. φ maps this set onto Θ′_v′ and preserves types. Read Θ_v as a globular pasting context in the hom (X⃗ ▸ z), with the multimaps as its 0-cells. Then φ restricted to Θ_v is an isomorphism of globular pasting contexts, and globular rigidity (proved in Rocq for S105) makes it unique. This step settles parallel multimaps f, f′ : (x ▸ y) at one vertex: α : f ⇒ f′ fixes which is which.
3. *Inputs.* For f in Θ_v, the type of φ(f) is (φX₁, …, φXₙ ▸ φz), and it is also the type of the image cell, whose inputs are X′₁, …, X′ₙ. So φX_i = X′_i. Each X_i is a leaf or the root of the subtree above it. These subtrees are disjoint, since every edge is used once. Apply the induction to each.
4. Every variable is an edge or a cell of some Θ_v. ∎

*Shapes in gaps* change nothing: the gap is part of each cell's type, and the cells of one vertex stand in one gap of one hom, so step 2 is globular. *Vertices without inputs* (Θ_v over ( ▸ y)) end a branch, and step 2 covers their cells. *⊤ as an input* is a constant, so φ does not move it.

*Where rigidity fails:* exactly the cases the definition excludes.
- An edge used twice, as in f ; f. Swapping the two uses is an automorphism.
- An uncontracted cell of type ≡.
- Two unused objects of the same type.

**Consequence.** Contracting to a planar tree can be a judgment, like ⊢ps. Two lists that both contract all cells of type ≡ to planar trees give the same tree and the same κ, up to the unique renaming. The proof is that of Proposition 1 of `decidability-new-kernel-check-2026-12-23.md`, as corrected there (the two lists can contract different cells, and joining repairs this), with this lemma in place of globular rigidity. The correction carries over to planar contexts ([check](contraction-without-display-check-2026-12-23.md), §3).
