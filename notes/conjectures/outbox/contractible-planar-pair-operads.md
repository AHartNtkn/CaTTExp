# Algebras over contractible operads of planar pasting shapes are monoidal (∞,ω)-categories with a module

## Setting

*Pairs.* Let Or be the ∞-category of oriented categories (Gepner–Heine, arXiv:2510.10504). It is presentable, and tensored over (Cat_∞, ×) by a functor C ⊠ J that preserves colimits in each variable. A **pair** consists of:
- a monoidal ∞-category 𝓜;
- a left 𝓜-module 𝓔 in Or;
- an equivalence of 𝓜-modules between the underlying ∞-category of 𝓔 and 𝓜.

Pairs form a presentable ∞-category Pair. This is because monoidal ∞-categories are the associative algebras in Cat_∞, modules over them in Or form a presentable ∞-category (Lurie, Higher Algebra §§3.2.3, 4.2.3), and Pair is a fibre product of these along accessible limit-preserving functors (HTT 5.5.3.18). Pair is presented by a combinatorial simplicial model category 𝓜_pair (HTT A.3.7.6).

*Planar contexts.* A *planar context* Π is a finite list of typed entries of three kinds:
- objects;
- multimaps (x₁, …, x_n ▸ y) between objects, with n ≥ 0;
- directed cells between parallel composites of earlier entries.

The composites are formed by the operadic composition and by the *slot action*. The slot action inserts a directed cell α into position i of a multimap, giving ⟪L, α, R⟫. P_Π is the free pair on Π, a finite cell complex in 𝓜_pair. A *coherence over Π* is a cell p of P_Π between two composites s̄, ū that is unique up to contractible choice with that boundary. Here "s and u are parallel, and the space of cells between their images in P_Π is contractible" is the side condition.

*The operad.* Let 𝒪 be the (coloured, ∞-) operad whose operations of a given shape are the formal coherence cells over planar contexts with their boundary data, and whose composition is substitution of contexts. An 𝒪-algebra in a fixed ∞-category of oriented categories is a structure X with:
- for each coherence over Π and each substitution τ of Π into X, a cell k[τ] in X with the image boundary;
- strict compatibility with substitution.

𝒪 is *contractible relative to the free pairs*. For each Π and each pair of parallel composites with contractible cell space in P_Π, the space of operations with that boundary is contractible. The coherence case one dimension up joins any two operations with equal boundary.

This is the planar-pair analogue of a contractible globular operad. For those, algebras are weak ω-categories (Batanin; Leinster), and the type theory CaTT gives such algebras (Benjamin–Finster–Mimram).

## Questions

1. **(Main.)** Let X be an algebra, in oriented categories, over a contractible operad 𝒪 of planar pasting shapes as above. That is, X has operations for all coherences over planar contexts with directed cells, compatibly with substitution. Prove or refute: X underlies a pair (𝓜, 𝓔), unique up to contractible choice, such that the following hold.
   - (a) 𝓜's tensor of objects and multimaps, and 𝓔's left action on directed cells, are given by X's operations.
   - (b) For every planar context Π and substitution τ, the induced map P_Π → (𝓜, 𝓔) sends each coherence cell p to a cell joined to the operation k[τ] by an invertible cell, relative to its boundary.

   Equivalently: is there a model structure, or a presentation of Pair, in which 𝒪 is a cofibrant replacement of the operad whose algebras are strict pairs, so that the ∞-category of 𝒪-algebras is equivalent to Pair? A general rectification theorem of Berger–Moerdijk type for operads coloured by planar pasting shapes with directed cells would answer this.
2. The same question with only the *undirected* data: a planar ∞-multicategory whose multimaps compose with coherences over contexts without directed cells. When is it representable, so that it is a monoidal ∞-category?
3. (Fallback.) The truncation to (2,1): bicategories with a monoidal structure and a module of directed 2-cells, from coherence operations over planar contexts of dimension ≤ 2.
