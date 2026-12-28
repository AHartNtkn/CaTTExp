# The presentation of C for lists of inputs and cells in every gap

*2026-12-28, ledger S153 (a). Thread "Prove the kernel sound in Rocq". By hand, argument level, **unread**. It extends `diagram-models.md` and Theorem L (`models-comparison-extensions.md` §B.3) from maps with one input and cells on one side to multimaps (X₁, …, Xₙ ▸ Z) and cells in any gap. It proves the assumption O1 of `conjectures/outbox/complete-rocq-formalization.md`, and the part of O2 on functoriality, restriction and faces.*

## 0. Outcome

**The extension holds, and nothing in it fails.** One presheaf Y of Kan complexes holds the objects of C, the multimaps, and the cells in every gap. Its site has a planar tree for each planar pasting context.

| Statement | Where |
|---|---|
| The free monoidal category on a labelled planar tree is an ordinary category, with an explicit formula for its homs | Theorem 1 |
| The site Ω^or, the model category 𝓜_pl, and the object Y_D of a monoidal ∞-category D | §3 |
| Representables are discrete and fibrant, spine inclusions are equivalences, Y_D is local | Theorem 2 |
| O1: the sets of objects, multimaps and cells in gap g, as points of Kan complexes | Corollary 3 |
| A strict-substitution model of (coh) over planar trees, in all gaps | Theorem 4 |
| Diagram shapes: strict restriction, Kan fibrations onto faces, product law, 𝔼 a point | Theorem 5 |

*Why the one-input presentation is not enough.* In a category enriched in (∞,ω)-categories the homs are the cells on one side only. Currying gives an equivalent object for the other gaps, but the residuals are chosen up to equivalence, so it gives no strict substitution. The remedy is to present the tensor itself and not the enrichment: a cell in gap g is a map out of a word with a disk at place g, so all gaps are treated alike.

*Conventions.* As in `diagram-models.md` §1: W_Θ is the closure of Θ under Gray products, and ⊗ is Campion's tensor. W_Θ is gaunt: its isomorphisms are identities once one object is chosen in each isomorphism class. So it is a strict monoidal category. Mon is the ∞-category of monoidal ∞-categories and strong monoidal functors, and Mon_W is Mon under W_Θ.

## 1. What the target has to satisfy

> **Definition.** A *target* is a monoidal ∞-category D with a strong monoidal functor ι : W_Θ → D such that, for all A, B, Z in D and every Θ in Θ, with its presentation as the colimit of its globular spine of disks,
> ```
> (∗)    D(A ⊗ ι(Θ) ⊗ B, Z)  →  lim over the spine of D(A ⊗ ι(Dᵏ) ⊗ B, Z)       is an equivalence.
> ```

**Examples.** (a) C, and D, the coinductively complete categories: Θ is the colimit of its spine there, and ⊗ preserves colimits in each variable. ι is strong monoidal by Campion, Cor. 3.5 and Cor. 3.15. D is a monoidal localisation of C, and the shapes lie in it: they are gaunt and finite-dimensional, so a coinductive equivalence in them is an identity. (b) Fun(J, D) for a target D, with ⊗ taken at each j and ι(w) constant. Maps of diagrams are an end of maps in D, so (∗) is a limit of equivalences. (c) A gluing Gl, when its tensor and its shapes are defined and its shapes are the colimits of their spines, preserved by ⊗. For the marked gluing this is a condition to check there, and this note does not claim it.

## 2. The free monoidal category on a labelled tree

**Labelled trees.** A *labelled tree* T is a finite planar rooted tree, with inputs and a root, in which a vertex v with inputs e₁, …, eₙ and output e (n ≥ 0) has labels w₀, …, wₙ in W_Θ. The label wᵢ stands in gap i. It is to be read as an operation v : w₀ ⊗ e₁ ⊗ w₁ ⊗ … ⊗ eₙ ⊗ wₙ → e. The tree η has one edge and no vertex. A *subtree* S of T has a root edge f and a sequence of leaves, and it contains with each vertex all inputs of it. It is determined by its root and its leaves. Its labels, multiplied in the planar order, give a word
```
g_S(0) , l₁ , g_S(1) , … , l_m , g_S(m)          l₁, …, l_m the leaves of S,  g_S(i) in W_Θ.
```
For the subtree with no vertices and root f the word is ∗, f, ∗. When S′ is grafted on the leaf lᵢ of S, the label g_S(i − 1) is multiplied by g_{S′}(0) on its right, and g_S(i) by the last label of S′ on its left.

> **Theorem 1.** Let M_T in Mon_W be the object that is free on objects e, one for each edge of T, and maps v as above, one for each vertex. So for every D in Mon_W, the space Map_W(M_T, D) is the space of families of objects X_e of D and maps w₀ ⊗ X_{e₁} ⊗ … ⊗ X_{eₙ} ⊗ wₙ → X_e. Then M_T is an ordinary category. Its objects are the words u₀ e₁ u₁ … e_m u_m with uᵢ in W_Θ and eᵢ edges of T, and
> ```
> M_T(u₀ e₁ u₁ … e_m u_m,  y₀ f₁ y₁ … f_l y_l)  =  ⨆ over (S₁, …, S_l) of  ∏ᵢ W_Θ(uᵢ, y(i)).
> ```
> Here S_j is a subtree of T with root f_j, and the leaves of S₁, …, S_l in this order are e₁, …, e_m. The object y(i) is the product, in order, of the labels in the word y₀ g_{S₁} y₁ … g_{S_l} y_l that stand between the i-th and the (i+1)-th leaf. All of M_T is gaunt.

*Proof.* Build T from the leaves to the root. Start with W_Θ, add each input edge of T as a free object, and then, for each vertex v whose inputs are present, add an object e with a map a → e, where a := w₀ e₁ w₁ … eₙ wₙ. Each step is a pushout in Mon, along Free(∅) → Free(∗) in the first case and along Free({0}) → Free([1]), 0 ↦ a, in the second. The universal property is that of these pushouts.

*The pushouts.* Mon is presented by monoids in marked simplicial sets with the cartesian product (HA 4.1.8.4). There every object is cofibrant. A pushout of a monoid M along Free(K) → Free(L), K → L a cofibration, is the union of stages A₀ = M, A₁, …, where A_n is the pushout of A_{n−1} along
```
Q_n × M^{n+1}  →  Lⁿ × M^{n+1},           Q_n the union of the subobjects of Lⁿ with one factor in K
```
(Schwede–Shipley, proof of Lemma 5.2). These are homotopy pushouts.

*Free object.* K = ∅, L = ∗, Q_n = ∅. So the result is ⨆ₙ M^{n+1}: words in M and the new object e, with maps between words with the same number of e, letter by letter. This is the formula for a new edge without a vertex.

*An object under a.* K = {0}, L = [1]. In [1]ⁿ the part Q_n consists of all vertices but (1, …, 1). It is a sieve: a full part closed under maps into it. Write m̲[J], for m̲ in M^{n+1} and J ⊆ {1, …, n}, for the word m₀ x₁ m₁ … xₙ mₙ with xᵢ = e for i in J and xᵢ = a otherwise. A pushout of A_{n−1} along a sieve inclusion Q → P has the objects of A_{n−1}, as a full part, and those of P outside Q. The maps from an old object b to a new object p are the colimit of A_{n−1}(b, φ(q)) over the maps q → p with q in Q. There are no maps back, and maps between new objects are those of P. Here p = m̲[all], and by the Yoneda lemma in the variable M^{n+1} the colimit is
```
colim over the proper subsets J of {1, …, n}  of  A_{n−1}(b, m̲[J]).
```
*Claim.* For a word b and any J, A(b, m̲[J]) = ⨆ over I ⊆ J of h(I), where h(I) consists of the maps for which the e at a place i comes from an e of b exactly for i in I, and otherwise through a → e. h(I) does not depend on J. Assume this for A_{n−1}. Then the colimit is the sum over proper I of h(I) times the classifying space of the poset of the proper J ⊇ I. This poset has a least element, so the classifying space is a point. The result is ⨆ over proper I of h(I), a set. The maps between new objects give h(all) = ∏ᵢ M(m′ᵢ, mᵢ), since every e is matched with an e. So the claim holds for A_n, and the category stays an ordinary one.

*The formula.* A map into a word with places f_j = e is, by the claim, a choice at each such place of the trivial subtree e or of the vertex v with a map into a. By induction the latter is a choice of a subtree on each input of v. Together these are the subtrees with root e, and the labels multiply as in the statement. ∎

*Gaunt:* an isomorphism has only trivial subtrees, since a nontrivial one has no inverse, and isomorphisms in W_Θ are identities.

**Two cases.** Let the edges of T be variables, let w̲ be the word of T itself, and let X⃗ be its leaves and Z its root.
- M_T(X⃗ with Dᵏ in gap g, Z) = W_Θ(Dᵏ, g_T(g)) × ∏_{i ≠ g} W_Θ(∗, g_T(i)). So a k-cell in gap g over the diagram T is a cell of the Gray product of the shapes in gap g, in the order of the input word, together with a point of the product in every other gap. This is 𝔉(T) of sheet §5: the point chooses which of the parallel multimaps is used at each vertex whose cells stand elsewhere.
- If T is a chain and all labels stand in the last gap, then M_T(e_a ⊗ w, e_b) = W_Θ(w, w_{a+1} ⊗ … ⊗ w_b), the hom θ(a, b) of `diagram-models.md` §1. If they stand in the first gap, the order is reversed. This is sheet §2.

## 3. The site, the model category, and the object of C

**The site.** Ω^or has the labelled trees as objects. A map T → T′ is a map M_T → M_{T′} in Mon_W that sends edges to edges. By Theorem 1 these form a set: such a map is a map of edges with, for each vertex v of T, a subtree of T′ over it and maps of labels in W_Θ. So Ω^or is an ordinary small category, and Θ^or is the full part of the chains with all other labels ∗.

*"Edges to edges" is needed.* Without it, an edge could go to a word of shapes, and the two inclusions of an input would not be disjoint.

**Disks and spines.** Let c_{n,g}(w) be the tree with one vertex, n inputs, label w in gap g and ∗ elsewhere. For k ≥ 0 the *disk* c_{n,g}(Dᵏ) stands for a k-cell in gap g between multimaps with n inputs. For k = 0 it does not depend on g, and it stands for a multimap. Let P be the category of simplicial presheaves on Ω^or with the injective model structure, and y the Yoneda embedding. The boundary ∂c_{n,g}(Dᵏ) → y c_{n,g}(Dᵏ) is
- for k = 0, the sum of n + 1 copies of yη, the inputs and the output;
- for k ≥ 1, two copies of y c_{n,g}(D^{k−1}) glued along ∂c_{n,g}(D^{k−1}).

> **Lemma (boundaries).** ∂c_{n,g}(Dᵏ) → y c_{n,g}(Dᵏ) is a monomorphism.

*Proof.* A subtree of a corolla is an edge or the whole corolla. So an element of y c_{n,g}(Dᵏ) at T is an edge of the corolla, or it sends exactly one vertex of T to the whole corolla, by a label map u → Dᵏ with u in W_Θ. The two maps D^{k−1} → Dᵏ are monomorphisms, so each copy is embedded. For k = 0 the edges are distinct. For k = 1 the two images meet only in edges, since u is not empty. Let k ≥ 2, and let u → Dᵏ factor through both copies of D^{k−1}. Then it factors through their intersection, the category S^m with two parallel m-cells p and q on top, m = k − 2. It must be shown that it reaches at most one of p and q, for then it factors through one Dᵐ and is an element of ∂c_{n,g}(D^{k−1}).
- For m = 0, u is connected and S⁰ is discrete.
- For m ≥ 1, u is a strongly loop-free complex, and it is a pasting diagram: its cells have one total composite. Every generating m-cell x of u occurs in an m-cell y of u that is parallel to the m-source y₀ of the total composite and is joined to y₀ by an (m+1)-cell y₀ → y. (Write the total composite as a composite of cells with one top generator each: Steiner, arXiv:math/0403237, Theorem 5.6 with Proposition 4.2, or directly Proposition 5.4. For a d-cell with at least two top generators, r = d − 1 there. The slices between them contain every generator of one dimension less that is a face of a top generator, and a generator that is not such a face occurs in every slice. Repeat this down to dimension m.) S^m has only identities in dimension m + 1. So y and y₀ have the same image. The image of y₀ is one m-cell of S^m, that is p, q or an identity, and p and q are indecomposable. So no x goes to the other one. ∎

A planar pasting context Γ (sheet §5) is a tree with a globular pasting context Θ_v in one gap g_v at each vertex. It gives a labelled tree, also written Γ. Its spine Sp Γ → yΓ is glued from its disks: the edges, and at each v the disks c_{n,g}(Dᵏ) of the globular spine of Θ_v, each attached along a lower disk, or along edges. So Sp Γ is a finite iterated pushout along monomorphisms, hence a homotopy colimit.

**Definition.** 𝓜_pl is the left Bousfield localisation of P at the maps Sp Γ → yΓ, for all planar pasting contexts Γ. It is combinatorial, left proper and simplicial, and its cofibrations are the monomorphisms (HTT A.3.7.3).

For a target D let Y_D be an injectively fibrant presheaf that presents T ↦ Map_W(M_T, D). It is a presheaf on Ω^or because T ↦ M_T is a functor.

> **Theorem 2.** (a) For every T, yT is a discrete fibrant object of 𝓜_pl. (b) Sp Γ → yΓ is a weak equivalence, for every planar pasting context Γ. (c) Y_D is fibrant in 𝓜_pl, for every target D. (d) For C, a path in Map(R, Y_C) is the same as an equivalence of the R-shaped families in C.

*Proof.* (b) holds by definition. For (a) and (c) one needs that maps out of Γ are the limit over its spine.
- By Theorem 1, Map_W(M_Γ, E) is the space of objects X_e and maps at the vertices, for every E in Mon_W. The part at v is E(X₁ ⊗ … ⊗ ι(Θ_v) ⊗ … ⊗ Xₙ, X_e). For E = D it is the limit over the spine of Θ_v, by (∗). This is (c).
- For E = M_T, condition (∗) holds on homs into any word: by the formula, maps out of A ⊗ Θ ⊗ B are a sum, over a set that does not depend on Θ, of products with one factor W_Θ(u ⊗ Θ ⊗ u′, y). That factor sends the spine of Θ to a limit, because W_Θ is full in the (∞,ω)-categories, Θ is the colimit of its spine there, and ⊗ preserves colimits. The spine is connected, so sums commute with this limit. "Edges to edges" is a condition on edges, so it is a condition on the spine. This gives locality in (a). Discrete presheaves are injectively fibrant (`models-comparison-extensions.md` §B.3 (H1)).
- (d) Y_C(η) is the space of objects of C, and Y_C(c_{n,g}(Dᵏ)) is over the objects the space of maps out of the tensor. In the ∞-category C the paths of these spaces are the equivalences. A finite complex R is glued from these. ∎

*Univalence.* In `diagram-models.md` §1 the model category had to be localised at 𝔼 → pt, because it was meant to present all enriched categories. Here Y_C is defined from the ∞-category C, and its space of objects is the right one. 𝓜_pl is only the place where Y_C is fibrant and lifts are made. It is not claimed that every fibrant object of 𝓜_pl comes from a monoidal ∞-category.

> **Corollary 3 (O1).** Put
> - *objects:* the points of Y_C(η);
> - *multimaps* (X₁, …, Xₙ ▸ Z): the points of the fibre of Y_C(c_n) → Y_C(η)^{n+1};
> - *k-cells in gap g,* for k ≥ 1, with given boundary: the points of the fibre of Map(y c_{n,g}(Dᵏ), Y_C) → Map(∂c_{n,g}(Dᵏ), Y_C);
> - *a : t ≡ u:* a path in the fibre that has t and u as points, and for objects a path in Y_C(η).
>
> Each of these maps is a Kan fibration, so each set is the set of points of a Kan complex. The complex of k-cells in gap g presents the space of maps X₁ ⊗ … ⊗ X_g ⊗ Dᵏ ⊗ X_{g+1} ⊗ … ⊗ Xₙ → Z with the given boundary.

*Proof.* The boundary inclusions are monomorphisms and Y_C is fibrant, so SM7 applies. The second statement is Theorem 1 at T = c_{n,g}(Dᵏ). ∎

With n = 1 and g = 1 these are the cells of the one-input presentation, since Y_C restricted to Θ^or is θ ↦ Map(θ, C). With g = 0 they are the cells on the other side. n = 0 gives points ( ▸ Z), and cells between them, with one gap.

## 4. Strict substitution for coherences over planar trees

Let 𝕋 be the raw theory of (coh) over planar pasting contexts without entries of type ≡: free on one operation for each admissible head (Δ, A), as 𝕋_L is in `models-comparison-extensions.md` §B.3. Entries of type ≡ are contracted first, and that step is S.2 of `kernel-soundness.md`, unchanged. Let 𝒜 be the category of algebraically fibrant objects of 𝓜_pl, with F ⊣ U.

> **Theorem 4.** There is a functor R from 𝕋 to 𝒜 with R(Γ) = F(Sp Γ), which preserves the gluing of contexts from disks. So S(Y) := 𝒜(R(–), Y) is, for every algebraically fibrant Y, a model of (coh) over planar trees with cells in every gap, with **strict** substitution. Its objects, multimaps and cells are the sets of Corollary 3 if Y = Y_C.

*Proof.* This is the proof of Theorem L, with Ω^or for Θ^or.
1. *Strict values.* Define ⟦t⟧, for a term t over Γ, as a map from the disk of its type to yΓ, by recursion. A variable is the inclusion of its disk. Let t = coh_{Δ,A}[σ]. The values of the entries of σ give Sp Δ → yΓ. It extends uniquely to s : yΔ → yΓ, by Theorem 2 (a), (b) and discreteness. By the side condition, 𝔉(Δ) has exactly one cell of type ⟦A⟧. It is a map from the disk to yΔ, by §2 "Two cases", and ⟦t⟧ is this map followed by s. If A is a type t₁ ≡ t₂, the condition is ⟦t₁⟧ = ⟦t₂⟧. This recursion is compatible with substitution, because the extension s is unique.
2. *Comparison.* ε_Γ : F(Sp Γ) → yΓ is a weak equivalence onto a discrete fibrant object, so it is a trivial fibration in 𝒜, as in §B.3.
3. *Heads.* Let R be defined on the stage that contains the ends of A, with ε ∘ R(t) = ⟦t⟧ for its terms. The ends give a map from the boundary of the disk to F(Sp Δ), and ⟦coh_{Δ,A}⟧ fills it in yΔ. The boundary inclusion is a monomorphism, so there is a lift, and it is R(coh_{Δ,A}). For A = (t₁ ≡ t₂) the two maps from the disk to F(Sp Δ) agree on the boundary and in yΔ. So lift along disk × ∂Δ¹ ∪ ∂disk × Δ¹ → disk × Δ¹. This gives a path that is constant on the boundary.
4. *Substitution* is composition in the free theory. ∎

**What this covers.** Every instance of (coh) over a globular context, in either gap, or over a planar tree: composites of multimaps, units, associativity, interchange of disjoint slots, whiskering of a cell in gap g by multimaps in the other slots, and interchange between cells in different vertices. The reverse interchanger is not covered, and must not be: the Gray product has no such cell, so the side condition fails.

**The other formers** are values at elements of Y, chosen at each datum as before (`theorem-r-proof.md` §§3, 4). Their data and solutions are maps from finite complexes of the disks above into Y. With Corollary 3 these complexes may contain multimaps with n inputs and cells in any gap. So the residual A\C as the object of maps out of (A, W⃗ ▸ C), and (arrow), whose input I stands between other inputs, are read directly, and not through a chosen currying. A multimap with the shape Dᵏ as an input at place g is a point of the space in Corollary 3, by definition of the tensor.

## 5. Diagram shapes

> **Theorem 5.** Let D be a target. For a small category J let D^J := Fun(J, D) with ⊗ taken at each j and constant shapes.
> 1. J ↦ D^J is a functor from the opposite of small categories to targets, D^{J × K} ≃ (D^J)^K, and D^𝔼 ≃ D.
> 2. There is a strict functor Y_• : □^op → 𝓜_pl that presents J ↦ Y_{D^J} and is Reedy fibrant. So restriction along maps of □ acts strictly on the sets of Corollary 3, and for each finite complex R of disks the map from R-shaped families over J to families over the proper end faces of J is a Kan fibration.
> 3. For fixed K in □, the diagram J ↦ Y_{J×K} is Reedy fibrant relative to the ends of K.
> 4. The fillers of Theorem 4 can be chosen at every J so that all restrictions preserve them.

*Proof.* 1. Mon_W is cotensored over ∞-categories, with underlying category Fun(J, –), and (–)^J preserves targets by example (b) of §1. The product law and D^𝔼 ≃ D hold for functor categories, since 𝔼 is equivalent to a point.
2. By 1, J ↦ Y_{D^J} is a functor to the ∞-category of 𝓜_pl. Rectify it (HTT 4.2.4.4) and take a fibrant replacement in the Reedy model structure over □. This is Lemma 2.1 of `theorem-r-proof.md`. The map to the matching object is a fibration, and SM7 gives the Kan fibration.
3. The relative matching map is that of Y_• at (∂J × K) ∪ (J × ∂K), a union of faces of J × K.
4. This is Lemma 2.2 there, by Lemma S. The package of a coherence has as data the maps F(Sp Δ) → Y_J, and its solutions form a contractible space, since F(Sp Δ) → yΔ is a trivial fibration. ∎

*Comparison with `diagram-models.md`.* There Y_J is the literal exponential Y^{NJ}, so no rectification is needed. For chains the two agree up to equivalence. A literal exponential for trees should exist as well (the maps of the edges of a tree, ordered towards the root, into J), but it would need its own version of Theorem 3 there, and nothing uses it. Homs as ends (Theorem 7 there) and the formers of §6 there are about the ∞-category Fun(J, D) with its tensor, so they need no change. A cell in gap g of D^J from W⃗ to Z is a natural family of maps W₁(j) ⊗ … ⊗ Dᵏ ⊗ … ⊗ Wₙ(j) → Z(j), and by the end formula it is the limit over Tw(J) of the cells in gap g from W⃗(j) to Z(j′).

## 6. Consequences for the other notes

- **O1 and O2** of `conjectures/outbox/complete-rocq-formalization.md`: the definition to use is Y_• of Theorem 5. It contains the one-input presentation, so no second one has to be built. *What O2 says about presentability, colimits, ⊗ and the ends* stays in `diagram-models.md` §6.
- **Theorem R:** H1 and H2 are to be read for Y_• of Theorem 5. Lemma 2.3 and Lemma S use only that Y_• is Reedy fibrant and that the boundary inclusions are monomorphisms.
- **Theorem L** is the case of chains with the shapes in the last gap.
- **The mirror** (`kernel-soundness.md` S.6) reverses trees and labels. It is an automorphism of the site if co is applied to the labels. So the sets of Corollary 3 for X and X^M correspond, gap g to gap n − g.
- *Not covered:* that the marked gluing Gl is a target (§1, example (c)). It is needed for canonicity and not for soundness in C.

## 7. The published statements used

| Statement | Source | Opened |
|---|---|---|
| Pushouts of monoids along free maps, by a filtration with punctured cubes | Schwede–Shipley arXiv:math/9801082, proof of Lemma 5.2 | yes |
| The Gray tensor on (∞,ω)-categories: strict on shapes, preserves colimits in each variable, compatible with completion | Campion arXiv:2311.00205v1, Cor. 3.5, Thm 3.14, Cor. 3.15 | yes |
| Monoidal ∞-categories as monoids in a model category; rectification of diagrams; localisation | HA 4.1.8.4, HTT 4.2.4.4, A.3.7.3 | from memory |
| Strict ω-categories of strongly loop-free complexes: decomposition of cells into cells with one top generator; Gray products of pasting diagrams are pasting diagrams | Steiner, *Omega-categories and chain complexes* | from memory |
| Algebraically fibrant objects | Nikolaus, as in `models-comparison-extensions.md` §B.2 | as cited there |
