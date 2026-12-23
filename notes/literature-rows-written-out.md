# Rows of the literature list, written out

*2026-12-23, ledger S125, items C and F of [`wanted-results-literature-compared.md`](wanted-results-literature-compared.md) §6, and the sketches that most other rows lean on. Thread "List wanted results from the literature". Argument level. §1 up to Proposition 3a and Theorem 10 are read and hold (§7). Notation of the sheet. "f then g" is the order of composition.*

## 0. Outcome

| Result | Where | New rule |
|---|---|---|
| The free ω-equivalence E is a first structure with **finitely many** entries, and no family over ℕ | §1 | none |
| A cell extends to a map from E if and only if it lies in a system of cells with left and right inverses. So E represents the coinductive notion. Closure under composites, inverses, two out of three. E becomes a point when ω-equivalences are made into identities | §1, Theorems 1 and 2, 3a to 3d | none |
| A first entry with a coinductive target can be unfolded when the target is represented by a fixed object. This covers streams, trees with fixed branching, and ω-equivalences | §2 | none |
| Lax functors to 2-categories, from any category A with a chosen groupoid of objects, are the maps out of one object, with monads and enriched categories as cases. The same object serves for targets of any dimension if associativity is coherent. With directed associativity there is a finite signature for each n | §3 | none |
| An object from a groupoid of objects and sets of arrows, and the functors out of it | §4 | none |
| Restriction along an initial functor: limits, Quillen's Theorems A and B | §5 | none |
| Into an (∞,1)-category, lax is pseudo. Proposition D of `groupoid-on-the-right.md` at k = 2 follows | §6 | none, and no use of Proposition D |

## 1. The free ω-equivalence

**The notion.** An ω-equivalence is an arrow d : a → b with a left and a right inverse, whose two witnesses are ω-equivalences one dimension up. In [arXiv:2404.14509](https://arxiv.org/abs/2404.14509), Definition 1.6, this is a cell in a *bi-invertibility set*: a set of cells that contains, with each cell, the two witnesses for some choice of inverses.

**The signature.** One carrier X:

    a, b  :  ⊤ → X
    d     :  a → b
    g, h  :  b → a
    λ     :  X → Hom_X(a, a),     with cells   λ(a) ≡ (d then g),   λ(b) ≡ 1_a
    ρ     :  X → Hom_X(b, b),     with cells   ρ(a) ≡ (h then d),   ρ(b) ≡ 1_b

Hom_X(a, a) is `lim`, so λ stands for an entry that ends in X. All sources are ⊤ or X. So this is a first signature. Call its first structure **E**.

*In words.* λ is a copy of the whole structure in the homs from a to a. It sends d to a 2-cell λ(d) : (d then g) → 1_a, sends g and h to its inverses, and sends λ(–) to the witnesses for those. This replaces the sketch of the comparison note, which indexed all cells by words over ℕ. So the suspension of maps of families, which that sketch used in every line (point S-1 of its review), is no longer needed. One lemma about disks is left, Lemma 3.

> **Theorem 1 (unfolding).** A map E → Y is the same as an arrow d : a → b of Y, arrows g, h : b → a, and maps E → Hom_Y(a, a) and E → Hom_Y(b, b) that send the arrow of E to a cell (d then g) → 1_a and to a cell (h then d) → 1_b.

*Proof.* Let F(X), for an object X with two points, be the free object on a, b, d, g, h and on two maps X → Hom(a, a) and X → Hom(b, b) with the four conditions. A structure on X is a map F(X) → X that keeps the two points. E is the first one, so F(E) → E is an equivalence, by the usual argument (`recursive-families-and-sequential-colimits.md` §1, step 2). A map out of F(E) is the list in the theorem. ∎

**Systems of cells.** To say "a set of cells of all dimensions" let P be a groupoid with a map to ℕ, and let σ : ∂D ×_ℕ P → Y be a family of spheres, where ∂D ⊂ D is the family of the boundaries of the disks. The object of their fillers is the limit

    H(σ)  :=  ∀(W;  e : (W, D ×_ℕ P ▸ Y),   e on ∂D ×_ℕ P is σ and does not depend on W)

A point of H(σ) is a choice of a filler for every p in P. An arrow of H(σ) is a choice, for every p, of a cell one dimension higher between two fillers. For P = ⊤ over n, H(σ) is an iterated hom of Y. Composition in H(σ) is composition of cells for all p at once, so no formula for a composite in variable dimension is needed.

> **Definition.** A *system of ω-equivalences* in Y is a family P, σ with points a, b and arrows d : a → b, g, h : b → a in H(σ), and maps l, r : P → P over the successor, such that
> - the spheres at l(p) are (a_p, a_p), and those at r(p) are (b_p, b_p);
> - the source, the target and the cell d itself at l(p) are (d_p then g_p), 1 and a cell between them, and the same at r(p) with (h_p then d_p) and 1.

So P names certain cells d_p, and the witnesses of d_p are again named, by l(p) and r(p).

> **Theorem 2 (coinduction).** Let P be a system of ω-equivalences in Y. Then there is a map E → H(σ) that sends the arrow of E to d. In particular each cell d_p extends to a map from E to the iterated hom of Y in which it is an arrow. It is the only map that is compatible with l and r.

*Proof.* H := H(σ) is a structure of the signature. The points and arrows a, b, d, g, h are given. For λ : H → Hom_H(a, a) we need, from a filler x_q for every q in P, an arrow from a_p to a_p for every p. Take x at q := l(p). It fills the sphere (a_p, a_p) in dimension one higher, so it is a cell from a_p to a_p. For this to be a map one reads a disk D_{n+1} as an arrow with the disk D_n as a parameter, which is Lemma 3. The conditions λ(a) ≡ (d then g) and λ(b) ≡ 1 are the second condition of the definition: a at l(p) is the source of d_{l(p)}. In the same way for ρ. So recursion gives E → H, and it is unique as a morphism of structures. ∎

> **Lemma 3.** There is a map of families over ℕ from ⟦D¹⟧ ⊗ D to the successor of D, D_{n+1}, that makes D_{n+1} the quotient of ⟦D¹⟧ ⊗ D_n in which ⟦D¹⟧ ⊗ ∂D_n is collapsed to ∂D_n.

*Proof.* D is defined by D_{n+1} := D_n ⊗ ⟦D¹⟧ with the two ends collapsed. By this definition D_n is ⟦D¹⟧ ⊗ … ⊗ ⟦D¹⟧ with collapses, and the lemma takes off the first factor in place of the last. By recursion on n:
- n = 0: both sides are ⟦D¹⟧, as ∂D₀ is empty.
- n + 1: the quotient of ⟦D¹⟧ ⊗ (D_n ⊗ ⟦D¹⟧) that collapses the two ends of D_n ⊗ ⟦D¹⟧ and the image of ⟦D¹⟧ ⊗ ∂D_{n+1} is formed in two steps, in either order, since both have the same maps out. Do the quotient in the factor ⟦D¹⟧ ⊗ D_n first: by the hypothesis it is D_{n+1}. What is left is D_{n+1} ⊗ ⟦D¹⟧ with its ends collapsed, which is D_{n+2}.

This is a proof for all n at once, by Theorem 1 of `recursive-families-and-sequential-colimits.md`, since D_{n+1} is made from D_n by ⊗ and pushouts. ∎

*Both directions together.* The maps E → Y give a system: P_n is the groupoid of the maps from E to all n-fold homs of Y, and l, r restrict along λ, ρ. By Theorem 2 it is the last system. So **ω-equivalences in Y, defined by coinduction, are the maps E → Y.**

**E is not a point, and should not be.** If E → ⊤ were an equivalence, d would be |c| for a cell c of type ≡, and so every ω-equivalence would be one. That is false in the reference model (spec ch. 3, §3.2). In which sense it is contractible is Proposition 3d.

**Closure (D22).**

> **Proposition 3a.** (1) Every |c|, for c of type ≡, is an ω-equivalence. (2) Maps Y → Z send ω-equivalences to ω-equivalences, and so do whiskerings by fixed cells. (3) The composite of two ω-equivalences is one.

*Proof.*
1. Contract c. The identity of x is the map E → ⊤ → Y.
2. Compose with E → Y. Whiskering by fixed cells is a map between homs of Y.
3. Let P_n be the groupoid of composable pairs (φ, φ′) of maps from E to n-fold homs of Y, that is of maps out of two copies of E glued at b and a′. We make P a system, where the cell named by (φ, φ′) is the composite (d then d′). Its inverses are (g′ then g) and (h′ then h). The left witness has to go from (d then d′ then g′ then g) to 1. By 2, whiskering the map λ′ of φ′ with d and g gives a map from E whose arrow goes from (d then d′ then g′ then g) to (d then g). The map λ of φ has an arrow from (d then g) to 1. The ends are moved along associativity and unit cells, which have type ≡. So this is again a composable pair, one dimension up. Call it l(φ, φ′), and define r in the same way with h, h′, ρ, ρ′. The witness is the composite that l(φ, φ′) names, as the definition of a system asks. By Theorem 2 every composite extends to a map from E. ∎

The point is that whiskerings do not have to be put into the system, because they are maps.

> **Proposition 3b.** The inverses g and h of an ω-equivalence d are ω-equivalences.

*Proof.* A witness for d after g needs an inverse of a witness of d, which is again an inverse of an ω-equivalence. So the system names composites of ω-equivalences and of such inverses together. A *letter* is a map φ from E to an n-fold hom of Y, with one of the three marks d, g, h. It names the arrow d, g or h of φ. Let P_n be the groupoid of composable finite lists of letters. A list names its composite, and the empty list an identity.
1. *Letters.* It is enough to give, for each letter x, a left and a right inverse that are letters, and lists that name cells (x then left inverse) → 1 and (right inverse then x) → 1.
   - (φ, d): the inverses are the letters g and h of φ, and the witnesses are λ(d) and ρ(d), lists of length one.
   - (φ, g): the right inverse is d, with witness λ(d) : (d then g) → 1. The left inverse is d too. The witness (g then d) → 1 is a list of three letters. The first goes from (g then d) to (h then d then g then d): it is the letter g of the ω-equivalence that one gets by whiskering ρ(d) with (g then d). The second goes from there to (h then d): it is λ(d), whiskered with h and d. The third is ρ(d).
   - (φ, h): the same with the two sides exchanged. The left inverse is d with witness ρ(d), and (d then h) → 1 goes through (d then h then d then g).
2. *Lists.* The inverse of a list is the list of the inverses in the reverse order. The witness cancels the innermost pair first. Whiskering a witness by the rest of the list sends each of its letters to a letter with the same mark, by 3a.2. So the witness of a list is a list. The length of a list is internal, so this is a recursion on lists.

Ends are moved along associativity and units, of type ≡. So P is a system, and Theorem 2 applies. ∎

> **Corollary 3c.** Write x ∼ y if there is an ω-equivalence from x to y.
> 1. ∼ is an equivalence relation, and it is kept by composition and by maps.
> 2. If x ∼ y for two arrows, and y is an ω-equivalence, then so is x.
> 3. An arrow d is an ω-equivalence as soon as there are g and h with (d then g) ∼ 1 and (h then d) ∼ 1. Then g ∼ h.
> 4. *Two out of three:* if two of d, e, (d then e) are ω-equivalences, so is the third.

*Proof.* 1: 3a and 3b. 3: the first part is Theorem 1 read from right to left. Then g ∼ (h then d then g) ∼ h. 2: if (y then k) ∼ 1, then (x then k) ∼ (y then k) ∼ 1, and the same on the other side. Use 3. 4: let g be an inverse of d. Then e ∼ (g then d then e), a composite of ω-equivalences if d and (d then e) are. Use 2. The other case is the same. ∎

**In what sense E is contractible (D24).** Call Y *complete* if every ω-equivalence of Y, in every dimension, is an identity: for each n, constant maps give an equivalence from the n-cells of Y to the maps from E to n-fold homs of Y. This is Inv of one map of families over ℕ. The complete objects are those in which invertible in the coinductive sense and joined by ≡ are the same.

> **Proposition 3d.** Every X has a first map X → X̂ to a complete object. For X = E it is E → ⊤.

*Proof.* The conditions on a carrier Z are inverse data for a map between two last structures in Z, one of them the groupoid of the maps from the fixed object E to homs of Z. A map into the n-cells of Z is an entry that ends in Z, and all else is in the sources. So X̂ is a first structure. ⊤ is complete. For complete Y, maps E → Y are the ω-equivalences of Y, so by completeness the points of Y, that is the maps ⊤ → Y. So ⊤ has the property of Ê. ∎

*In words:* E becomes a point as soon as ω-equivalences are made into identities, and that is all that the kernel can say. In the reference model E is not a point, and X ↦ X̂ is the passage from the inductive to the coinductive (∞,ω)-categories.

*A stronger statement holds:* any two parallel cells of E are merely joined by a cell (`joined-cells-and-orientals.md` §1, unread). For strict ω-categories this is the theorem of arXiv:2404.14509. The first idea fails here: to contract E to a one gives a structure on a ↓ E, and λ(b) ≡ 1 then asks that a composite of an inverse and a witness is ≡ 1, where only ∼ is available.

## 2. Which coinductive targets unfold

> **Proposition 4.** Let T(X) be a coinductive object that is represented by an object R over Γ: a map S → T(X) is the same as a multimap (R, S ▸ X), or a map R × S → X, naturally in S and X. Then a first entry S → T(X) is an entry (R, S ▸ X), or R × S → X. So it needs no wider table.

*Proof.* The two entries have the same structures and the same morphisms. ∎

| T(X) | R |
|---|---|
| streams in X | ℕ |
| trees with branching over a fixed set B and labels in X | List(B) |
| labelled trees whose shape is a given k in a fixed M-type | the positions in k, a family over the M-type |
| ω-equivalences in X | the free ω-equivalence E, for S = ⊤. For a groupoid S, S × E |

*What does not unfold.* If the target lets the entry choose a shape, as in νY. (A ⊔ X × Y), then S → T(X) contains a map from S to the fixed object of shapes. If S is fixed, this map can be given beforehand and the third line applies. If it is left to be chosen, it is an entry that ends in a fixed object. That is refused for finite signatures too, and rightly (sheet §6, *An entry of another kind is refused*).

**So for every coinductive target that I found in the literature list the table of places loses nothing.** That every functor T that passes the comparison test is of this form is expected and not proved: such a T preserves limits, and is accessible, so it has a left adjoint, which on groupoids S is S times an object R. For general S the representing objects depend on S.

## 3. Lax functors out of a category

**Which objects of A count.** The objects of a category A in the kernel are known only up to isomorphism, while Bénabou's lax functors are given on a set of objects and need not send isomorphisms to equivalences. *Example:* the indiscrete category on a set S is equivalent to ⊤. But lax functors out of it are enriched categories with objects S, and lax functors out of ⊤ are monads. So the objects have to be part of the data.

> **Data.** A category A with a groupoid K and a map a : K → A. Write C_k for the groupoid of chains of k arrows of A whose k + 1 objects are given in K:
>
>     C_k := K^{k+1} ×_{Core(A)^{k+1}} Core([⟦[k]⟧, A]),
>
> where [k] is the pasting diagram of k arrows in a row and the map to Core(A)^{k+1} takes the objects of a chain. So C₀ = K, and C₁ consists of x, y in K with an arrow a(x) → a(y).

Faces compose two arrows or leave out an end. Degeneracies put in an identity at a point of K. Only K and the homs between its points are used, so (K, H) as in §4 is the same data.

**The signature A^lax₂.** One carrier X with the datum `X : ⋆^{≤2}` of sheet §9, so that X is a 2-category:

    u  :  C₀ → X
    m  :  u(s) → u(t)                        over C₁, where s, t are the ends of the arrow
    c  :  (m(f) then m(g)) → m(f then g)     over C₂
    e  :  1_{u(x)} → m(1_x)                  over C₀ = K
    (c(f, g) with m(k)) then c(f then g, k)  ≡  (m(f) with c(g, k)) then c(f, g then k)      over C₃
    (e(x) with m(f)) then c(1_x, f)  ≡  1       and       (m(f) with e(y)) then c(f, 1_y)  ≡  1       over C₁

In the last lines m(1 then f) is moved to m(f) along the cell of type ≡ between the chains in C₁, and the unit and associativity cells of X are coherences.

> **Theorem 5.** Let ⟦A, K⟧ₗ be the first structure, and B a 2-category.
> 1. If K is a set, maps ⟦A, K⟧ₗ → B are the lax functors in the sense of Bénabou, from the category with the set K of objects and the homs of A, to B.
> 2. If K = Core(A), they are the lax functors that respect the isomorphisms of A: u sends an isomorphism f to an equivalence u(f) that m, c and e are compatible with. If all isomorphisms of A are identities, 1 and 2 agree.
> 3. Lax and oplax transformations between them are the arrows of the two function objects of ⊗ on ⟦A, K⟧ₗ and B.

*Proof.* It is a first signature: the C_k are objects over the context, and every entry ends in X.
1. The homs of A are sets, so if K is a set then every C_k is one: it is the set of chains of k arrows. A structure on B is then an object u(x) for each x in K, an arrow m(f) for each arrow, a 2-cell for each composable pair and each object, and one equation for each triple and two for each arrow. That is Bénabou's definition. The equations have type ≡ between 2-cells of a 2-category, so they are properties.
2. A map out of a groupoid sends its paths to cells of type ≡. The paths of Core(A) are the isomorphisms of A, and those of C_k are the isomorphisms of chains.
3. This is the universal property of A\C and C/A, with (shape). For modifications the same. ∎

*Read* in its first form, which had K = Core(A) and claimed 1 for it. The reader ("Get the groupoid core by comprehension") found that this is false when A has isomorphisms that are not identities. The form with K is new, after a suggestion of the coordinator.

*Cases.*
- **A = ⊤, K = ⊤.** The signature is t : x → x, c : (t then t) → t, e : 1 → t with the three laws. So maps out of ⟦⊤, ⊤⟧ₗ are monads in B.
- **A = ⊤, K a set S.** C_k is S^{k+1}: an arrow for each pair, and one chain for each list. This is the indiscrete category with S as its set of objects. Into the 2-category with one object made from a monoidal category V, a structure is V(x, y) for x, y in S, with composition and units: a category enriched in V.
- **A 2-category as source.** Add an entry m(α) : m(f) → m(g) over the groupoid of 2-cells of A, with functoriality over the groupoid of pairs of composable 2-cells, and naturality of c.

*Oplax* is the same with c and e reversed.

**Composition.** For lax F : A → B on objects K and G : B → C on objects L, with 2-categories B and C, suppose that u_F factors through L. Then u := G₀F₀, m := G₁F₁, and c is the composite of c_G and G₁(c_F). This is a structure of the signature of A, so it gives one map ⟦A, K⟧ₗ → C. The laws are the usual ones. It is not a composite of maps, since G is a map out of ⟦B, L⟧ₗ and not out of B.

**Targets with more dimensions.** Two notions of lax functor part here. They differ in whether associativity of c holds up to ≡ or up to a directed cell.

> **Definition.** A *lax functor with coherent associativity* from (A, K) to **any** object B is a map ⟦A, K⟧ₗ → B.

⟦A, K⟧ₗ is a 2-category, but B need not be one. A map out of it into B carries all higher coherence of the associativity and unit laws, since these are equations in ⟦A, K⟧ₗ. *Why it is the usual notion:* for A = ⊤, a homotopy coherent monad is a functor out of the free monad 2-category (Riehl–Verity, arXiv:1310.8279), and ⟦⊤, ⊤⟧ₗ is this 2-category by its universal property among 2-categories. For K = Core(A) and (∞,2)-categories B this should be the lax functor of the literature (Gaitsgory–Rozenblyum), whose classifier has as homs the 1-categories of chains in A. That ⟦A, K⟧ₗ has these homs is expected from its universal property, and is not proved here. **So for this notion there is no bound on B, and the finite signature above is all that is needed.**

*The oriental notion,* that of ch. 9 §9.8, has a directed 3-cell for associativity, a directed 4-cell above it, and so on. For 2-categories B the two agree. For it the statement is:

> **Proposition 5a.** Let A and K → A be as above. For each external n there is a finite first signature whose structures in an n-category B are the normalised lax functors (A, K) → B in the oriental sense.

*Proof.* The carrier has the datum ⋆^{≤n}. For a chain length k ≥ 0 and a subset S of its k places, there is one entry x_{k,S}. It lies over the groupoid C_{k−|S|} of chains with the places in S left out, read as chains of length k with identities at S.
- *S empty.* x_k is a k-cell over C_k, whose boundary is the composite, in the entries before, that Street's k-th oriental prescribes.
- *S = {i}.* A cell of type ≡ from x_k at the chain with an identity at i to the degenerate k-cell. This normalises x_k.
- *S larger.* The conditions for the proper subsets of S meet, and x_{k,S} is the cell of type ≡, of dimension k + |S|, that fills what they bound.

Entries of dimension n + 1 are of type ≡, and those above are left out, since such cells in an n-category exist and are unique. So the list is finite.

*The boundaries exist, and a program finds them.* Go through the pairs (k, S) by dimension. For S = ∅ the boundary is the one of ch. 9. For S not empty, look at the context with one variable for each value that occurs, a variable for each degenerate value too, and the conditions already listed as cells of type ≡ from these variables. Contract these cells. The degenerate values become identities, and what is left is the oriental of the shorter chain, a finite context. The boundary to be filled becomes a sphere made of coherences only: with all cells of the shorter chain fixed, both sides are the degenerate cell. A sphere of coherences over the support of one cell of an oriental is filled by (coh′). So the type of x_{k,S} is a type over the entries before it. All sources are the groupoids C_j, and all entries end in X. ∎

*Example, n = 3.* Over C₀: u, and ν : m(1) ≡ 1. Over C₁: m, and c(1, f) ≡ 1, c(f, 1) ≡ 1, both moved along ν. Over C₀ again: the two cells for c(1, 1) agree. Over C₂: c, and a(1, f, g) ≡ 1, a(f, 1, g) ≡ 1, a(f, g, 1) ≡ 1. Over C₃: the directed 3-cell a. Over C₄: the equation of the fourth oriental.

*All n at once:* `joined-cells-and-orientals.md` §§2 to 4 (unread) has the orientals as one family over Δ, and one object for the normalised lax functors into all B.

**For chapter 9.** The sentence "There is no object former A ↦ A^lax for arbitrary objects A" can be made exact: for a category A with a chosen groupoid K of objects, and 2-categories as targets, there is one, by Theorem 5. For coherent associativity the same object serves for every target. For the oriental notion there is one for each n, by Proposition 5a, and one for all B in `joined-cells-and-orientals.md` §4 (unread).

## 4. A category from its sets of arrows

> **Theorem 6.** Let K be a groupoid and H → K × K a family of sets, with units 1_k in H(k, k), a composition H(k, k′) × H(k′, k″) → H(k, k″), and the three laws. There is a category C with a map j : K → C such that
> 1. every object of C is merely j(k) for some k;
> 2. Hom_C(j k, j k′) ≃ H(k, k′), and composition and units are the given ones.

*Proof.* This is `wanted-rows-second-batch.md` §1 with K in place of one object.
1. *Families over K.* For k in K let H_k → K be the family with fibre H(k₀, k) over k₀. By `monads-and-fractions.md` §2, with base D := K, there is an object P with a family El → P × K, such that maps W → P are the families of sets over W × K that are merely equivalent to some H_k, and Hom_P(k, k′) is the object of maps H_k → H_k′ over K. As K is a groupoid, the condition about lifts is empty.
2. *Actions.* An action on such a family F is a map H(k₀, k₁) × F(k₁) → F(k₀), over K × K, with a unit law and an associativity law. Let Act be the last W with a map to P and an action on the pulled back family. The sources are W ×_P N, where N is made from El and H by pullback over K. N → P is a fibration, since El → P × K is one and K is a groupoid. So Act is a last structure. The laws are propositions, since the fibres are sets.
3. *Arrows of Act.* By (DESC) at →, a family of sets over W ⊗ ⟦D¹⟧ is a map F₀ → F₁ of families over W. An action on it is a pair of actions that the map commutes with. So an arrow of Act is a map that commutes with the actions.
4. *Representables.* Composition is an action on H_k, so k ↦ H_k is a map K → Act. It need not be monic: if H has an isomorphism between k and k′, then H_k ≃ H_k′. So let G → Core(Act) be its (−1)-truncation over Core(Act), which is monic, and C := Img(G → Act). Then 1 holds by (img).
5. *Homs.* The full image has the homs of Act. A map t : H_k → H_k′ that commutes with the actions is determined by x := t(1_k), as t(f) ≡ t(f · 1_k) ≡ f · x. Every x in H(k, k′) occurs, by f ↦ f · x, which commutes by associativity. So Hom_C(j k, j k′) ≃ H(k, k′). Composition of maps is composition of elements, by associativity, and 1 goes to 1. ∎

- **The objects of C** are K completed: j k and j k′ are joined by ≡ when H has an isomorphism between them. If K already has these as its paths, then j : K → Core(C) is an equivalence: it is merely surjective, and it is an equivalence on paths.
- **Functors out of C:** Theorem 6a.
- **Uses.** Internal categories in sets (A21), the Int construction (E9), the relation of a regular 1-category as a category without 2-cells (A19), polynomial comonads on sets (E20).
- **The limit.** Homs that are not sets need laws with higher coherence. That is item D.

> **Theorem 6a.** Let Q be the first 1-category with a map k ↦ [k] from K, arrows [h] : [k] → [k′] for h in H(k, k′), and cells [h] then [h′] ≡ [h h′] and [1_k] ≡ 1. Then the map Q → C that j gives is an equivalence. So for a 1-category Z, functors C → Z are the maps K → Z with an action of H on arrows that keeps composites and units, and natural transformations are the families of arrows over K that commute with the actions.

*Proof.* As Proposition 1a of `wanted-rows-second-batch.md`, with K as a parameter.
1. *Codes.* Let E be the family over K × Q with fibre Hom_C(j k₀, q(x)) over (k₀, x), for q : Q → C. It is covariant in x. Over x = [k] it is H(k₀, k), and transport along [m] is f ↦ f m.
2. *Encode.* Let G be the family with fibre Hom_Q([k₀], x), the free fibration on K → K × Q, k ↦ (k, [k]). The map G → E that sends 1 at [k] to 1_k sends [h] to 1 h = h.
3. *Decode.* Let B′ be the object of the families of sets over K that are merely of the form E_x or G_x (`monads-and-fractions.md` §2). It is a 1-category. Let P → Q be the pullback of [⟦D¹⟧, B′] → B′ × B′ along the maps that classify E and G. Its homs over a fixed arrow of Q are propositions, so P is a 1-category. A section of P is a map E → G over K × Q. P is a structure of the signature of Q: over [k] take the map f ↦ [f] of families over K, and over [m] the required equation is [f m] ≡ [f] then [m]. The cells lift, as they are equations. So there is a map Q → P of structures, and by uniqueness it is a section.
4. *Both composites are identities.* Decode after encode fixes 1 at each [k], so it is 1 by freeness of G. Encode after decode at [k] is f ↦ enc[f] ≡ f. So Hom_Q([k₀], [k]) ≃ H(k₀, k).
5. *Every object of Q is merely some [k].* Let G₀ be the (−1)-truncation of K → Core(Q) over Core(Q). Img(G₀ → Q) is a 1-category with the data of the signature, so Q maps to it by a section of its inclusion. So Core(Q) ≃ G₀, by (img).
6. q is an equivalence on homs at the objects [k], by 4, and so at all, by 5. It hits every object merely. On cores it is then monic and merely surjective, so an equivalence, and q is one by (E′).

The last part is the universal property of Q, at Z and at Fun(⟦D¹⟧, Z). ∎

Here nothing asks that the isomorphisms in H come from paths of K, since every Z is an object in which isomorphisms are paths.

## 5. Initial functors, and Quillen's theorems

*§5 is **read and holds**, with W-1 to W-6 written in (`reviews/initial-functors-and-quillen-check-2026-12-23.md`). Its remarks G-1 (any cocartesian fibration, cocartesian sections) and G-2 (the converse) give the general form for row B15.*

In this section A and B are (∞,1)-categories and f : A → B is a map. f ↓ B is the comma object of arrows f(a) → b. With its map to B it is the free fibration on f (sheet §11, (DJ-cocart_L)), and its fibre over b is f ↓ b. |X| is the free groupoid on X.

*The fibrewise groupoid.* Let L(f) → B be f ↓ B localised at all its vertical arrows. By Proposition B′ of `lost-results-still-wanted.md` §2.3 (with `localisation-of-families.md` §1) it is a fibration, and its fibres are |f ↓ b|. They are groupoids since the fibres f ↓ b are (∞,1)-categories. B′ applies because the vertical arrows are closed under transport.

> **Theorem 7.** Suppose |f ↓ b| ≃ ⊤ for all b in Core(B). Let M → B be a fibration whose fibres are groupoids. Then restriction along f is an equivalence from sections of M over B to sections of M over A, that is, maps A → M over f. The same with a parameter W that is a groupoid. (W-2: for a directed W the statement would need a family of mixed variance. Every use tests at points, so a groupoid parameter is enough.)

*Proof.* Maps A → M over B are the maps of fibrations f ↓ B → M, by (DJ-sec) and (DJ-uni). M inverts vertical arrows, since its fibres are groupoids. So they are the maps of fibrations L(f) → M. (Every map over B into M is a map of fibrations: an arrow of M is a lift followed by a vertical arrow, which is invertible, so every arrow of M is a lift. W-1.) The map L(f) → B is an equivalence over Core(B) by hypothesis, so it is one, by Theorem 1 of `wanted-rows-derivations.md` §2. So they are maps of fibrations B → M over B. Every section is one: the arrows of M are all lifts, as its fibres are groupoids. Going through the equivalences, the section s goes to f then s. ∎

> **Corollary 8 (limits).** Under the same hypothesis let t : B → Z be a diagram in an (∞,1)-category. The cones on t with vertex z and on t ∘ f with vertex z are the same. So one has a limit if and only if the other has, with the same vertex.

*Proof.* A cone with vertex z is a section of the pullback of z ↓ Z → Z along t, whose fibres are the groupoids Hom_Z(z, t b). For z use a variable vertex, as a parameter W. ∎

For colimits and *final* functors use b ↓ f and the other variance. This is the total dual (sheet §3), so B′ and Theorem 1 hold for it too (W-5).

> **Corollary 9 (Quillen A).** Under the same hypothesis |f| : |A| → |B| is an equivalence.

*Proof.* Take M := B × G for a groupoid G. Sections are maps B → G, that is maps |B| → G. So restriction along f gives maps(|B|, G) ≃ maps(|A|, G) for every groupoid G. It is precomposition with |f|, so it is natural in G, and Yoneda among groupoids (G := |A| and G := |B|) gives the inverse of |f| (W-3). ∎

- *An adjoint.* If f has a right adjoint R, then f ↓ b is A ↓ R b, which has a last object. If X has a last object x, the arrows y → x are a cell from 1_X to the constant map at x, which is inverted in |X|, because maps from X into a groupoid form a groupoid (W-6). So |X| ≃ ⊤, and |f| is an equivalence.

> **Theorem 10 (Quillen B).** Suppose that each arrow b → b′ induces an equivalence |f ↓ b| → |f ↓ b′|. Then the fibre of |A| → |B| over b is |f ↓ b|.

*Proof.*
1. All transports of L := L(f) are equivalences. |B| is the pushout of B ← V ⊗ ⟦D¹⟧ → V, where V := Core([⟦D¹⟧, B]) is the groupoid of the arrows of B. By (DESC) at →, the restriction of L to V ⊗ ⟦D¹⟧ is the map of families over V given by transport, and it is an equivalence, so this restriction is the constant family on ev₀*L (W-4). So by (DESC) at ≡ there is a family L′ over |B| that restricts to L. Its fibres are |f ↓ b|.
2. L′ is a groupoid, as a family of groupoids over one.
3. L → L′ is the localisation at all arrows, by universality of the same gluing (sheet §11, (universal) at ≡): pulling the pushout of step 1 back along L′ → |B| presents L′ as the pushout of L ← E_V ⊗ ⟦D¹⟧ → E_V, where E_V is the pullback of L to V along the source. The middle term is this because E_V is a groupoid (Theorem C, with (C1′)). So L′ is L with the lifts of the arrows of B inverted. The vertical arrows of L are invertible already, so all arrows are inverted.
4. So L′ ≃ |L| ≃ |f ↓ B|, as L is a localisation of f ↓ B. The projection f ↓ B → A has the left adjoint a ↦ (a, 1_{f a}), so |f ↓ B| ≃ |A|. The map to |B| corresponds to |f|, since the arrow f(a) → b is inverted in |B|. ∎

## 6. Lax and pseudo into an (∞,1)-category

> **Theorem 11.** Let C be an (∞,1)-category, that is, let it have the `grpd_2` datum. Then A\ᵐC → A\C is an equivalence for every A. So maps A × W → C are the same as multimaps (A, W ▸ C), for all A and W.

*This does not use Proposition D of `groupoid-on-the-right.md`* (point D-2 of `reviews/wanted-results-literature-check-2026-12-23.md`). The review argues with a family of arrows of W on the left. The universal arrow of W has its parameters on the right, (⟦D¹⟧, ⟦D¹⟧\W ▸ W), and there the datum does not apply directly. So the proof goes through objects and arrows of W instead.

*Proof.*
1. *Both sides are (∞,1)-categories.* A\C has the datum, since its cells in the last slot are cells of C in the last slot. For A\ᵐC this is the row "functors into an n-category form an n-category".
2. *Objects.* For a groupoid V, maps V → A\C are multimaps (A, V ▸ C). A groupoid on the right commutes with everything, so these are the maps A × V → C (`groupoid-on-the-right.md`, Theorem C). So the map is an equivalence on cores.
3. *Arrows.* Families of arrows of A\C over a groupoid V are multimaps (A, V, ⟦D¹⟧ ▸ C), and V moves to the front. The mixed cells of such a multimap, for A against ⟦D¹⟧, are the 2-cells of (V, A/⟦D¹⟧, ⟦D¹⟧, ⟦D¹⟧ ▸ C) that (tensor) gives. Nothing stands to the right of them, so they are invertible by the datum. By (prod) at n = 2 these multimaps are the maps out of A × ⟦D¹⟧, with V as a parameter. These are the families of arrows of A\ᵐC.
4. The homs of both sides are groupoids, by 1. So 2 and 3 say that the map is an equivalence on homs over the core. By Corollary 2 of `wanted-rows-derivations.md` §2 it is fully faithful, and with 2 it is an equivalence. ∎

So for ordinary categories and (∞,1)-categories as targets a user need not choose between the two function objects.

> **Corollary 12 (Proposition D at k = 2).** If C has the `grpd_2` datum, so does C/Y, and the top cell of every (X, ⟦Dʲ⟧, Y ▸ C) with j ≥ 2 is invertible in its gap.

*Proof.* Replace C by X\C, which has the datum, so take X = ⊤. By Theorem 11, used twice, multimaps (⟦Dʲ⟧, Y ▸ C), maps ⟦Dʲ⟧ × Y → C, maps Y × ⟦Dʲ⟧ → C and multimaps (Y, ⟦Dʲ⟧ ▸ C) are the same. The same holds for ⟦Dʲ⟧ with its top cell inverted in place of ⟦Dʲ⟧, and restriction is compatible with this. In (Y, ⟦Dʲ⟧ ▸ C) the top cell is invertible by the datum. So every such multimap extends to the disk with its top cell inverted. ∎

For k ≥ 3 the argument stops, since ⊗ and × no longer have the same maps into C. For all k there is a proof by induction on cubes in `groupoid-on-the-right.md` §9 (unread).

## 7. Open items

| Item | Owner |
|---|---|
| Readings | §1 up to 3a and Theorem 10: read, hold ("Get the groupoid core by comprehension"). Theorem 5: read, corrected, the new form to be read by the same. §6 and Corollary 12: "Review the conservativity reduction proof". Theorem 7: read, holds (`reviews/initial-functors-and-quillen-check-2026-12-23.md`). New and asked for: 3b to 3d, 5a, 6a |
| Whether every two parallel cells of E are joined by a cell (end of §1, D24) | done, unread: `joined-cells-and-orientals.md` §1 |
| All n at once in Proposition 5a (§3, D21) | done for normalised lax functors, unread: `joined-cells-and-orientals.md` §§2 to 4. Directed units: "List wanted results from the literature" |
| That the homs of ⟦A, K⟧ₗ are the categories of chains | "List wanted results from the literature" |
