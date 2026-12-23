# Rows of the literature list, written out

*2026-12-23, ledger S125, items C and F of [`wanted-results-literature-compared.md`](wanted-results-literature-compared.md) §6, and the sketches that most other rows lean on. Thread "List wanted results from the literature". Argument level, **unread**. Notation of the sheet. "f then g" is the order of composition.*

## 0. Outcome

| Result | Where | New rule |
|---|---|---|
| The free ω-equivalence E is a first structure with **finitely many** entries, and no family over ℕ | §1 | none |
| A cell extends to a map from E if and only if it lies in a system of cells with left and right inverses. So E represents the coinductive notion. Composites of ω-equivalences are ω-equivalences | §1, Theorems 1 and 2, Proposition 3a | none |
| A first entry with a coinductive target can be unfolded when the target is represented by a fixed object. This covers streams, trees with fixed branching, and ω-equivalences | §2 | none |
| Lax functors from any category A to 2-categories are the maps out of one object, with monads and enriched categories as cases. Normalised ones into n-categories: a plan | §3 | none |
| An object from a groupoid of objects and sets of arrows | §4 | none |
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

**E is not a point, and should not be.** If E → ⊤ were an equivalence, d would be |c| for a cell c of type ≡, and so every ω-equivalence would be one. That is false in the reference model (spec ch. 3, §3.2). "The walking ω-equivalence is contractible" (D24) is true for strict ω-categories up to ω-equivalence. Here it says only that E is contractible as seen by ω-equivalences: that a, and the constant map at a, are joined to 1_E by them. I have not proved that.

**Closure (D22).**

> **Proposition 3a.** (1) Every |c|, for c of type ≡, is an ω-equivalence. (2) Maps Y → Z send ω-equivalences to ω-equivalences, and so do whiskerings by fixed cells. (3) The composite of two ω-equivalences is one.

*Proof.*
1. Contract c. The identity of x is the map E → ⊤ → Y.
2. Compose with E → Y. Whiskering by fixed cells is a map between homs of Y.
3. Let P_n be the groupoid of composable pairs (φ, φ′) of maps from E to n-fold homs of Y, that is of maps out of two copies of E glued at b and a′. We make P a system, where the cell named by (φ, φ′) is the composite (d then d′). Its inverses are (g′ then g) and (h′ then h). The left witness has to go from (d then d′ then g′ then g) to 1. By 2, whiskering the map λ′ of φ′ with d and g gives a map from E whose arrow goes from (d then d′ then g′ then g) to (d then g). The map λ of φ has an arrow from (d then g) to 1. The ends are moved along associativity and unit cells, which have type ≡. So this is again a composable pair, one dimension up. Call it l(φ, φ′), and define r in the same way with h, h′, ρ, ρ′. The witness is the composite that l(φ, φ′) names, as the definition of a system asks. By Theorem 2 every composite extends to a map from E. ∎

The point is that whiskerings do not have to be put into the system, because they are maps. *Not written:* that the inverses g and h are ω-equivalences too, and two out of three.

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

Let A be a category (a 1-category, as a variable object). Write C_k for Core([⟦[k]⟧, A]), the groupoid of chains of k arrows, where [k] is the pasting diagram of k arrows in a row. The faces and degeneracies between the C_k are restriction maps.

**The signature A^lax₂.** One carrier X with the datum `X : ⋆^{≤2}` of sheet §9, so that X is a 2-category:

    u  :  C₀ → X
    m  :  u(s) → u(t)                        over C₁, where s, t are the ends of the arrow
    c  :  (m(f) then m(g)) → m(f then g)     over C₂
    e  :  1_{u(x)} → m(1_x)                  over C₀
    (c(f, g) with m(k)) then c(f then g, k)  ≡  (m(f) with c(g, k)) then c(f, g then k)      over C₃
    (e(x) with m(f)) then c(1_x, f)  ≡  1       and       (m(f) with e(y)) then c(f, 1_y)  ≡  1       over C₁

In the last lines m(1 then f) is moved to m(f) along the cell of type ≡ between the chains in C₁, and the unit and associativity cells of X are coherences.

> **Theorem 5.** Let ⟦A⟧ₗ be the first structure. For a 2-category B, maps ⟦A⟧ₗ → B are the lax functors A → B in the sense of Bénabou. Lax and oplax transformations between them are the arrows of the two function objects of ⊗ on ⟦A⟧ₗ and B.

*Proof.* It is a first signature: the C_k are objects over the context, and every entry ends in X. A structure on B is a list of data for the groupoids of objects, arrows and composable pairs of A, with the laws. That is Bénabou's definition, with one thing left out: m is given on the groupoid C₁, and 2-cells of A are only identities, which the paths of C₁ carry. Since B is a 2-category, equations between 2-cells are propositions, so no further law about the ≡-cells is needed. The last sentence is the universal property of A\C and C/A, with (shape). For modifications the same. ∎

*Cases.*
- **A = ⊤.** The signature is t : x → x, c : (t then t) → t, e : 1 → t with the three laws. So maps out of ⟦⊤⟧ₗ are monads in B.
- **A indiscrete on a set S.** An arrow for each pair, and one chain for each list. Into the 2-category with one object made from a monoidal category V, a structure is V(x, y) for x, y in S, with composition and units: a category enriched in V.
- **A 2-category as source.** Add an entry m(α) : m(f) → m(g) over the groupoid of 2-cells of A, with functoriality over the groupoid of pairs of composable 2-cells, and naturality of c.

*Oplax* is the same with c and e reversed.

**Composition.** For lax F : A → B and G : B → C between 2-categories, u := G₀F₀, m := G₁F₁, and c is the composite of c_G and G₁(c_F). This is a structure of the signature of A, so it gives one map ⟦A⟧ₗ → C. The laws are the usual ones. It is not a composite of maps, since G is a map out of ⟦B⟧ₗ and not out of B.

**n-categories as targets, normalised.** *A plan, not a proof.* For k = 0, …, n + 1 there is one entry over C_k, a k-cell whose boundary is that of Street's k-th oriental in the earlier entries, and at k = n + 1 it has type ≡. This is a finite list, and the boundaries are the ones that ch. 9 §9.8 computes. What the finite case of ch. 9 does by leaving out degenerate chains has to be done here by a condition, since a variable A has no way to tell which arrows are identities: the k-cell at a degenerate chain is the degenerate cell. The degenerate chains overlap, so this is one cell of type ≡ over the object L_k glued from the chains with an identity in some place. To write it one needs the degenerate cells as one map on L_k, for each k ≤ n + 1. *For n = 2 this is what the unit laws would be with e of type ≡.* For all n at once one needs the orientals as a family over ℕ with faces and degeneracies, as in D21.

**For chapter 9.** The sentence "There is no object former A ↦ A^lax for arbitrary objects A" can be made exact: for 2-categories as targets there is one, by Theorem 5. For ω-categories none is known.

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
- **Functors out of C.** For a 1-category Z, maps C → Z should be the maps K → Z with an action on arrows that keeps composites and units. For K = ⊤ this is Proposition 1a of `wanted-rows-second-batch.md`. *Not written for general K.*
- **Uses.** Internal categories in sets (A21), the Int construction (E9), the relation of a regular 1-category as a category without 2-cells (A19), polynomial comonads on sets (E20).
- **The limit.** Homs that are not sets need laws with higher coherence. That is item D.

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
3. L → L′ is the localisation at all arrows, by universality of the same gluing (sheet §11, (universal) at ≡): pulling the presentation of |B| back along L′ → |B| presents L′ from L, by inverting the lifts of the arrows of B. The vertical arrows of L are invertible already.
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
| A reader for §§1 to 6, first §1 (Theorem 2 with Lemma 3, Proposition 3a), Theorem 5, Theorem 10 and §6 | "Review the conservativity reduction proof" |
| Inverses of ω-equivalences and two out of three (end of §1); in what sense E is contractible (D24) | "List wanted results from the literature" |
| The normalised classifier for n ≥ 3, and the orientals as a family over ℕ (§3, D21) | "List wanted results from the literature" |
| Functors out of the category of Theorem 6, for general K | "List wanted results from the literature" |
