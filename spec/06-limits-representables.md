# Chapter 6. Limits, colimits, full sub-objects and the core

A limit of a diagram is an object L with a cone over the diagram, such that every cone factors through it, and in an essentially unique way. In this theory the cone is a context (chapter 5, §5.4), and the universal property is stated by cells. This chapter explains the rule in this case, and then what is built from it: colimits, products, comma objects, homs, elements, full sub-objects and the groupoid core.

The rule itself is more general. It gives the first and the last structure of a *signature*, and it is explained in chapter 9, §9.3 and stated in sheet §6. A limit is the last structure of a cone, a colimit the first structure of a cocone. Sheet §6 writes ∀Δ for the last structure of Δ and μΔ for the first.

*Numbering:* there is no §6.7. The later sections keep their numbers because the notes cite them.

## 6.1 The limit object and its cone

**The data.** Let Γ be a finite context, the *base*, and Δ ⊢ γ : Γ a diagram of shape Γ. Cone(Γ; W)[γ] is the context of a cone over the diagram with apex W. Its entries are the object W, the legs p_x : W → γ(x), and a cell p_t for each cell t of Γ. Then
```
lim_Γ[γ]  :=  ∀(Cone(Γ; W)[γ])          with its universal cone  π
```

**Lax, pseudo, and in between.** A cell p_t of the cone is an arrow or, if we want it, of type ≡. So for the same diagram there are several limits:
- all p_t arrows: the *lax* limit;
- all p_t of type ≡: the *pseudo* limit;
- some of each: a partially lax limit. We write lim^μ, where μ is the set of variables t of Γ at which p_t has type ≡. Such a variable is called **marked**. This is a choice about the cone and says nothing about the diagram.

*Example.* Let Γ be an arrow f : x → y, and let γ send it to F : A → B. A cone with apex W is a map a : W → A, a map b : W → B and a cell p_f : b → a ; F. So the lax limit is the object of triples (a, b, b → F a). If f is marked, b is determined by a, and the limit is equivalent to A.

**No condition on the base.** Γ is read weakly (chapter 4). The kernel sees the cone, and it checks that its entries are well typed.

**Meaning.** In 𝒦, maps W → lim_Γ[γ] correspond to cones with apex W, arrows between such maps to lax maps of cones, and so on in every dimension.

## 6.2 The universal property

The first two parts are instances of rules of sheet §6. The third is derived from them and from the rule for the free arrow, which gives (tensor): *the tensor of free objects is free on the pairs of their cells* (chapter 8, §8.0).

**Existence, (lift).** A cone c with apex W gives a map Λc : W → lim_Γ[γ], with a cell Λc ; π_x ≡ c_x for each object x, and cells that relate Λc ; π_t to c_t for each cell t of Γ.

**Uniqueness, (unit),** the case (lift) of (con). Let c be a cone with apex W. Whatever holds for the map Λc with its cells holds for every map f : W → lim_Γ[γ] with cells that relate f ; π to c. In particular Λc ≡ f. With c := f ; π this says that every map is the lift of its own cone, Λ(f ; π) ≡ f, and two maps with joined cones are joined.

**Arrows.** The first two parts speak of maps up to ≡. They also say what an arrow f → f′ between two maps W → lim_Γ[γ] is, because such an arrow is a map with one more input, (W, ⟦D¹⟧ ▸ lim_Γ[γ]). So it is a cone on (W, ⟦D¹⟧). At a leg this cone has an arrow between maps W → γ(x). At a cell p_t of the cone it has a cell with two shapes as inputs, ⟦D¹⟧ and the disk of t. By (tensor), the tensor of two disks has one top cell, so this is one cell that fills a square. An arrow between maps into a limit is therefore the same as a lax map of cones: an arrow for each leg, and for each p_t a cell that fills the square. For the last cell r of the cone the arrow is written [φ, m]. Here φ is the arrow into the limit of the shorter cone without r, and m is the cell that fills the square of φ and r (sheet §11, (lift→) and (unit→)).

*Example.* In the example above, an arrow (a, b, p) → (a′, b′, p′) is an arrow φ_a : a → a′, an arrow φ_b : b → b′ and a cell m that fills the square made of p, p′, φ_b and φ_a ; F. In general m is not invertible.

*Why the squares are only filled by a directed cell.* In CaTT_lim (Mikhail, arXiv 2412.13310) the filling cells of maps of cones are forced to be invertible. With a universal property in every dimension, this makes every cell of dimension ≥ 3 in the ambient world invertible. In 𝒦 the naturality square of a lax transformation has a directed filler, and here the rule follows that. If p_t has type ≡ in the cone, its square is filled by a cell of type ≡.

*Higher cells* between maps into a limit need no further clause. A k-cell between maps W → L is an arrow between maps W ⊗ ⟦Dᵏ⁻¹⟧ → L (sheet §6, "Diagrams as inputs"), so it is given in the same way.

**What the user writes.** For a diagram Γ, the program of chapter 5 writes the context of a k-transfor of cones, Tr_k(Γ; W). A filler of dimension k then takes a k-transfor whose boundary is given by cells into L, and returns the k-cell of 𝒦(W, L) with that boundary, and cells of type ≡ that relate the image of the k-cell to the transfor. To state this one needs the image of a cell w under the universal cone: at an object x it is w ; π_x, and at a cell t it is the Gray cell of w and π_t, with the associators that make its type fit.

## 6.3 Colimits

colim_Γ[γ] is the first structure of the cocone context:
```
colim_Γ[γ]  :=  μ(Cocone(Γ; X)[γ])      with its universal cocone  η
```
For f : x → y the cocone has a cell q_f : q_x → γ(f) ; q_y. Marked variables give cells of type ≡, as for limits.

*Example.* The pushout A ⊔_C B of f : C → A and g : C → B is μ(X; a : A → X; b : B → X; r : f ; a ≡ g ; b). A map out of it is a map out of A, a map out of B, and a cell of type ≡ between their restrictions to C. With r an arrow it is the lax pushout.

**Why colimits have their own rule.** In many settings a colimit rule is the limit rule read backwards. Here that fails. To reverse the maps of 𝒦 reverses the interchanger too (chapter 2, §2.7), so it does not send rules to rules. That is why the rule for signatures has the two cases first and last.

**Arrows out of a colimit** need no clause of their own. An arrow between maps X → A is a map X → [⟦D¹⟧, A], and for that the rule for maps can be used.

**A user's form.** For arrows and higher cells between maps out of a colimit, the program writes the context coTr_n(Γ; X) of chapter 5, §5.4.3.

## 6.4 Weighted limits

A weight for a diagram of shape Γ is given by its category of elements: a context Ψ with a set μ of marked variables, and a projection π that sends each variable of Ψ to a term over Γ. A Γ-diagram γ then gives the Ψ-diagram γ ∘ π, and the weighted limit is its limit lim^μ.

*Example.* The comma object f ↓ g is the limit of the cospan A → C ← B, given by the weight that asks for an arrow a ; f → b ; g in place of an invertible cell.

The kernel needs no notion of weight. That Ψ is a fibration over Γ matters only for comparing with weighted limits in the literature.

## 6.5 Objects built with limits

| Object | Cone |
|---|---|
| the terminal object ⊤ | (W), with no legs |
| A × B | a : W → A, b : W → B |
| the pullback A ×_C B of f and g | a, b, r : a ; f ≡ b ; g |
| the comma object f ↓ g | a, b, r : a ; f → b ; g |
| Hom_C(x, y), for x, y : ⊤ → C | r : ! ; x → ! ; y, where ! : W → ⊤ |
| the cotensor [⟦Θ⟧, C], for a pasting context Θ | a Θ-diagram of maps W → C |

- **f ↓ g** has as points an a, a b, and an arrow f a → g b. The arrow is any arrow, not only an invertible one.
- **Hom_C(x, y)** is the ω-category of all arrows from x to y, with all cells between them.
- **[⟦Θ⟧, C]** is the object of Θ-diagrams in C. [⟦D¹⟧, C] is the object of arrows of C, and ev : src → tgt is its universal arrow. [⟦Dᵏ⟧, C] is also written C_kC.

**An orientation.** The cotensor can also be written as a limit over a constant diagram. The base is then not Θ, but Θ with all cells reversed. *Reason:* over the constant diagram at C, the cell of the cone at f : x → y runs from the leg p_y to the leg p_x. For a globe this only exchanges source and target. For other shapes it matters.

## 6.6 Elements

An **element** (or *point*) of C is a map ⊤ → C. An arrow between elements is a cell between two such maps, and so on. So the elements of C and their cells form the ω-category 𝒦(⊤, C), which is C itself in the model. No rule is needed: composition in C is composition of cells in the hom 𝒦(⊤, C).

- A functor F : C → D acts on elements by composition: F x := x ; F. That it preserves composites is a coherence of 𝒦.
- A transformation α : F → G has the components α_x := x ◃ α.
- The naturality cell of α at an arrow f : x → y is the Gray cell f ⊗ α, from α_x ; G f to F f ; α_y. It is directed, unless α is pseudo or f is invertible.

A **generic element** W → C is used in the same way as an element, with W in place of ⊤. A statement about all generic elements is stronger than one about all elements: an ω-category is not determined by its points.

## 6.8 Full sub-objects

A *full sub-object* of L is the full subcategory on some of its objects. It has all arrows of L between them, and all higher cells.

**No limit gives it.** A limit is described by the maps into it. A map from W into the full sub-object on a family of objects is a map W → L that sends *the objects of W* into the family. To say this in a cone, one would need an entry whose source is the object of objects of W. That does not depend on W in the way that the source of a cone entry must: it does not preserve colimits. So the full sub-object is described by the maps **out of** it.

**Families of objects.** The groupoid of objects of L is its core Core(L), with the map ι : Core(L) → L (§6.9). A family of objects of L is a map g₀ : G → Core(L), and g := ι ∘ g₀. The family is **monic** if G → G ×_{Core(L)} G is invertible, that is, if G is a part of Core(L) given by a property.

*A monic family is a groupoid.* Let a : x → y be the universal arrow of G. Its image in Core(L) is |c| for some c : g₀x ≡ g₀y, since Core(L) is a groupoid. As g₀ is monic, c lifts to c′ : x ≡ y. After contracting c′, the arrow a and the constant arrow at x agree over Core(L). So they are joined, and a is invertible.

**The full image** Img(g) of g : G → L is the first object X over L with a map j : G → X over g, such that X → L is fully faithful. "Fully faithful" is stated by two entries (sheet §8), for p : X → L:
- d gives, for a and b in X and an arrow g : p a → p b, an arrow a → b *over* g;
- e says that every arrow r : a → b with a cell κ : g ≡ p r is joined to the arrow that d gives over g, by a cell *over* κ.

In words: *every arrow g of L between two images has a chosen arrow over it, and every arrow over g is the chosen one.* Together they say that the map
```
c : [⟦D¹⟧, X]  →  (X × X) ×_{L×L} [⟦D¹⟧, L]
```
is invertible. It sends an arrow of X to its ends and its image in L. An object X with these entries is called **full over L**.

*Why e lies over κ.* The map d with two unrelated equations is not a property of X (chapter 3, §3.3), and the first structure would get an extra cell. That e lies over κ says that the arrows over g, as arrows with a cell κ, are one point up to ≡. That is a property (`notes/structures-over-a-base.md` §2).

By the rule for first structures, maps from Img(g) into a fully faithful X → L are the same as maps from G to X over L. But the rule does not say what the objects of Img(g) are. That is an assumption:

> **(img).** If g₀ : G → Core(L) is monic, Core(j) : Core(G) → Core(Img(ι ∘ g₀)) is invertible, for the map j : G → Img(ι ∘ g₀) of the signature.

G is then a groupoid, since Core(L) is one, so G ≃ Core(G), and the assumption says that G → Core(Img(ι ∘ g₀)) is invertible. The form at Core(j) needs no proof that G is a groupoid to be stated.

In words: *a full image has no objects besides the given ones.*

*Why it is needed.* Suppose Y is given and Img is the full sub-object of [⟦D¹⟧, Y] on the invertible arrows. One wants every point of it to be an invertible arrow, and that is what (img) says. It is also used to show that a property that holds at the vertices of a free category holds at all its objects. It does not follow from the other rules: in ω-categories in which idempotents split, the full image would also contain the retracts of the given objects, and the other rules hold there.

**Lifting of cubes.** The second assumption is about maps in general:

> **(fill).** A map f : X → Y is invertible if every cube of Y, given with a sphere of lifts to X, merely has a lift that fills the sphere.

*What it says.* For spheres of dimension −1, 0, 1, … in turn:
- every cube of Y merely has a lift;
- any two lifts, with a cell c of type ≡ between their images, are merely joined by a cell over c;
- any two such cells over c, with a cell between their images, are merely joined by a cell over that one, and so on.

The words "over c" are needed. Without them the map ⊤ → S¹ would pass the second test, since any two points of ⊤ are joined.

 This is the usual definition of an equivalence by lifting of cells, for cells of both types. "Merely" means that the projection of the image of a map of groupoids is invertible. No lift is chosen, and the premise is a property.

It is built as follows (sheet §8). The cubes of X of all dimensions form one groupoid, Cube(X).
- Q is the family of all cubes. It is the first X over ℕ with a point a over 0 and a multimap m : (X, ⟦D¹⟧ ▸ X) over the successor. So Q₀ is a point, and Q_{k+1} is Q_k ⊗ ⟦D¹⟧.
- [Q, X] is the object of pairs of a dimension q and a map from the cube of dimension q to X.
- Cube(X) := Core([Q, X]). It is the sum over k of the groupoids of maps Q_k → X, since every arrow of [Q, X] lies over an identification in ℕ.
- S is the family of all spheres over ℕ. S₀ is empty, and S_{j+1} is the suspension of S_j by cells of type ≡. So S_j is the sphere of dimension j − 1.
- For a map g : G → H of groupoids, Lifts(g) is the object of the points y of H with a j and a map S_j → G over y. The map gap(g) : G × ℕ → Lifts(g) sends x to g x with the constant sphere at x. A preimage of a sphere of lifts is a filling of it.
- Im(a) is the image of a map a. The premise of (fill) is that Im(gap(Cube(f))) → Lifts(Cube(f)) is invertible.

**What follows at once.**

> **(cubes)**, derived. A map is invertible if it is one on the cubes of every dimension.

If g is invertible, so is gap(g). *Whitehead's theorem,* derived: a map of groupoids that is an isomorphism on components and on all homotopy groups, at all base points, is invertible. Together (cubes) and Whitehead's theorem give back (fill), so it is their conjunction, stated as one property (`notes/reviews/whitehead-by-coinduction-reading-2026-12-23.md` §3, read).

*Why not (cubes) alone.* Until 2026-12-23 (cubes) was the assumption. The reason for it was that an ω-category has nothing besides its cells. That reason holds for cells of type ≡ as well as for those of type →, and (cubes) is silent about the first.

*Why cubes and not disks.* The familiar statement is about cells:

> **(cells)**, derived. A map is invertible if it is one on the cells of every dimension.

(cells) and (cubes) are equivalent (`notes/cubes-in-place-of-disks.md` §§3, 4, unread): every cube is glued from disks, and every disk is a retract of a cube. The disks of all dimensions are made by a suspension at each step, and the new cell of a suspension stands after the object or before it. So (cells) needs a choice of side. For cubes there is no such choice, since Q_k ⊗ ⟦D¹⟧ ≃ ⟦D¹⟧ ⊗ Q_k by associativity. (cells) then holds for disks built at either side.

*Why it is needed.* It is the statement that a functor of ω-categories that is bijective on cells is an equivalence. From it follows the most used criterion: a fully faithful map that is surjective on objects is an equivalence.

It does not follow from the other rules (below, *Independence*).

*Infinite towers.* (fill) does not make a cell invertible that has only an infinite tower of inverses. Cube(X) is a core, so its points are compared by cells of type ≡, and the spheres are spheres of such cells.

**Derived.**
```
(gen)        Img(ι_B) → B is invertible, for ι_B : Core(B) → B
(full)       k is invertible iff h is,  for X → L fully faithful, G monic, k : G → Core(X) over Core(L), and h : Img(g) → X the map that k gives
(E′)         f : P → B fully faithful,   s : Core(B) → P,   f s ≡ ι      ⟹   f is invertible
(FULL-uni)   h : W → L,   h ∘ ι_W factors through G                      ⟹   h factors through Img(g), essentially uniquely
(FULL-lift)  cells of L between maps into Img(g) lift to Img(g), in every dimension
(FULL-pr)    a map W → Img(g) restricts on Core(W) to a map into G over L
(INV-pt)     α a pseudo cell between maps W → Z,   α ∘ ι_W invertible    ⟹   α is invertible
```
- *(E′)* says that a fully faithful map that is surjective on objects is an equivalence. f is monic on objects, so Core(P) → Core(B) is invertible, and f is an equivalence on 0-cubes. A cube of dimension k + 1 is a map Q_k → [⟦D¹⟧, P]. Since f is fully faithful, this is a map Q_k → [⟦D¹⟧, B] together with its two ends in P, which are cubes of dimension k. So if f is an equivalence on k-cubes, it is one on (k + 1)-cubes, and (cubes) applies.
- *(gen).* Let M := Img(ι_B). M → B is fully faithful, and every object of B lifts to M. So (E′) applies.
- *(full).* If h is invertible, so is k, by (img). If k is, the objects of X are those of G, and (E′) applies to h. So a full sub-object and its family of objects determine each other.
- *(FULL-uni).* The pullback Img(g) ×_L W → W is fully faithful, and it is surjective on objects by assumption. So it is an equivalence by (E′).
- *(FULL-lift)* is that Img(g) → L is fully faithful. *(FULL-pr)* is (img) with the universal property of the core.
- *(INV-pt).* The points of W at which α is invertible form a full sub-object of W. By assumption it has all objects of W, so it is W, by (E′).

**Properties given by a locus.** The family of all objects of L with some property is called the *locus* of the property. It is written down as a limit or a last structure over Core(L), and it is monic if the property is one.
- *"The cell c is invertible"*, for a k-cell c of a fixed Z given over Core(L): the pullback Core(L) ×_{C_kZ} C_{k−1}Z along the map that sends a cell to its degenerate cell.
- *"The map m is invertible"*, for m : A → C between objects that depend on the point: the last X over Core(L) with an inverse of m on each side over X. The inverses are entries with sources X ×_K C, K := Core(L).

**Tests at points.** (FULL-uni) and (INV-pt) test a map or a cell on Core(W). They cannot be tested at a generic point ⊤ → W (chapter 3, §3.8).

**Meaning.** In 𝒦, Img(g) for a monic family g is the full sub-ω-category on the objects of G. (img) holds because a monic map into a groupoid is a union of components. (fill) holds because ω-categories are determined by their cells, every cell is a retract of a cube, and the cubes of an ω-category form a space, for which Whitehead's theorem holds.

**Independence.** Neither rule follows from the others. (img) fails in the ω-categories in which idempotents split (`notes/img-is-independent.md`). (fill) fails in the ω-categories with a set of marked cells, since (cubes) does, where every map preserves the marks (`notes/cells-and-ghost-disks.md` §2.7, read in `notes/reviews/marked-cells-model-check-2026-12-23.md`). (fill) also fails in the ω-categories in parametrised spectra, where (cubes) holds and Whitehead's theorem does not (`notes/whitehead-and-cells.md`, read). In the model with marked cells Whitehead's theorem holds, since its groupoids are spaces with the least marks (§3 there). So neither half of (fill) gives the other. In each of these models the other rules hold, at argument level.

## 6.9 The groupoid core

The **core** of Y is the largest groupoid with a map to Y. It consists of the objects of Y and the invertible cells between them. The **free groupoid** |W| on W makes all cells of W invertible. "G is a groupoid" is the `grpd_1` datum (chapter 3, §3.2). By the rule for signatures (sheet §§6, 8):
- Core(Y), with ι : Core(Y) → Y, is the last groupoid with a map to Y;
- |W|, with η : W → |W|, is the first groupoid with a map from W.

*How the core is written.* The entries of a last signature start from the object X that is to be given (chapter 9, §9.3). "Every arrow of X is invertible" does not start from X. Instead one asks that the canonical map can : X ⊗ ⟦D¹⟧ → X × ⟦D¹⟧ is invertible. In X ⊗ ⟦D¹⟧ there is a square for each arrow a of X, with a directed cell in it. In X × ⟦D¹⟧ this square commutes. *This says that X is a groupoid:*
- If a is invertible, its square is.
- For the converse, glue the family X over X to the family X × X over X along the diagonal, by (effective) (chapter 9, §9.2). In the glued family over X ⊗ ⟦D¹⟧, going from x to y in the first copy and then across gives (y, y). Going across first gives (x, x), and then the lift of a gives (y, x). If the square of a is invertible, the two results are joined by an invertible arrow, and that arrow is (1, a). So a is invertible.

The proof is `notes/signature-places.md` §3, for the universal arrow of X with all its parameters.

So a map Z → Y from a groupoid Z factors through ι, essentially uniquely, and a map W → Z to a groupoid extends to |W|. Hence maps W → Core(Y) are the same as maps |W| → Y.

*Example.* The core of ⟦D¹⟧, the free arrow, has two points and no arrow between them.

**Derived.**
```
(CORE-cons)  f, g : V → Core(Y),   e : ι ∘ f ≡ ι ∘ g        ⟹   ē : f ≡ g,   ē ▹ ι ≡ e
(CORE-uni)   h : W → Y  that sends every arrow of W to an invertible one
                                                            ⟹   ⟨h⟩ : W → Core(Y),   ε_h : ι ∘ ⟨h⟩ ≡ h
(CORE-η)     f : V → Core(Y)                                ⟹   ⟨ι ∘ f⟩ ≡ f
```
- *(CORE-cons)* says that ι is monic. For V a groupoid it is the uniqueness of factorizations. For a general V, extend f and g to f̂, ĝ : |V| → Core(Y). The object E of points of |V| with a cell ι ∘ f̂ ≡ ι ∘ ĝ is a groupoid, because |V| is one, and Y → [⟦D¹⟧, Y] is monic by (eqv). The cell e gives a map V → E, and so a map |V| → E. That is a cell ι ∘ f̂ ≡ ι ∘ ĝ on all of |V|, and it gives f̂ ≡ ĝ.
- *(CORE-uni).* The hypothesis is about one generic arrow α : 𝒦(X, W). If W is a groupoid, this is the definition of the core. In general let P := W ×_Y Core(Y). The map P → W is monic. It is fully faithful, since h sends the universal arrow of W to an invertible one, which lifts to Core(Y). ι_W lifts to P. So P → W is an equivalence by (E′).

The order of definitions is: limits and first structures, the core, the full image, and then (CORE-uni) for a general W.

**The core is not functorial for transformations.** A transformation α : F → G between functors Y → Z gives no transformation between the maps Core(Y) → Core(Z), unless its components are invertible.

**The k-cores.** For k ≥ 2 there is a largest object T_k(Y) over Y with the `grpd_k` datum. It has all cells of Y of dimension < k, and the invertible ones above. Every map to Y from an object with the datum factors through it, essentially uniquely. It is constructed by induction on k: its objects are those of Y, and its homs are the (k−1)-cores of the homs of Y (`notes/k-core-by-classifier.md`).
