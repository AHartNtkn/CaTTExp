# Full sub-objects without a bound point

*2026-12-23, thread "Rebuild invertible cells in CaTT style" (S105). A proposal to replace FULL. Argument level. **Second version.** The operation (img) is checked sound (`reviews/full-by-image-check-2026-12-23.md`). New and unchecked: §3 uses (gen) in place of (EQ-pt), and §4 covers properties of families of objects.*

## 0. Proposal

What is wanted from FULL is the full subcategory of L on the objects with some property, with **all** arrows of L between them. No limit gives this (`full-subobjects.md` Theorem 1). FULL gives it with a rule that binds a point of L, and with four parts: form, pr, uni, lift.

Instead: say which objects by a **family** g : G → L, G a groupoid, and take its full image.
1. The full image Img(g) is an initial model. It needs no new rule.
2. (img) says that taking the image adds no objects.
3. (gen), of `core-and-points-operations.md` §2A, says that every object is the full image of its core. (`wanted-results.md` calls it (obj).)

Together: an object is a groupoid of objects with arrows between them, and a full subcategory is given by choosing some of the objects.

## 1. The full image

    Img(g) := μ( X over L by p;   j : G → X over g;   d, d′ : (X × X) ×_{L×L} [⟦D¹⟧, L] → [⟦D¹⟧, X],  c ∘ d ≡ 1,  d′ ∘ c ≡ 1 )

where c : [⟦D¹⟧, X] → (X × X) ×_{L×L} [⟦D¹⟧, L] is the comparison. Two one-sided inverses are needed. With one map d on both sides the data is not a property, and the initial model gets a free cell c ≡ c (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` P3).

So X has the objects of G and all arrows of L between them. This is the object J of `primitive-rules.md` §5.
- *Lifting arrows,* (FULL-lift): d.
- *Maps out of it:* the universal property of μ.

## 2. The operation

```
(img)   arity:   L, G : ⋆,   a grpd_1 datum of G,   g : G → L,   the data that G → Core(L) is monic
        type:    Inv( G → Core(Img(g)) )
```
In words: if G is a collection of objects of L, then every object of Img(g) is one of them.

It binds nothing and has no premise at a generic point. By the agreed form it is two operation symbols, for the two entries of Inv.

*Wanted because* without it an object of the full subcategory of, say, commutative monoids in L could not be used as a commutative monoid.

## 3. How the uses of FULL look

**A property that is a cell being invertible.** Let c be a cell with ends in Z, given over Core(L). To give it "at a generic object x of L" is to give it at the family ι : Core(L) → L. Put

    G := Core(L) ×_{C_k Z} C_{k−1} Z,    the objects at which c is a degenerate cell.

This is a limit. It is monic over Core(L), since being invertible is a property. Img(G → L) is Full(L; x. Inv(c(x))).

*Example.* Inv(Y), the invertible arrows inside [⟦D¹⟧, Y]: L := [⟦D¹⟧, Y], c the universal arrow, G := the invertible arrows. Its image has them as objects and all lax squares as arrows.

**Maps into it,** (FULL-uni). Let h : W → L, and let Core(W) → Core(L) factor through G. The pullback P := Img(g) ×_L W → W is fully faithful, and ι : Core(W) → W lifts to it. So P is a model of the signature of Img(ι), which gives Img(ι) → P over W. By (gen) this is a section of P → W. A fully faithful map is monic, and a monic map with a section is an equivalence. So h factors through Img(g). The premise is one map, not a judgment about a generic w. (img) is not used here. It is used for the converse, that the objects of Img(g) have the property.

## 4. Properties of families of objects

Often the property of x is that a map between *objects that depend on x* is an equivalence. Examples are "the fibre P_x is contractible", "C(x) is a set", and in T-graph "the map from words to Hom(a, x) is an equivalence".

Put K := Core(L). The two objects are families A → K and C → K, and the property is about a map m : A → C over K. The objects x with m_x an equivalence form

    G := the universal X with   k : X → K,
                                s, s′ : X ×_K C → X ×_K A   over X,
                                cells of type ≡ saying that s and s′ are inverses of m on the two sides.

- **The shape of cone.** The entries s, s′ have the source X ×_K C, a pullback of the apex over a **groupoid** K. This is the one new shape that `wanted-results.md` §4 asks for (F), wanted there for function objects between the members of a family. At K = ⊤ it is the entry A × X → C of ordinary function objects. So it is one shape, and FULL adds none.
- *Sound.* Over a groupoid K, objects over K are families indexed by the space K, and – ×_K C is the product in each fibre. So it preserves colimits, and the universal object exists.
- *Monic.* G → K is monic, since inverse data on two sides is a property (`invertible-cells-by-coherence.md` §2.1). So (img) applies.

*Example: extending a statement from the vertices of a graph.* Let L be free on a graph with vertices V, and let the property hold at each vertex. The vertices give V → G, so V → Img(G → L). The edges are arrows of L between such objects, so they lift. By recursion L → Img(G → L) is a section, and Img(G → L) → L is an equivalence. By (img), Core(L) = G: the property holds at every object of L. This is the use of FULL in the homs of free categories. It uses no test at a point.

**What is still outside.** A property tested by the present fibration types. With finite transport data it is a finite list of entries over K, and the first question is whether it is a property.

**Giving the property over Core(L).** FULL lets a user write c(x) for a point x : ⊤ → L. Here c is written for x := ι. Most formers are available over a base. A term that uses that x is a point becomes its version over K: Hom_L(x, y) becomes a comma object, and functions out of A_x use the entry above.

## 5. The comparison of ⊗ with ×, (C1′)

*The question was whether (C1′) can go once function objects have the entry A × X → C.* It had two wanted uses left. **Both are now derived without it** (`product-comparison.md` §2, unchecked, and `groupoid-on-the-right.md`, checked), but it stays for a third: functions of two arguments are functions on pairs, already for sets.
- *Natural transformations.* An arrow of the function object A\ᵐB is a map A × ⟦D¹⟧ → B. A user gives a natural transformation by its components and invertible naturality cells, a map A ⊗ ⟦D¹⟧ → B whose mixed cells are invertible. That the two are the same is (C1′).
- *Functors into a groupoid form a groupoid.* This uses U ⊗ ⟦D¹⟧ ≃ U × ⟦D¹⟧ for a groupoid U.

What goes is the label mix(A|Φ) in A\ᵐC. (C1′) itself needs no label: its left side is the initial X with m : (A, W ▸ X) and the two entries of Inv for the square of m.

The core, which used (C1′), would not need it with the definition of `core-and-points-operations.md` §2B.

## 6. What to check

1. §4: that the entry with source X ×_K C is a legal cone, and that G is monic.
2. The example of §4 against the proof of T-graph.
3. Img(g) as a legal signature after labels are replaced by entries of type ≡.
