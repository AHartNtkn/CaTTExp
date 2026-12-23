# Full sub-objects without a bound point

*2026-12-23, thread "Rebuild invertible cells in CaTT style" (S105). A proposal to replace FULL. Argument level, **unchecked**. It rests on `primitive-rules.md` §§5.1–5.3 (checked) and on (EQ-pt), whose derivation uses transport along lax cells, which is being rebuilt.*

## 0. Proposal

What is wanted from FULL is the full subcategory of L on the objects with some property, with **all** arrows of L between them. No limit gives this (`full-subobjects.md` Theorem 1). FULL gives it with a rule that binds a point of L, and with four parts: form, pr, uni, lift.

Instead: say which objects by a **family** g : G → L, G a groupoid, and take its full image.
1. The full image Img(g) is an initial model. It needs no new rule.
2. One operation of fixed arity says that no objects were added.

## 1. The full image

    Img(g) := μ( X over L by p;   j : G → X over g;   d : (X × X) ×_{L×L} [⟦D¹⟧, L] → [⟦D¹⟧, X],  inverse to the comparison )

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

**Maps into it,** (FULL-uni). Let h : W → L, and let Core(W) → Core(L) factor through G. The pullback Img(g) ×_L W → W is fully faithful, and every point of W lifts to it, since it goes through Core(W). By (EQ-pt) the pullback is invertible, so h factors through Img(g). The premise is one map, not a judgment about a generic w.

**No circle.** (EQ-pt) needs FULL only at one instance: every point of ⟦D¹⟧ is an end. That is (img) at G := ⊤ ⊔ ⊤ → ⟦D¹⟧ (`primitive-rules.md` §5.2).

## 4. What is not covered

- **Families of objects.** If the property is that a map between *objects that depend on x* is invertible, such as "the fibre P_x is contractible", then G is not visibly a limit. The operation (wh) of `g-abs-uses.md` §9 has such a property in its type. Either (wh) gets another form, or it goes if (T-hom-pt) is not wanted or is found another way.
- **Fibration types as tests.** They leave the kernel. With finite transport data the test would be a finite telescope, and the first question is again whether G is a limit.
- **Giving c over Core(L).** FULL lets a user write c(x) for a point x : ⊤ → L. Here c is written for x := ι. A term built from formers that take parameters goes through. A term that uses x : ⊤ → L being a point, for example Hom_L(x, y), becomes the family version, here a comma object. I have not gone through the uses in the spec.

## 5. What to check

1. Img(g) as a legal signature after labels are replaced by entries of type ≡.
2. (img) in the two models, and that it equals the statement (FULL-mark) of `primitive-rules.md` §5.3.
3. The uses of FULL in `derived-rules.toml`, one by one, against §4.
