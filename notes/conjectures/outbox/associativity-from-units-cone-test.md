# One product arrow suffices for Question B

The following test uses the corrected naturality assumption. It
reduces the two cancellations of the interval test to **one**
extension problem with no condition on the crossing arrow. This
is a reduction, not a construction of the required extension.

Let p : E → I be the family in 6 for the unique transition I → *
over the terminal base, and j : I → E its inclusion at 0. Let
K = K_I(0,1), the object of arrows with left parameters, and let
i denote the generator. Then the following are equivalent.

1. The pasting law of Question B.
2. K is terminal.
3. There is a map R : E → I with Rj equal to the identity.
4. In the **cartesian** exponential of I by I there is an arrow
   from the identity to a constant map.

In item 3 even a map whose restriction acts by a split epimorphism
on K suffices, provided that restriction fixes the endpoints.
In particular this is a different problem from the pointed family
* → Z used for Question A. Here the fibre on which one needs a
retraction is the **source**.

The equivalence between 1 and 2 is the chain comparison together
with the correction in the rectangle argument. Below are direct
proofs of the other steps.

## 1. A product arrow contracts the entire hom object

Suppose more generally that f : I → I fixes 0 and 1 and that
P : I × I → I is an arrow from f to a constant map with value v,
the second coordinate being time. Write d for its restriction at
the first coordinate 0 and d′ for its restriction at 1. Then d′
starts at 1, so v = 1 and d′ is the identity there by the endpoint
family lemma. These identifications are compatible with the
constant side, by monicity of 1.

Take the universal a : K ⊗ I → I from 0 to 1. In the product
compare the two paths of arrows with this same parameter

    (a,1₀) ; (1₁,i)       and       (1₀,i) ; (a,1₁).

The two components give the same pair (a,i) by units. Applying
P and using units gives f a = d relative to the endpoints.
For an explicit check of endpoint identifications, after
uncurrying the square, the two composites are f a followed by d′
and d followed by the constant arrow of v. Use the same path
v = 1 for both targets and the chosen endpoint paths of f for
the source and the intermediate vertex. The endpoint at 1 has
contractible path choices. This gives an equality of maps

    K → K,      f_* = constant at d.

When f is the identity this contracts K. The same holds if f_*
has a right inverse. A contraction makes K a retract of *, hence
terminal. This proves 4 ⇒ 2 without the mixed-square criterion,
and does not need associativity. The argument is internal to 𝒱,
not just a calculation on components of its mapping spaces.

## 2. The source extension

For 3 ⇒ 4 use the square of transitions from id_I to I → *
whose source map is id_I and whose target map is I → *.
By naturality and the product model of the identity family this
gives a map I × I → E over the time coordinate with restrictions
j and the final point. Follow by R. The more general version in
§1 applies to this composite as well.

Conversely 2 gives a cartesian maximum by §1 of the rectangle
argument. Write C(A) for the pushout of A × I and * over A × {1}.
Thus a cartesian maximum gives C(I) → I restricting to the
identity on the first copy of I. There is a map E → C(I) which
is the identity on that copy. This last assertion works for every
family with initial fibre A, without naturality, as follows.

Write J = I ∨ I, r : J → I for collapse of the first edge and
δ : I → J for subdivision. For any family D → I with initial
fibre A, pulling back along r gives total object

    (A × I) ⊔_A D

by 7, attaching at the final end of A × I. Subdivision gives a
map from D to this pushout with components δ applied to the base
and the identity on D, using rδ = id relative to the endpoints.
Collapse the second piece D to *. The resulting map D → C(A)
restricts to the first inclusion on A and is constant at the
final end. Applying this to E proves 2 ⇒ 3.

## 3. A split comparison with a cartesian cone

In fact when D is the family of A → *, the map D → C(A) just
constructed has a section under A. Let s : A × I → D be the
map supplied by naturality from the identity transition as in
§2. It induces S : C(A) → D. Subdivision commutes with maps of
families over I by its two pullback components. Applying it to
s shows that the composite C(A) → D → C(A), on the product
piece, is obtained from

    A × I → A × J → C(A),

where the first map uses δ and the second retains the first
interval and collapses the second to the cone point. This is
the quotient map up to the other unit of subdivision relative
to both ends. On the point piece it is the identity, with the
same gluing identification since the final fibre is terminal.
Hence the composite is the identity.

Thus restriction to A of maps out of D has exactly the same
extension possibilities as restriction to A of maps out of
C(A), into any target. This comparison does not assert that the
two total objects are equivalent. In particular existence of s
alone gives no retraction of j.

## 4. A further constraint on a negative answer

Under the corrected assumptions a failure of B requires that
**every** cartesian arrow from an endpoint-preserving f to a
constant induce a constant f_* on K with no right inverse.
Indeed the argument of §1 works simultaneously for two
independent parameters. For any I × I → I with the vertex
pattern of maximum, write f and g for its two edges out of
(0,0). For independent a,b parameterized by K × K the two
routes give

    f a = g b.

Both remaining edges start at 1 and hence are identities.
Taking a or b to be i shows that f = g as points of K, and
that this common point e satisfies e a = e for the universal
a. Here e a denotes substitution of endomorphisms of I, not
arrow composition. In particular e is idempotent. On the other
hand, the existence of such an absorbing point alone does not
supply a cartesian square or identify e with i.

## 5. What the split comparison does on hom objects

There is a useful computation without any thinness hypothesis.
Write a₀ for a point a of A included at time 0, and ∞ for the
cone point. In both C(A) and D of §3 one has

    K(a₀,b₀) ≃ K_I(0,0) × K_A(a,b),
    K(a₀,∞)  ≃ K_I(0,1),
    K(∞,∞)   ≃ *,
    K(∞,a₀)  ≃ initial object

in the nontrivial case. The first equivalence is directed from
right to left by the product inclusion. The second is induced
by the time projection. In particular the computation at the
cone point gives a copy of the very hom object in question.

First work in D. For the first line take an arbitrary parameter
W and an arrow t from constant 0 to constant 0 with that parameter.
Compare the family A × I with D along s. In the product, lift t
keeping a fixed. The lift maps to a cocartesian lift in D, by
naturality. To see that it does not matter which lift was chosen
in identifying the identity family with the product, factor any
two lifts through each other over the identity. Associativity and
the comparison equivalences make the vertical continuations
mutually inverse. Thus they are invertible by 8 and either lift
can be used. For target b₀ and base continuation the identity
at 0, the spaces of continuations are identified by s since
its restriction at 0 is the identity. The two cocartesian
comparisons now show that s induces an equivalence on lifts
of t with these ends. Vary W and t to get the first line.

For the second line use the same argument on each t from 0
to 1 in D alone. The continuation lies entirely in the terminal
final fibre, so the space of lifts with the prescribed ends is
contractible. The last two lines follow from the endpoint lemma
and the terminal final fibre. In the last line an object with no
points is initial by 9.

Finally the map S from the cone is split by §3, so on each
indicated hom object it has a left inverse (transporting the
ends by the splitting homotopy). It also has a right inverse.
In the first line the product comparison factors through S.
In the second line a section of the time projection in C(A)
is provided by keeping a fixed along the free cylinder. Thus
the isomorphism to the time hom in D supplies a right inverse
to S on this hom as well. The two remaining cases are immediate
from the splitting. This proves the formulas in C(A).
