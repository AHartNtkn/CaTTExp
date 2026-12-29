# Associativity alone suffices for the interval equations

Assume 1–10 and associativity of arrows, without naturality
of 6. Associativity means the generic path relative to the
two endpoints, hence also the law with parameters. We prove
that the crossing hom of I is terminal. The converse is in
the [large wedge note §3](associativity-from-units-large-wedge.md).
This removes naturality from the step of the
[follow-up resolution](associativity-from-units-resolution.md)
that kills the subdivision defect.

## 1. The test for an ordinary family

Fix a maximum P as in the resolution. For a transition f : X → Y
choose its interval family, and for x in X lift i at x, giving
λ with endpoint f x. Lift the square P vertically from the
horizontal arrow λ with parameter I. Its bottom is an arrow

    D_f(x) : f x → f x

in Y. Its source identification uses the lift of i again at
the left and its target identification uses a lift of the
identity at the right. The latter is invertible by associativity
and 8 as in the proof of Question A. We will only use whether
this arrow is invertible or has a one-sided inverse, properties
independent of the two endpoint identifications.

Comparisons of lifts here and below use the argument of
[interval test §2](associativity-from-units-interval-test.md).
Equivalences of families with the given data therefore identify
the D arrows up to paths, allowing paths at their ends. This
uses uniqueness with the given data in 6 and no functoriality
in a noninvertible map of data. For the identity transition
D is invertible by the product model with constant lift in the
fibre coordinate.

## 2. Composition

For X → Y → Z with maps f,g respectively, one can compute
the defect of the composite by the following two steps in Z:

    g D_f(x)   followed by   D_g(f x).                         (1)

Here the two steps are joined by the identification of the
common endpoint. We need only the formula up to changing
endpoint identifications, including at the joint.

Glue the two families by 7 over the two-edge chain J with
edges p,q. The pullback along the binary subdivision has
transition g f. Indeed lifts compose by reassociating the two
continuation comparisons with the same associator in total
object and base, as in [coherence §1](associativity-from-units-coherence.md).
This works with parameters, so identifies the transition as
a map. Thus by 6 we may compute using this pullback.

The square P on the composite p followed by q is the grid

    (P(p) / H(q)) | P(q),                                     (2)

where H is constant horizontally. Check by the two collapses
of J. Killing q leaves P(p) by the two units. Killing p leaves
H(q) | P(q) = P(q). These tests suffice on squares with
the prescribed edges. Indeed the two collapses are an
equivalence on the outer crossing hom by the
[large wedge note §4](associativity-from-units-large-wedge.md),
using associativity alone. Apply 4 and units to identify the
fixed-boundary filler space with the arrow space between the
routes in that hom. In these checks the left and top edges
both use the right unit when killing q and the left unit when
killing p. Constant pieces have their paths from the point.

For precision, lift the grid **before** horizontally composing.
Take as source over the top chain the two successive chosen
lifts from x. A uniform vertical lift with the chain as
parameter restricts to the lifts of the columns. For the first
column lift P(p), then lift H(q) at the resulting bottom
arrow. This applies the transition g to D_f(x), since H(q)
is the constant family of base arrows q and the source varies
in the middle fibre. For the second column lift P(q) starting
at the second chosen lift. This gives D_g(f x). The joint
vertical lift is over q at f x, with the identity step from
the first column removed. Uniqueness identifies it with the
one at the left of the second column. More explicitly, one
may first use the uniform lift for the whole chain and then
compare its first restriction with the successive lifts by
uniqueness with the first interval as parameter. This allows
the resulting endpoint path at the joint. Restricting the
uniform lift along subdivision in the horizontal parameter
now gives (1), by (2) and the fact that the composite top is
a lift over the composite. In particular this argument changes
only a parameter of a lift when composing horizontally.

## 3. A split inclusion and an unused branch

Let z : * → Z be arbitrary. Choose a large wedge W of copies
of Z at z, with common point w. Write m : Z → W for a branch
and r : W → Z for the projection keeping it and sending all
others to z. Thus r m = id and m z = w.

Choose the branch after forming D_w(*) in W. It can be chosen
so that r D_w(*) is invertible. Indeed I is κ-compact for
some regular infinite κ. The wedge with at least κ branches
is the κ-filtered colimit of the subwedges with fewer than κ
branches, as in the large wedge note §1. The single map out
of I factors up to path through one such subwedge. Choose
the branch outside it. No endpoint control is required to
conclude invertibility in the sense of 2.

Work on components of arrows with fixed ends, where we have
an ordinary category by associativity and units. Apply (1)
to m followed by r at z. Since the composite transition is
the identity, the arrow r D_m(z) has a right inverse.
Apply (1) to z followed by m and project by r. The composite

    D_z(*)   followed by   r D_m(z)

is invertible by the choice of branch, with a possible path
at the joint. Consequently r D_m(z) has a left inverse as
well. Both one-sided properties are unchanged by composing
at either end with isomorphisms arising from paths. Thus
r D_m(z) is invertible and so is D_z(*), by cancellation
and 8. This proves the ordinary point test for every z.

In fact D_f(x) is invertible for every transition and point:
apply (1) to x : * → X followed by f. Both the defect for
x and that for f x are now invertible. The same conclusion
with a parameter follows by applying the ordinary test in
the residual family of §1 of the resolution, pulled back
along the constant family of copies of i. Its initial and
final objects are the residuals of the two fibres, and its
transition is postcomposition by f, directly by the lift
description there.

## 4. Consequence for the interval

Apply the point test to Z = [I,I] and z = i in §2 of the
resolution. Thus D₀ is invertible, giving the splitting of
the [lift retraction note §3](associativity-from-units-lift-retraction.md).
The rest of §§1–2 of that note uses only 4, the cocartesian
comparison, units and associativity. The endpoint loop
calculation needed there is available by the large wedge
note §3 and the terminal endpoint family. The diagonal
family itself came from 6 and 7 with no naturality. We obtain
the interval equations, allowing the boundary variation
of interval test §6.

Finally use the large wedge note §5, which compares the
two pairs of connections after substitution into a universal
crossing. For the weaker version of the equations, the
vertical equation in the lift retraction calculation is
relative to both horizontal sides, and in the horizontal
equation one can fix the top and let the bottom trace a
loop. In the two grids in §5 that loop occurs only on the
outside bottom. After horizontal substitution there may be
another unit loop, handled in exactly the same way there.
Thus the two comparison maps are still equivalences. This
gives terminality of the crossing hom without using a
preserving map into the comma family.

This implication assumes associativity. It does not use the
follow-up's naturality to infer associativity from 1–10.
