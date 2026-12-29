# The total object over I is a cartesian mapping cylinder

Under the follow-up's naturality hypothesis there is a stronger
version of the cone and chain comparisons. For **every** map
h : A → B the family of 6 over I with that transition has total
object, over I,

    C(h) = (A × I) ⊔_{A × {1}} B.

The comparison from this pushout can be taken to preserve lifts
on the product piece. In particular the freeness in (b) of the
original question holds, and the split comparison of the cone
test §3 is an equivalence. This result uses the already proved
associativity of arrows, but does not use Question B, thinness
of I or the existence of cartesian connections.

## 1. A comparison in each direction

Let p : E → I be the family. Compare the three transitions

    id_A → h → id_B

by the squares (id_A,h) and (h,id_B). As in the follow-up
answer, the identity transitions can be realized by products.
Thus we have preserving maps over I

    A × I  ─s→  E  ─(R,p)→  B × I.

They have the given end maps. As usual, to change choices of
lifts factor one through another over the identity. Associativity
and cancellation make the two vertical factors inverse, and 8
turns them into paths in the fibre. This also works uniformly
with parameters. Hence the comparisons preserve the product
lifts keeping the other coordinate fixed, whether or not these
were the chosen lifts.

Write j : B → E for the last fibre. Gluing s and j gives
S : C(h) → E. In the reverse direction subdivide as in the cone
test. If r : J → I collapses the first edge of the two-edge
chain and δ is subdivision, then the pullback of E along r has
total object (A × I) ⊔_A E by 7. The pair (δp,id_E) over the
path rδ = id gives a map from E into this pushout. Keep the first
piece and send the second to B by R. They match at h. This gives

    D : E → C(h).

The projection to time uses collapse of the second edge after
subdivision, hence agrees with p. D is the given inclusion on
each end.

## 2. Why the comparison is split

We first claim that R s : A × I → B is homotopic to the constant
in time h, relative to time 0. We make no assertion that the
homotopy is relative to both ends.

Restrict to A ⊗ I. The vertical arrow at the universal parameter
A is sent to a cocartesian arrow in the product over i. Its
B-component is invertible. Indeed compare with the lift keeping
h fixed, as in §1, over the same base arrow. By the unit law the
vertical factor is this B-component. Thus by 2 the restriction
is homotopic to a constant in time. One can fix the initial end
by following the reverse of the source path on constant arrows.
By 5 restriction from the cartesian product identifies the map
space with the subspace of maps satisfying the mixed invertibility
condition. This is a union of components, since invertibility
is a property. Hence the path lifts, including its identification
at the initial end.

Compute DS on the cylinder piece by subdivision before gluing.
Subdivision commutes with s by the two pullback components.
For the product this is A × δ, so on the first interval one
gets the inclusion of the cylinder and on the second one gets
R s followed by inclusion of B. Their joint uses the specified
initial identification with h. On the B piece one gets Rj,
identified with the identity. Replace R s by the constant h by
the preceding path. Collapse of the second interval after δ
is the identity relative to the two ends. Consequently DS has
the two usual pushout inclusions as restrictions up to path.

For clarity this last argument allows the gluing identification
to change. After transporting the two restrictions to the usual
inclusions, the gluing path differs from the canonical one by
the image of a loop at h in Map(A,B). Indeed at the final end
of the subdivided cylinder the entire change takes place in B,
including the change from Rj to the identity. The subdivision
unit is relative to the ends. A self-map so obtained is an
equivalence. It is induced by the equivalence of spans with
identity object maps and that loop on the h leg, whose inverse
uses the reversed loop. Thus DS is an equivalence, and S has a
left inverse. It suffices here to work on total objects.

## 3. Hitting the points and the homs

On point spaces S has a right inverse up to homotopy. Indeed the
points of I belong to the two endpoint components by 10 applied
to their union and the lift of i. Over the component of 0 the
map on point spaces induced by s is an equivalence, since on
the homotopy fibre at 0 it is the identity of the point space
of A. Over the component of 1 use j and the contractibility of
that component by the endpoint lemma. The two components are
disjoint in the nontrivial case. Thus S is an equivalence on
point spaces without assuming that the component of 0 is
contractible.

It remains to check hom objects between the standard points.
They suffice by the point equivalence. The left inverse supplies
a left inverse on homs, transporting endpoints along the splitting.
Here are right inverses.

* Between two initial points the product map s already induces
  an equivalence on homs. Fix any parameterized base arrow
  t : 0 → 0 and lift it in the product keeping the first
  coordinate fixed. Compare with the image lift in E. At the
  given target and continuation the identity of 0 the two
  continuation spaces are identified by the initial restriction
  of s. The two cocartesian comparisons give the assertion over
  t by the right unit. This works for every parameter and t.
* Between final points j induces an equivalence since every
  arrow starting over 1 stays over 1 by the monic endpoint
  family. For the same reason there are no arrows back to the
  initial end.
* From an initial a to a final b the map (p,R) induces an
  equivalence to K_I(0,1) × K_B(h a,b). Fix any t : 0 → 1
  with parameters. Compare a lift in E with its image in the
  product, using the final identity continuation. The map on
  continuation spaces is an equivalence by Rj = id, as in
  the chain comparison §1. For the right inverse to S one
  can simply factor the given arrow in E through the image
  under s of (1_a,t), with continuation over the identity of 1.
  In C(h) take that same product arrow followed by the resulting
  arrow in B. This is uniform since the comparison is an
  equivalence of objects.

Thus S is fully faithful on the specified hom objects. Together
with the point equivalence this implies equivalence by 9. Indeed
positive-dimensional globe fillers with fixed lifted boundary
are preserved and reflected by the cylinder comparison of §2
of the coherence note, which uses only 3 and 4 for that step.
Induct over the globe attachments of a cube using 4. This gives
equivalences of spaces of cube diagrams, hence also the indexed
lifting condition. The trivial category is immediate.

## 4. What this leaves open

For h : * → B the product piece is just I and the pushout is
the free first edge. For h : A → * the product piece attaches
a single final point. In the latter case the crossing hom is
still K_I(0,1) by §3. In particular the new computation alone
does not give a contraction of I. A map from C(I → *) to I
extending the identity on the initial copy would require exactly
the cartesian arrow of the cone test. The argument also does
not manufacture the two preserving comparisons of §1 from
uniqueness of objects alone.
