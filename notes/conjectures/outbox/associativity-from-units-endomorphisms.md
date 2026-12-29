# An endomorphism test at the generator

Assume the corrected naturality hypothesis together with 1–10.
Write K = K_I(0,1), with left parameters as in the interval test.
Write i for its distinguished point. The following are equivalent.

1. Question B has a positive answer.
2. K is terminal.
3. Every **ordinary** arrow i → i in K has a left inverse
   (with the composite path relative to i at both ends).
4. The same assertion with right inverses.

Here composition in 3 and 4 is composition of arrows in K.
No comparison with the specified composition of globular 2-cells
is assumed. In particular a negative answer requires an actual
endomorphism of i without a left inverse, and one without a right
inverse. Both have arrows to and from the identity one level up.
We give the details, including the change of orientation in the test.

## 1. There are no initial loops

First there is a consequence of subdivision independent of all
four conditions. The initial endpoint 0 of I, like 1, has terminal
endomorphism object.

Indeed let J be the two-edge chain, with o its first vertex,
and let l,r retain the first and second edge respectively.
By §2 of the suspension note,

    l : K_J(o,o) → K_I(0,0)

is an equivalence, with inverse given by including the first edge.
Here use the suspension of * and take the second summand to be I.
In this particular case the proof is just the splitting of J into
the family of the point 0 of I. On loops of the initial point
the family projects by an equivalence, since after lifting a
parameterized loop the continuation over the identity is in the
terminal initial fibre. The first edge provides a section.

Consequently r is constant on this hom object. But r after the
binary subdivision is the identity relative to endpoints.
Thus the identity of K_I(0,0) factors through *.

It follows that the two point components of I are contractible
and exhaust the point space, by the full image and copower
arguments of §3 of the coherence note. We take I nontrivial.
Each endpoint is a full subobject, and a map into I taking all
points to that endpoint factors through it. In detail, the map
from the point is fully faithful on the sole hom object and
monic on point spaces. It therefore induces a monomorphism on
spaces of cube diagrams, with image precisely the diagrams
whose vertices lie in that component. Use the positive-dimensional
globe filler comparison and the globe attachments of cubes as
in §3 there. For a general source pull back the point inclusion
and apply 9 to the projection. In particular an arrow ending
at 0 stays there, also with parameters, since no point of its
source can be 1 and all loops at 0 are trivial. No dual version
of axiom 7 has been assumed.

## 2. A test in one orientation only

Consider the space of squares in I with constant horizontal
sides at 0,1 and vertical sides i,i. It is the space of arrows
i → i in K. Allow the two vertical sides to vary through
endpoint-preserving arrows, keeping the horizontal sides fixed.
If every arrow i → i in K is invertible, **every square in
the specified fibre can be deformed to every other allowing
those two vertical sides to trace loops**. Indeed each can be
deformed to a constant arrow by 2, then along its source path
back to the constant arrow on i.

This statement transfers to squares whose *vertical* sides are
constant at 0,1 and whose horizontal sides are i,i. To check
the transfer, put U = Map(*,K). In each case allow the two
nonconstant sides to vary in U. Over U × U the resulting
space of squares is, by 4, the pullback of the space of 2-cells
with fixed outer ends along the map taking the sides to the
two routes. Each route consists of one variable arrow and a
unit. The two route maps are therefore homotopic to the two
projections by units, with the order exchanged in the second
case. This identifies the two total spaces over the exchanged
base and identifies the fibres at (i,i) using the unit paths.
In particular paths in the total space between points of that
fibre transfer. The comparison need not take one chosen
degeneracy to the other. All points of the second fibre are
connected in its total space, including the vertically constant
square on i. Thus each is invertible vertically with the two
constant sides held fixed.

For any minimum and maximum, M / N and M | N belong to the
indicated fibres after moving by the units on their sides.
We have exactly the two invertibilities of §6 of the interval
test. Hence K is terminal. This proof uses no parameters in
the hypothesis about endomorphisms.

Finally the components of the space of arrows i → i with both
ends fixed form a monoid by the follow-up answer. A monoid
where each element has a left inverse is a group. Indeed if
ba = 1 and cb = 1 then c = c(ba) = (cb)a = a. The right-hand
version is dual. Thus either 3 or 4 gives the required
invertibility by 8 in K. Conversely 2 gives both assertions,
and 1 and 2 are equivalent by the chain and rectangle notes.

## 3. Normalized arrows in both directions

There are arrows of maps in K

    id_K → constant i,            constant i → id_K

with time on the right, each restricting at i to the identity
up to a path relative to the ends. Here the parameter placement
is important. One can use the *same* slot of two different
connections.

For a square with constant horizontal sides, let the filler
of the horizontal identity on i be e, regarded using units
as a 2-cell from i to i. We do not need e to be the globular
identity. Choose minimum and maximum by 4, taking e as the
filler of each after removing the boundary units. Precompose
the **first** variable of each connection with the universal
t : K ⊗ I → I, leaving the second variable free. For the
minimum the two routes, after units, are t and i. For the
maximum they are i and t. In both cases the domain is
K ⊗ I ⊗ I. Use 4 with left parameter K to read the filler,
then use 4 backwards with constant horizontal sides to make
it an arrow in K with the indicated source and target.
At t = i these procedures return the horizontal identity by
the choice of e. The unit identifications at that point are
the restrictions of the generic ones, which we use also in
choosing the two fillers.

More generally let X have two such normalized arrows at x.
Then L = K_X(x,x) has two normalized arrows at 1_x as well.
For either arrow of maps X ⊗ I → X, precompose in the first
variable with the universal loop L ⊗ I → X. The resulting
square with parameter L has vertical sides the given arrow
at x, identified with the identity by normalization. Its
horizontal sides are the universal loop and the constant
loop in one order or the other. Pass through 4 and units as
above to present the filler with constant horizontal sides.
This gives both directions in L. At the identity loop the
input square is horizontally constant on the given arrow at
x, hence deforms by the very same normalization to the
constant square at x. After the change of presentation this
is still constant, since the entire calculation there is the
image of the one in *. This proves normalization at 1_x.

Applying this first to X = K gives the assertion about higher
arrows to and from the identity for every possible witness
in §2. The construction iterates at successive identities.
It does not normalize at an arbitrary endomorphism. In
particular two arrows between an endomorphism and the identity
need not have either inverse equation by this argument.
That is where the endomorphism test still requires an input.
