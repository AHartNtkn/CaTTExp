# Resolution of the follow-up by taking a residual before base change

**Both A and B hold under the corrected naturality assumption.**
In particular the answer to the general coherence question under
that assumption is yes, in all dimensions. No truncation hypothesis
is needed. This note supplies the missing step in the
[lift retraction](associativity-from-units-lift-retraction.md).
It supersedes the open conclusions there and in the
[filler comparison](associativity-from-units-filler-comparison.md).
The latter's two compatibility equations are consequences and
are not used in the proof.

We separate the use of naturality. Sections 1–2 below need only
1–10 and associativity of arrows, the latter already proved under
naturality in the [follow-up answer](associativity-from-units-followup-answer.md).
Section 3 gives a short argument with naturality. We give a second
argument for that step in the [composition note](associativity-from-units-defect-composition.md).

## 1. Taking a residual preserves families

Write [A,X] for the residual with

    Map(T,[A,X]) = Map(A ⊗ T,X).

In particular the time slot of an arrow of [A,X] is **after** A.
For any family p : E → Y, the induced map

    [A,E] → [A,Y]

is a family. One can use the original uniform lift under adjunction.

Indeed a source and base arrow at parameter T correspond exactly
to a source and base arrow at parameter A ⊗ T. Apply the uniform
lift there and transpose. This is natural in T, so gives the
required map of objects of lifting data. Equivalently, the
object of arrows for this time convention commutes with [A,–]
by tensor associativity, and [A,–] preserves limits. Applying
[A,–] to the original lifting operation on the pullback of
sources and base arrows gives the stated operation.

Here is the cocartesian check. For any additional test object
and map U → T, the pullback of this choice corresponds to the
original choice pulled back along A ⊗ U → A ⊗ T. At U, the
space of continuations and the space of arrows with a base
factorization are precisely the two spaces for that choice
at A ⊗ U. Their comparison is the original comparison since
composition uses the final interval slot. It is an equivalence
by 6. This proves the object comparison over the parameter.
In particular there is no exchange of A with U and no claim
about substituting a new variable inside the time slot of a
cocartesian arrow.

We use the usual uniqueness of lift targets, with parameters.
Factor two lifts through one another over the identity. The
two vertical factors are inverse by associativity, units and
cancellation against the lifts, so 8 in the fibre gives the
path. One can also compare the two equivalences on vertical
continuations and apply A there. This is the argument of
[interval test §2](associativity-from-units-interval-test.md).
In particular a choice can be changed by a vertical equivalence.
Pullback of families with their lifts uses just the defining
comparison as in [the first answer §1](associativity-from-units-answer.md).

## 2. The ordinary interval to which to apply 6

Write Q = I ⊗ I, W for Q with the top collapsed, and V for
Q with both horizontal sides separately collapsed. Denote the
quotient square by B and its outer vertices by o,e. Take the
diagonal family G → V with fibres * and I and transition i.
For existence, over Q use 6 with top id_I, bottom the first
projection I × I → I and transition the diagonal. Glue to the
two point pieces by 7. Lift B from the initial point with
parameter I, giving the square s w of the lift retraction note.
Its bottom in the last fibre is i by the transition.

Fix any maximum P with horizontal and vertical inputs in that
order. The defect D₀ of §3 of that note has the following
description. Lift

    B (id_I ⊗ P) : I ⊗ I ⊗ I → V

from s w, taking the last slot as time. The target, viewed in
the last fibre I, is D₀. Indeed restricting the contraction
used to define R along L gives exactly this base arrow and
this source. The comparison of lift targets works uniformly
in the two parameters.

Transpose B to an ordinary arrow b : I → [I,V]. Form the
ordinary interval family

    E = I ×_[I,V] [I,G] → I

using b. It is a family by §1. Its end fibres are * and
Z = [I,I] by limit preservation. Its lift λ over i from
the initial point has components i and the transpose of s w.
It ends at z = i in Z. Now lift P in E with parameter I at
the source λ. Its target in Z is the arrow corresponding to
D₀. To verify this, the base arrow for the residual component
is b P. Its transpose is B (id_I ⊗ P), and the transpose of
the residual source is s w. The first component in the
pullback is prescribed, and the definition of the lift in
§1 gives exactly the preceding calculation.

Thus the problem is ordinary. For a family on I with initial
fibre *, final fibre Z and lift λ ending at z, is transport
of λ along P an invertible arrow in Z? The role of the
residual is to make the entire original parameter part of Z.

## 3. The point comparison

With the naturality assumption this ordinary question has a
short affirmative answer. Use the map of transitions

    (* → *) → (* → Z)

with initial map the identity and final map z. The left family
can be taken to be the identity on I. The right family is E
by uniqueness with its specified data. Naturality gives a
preserving section c : I → E. The arrow c i is cocartesian
at the initial point. Identify it with λ by comparison of
lifts, allowing the endpoint identification in Z to vary.
The section applied to P is a cocartesian lift with source
c i, since in the identity family every arrow is cocartesian.
Its bottom is constant at c(1). Consequently the target of
the lift with source λ is homotopic to a constant arrow in
Z. In making this comparison one transports the lift along
the source path over i and uses uniqueness with parameter I.
This proves invertibility in the sense of 2.

Under adjunction the path is a deformation of D₀ to a square
constant in vertical time. Its vertical sides are loops at
0 and 1 with contractible choices by the
[endomorphism note §1](associativity-from-units-endomorphisms.md).
Equivalently fix the top first by following the reverse source
path on constant arrows, as in the lift retraction note. For
the splitting only the joint with the preceding square needs
to stay fixed. The bottom is free. This supplies exactly the
premise of that note.

## 4. From the splitting to the conclusions

For clarity, the following is the dependency order. In particular
no assertion that presentation changes preserve pasting has
entered the proof.

1. The [follow-up answer §§1–4](associativity-from-units-followup-answer.md)
   gives associativity with parameters, then A by cancellation
   and 8. Applied to the chosen lift over an identity it gives
   the path from the identity map to ζ and hence the equivalence
   requested in §1 of the follow-up.
2. By §§1–3 above and [lift retraction §3](associativity-from-units-lift-retraction.md),
   subdivision gives a left inverse of s : W → G. Its composite
   with s is w stacked above D₀ on the bottom edge. This is w
   by the deformation just proved and the vertical unit.
3. Sections 1–2 of that note give a maximum N by factoring
   the changed presentation of s w through s w. The splitting
   makes the change of presentation out of W itself stacking
   with N. Applying this to the minimum M presenting H(i)
   gives M / N = H(i). Stacking with N cancels by the two
   cocartesian comparisons and the equivalence of 4. The grid
   then gives M | N = V(i), with the weaker relative version
   of [interval test §6](associativity-from-units-interval-test.md)
   also sufficient. The maximum P in §2 here was arbitrary
   and need not be N.
4. The [interval test §§1–3](associativity-from-units-interval-test.md)
   gives terminality of the crossing hom of I. The
   [rectangle argument](associativity-from-units-rectangle.md)
   gives B for arbitrary objects, over the prescribed right
   unit on the bottom edge. In particular the comparison with
   the specified vertical composite in 3 uses the rectangle,
   avoiding the issue in review P-1.
5. For Fact 2, the [suspension computation](associativity-from-units-suspensions.md)
   and [coherence proof](associativity-from-units-coherence.md)
   now apply. They compute mixed homs as pairs of arrows,
   prove discreteness on cubes and their indicated retracts,
   and identify the operations on globular shapes by top-cell
   uniqueness. Thus equal strict values give equal parallel
   composites for all the tensors asked about.

This proves the conclusions of Facts 1–3 under the follow-up
hypotheses. For Fact 1 one can also go from B to the interval
premise by the [chain comparison §4](associativity-from-units-chain-comparison.md).
Fact 3 follows here by specialization to bounded targets, without
an induction involving the two possible vertical composites.
The original question omitting naturality must be distinguished
from this conclusion.
