# An interval test for Question B

Assume 1–10 and the corrected naturality assumption of the follow-up
(including preservation of chosen lifts). Use the associativity and
single-triangle reductions of the follow-up answer. In particular we
have associativity with arbitrary parameters. This is a sufficient
condition for B. The two interval equations in the condition remain
to be proved.

**It suffices to find a minimum M and a maximum N on I ⊗ I for which**

    M | N = V(i)              M / N = H(i).                    (Z)

Here the first coordinate runs to the right, the second downwards,
A | B means A then B horizontally and A / B means A above B.
H(r) has vertical sides r,r and is constant horizontally.
V(y) has horizontal sides y,y and is constant vertically.
The boundary of M is constant at 0 on the top and left and i on
the bottom and right. That of N is i on the top and left and
constant at 1 on the bottom and right. Both equations are relative
to the four sides, using units to identify the composite sides.

The point of (Z) is that both tests have target **I**, even though
the generic triangle has a genuinely two-dimensional target. We
do not identify a pasted square with the paste of its axiom 4
fillers. In particular the argument does not need that identification
for squares with arbitrary, possibly noninvertible, fillers.

## 1. The grid calculation

Write C = u↓X using the tensor residual, so its points are arrows
r : u → x. Write π for evaluation at the target. Arrows in C are
squares with constant top edge at u. All squares below can have
an arbitrary common parameter on the left. Composing in either
direction means precomposing by the binary subdivision of I in
that slot. The two orders of composing a rectangular grid agree
because both precompose by the tensor of the subdivisions. This
uses the monoidal bifunctor and preservation of the edge pushouts.
It is independent of any equation for the fillers of squares.

Let M(y), N(y) be M, N followed by y. Over y : x → x′ at r take

    L(r,y) = H(r) / M(y) : r → r ; y.

This depends uniformly on r,y. We claim it is cocartesian. Fix
the final object t : u → x″ and the continuation b : x′ → x″.
The comparison on this fibre and a map back are

    P(B) = L(r,y) | B,                R(D) = D / (N(y) | V(b)).

Here B has left side r ; y, right side t and bottom b.
D has left side r, right side t and bottom y ; b.
Both have constant top. The formula for R uses the left and
right units to identify the bottom and right sides.

For RP, the grid is

    H(r) / M(y)     |    B
    ----------------+-------
         N(y)       |   V(b)

where the upper left entry is one square. Its left column reduces
by vertical associativity and the second equation of (Z) to
H(r) / H(y) = H(r ; y). Its right column reduces to B. Thus RP
reduces to B. For PR the grid is

       H(r)    |       D
    -----------+----------------
       M(y)    |   N(y) | V(b)

and the bottom row reduces by horizontal associativity and the
first equation of (Z) to V(y) | V(b) = V(y ; b). The top row
reduces to D. Thus PR reduces to D.

Here is a detail about paths in the fibres. All reductions use
generic unit and associativity paths and (Z) relative to the sides.
On the outer boundary each such path is obtained by restriction,
hence depends on the prescribed sides alone. If the boundary
identification used in forming P or R differs from the one in
a reduction, the composite on the space of squares with fixed
boundary is homotopic to transport around a fixed boundary loop.
That is still an equivalence. Both composites being equivalences
suffices. We do not need a triangle or pentagon equating the paths.
Taking all t,b and all parameters proves the required equivalence
of objects by the mapping-space criterion. This proves the claim.

## 2. A retract argument for the family u↓X

We use the following elementary observation. If F is a family over
X and there is a map d : F → u↓X over X preserving cocartesian
arrows, taking some e over u to 1_u, then u↓X is a retract of F
over X.

In fact lift the universal arrow r : u → π(r) at e with parameter
u↓X. The target gives a map c : u↓X → F. Its lift after d and the
arrow L(1_u,r) are both cocartesian over that same universal arrow,
with the same source. Their targets agree over X. This gives
d c = id over X by the left unitor. We need no preservation claim
for c.

For clarity, the uniqueness used here comes from factoring each
lift through the other over the identity. The two resulting vertical
arrows are inverse by associativity and cancellation, hence give
a path by 8 in the fibre. Equivalently, on the objects of vertical
continuations precomposition by either lift is an equivalence onto
the same mixed-arrow object, so the comparison arrow acts by an
equivalence there and Question A applies in the fibre. This works
also at a variable target in the slice, by using arrows with fixed
projection throughout. In particular preserving the specified
lifts suffices for preservation of cocartesian arrows.

## 3. The interval has thin arrow spaces under (Z)

Apply §1 to 0↓I. Its transition from the fibre at 0 to that at 1
takes 1₀ to i up to units. The pair of points 1₀,i therefore
defines a map of transition data from the identity of *.
By naturality in 6 and uniqueness with specified data this gives
a preserving map from the identity family of I to 0↓I. By §2,
0↓I is a retract of I over I and hence equivalent to it. In
particular the objects of arrows 0 → 0 and 0 → 1 are terminal.

For arrows out of 1, use the endpoint family 1 → I proved by
subdivision in §1 of the partial answer. Every such arrow lifts
at its source, so it stays at 1. Since that endpoint is monic,
the arrow space from 1 to 1 is contractible and there are no
arrows to 0 in the nontrivial case.

Every point of I is in one of the two endpoint components. Indeed
apply 10 to the union of these components. The generating arrow
lifts between the two lifted points by full faithfulness, giving
a section of the full image over I. Consequently between any two
points of I the arrow space is empty or contractible.

## 4. The one fibre of the square that matters

Let Q = I ⊗ I, o = (0,0), v = (1,1), and C = o↓Q.
We will show that its fibre C_v is a retract of I. This only
needs the existence of maps supplied by naturality in 6. We do
not assume that all preserving maps descend from their end maps.

View Q as A ⊗ I with A = I horizontal. By §1, C is a family.
Write C₀,C₁ for the top and bottom families over A and h : C₀ → C₁
for transport down the square. We make a second family with a
preserving map to C as follows.

1. Take R₀ = id_A. There is a preserving map j₀ : R₀ → C₀
   starting at 1_o. Indeed choose the point 1_o in the left
   fibre and its transport in the right fibre, then use 6 on
   the map from the identity transition of *, exactly as in §3.
2. The section h j₀ of C₁ is an arrow a over i. Let its ends
   be x,z. Write U,V for the left and right fibres of C₁ and
   l : U → V for its transition. Factor a as a chosen lift at
   x followed by a vertical arrow m : l(x) → z by 6.
3. Take R₁ over A to be the family of the point 0 : * → I.
   The map of transitions to l given by x : * → U and
   m : I → V induces a preserving j₁ : R₁ → C₁. This uses
   naturality at the terminal base. In R₁ follow the specified
   lift at its source point by the vertical generator i in its
   final fibre I. The composite is a section k of R₁ over A
   using the right unitor. By construction j₁ k = a over A.
4. Apply 6 over A to k : R₀ → R₁. The maps j₀,j₁ are preserving
   over A and their square with k,h commutes by step 3. Thus
   naturality gives a preserving map d : R → C over Q sending
   the selected point over o to 1_o. Here it is essential that
   the transition k itself need not be preserving.

In using 6 on an existing family we identify it with the family
of its own end data by uniqueness with those data. Equivalences
over the base preserve the defining comparisons. Choices of
cocartesian lift can be compared by the unique vertical equivalence
of §2, including with the parameter of the transition.

Now §2 gives C_v as a retract of R_v = I. For two specified points
of C_v their arrow space is a retract of the corresponding arrow
space in I, using the homotopy of the retraction to transport
the endpoints. It is therefore empty or contractible by §3.

## 5. Return to the triangle

The arrows of C_v between fixed points are the squares with
constant top and bottom at o and v and specified vertical sides.
By 4 and units these are precisely the 2-cells between those sides.
In particular any two fillers from the source route of Q to
its target route agree relative to the two routes.

In the square test at the end of §5 of the follow-up answer,
transport the pasted triangle along the prescribed right unitor
of its bottom edge. Its filler and the given generator are now
in this same space. Contractibility gives the path there, and
the fibrewise equivalence of 4 returns a path over the required
unitor. This proves the single-triangle case under (Z). For
the general case use the rectangle note, §§1–3, starting from
terminality in §3 here. This replaces the earlier appeal to
vertical composition (review P-1). Thus we get the conclusion of
Fact 2 subject to the dependencies of that fact.

Neither the grid calculation nor the retract argument proves (Z).
Axiom 4 supplies squares with the two required boundaries. Their
horizontal and vertical composites have the boundaries of the
two identity squares, but boundary agreement alone is insufficient
at that stage.

## 6. A weaker premise for the grid

It suffices that M | N be invertible **vertically**, with its
constant left and right sides held fixed, and that M / N be
invertible **horizontally**, with its constant top and bottom
held fixed. Here an arrow of a fixed-end arrow object is
invertible in the sense of 2. This formulation avoids requiring
an identification between the two possible presentations of a
globular cell by collapsing different sides of the square.

Indeed M | N then deforms to V(i) fixing the top and constant
sides, allowing the bottom to trace a loop at i. To see this,
deform to a constant arrow in the fixed-end object and use the
reverse of the induced source path on that constant arrow.
The resulting source loop is canonically null. Using the target path instead, deform
M / N to H(i) fixing the right and constant sides, allowing a
loop on the left. Substitute y for i. In PR the first deformation
is used in the bottom row, so only the outside bottom changes.
In RP the second deformation is used in the left column, so the fixed
right side glues to B and the loop is on the outside left. In both grids any extra transport is on
the prescribed boundary and independent of the input filler.
The two composite maps are still equivalences, as in §1.

Conversely, under the conclusion of §3 that the object of arrows
0 → 1 is terminal, the horizontal arrow M / N with fixed top
and bottom is automatically an identity up to a relative path.
For the other direction use axiom 4 for the square with constant
left and right sides. Its filler is a 2-cell on i up to unit
paths. The space of such cells is contractible by the same
terminal object, using squares with constant top and bottom
and 4. Thus both relative equations follow for any minimum
and maximum. In particular the interval test is equivalent,
under the hypotheses here, to terminality of this one hom
object.
