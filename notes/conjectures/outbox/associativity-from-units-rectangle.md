# Two adjacent squares and the vertical composition issue

**Correction to §5 of the follow-up answer (review P-1).** The
fibre inclusion preserves composition, but an equivalence of spaces
describing its arrows by 2-cells does not on its own identify that
composition with axiom 3. This note supplies a different argument.
Use the corrected naturality assumption, associativity from §§1–4
of the follow-up answer, and the grid and chain comparisons. No
compatibility of the two compositions of vertical cells is assumed.

We prove that terminality of K_I(0,1) gives the **whole** pasting
law, including the case y = 1. Here K_X(a,b) has S-points given
by arrows S ⊗ I → X with ends a,b. We then explain why the
single-triangle reduction still works. The terminality premise
itself remains open.

## 1. From the interval to the chain J of two edges

Under the premise, §§6 and 1–3 of the interval test apply. Thus
K_I(a,b) is terminal for a ≤ b among the two vertices and initial
for 1 → 0. Every point belongs to an endpoint component by 10.
Each such component G is contractible. Take the copower S of *
by G. From the universal map S → I to the constant at the chosen
endpoint, and back, there are arrows, unique up to contractible
choice. Indeed these spaces are spaces of sections over G with
contractible fibres, since tensor preserves colimits. Both
composites are identities for the same reason. By 8 the maps
are joined by a path. This contracts G.

Consequently maps of a cube to I form a discrete space and are
determined by their vertices. Here are the details.

* Every nonempty space of n-cells of I with prescribed boundary
  is contractible. For n = 1 this was proved above. For n > 1
  fix outer ends a,b. If the boundary exists then K_I(a,b)
  is terminal. Maps Dⁿ⁻¹ ⊗ I → I constant at a,b on the two
  ends are maps Dⁿ⁻¹ → K_I(a,b). The space of such maps and
  the space for the boundary of Dⁿ⁻¹ are contractible. By 4
  the fibre of restriction is the space of n-cells with the
  prescribed cylinder composites as ends. This proves the
  assertion for every globular boundary with outer ends a,b:
  by induction the space of pairs of parallel (n−1)-cells
  with those outer ends is contractible, filling the lower faces
  successively, with identities giving existence over the repeated
  identity boundary. Thus one boundary suffices.
* Cubes are built by attaching globes, with no new vertices
  besides the cube vertices. Inductively tensor the presentation
  with I. A globe attachment gives the two end globes and one
  higher globe by 4, the old boundary cylinder already being
  present. The assertion follows by restriction at each attachment.
* For an arbitrary source, maps into I are discrete and detected
  by their values on points. The property is closed under colimits
  of sources, since limits of discrete spaces are discrete and
  their projections jointly detect equality. Use colimit generation
  by cubes as in §3 of the partial answer.

In particular every S ⊗ D² ⊗ T → I factors through the collapse.
First take S,T cubes. Precompose with the quotient from the square
in the middle. The map and its source degeneracy agree at every
vertex and also on the two collapsed pieces, so agree on the
pushout by discreteness. Extend in each variable by colimits as
above. Thus by 5 both minimum and maximum descend to I × I.

Let J be the chain with edges p,q. It is a retract of I × I.
Include it along the bottom and then the right side, with vertices
(0,0),(1,0),(1,1). For a retraction use the cartesian exponential
with variable s, and compose the arrow from p to the constant
middle vertex given by p(max(s,t)) with the arrow from there to
q given by q(min(s,t)). Uncurry with t the second coordinate.
At t = 0 the result is p and at s = 1 it is q by units.
The restrictions coincide at the joint with the constant unit
identification since both arrows there are constant. Hence this
splits the inclusion.

Maps into J are therefore discrete and detected on points. Its
points are the three vertices: use 10 on their components and
lift the two edges. Between vertices a,b there is a unique arrow
for a ≤ b and none otherwise, by the two projections and the
chain composites. In particular every diagram in J commutes
whenever the corresponding maps agree pointwise. The same
discreteness applies to maps into its tensor arrow object.

## 2. The object of arrows across the rectangle

Take Q = J ⊗ I with upper left corner o and lower right corner v.
Use the family C = o↓Q → Q of the grid calculation in §1 of the
interval test. We only need (Z), already available by terminality.
We show that C_v is a retract of the object of arrows of J
ending at its last vertex. The latter has at most one arrow
between any two points: a square in J is determined by its sides,
and the sides in question are unique. Thus between any two points
of C_v the arrow space is empty or contractible.

Here is the comparison. Write C₀,C₁ for the two restrictions over
J and h for transport between them. Denote the row maps by
f₀,f₁ : J → Q. For points in row d an element of C_d is an arrow
from o to f_d(a). A lift at r over b in J is the square

    H(r) / M(f_d b),

by base change of the grid formula. This formula applies to
maps with arbitrary common parameter on the left.

Use R₀ = id_J and R₁ the object of arrows of J projected to the
target, with k the identity-arrow section. R₁ is a family by the
same grid calculation with variable source. More explicitly a
square over b at g with source leg an identity and target leg b
goes to g ; b. For every continuation the comparison is an
equivalence: keeping its source leg fixed, the composite square
can be factored by the same two grids, which never require the
top edge of B or D to be constant. The new top edge is the old
one up to units. Equivalently one can use thinness of J and 4,
since the required comparison of routes is then automatic by
associativity. In particular these lifts leave the source fixed.

Define j₀ : R₀ → C₀ by the arrows from the first vertex of J to
the varying vertex, mapped along f₀. The required map J ⊗ I → J
exists by restricting coordinatewise minimum on the square:
for a vertex represented by (s,t) use (min(s,w),min(t,w)) and
then the retraction, where w is the interval variable. At the
ends these are the first vertex and the given vertex. The section
is preserving. In J its square at a parameterized arrow b agrees
with H(g) / M(b) for g the arrow from the first vertex, since
maps into J are detected at points. More precisely for parameter
S compare on S ⊗ I ⊗ I by testing S on cubes and using the
vertices of the resulting cubes. Apply f₀.

Write a = h j₀, a section of C₁, and denote its arrow at s by
a_s : o → f₁(s). Define

    j₁(g : s → t) = a_s ; f₁(g).

This is a map R₁ → C₁ over J by composition in the last tensor
slot, with j₁ k = a by units. It preserves cocartesian arrows.
Indeed on the specified lift over b at g, the source stays fixed
so a_s contributes H(a_s). The second factor contributes
H(f₁(g)) / M(f₁(b)). Thus the result is the specified lift at
a_s ; f₁(g) by vertical associativity. Here one must take care
with associativity of the **whole squares**. Rebracketing is
performed in the residual with the horizontal coordinate among
the parameters. On the left and right sides it gives the ordinary
associativity paths, and on the bottom and top it uses only
identities, as detailed below.

At the top all three arrows are constant at o, so the path comes
from *. At the bottom the arrows are two identities at f₁(s)
and f₁(b). The path and the unit comparisons there are images
from J, whose mapping spaces are discrete. Thus the path is
compatible with the pullback defining C₁. Changes of source and
target by the side paths do not affect cocartesianness. This
calculation works with the full parameter of the lift. It suffices
to check the specified lifts since any other cocartesian lift
differs by a vertical equivalence as in §2 of the interval test.

Now apply 6 over J to k and the preserving maps j₀,j₁. By
naturality and uniqueness with the given data we obtain a
preserving map R → C taking the selected initial point to 1_o.
By the retract argument in §2 of the interval test, C_v is a
retract of R_v as claimed.

## 3. Realizing any pasting datum

Label the vertical arrows of the rectangle d₀,d₁,d₂, the top
edges p,q and the bottom edges b,c. Write the square fillers as

    A : d₀ ; b → p ; d₁,      B : d₁ ; c → q ; d₂.

Take r = d₀, y = b ; c. Use A whiskered on the right by c and
B whiskered on the left by p. With reassociations these give

    μ : r ; y → p ; (d₁ ; c),     κ : p ; (d₁ ; c) → p ; (q ; d₂).

Both sides of the pasting law, after moving the bottom by the
specified right unit, have fillers between the same two routes
o → v. These fillers agree by §2 and the fibrewise equivalence
of 4. Hence the law holds here with exactly the prescribed base
path.

For any datum in X, map Q to X by taking p,q,c to identities,
d₀ to the given r, b to the given y, d₁,d₂ to the given two
successive targets and A,B to the given μ,κ moved by units.
Such a map exists by 4 on the two squares and their pushout.
The displayed whiskerings reduce by the relative units of 3.
There is no residual ambiguity in the reassociations: any two
paths between the reduced boundary words in question are equal
when they come from those words alone. Indeed each word after
substitution is a string of identities with at most two
nonidentity letters, represented by *, I or J. In these three
objects all mapping spaces into them are discrete, by §1.
Apply this to the generic unit and associativity paths before
mapping into X. In particular the paths used on the common
middle arrow coincide. The resulting datum is therefore the
given one, and naturality gives the required path in X.

This includes y = 1 without using the assertion that the fibre
description of vertical arrows preserves binary composition.

## 4. Consequence for the earlier reduction

Suppose (†) of the follow-up answer, namely the pasting law just
for an identity first filler. Substitution gives this case for
all r,y and all second fillers. At y = 1 take the second square
to be the actual identity H(r), using its filler under 4.
The right unit for composition with H(r) and (†) show that
[1; 1] is H(r), moving along the units on r. The base unit
paths at the constant arrow are induced from *.

Take M with unit filler. Hence H(r) / M(y) is [y; 1] by the
two projections of the chain comparison, §4 there. Now (†)
says precisely that (6) in that comparison is an equivalence:
on the filler space it is homotopic to the identity. By §3
there, up to and including the invocation of the section and
retract for 0↓I, K_I(0,1) is terminal. That step only uses
the elementary part of the grid argument and does not invoke
the passage from (†) to general fillers. Apply §§1–3 here to
finish the proof, avoiding the disputed step entirely.
