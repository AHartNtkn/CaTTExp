# From the interval test to all dimensions

This is a conditional proof of Fact 2 of the follow-up. Use its
naturality assumption, and suppose K_I(0,1) is terminal, equivalently
suppose B by the chain and rectangle notes. Write K_X(a,b) and Σ as
in the suspension note, with time on the right. We use that note
throughout. We do not use descent for maps of families, a Yoneda
lemma for preserving maps, or a strictness assumption on the maps
splitting the cube retractions.

## 1. Recovering the two arrows

For X = A ⊗ I one actually has the following equivalence, with
the notation of §4 of the suspension note, for any a,d in A.

    {(r : a → s, g : s → d)} → K_X(f₀(a),f₁(d))
    (r,g) ↦ f₀(r) ; v(s) ; f₁(g)

Here v is the universal vertical arrow, and the source is the
fibre of R₁ at d. There is no contraction hypothesis on A in
the construction of R or in its split epimorphism onto this hom.

Indeed take the section given by transport in R from 1_a.
Transport along a composite agrees with successive transports.
For this, fix the final target and base continuation b in the
test of 6. Apply the comparison for the second lift with b,
then the comparison for the first with the second base arrow
followed by b. Reassociate the two composites in total object
and base by the same generic associativity path. This is the
comparison for the composite lift, hence an equivalence. The
uniqueness argument of the interval test §2 now compares targets.
This argument works in the parameter of the pair (r,g).

On the first row the grid lift takes 1_a to r by units. The
transition k inserts the identity at s. On the second row
transport along g keeps r and takes that identity to g. Thus the
section after the displayed map is the identity too. On the
first row alone the same proof gives the ordinary hom of A,
using j₀ and transport along the included arrow.

For the second row alone use the terminal endpoint family and
the cylinder calculation of §2 of the suspension note. Every
arrow starting there stays there, and there are no arrows back
to the first row in the nontrivial case. In the trivial case
all the requested equations hold immediately.

## 2. Reading cells in a hom

We spell out the convention involved in passing between quotients
of cylinders. For chosen a,b there is a natural identification

    Map(Dʲ,K_X(a,b)) ≃ {(j+1)-cells of X with outer ends a,b}.    (1)

For gaunt targets it respects the globular faces. At j = 0 this is the definition.
Apply 4 to Dʲ ⊗ I with both end diagrams constant. The side
boundary is exactly the pair of parallel cells at the preceding
stage. The two Gray boundary words reduce to the source and
target side cells by units. More explicitly in the source word
the crossing top face is the source (j−1)-face times i, and in
the target word it is the target (j−1)-face times i. All other
pasted pieces are in the ends. This is the usual prism boundary
rule, also obtained by taking the two signed boundaries of
Dʲ times i, where the sign of the end term alternates with j.
In the chosen binary bracketings, subtrees in an end are constant.
On the branch containing the crossing face each adjoining end
piece is an identity on the attaching cell, since that attachment
lies in the constant end. Thus 3 strips these pieces successively,
with the lower face identifications given by the same reductions.
For precision, before discreteness one can work just with the
following comparisons of spaces. Map the cylinder side data to
the globular boundary by the two actual bracketed words in 4.
This is an equivalence by induction. At j = 1 the two maps on
arrows are unit translations. At the next stage first fix the
common lower side data. The boundary of each word is determined
by these data alone. The reductions on that boundary use the
lower words and their units, so the map on common lower data is
the previous boundary comparison up to those paths. Over it,
each of the two independent top side fillers is carried to
itself with constant end pieces attached, hence by a relative
unit path to a transport of that filler. Even a change of the
boundary paths by a loop depending on the fixed lower data gives
an equivalence on this fibre. This proves the induction on the
boundary comparisons. Over each comparison the map on spaces of
fillers is the equivalence of 4 itself. This proves (1), including
the version comparing restriction to the boundary. In discrete
spaces all the face identifications are equalities.
It uses the bracketings in 4, not an equation for an arbitrary
higher operation with degenerate inputs. It makes no assertion
yet about the image of a degeneracy under (1).

When testing against gaunt objects, the globe obtained by suspending Dʲ with time on
the right represents the same functor under two vertices as
Dʲ⁺¹. These comparisons commute with face inclusions by (1).
Consequently, once both shapes are known to be gaunt, the
realization of a suspended globular diagram is Σ of its
realization by Yoneda on gaunt objects under two points. Indeed glue the face comparisons in
the category under two points, where Σ preserves colimits by
its adjunction with K. Equivalently glue one globe at a time
along faces, keeping the same two outer vertices. Both shapes are indeed retracts of cubes by the two versions of
the suspension retraction. We use this consequence only after §3.
This argument does not interchange arbitrary tensor factors.

## 3. Discreteness

Call an object gaunt here if each space of cells, including its
space of points, is discrete. We record details of the point
argument since keeping track of components alone would not imply
gauntness.

A map as in 10 induces equivalences on spaces of fillers of globes
with fixed lifted boundary in positive dimensions. For arrows this
is given, and for higher cells use (1) with the two outer vertices
fixed and the equivalence of hom objects, on both cell and boundary.
Thus in a presentation by globe attachments all points belong to
the components of the listed vertices. Apply 10 to that union of
components and lift the presentation successively, obtaining a
section. This applies also to cubes, by the attachment description
in §1 of the rectangle note.

When K_X(x,x) is terminal the component of x is contractible.
On the copower of * by this component compare the universal point
with the constant x. In both directions there is a contractible
space of arrows with these ends, by taking sections of the
pointwise contractible spaces. The same holds for endomorphisms,
so 8 supplies a path between the maps, contracting the component.

Now induct on cubes starting at *. Section 1 shows terminality
of the vertex endomorphism objects at the next stage and gauntness
of all the vertex homs. Indeed the same-row homs are gaunt by
(1) at the preceding stage, and the pairs object is a limit of
gaunt objects. The tensor arrow object of a gaunt A is gaunt
by 4, since each Dʲ ⊗ I diagram is given by a finite diagram
of cells with their boundary conditions, all in discrete spaces.
The point argument and (1) finish the induction. By the explicit
retractions of §3 of the suspension note every tensor product in
Question 1 is therefore gaunt, including single pasting shapes.

## 4. Which operations are strict?

First give the cells of any gaunt X an auxiliary strict structure.
Use (1) recursively. On arrows use the given composition, and
at the next levels use the structure inside each hom. Composition
across an object is induced at every level by the map

    K_X(a,b) × K_X(b,c) → K_X(a,c)

given by composition with a common parameter. This construction
is functorial in maps of gaunt objects and preserves products.
To see all these assertions simultaneously, work up to dimension
n, starting with sets in dimension zero. The homs are gaunt by
(1). By induction the displayed map induces a strict functor up
to dimension n−1, so preserves the inner compositions and identities,
which is the interchange required across an object. Associativity
and units for these functors follow by applying the construction
to the paths of maps on triple products and on single homs.
These paths come from associativity and units with parameters.
The identity object in each endomorphism hom is the identity
arrow. Functoriality follows because maps preserve that arrow
and the displayed composition map, and (1) is natural. Products
follow from the limit description of homs. This induction defines
compatible strict structures in every finite dimension.

For a globular diagram P this auxiliary structure on [P] is the
free strict one on P. Write P as a string of suspensions of
smaller diagrams. The vertices are exactly the listed vertices
by §3 and separation by the edge projections to I. The hom from
vertex l to vertex m for l < m is the product of the intervening
smaller realizations, by §§1, 2 and 4 of the suspension note
and (1). The comparison from each smaller realization is η,
so (1) takes its generating cells to the corresponding suspended
generators. Reverse homs are empty and endomorphism homs terminal.
Composition is concatenation, since the projections delete all
but one factor and then units apply. Applying the induction on
smaller diagrams and product preservation gives precisely the
strict free category description. Indeed a strict map out of this
string is specified by the vertices and one strict map into the
appropriate hom for each adjacent pair, extended to tuples by
composition.

Finally a diagram of dimension n has at most one n-cell with
given boundary for n positive. For n = 1 it is a chain, and for
larger n reduce to the product of the smaller diagrams just
described, where factors of dimension below n−1 contribute only
identities at that level. This also proves there are only
identities above the dimension of a diagram.

It follows that the identities and operations of 3 agree with
their strict values on every gaunt target. Induct on dimension,
checking identities first on the representing lower globe and
each operation on its own representing diagram. The ends have
the required values by induction, and uniqueness at the top
forces the strict value. Substitution along the map naming the
input diagram preserves the auxiliary structure by functoriality.
This step avoids assuming that the identification (1) preserves
the given composition of two higher cells.

For a tensor of shapes, the strict Gray product of the free
categories is presented by the tensor generators with their Gray
boundaries (equivalently, attach the globes successively using
the strict Gray cylinder rule). These generators have those
boundaries in the auxiliary category by 4 and the operation
comparison just proved. Thus there is a strict functor from that
presentation to the auxiliary category carrying each generator
to its namesake. As in Theorem E of §4c of the connection note,
only existence of this functor is needed. Every composite is the
image of its strict value, so equal strict values give equal cells.

This proves the implication asked of Fact 2 under the corrected
hypotheses. It leaves open whether the interval premise follows
from those hypotheses.
