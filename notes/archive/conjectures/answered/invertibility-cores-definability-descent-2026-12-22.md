# Descent tests for decorated cores

The answer depends on the cells meant by “maps glue likewise at every
level.” If the comparisons are unrestricted lax cylinders, there is a
counterexample in the ambient and in every proposed fixed-degree
decoration. Ordinary pseudo descent has no such obstruction. For
distinguished arrows, the pseudo comma condition gives an explicit
classification, from which pseudo descent and preservation by base
change follow. For every fixed degree $r\ge2$, the pseudo base-change clause fails
when fibrations are interpreted by the recursive comma criterion.

## 1. Unrestricted lax comparison fails

Use the constant point diagram over the unmarked interval. Its lax
colimit is $I$. Write $D=D^2$, with parallel arrows $f,g:0\to 1$
and $\alpha:f\Rightarrow g$. Over the colimit take the two product
fibrations
$$
                  I\times I\longrightarrow I,\qquad
                  I\times D\longrightarrow I .
$$
The transports are identity functors. Work with least decorations if
interpreting the diagram in a decorated model. All the product and
walking shape calculations below are then the underlying ones.

A local map with unrestricted lax comparisons can select $f$ at
one endpoint, $g$ at the other, and the Gray square with identity
vertical sides and filler $\alpha$ as edge comparison. Choose the
order of the endpoint maps to match the side convention. The endpoint
maps are maps of fibrations over the point. There is no higher
compatibility to check in the index. A global map over $I$ would
have second coordinate a functor $I\times I\to D$. Its vertical
sides would be identities, since there are no other endomorphisms
at the two vertices of $D$. Its product square would require an
invertible comparison of $f$ and $g$. No such comparison exists.
Nor can equivalences of the local endpoint maps exchange $f$
and $g$. Hence this choice cannot glue even up to equivalence.
It already fails for a global map with no cocartesian-preservation
requirement.

This is a test of the raw lax comparison convention. Gepner–Heine
use oriented categories of fibrations with a specified mixed
condition on their higher morphisms. The preceding unrestricted
square is inadequate as a description of descent data in that
theory. See [Fibrations, §4.3](https://arxiv.org/html/2607.18418v1#S4.SS3)
and [Colimits, Theorems 1.8.1–2 and Corollary 1.8.4](https://arxiv.org/html/2608.02592v1#S1.SS8).
The [repository's right morphism analysis](../../../conjectures/answered/lax-straightening-all-functors-2026-12-22.md)
gives the product-square calculation and spells out the off-diagonal
comparison objects. The counterexample therefore cannot establish
failure of genuine Gepner–Heine descent.

## 2. The pseudo comma condition with distinguished arrows

In this section the distinguished class is in degree one. For
$p:E\to B$, use the pseudo arrow object and the comparison
$$
     E^I\longrightarrow E\times_{B} B^I
$$
with source as the evaluation on the right. Cocartesian lifts give
its fully faithful left adjoint on underlying objects. Higher
fibration conditions use the usual iterated homs and alternating
variance. See [Fibrations, Corollary 3.2.11](https://arxiv.org/html/2607.18418v1#S3.SS2).
Distinction in the arrow object is detected on its source and target
components. Consequently the following conditions characterize when
the comparison's left adjoint preserves the decoration.

- Transport along any base arrow preserves the distinguished arrows
  of the fibres.
- A cocartesian lift of a distinguished base arrow is distinguished.
- A distinguished arrow over a distinguished base arrow has
  distinguished fibre part in its cocartesian factorization.

The first two conditions follow by applying the left adjoint to
squares with equal horizontal base arrows and with source-side
identity, respectively. For the second use the square from
$(x,1_{p x})$ to $(x,f)$ with endpoint component $f$. For the
third apply it to the square from $(x,f)$ to $(y,1_{p y})$ with
source component the given distinguished arrow $x\to y$ and
endpoint component $1_{p y}$. The resulting target component is
the fibre part. Conversely, in a marked square in the comma object,
the source component factors as a cocartesian lift followed by its
distinguished fibre part. The induced target component factors as
a lift of the distinguished target-side base arrow followed by a
transport of that fibre part, up to the invertible comparisons of
cocartesian transport. Closure under composition and repleteness
make that target component distinguished. The source component
was distinguished already. This proves the left-adjoint test. Its
unit and counit lift because the pseudo interval with least
decoration imposes the preservation requirement at its vertices.
Fixed-endpoint homs carry every arrow as distinguished by the
same fibre calculation as for the lax hom in the core analysis,
so the higher underlying fibration conditions impose no extra
arrow-decoration test there.

Equivalently, for each underlying fibration, choose a class in each
fibre preserved by every transport. Give the total category exactly
the arrows projecting to distinguished base arrows whose fibre
parts are distinguished. This is closed under composition: the
fibre part of a composite is obtained by transporting and composing
the two fibre parts. The class is independent of the choice of lift
by repleteness, and includes equivalences. The tests above then give
the required decorated fibration. A cocartesian map of these
fibrations preserves the decoration exactly when its restrictions
to the fibres do, since it preserves lifts and the factorization.

## 3. Descent consequences for degree one

**Pseudo descent.** Use the ordinary cartesian classifier whose
objects are decorated categories and whose morphism objects are
the full subobjects of the cartesian functor objects on
decoration-preserving functors. Composition restricts because
preservation composes, and a functor is an equivalence in this
classifier precisely when it has a decoration-preserving inverse.
Unstraightening after forgetting the fibre decorations, and then
using §2, identifies ordinary functors into this classifier from
$VB$ with the decorated cocartesian fibrations over $B$. Here
morphisms in ordinary straightening are maps preserving the
cocartesian cells, with the strong comparison convention.
Indeed a diagram valued in the classifier is an ordinary
straightening diagram with a marking on each fibre and a
preservation condition on every transport. The full morphism
objects add no further requirement to its coherences. The
characterization of maps in §2 gives the same description on
morphisms. The underlying category of a pseudo colimit of
decorated objects is the pseudo colimit of their underlying
objects, by the colimit construction. Mapping into the classifier
thus gives pseudo descent for objects and cocartesian maps with
pseudo comparisons.

**Pseudo base change.** Let $B$ be the pseudo colimit of $B_i$
and $p:E\to B$ a decorated cocartesian fibration. Use the ordinary
pseudo base-change assertion on underlying objects, as in item 7.
It remains to check the generated marking on the resulting total
category. Every marked base arrow is a composite, up to
equivalence, of images of marked arrows of the pieces and
equivalences. Lift each factor cocartesianly at its current source.
For an arrow from a piece this occurs in the pullback over the
piece, where the lift is distinguished. At a change of representative
of an endpoint, lift the equivalence, which is distinguished in
the total category. Composites of these lifts give a cocartesian
lift of the original base arrow. The whole arrow differs from that
lift by a distinguished fibre part, by §2. Its target occurrence
can be chosen in a piece. In fact the pseudo colimit is essentially
surjective on objects from the pieces, by the full-subobject-on-points
test and the colimit property. Fibre arrows at that occurrence
already appear in its pullback. Thus the marked total arrow belongs
to the class generated by the pullbacks. Conversely every generator
from a pullback is distinguished in the total category, proving
equality of the markings.

**Truncated groupoidal base descent.** In the degree-one classifier
the maximal groupoid on $d$-truncated fibres is a
$(d+1)$-type under the truncation convention of item 7. Its
path spaces are spaces of equivalences of decorated fibres.
These are unions of components of mapping spaces into the
underlying truncated objects, hence $d$-types. The classifier
of a family over a groupoid takes values in this maximal
groupoid, so factors with contractible choice along the specified
truncation of the base. This proves descent in the sense of the
truncation comparison. In particular it also gives uniqueness of
compatible equivalences of such families.

### Oriented gluing in degree one

For the formulation in which compatible data are cones into the
ordinary cartesian classifier described above, the construction
extends to partially lax colimits. Given a cone of classified
decorated fibres, its local maps are functors $VB_i\to\mathcal L$,
where $\mathcal L$ denotes that classifier. Its comparison data
are the specified oriented comparison cells with values in
$\mathcal L$. Since forgetting a fixed-degree decoration preserves
the partially lax colimit, the oriented mapping-out property
gives $VB\to\mathcal L$ with the same data. Apply the decorated
unstraightening of §2. The same mapping-out property on morphism
objects gives the higher gluing in this classifier convention.
For a cocartesian morphism the extra degree-one condition is
exactly that its fibre functors preserve distinguished arrows.
With minimally decorated globe parameters the decoration on the
total-space cylinder is generated by the distinguished cells
on its pure total-space faces. Thus the decorated condition
imposes preservation there and leaves the underlying
Gepner–Heine mixed tests in force. This interpretation of item 7,
including pseudo base change and truncated groupoidal descent,
still has the proper globe image $I^\flat\to I^\sharp$.
It gives independence in the degree-one classifier formulation.

There is an important distinction if cone edges in a proposed
descent equivalence are required to be mark-preserving functors
between the decorated total spaces over each piece. In general
the ordinary lax transition functor extracted from a global
decorated fibration does not preserve those total-space marks.
Here is a test. Take the unmarked interval indexing the constant
piece $A=I^\sharp$. The base of the colimit is $A\otimes I$,
in the convention with interval last. Use a classified cone
from the constant point fibre to the constant $I^\flat$ fibre.
Its lax edge has values $0,1$, with the comparison given by
the arrow $0\to1$ of $I^\flat$. Choose the direction as in
the right-morphism convention in
[the repository's cone example](../../../conjectures/answered/lax-straightening-all-functors-2026-12-22.md).
This is allowed in the classifier. Both endpoint transports
preserve the decorations, and a comparison between the two
point-fibre functors is an ordinary arrow of $I^\flat$.
The resulting global fibration satisfies the decorated comma
tests by §2. Its transition on total spaces over $A$ is the
section of $A\times I^\flat\to A$ with second coordinate $1_I$.
The distinguished edge of $A$ goes to the pair of the two
nonidentity edges, which is not distinguished in
$A\times I^\flat$. Hence this version of restriction does
not even produce a decorated comparison. One-way gluing of
cones already classified in $\mathcal L$ does not require
that stronger equivalence with total-space cone data.

## 4. Pseudo base change fails in every fixed degree $r\ge2$

Use the fixed-degree decoration with pure tensor marking from the
core analysis. Let $A_i=B^r\mathbb N$ for $i=1,2$. This is the strict
higher category with one cell below degree $r$ in each dimension,
$\mathbb N$ in degree $r$ with addition for compositions, and only
identities above degree $r$. Give each $A_i$ the maximal decoration.
Form the pseudo pushout
$$
                      B=A_1^\sharp\amalg_* A_2^\sharp .
$$
It has a map $q:B\to (B^r(\mathbb N^2))^\sharp$ sending the two generators
to $(1,0)$ and $(0,1)$. The underlying $B$ has only invertible
1-cells. Indeed each $A_i$ does, and the full subcategory of the
ambient with this property is closed under pseudo colimits. Its
inclusion is left adjoint to the ambient $\{1\}$-core. The claims do
not require the pushout itself to be the strict commutative monoid
object $B^r(\mathbb N^2)$.

Give the same underlying object $VB$ the decoration
$$
 E=\bigl(VB,\ \{a:\text{the value of }q(a)\text{ is on the diagonal of }\mathbb N^2\}
                  \cap \{\text{distinguished cells of }B\}\bigr).
$$
This class is replete, contains the equivalences, and is closed
under all the required compositions and whiskerings. Diagonal
entries are closed under addition, and the lower whiskers in the
target are identities. Let $p:E\to B$ be the identity after
forgetting the decoration.

**The comma tests.** Underlying, every lift test for $p$ is a test
for the identity. In degree one, the pseudo comma restriction
\[
   E^I\longrightarrow E\times_B B^I
\]
is an equivalence also with the decoration. An $r$-cell of the
pseudo arrow object has equivalent endpoint $r$-diagrams in $VB$.
In fact it is a map $D^r\times I\to VB$ whose interval components
are equivalences since all the $1$-cells of $VB$ are invertible.
It therefore gives an invertible comparison in the cartesian
functor object. An allowed $r$-cell of the comma object has
distinguished source diagram in $E$. Repleteness gives a
distinguished target diagram in $E$ as well, precisely the test
for it to land in $E^I$.

For the recursive higher conditions, forming a fixed-endpoint hom
makes the decoration maximal, since the $r$-cells evaluate to
identities at the fixed endpoints. Each hom comparison for $p$ is
thus an equivalence, and the whiskering condition holds for the
underlying identity. The same example passes the parametrized
pseudo-cotensor lift tests using the relevant higher source or
target inclusions $D^{j-1}\hookrightarrow D^j$, $j\ge2$. For such a
test, a decorated cell in the pseudo cotensor is tested at every
vertex of $D^j$. Those vertices already occur in $D^{j-1}$. So
the underlying inverse to restriction
\[
  E^{D^j}\longrightarrow E^{D^{j-1}}\times_{B^{D^{j-1}}} B^{D^j}
\]
preserves the decoration. These equivalences apply to either
variance. This is the comma interpretation obtained by applying
the pseudo tests and the recursive hom criterion in
[Fibrations, Corollary 3.2.11 and Proposition 3.2.12](https://arxiv.org/html/2607.18418v1#S3.SS2).

**The failure.** In each of the two pullbacks $E\times_B A_i^\sharp$,
every distinguished $r$-cell has $q$-value zero. The diagonal
intersects each coordinate axis only at zero. The same holds on
the pullback of the common point. Therefore the class generated
in their pseudo pushout still maps to zero. But $E$ contains a
distinguished $r$-cell of value $(1,1)$. Compose the two generator
images along their common identity $(r-1)$-boundary, transported
along the invertible comparisons at the common point if needed.
The generators and the transported composite are distinguished
in $B$, and the composite lies in the inverse image of the
diagonal. The base-change comparison from the pseudo pushout
of the pullbacks to $E$ cannot reflect that marking by an inverse
over $E$. The obstruction detects an actual distinguished cell,
independently of which representative models the underlying
pseudo pushout.

This also isolates a difference between two definitions of a
decorated fibration. An added test that explicitly requires a
distinguished lift of each distinguished $r$-cell excludes $p$:
the first generator is distinguished in $B$ but its lift over
the identity of the underlying object cannot be distinguished
in $E$. The decorated comma tests do not imply that added test.
The counterexample rules out item 7 for the stated recursive
comma interpretation in higher degrees. It leaves open a descent
theorem for a strengthened fibration definition, and does not
give a failure of Gepner–Heine's theorem in the unadorned ambient.
