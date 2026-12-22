# Discreteness and strict acyclicity for planar presentations

This answers Q1 of *Homotopical Squier theorem for planar ∞-operads*.
The companion *Critical branchings in planar trees* applies the result to Q2
and gives a direct proof of Q3.

**Theorem.** For the presentations in the question, the following are equivalent.

1. Each component of each operation space is weakly contractible.
2. In the free strict operad in strict ω-groupoids, every parallel pair of
   positive-dimensional cells has a filler.

Both component operads are the ordinary presented operad P. Throughout,
dimension means dimension **in an operation space**, so a generator of
the prompt of degree k has dimension k − 1. Colours are fixed.

There are two issues with applying the groupoid argument directly. Free
operad attachment produces products of cells. And the strict object makes
a square of independent moves commute already among paths. We will keep
the products in the space, and compare to the strict object by counting
one marked generator in a context. The main calculation (§§2–3) uses the
incidence map from vertices to edges of a planar tree. It works even for
operads with constants, units and noncancellative unary composition.

## 1. A cellular model

Use compactly generated spaces and strict topological non-symmetric
operads with the given colours, with weak equivalences and fibrations
tested on each profile. Here are details of the model input. The free
functor is the sum of products over coloured planar trees. The usual
transfer from collections works by the path-object argument (all objects
fibrant, paths with pointwise composition, and the small object argument
on free generating maps). To check the ∞-category being modelled,
pass to simplicial operads with the same colours and planar inputs.
The analogous transfer uses product-preserving fibrant replacement
and simplicial paths on fibrant objects. Realization and singular
complex give a Quillen equivalence since both preserve finite products,
the adjunction lifts, and equivalences are tested on collections.

In the simplicial model, realization of a simplicial object is the
diagonal. Indeed maps out of the diagonal are compatible maps of its
rows into the cotensors by the standard simplices, with operad laws
checked pointwise. This also computes derived realization after Reedy
replacement, since diagonal preserves rowwise weak equivalences of
bisimplicial sets. Thus the derived forgetful functor is conservative
and preserves geometric realizations. By ∞-categorical monadicity
the resulting model gives algebras over the planar tree monad in
spaces. The derived monad, including grafting and units, is the one
in the question since the free tree formula preserves equivalences.

Start with the initial operad and attach free discs along free spheres.
All stages are cofibrant. The ordinary pushouts compute derived pushouts
(the free sphere-to-disc map is a cofibration between cofibrant objects,
and the other object is cofibrant). The same holds for the sequential
colimit. Use cellular attaching maps, by cellular approximation. Write X
for the resulting operad. We will allow **arbitrary cellular attaching
maps** in the intermediate arguments.

At each profile its open cells are exactly trees of open generating
discs, with dimension the sum of the vertex dimensions. Include a point
for the empty unary tree. To see this, before imposing a boundary
identification take a tree of disc parameters. Replace any boundary
parameter by its attaching image and graft. Replacements at different
vertices agree in either order by operadic associativity. Induction on
the attaching stages gives the unique interior description, including
deletion of units. The quotient has the weak topology of these product
characteristic maps, by the free pushout construction (products preserve
colimits separately in compactly generated spaces). The boundary of a
product lands in smaller total dimension. This gives the CW structure,
with grafting cellular for the **total** filtration on products. In
particular the d-skeleton of a space need not be the operad generated
through dimension d.

The graph of vertices and edges is the graph of trees with one elementary
move in context. Its components give P in both models. In dimension two
there are exactly the generating discs in context and the products of
two edges in a tree. The latter impose exactly the commuting squares for
joint functoriality, including an inner move substituted at a leaf of
an outer one. This proves the fundamental groupoid comparison. Indeed,
paths modulo cancellation and these squares already give the free
groupoid-enriched operad on the moves. Compose paths by serializing
their steps in the several factors. Adjacent transpositions between
factors give the squares, so the result is independent of serialization,
associative and functorial, and satisfies the free property. Quotienting
by the generating disc boundaries gives both fundamental groupoids.

## 2. The complex D of generators in P-contexts

Work over the integers. Let A be the cellular chains of X, with
composition by the cellular cross product and grafting. As a graded
operad it is free on the oriented generators V, by §1. Orient products
using an order of the vertices and the Koszul sign when reordering.
The differential is a derivation. There is an augmentation
$A\to B=\mathbb Z P$ sending trees of points to their classes and
positive cells to zero.

For a graded operad L write $U_L(W)$ for trees with one distinguished
vertex decorated in a collection W and all the rest evaluated in L.
Explicitly there is one operation above the distinguished output
(towards the root) with a distinguished input, and one operation at
each distinguished input (towards the leaves). Allow identities.
Take direct sums of tensor products over the possible profiles and
slots. This is the free infinitesimal L-bimodule on W. Contexts compose
by substitution into the distinguished place.

Put $D=U_B(V)$. Mark a vertex of a tree, sum over all choices,
and evaluate the unmarked context by the augmentation. This defines
a map $p:A\to D$, zero on the identity. Set
$$
                 d_D v=p(\partial_A v)
$$
and extend over B-contexts. The marking rule is the Leibniz rule over
the augmentation. Hence $d_D p=p\partial_A$ by checking generators,
and $d_D^2=0$. In positive degrees p keeps a cell with one positive
vertex in its P-context and kills every product with two or more
positive vertices. At degree zero it marks **all** vertices in turn.
The groups and maps split by the operation in P obtained on forgetting
the mark and taking the component.

### Exactness for a resolution

If X has contractible components, then
$$
                       H_i(D)=0 \qquad(i>0).
\tag{1}
$$

First keep the unmarked context in A. Write $M=U_A(V)$ with the
differential differentiating unmarked factors as usual and replacing a
differentiated marked vertex by its differential with each new vertex
marked in turn. This is the same derivation construction with the
identity in place of the augmentation. There is a short exact sequence
of complexes at each profile with m inputs
$$
  0\longrightarrow M\xrightarrow{b} E
    \xrightarrow{a} A^{\oplus m}\longrightarrow 0.
$$
Here E consists of trees with an edge marked, external edges included.
Cutting there identifies E with contexts in A of a marked unary
identity of any colour. Differentiate on either side of the cut.
The map b sends a vertex to its output edge minus the sum of its
input edges. The map a sends an edge to the tree once for each input
leaf on its input side, in the corresponding summands.

For a fixed tree the relations express each non-leaf edge uniquely as
the sum of the leaves above it, by induction from the leaves. They
are independent, since each eliminates a new output edge. This
includes the empty sum at a nullary vertex and the single edge of
the identity tree. The maps commute with differentials. In b, when
the marked vertex expands, the internal edges cancel in pairs, and
expansion to an identity gives zero. In a, substitution preserves
the ordered input list on either side of the cut. All terms use the
orientation of the underlying tree.

Now $A\to B$ is a quasi-isomorphism. E has no positive homology by
its cut description and Künneth, so M has none by the exact sequence.
Finally $M\to D$ is a quasi-isomorphism. Filter by the dimension of
the marked generator. On each successive quotient the only
differential is on the context, and the comparison is a sum of
shifted tensor products of $A\to B$. All complexes here are
nonnegative and degreewise free, and the filtration is finite in
each degree. This proves (1).

## 3. Detecting a first class

Suppose all components of X are simply connected and have zero homology
in degrees $0<i<n$, with $n\ge2$. Then
$$
                   p_*:H_n(A)\longrightarrow H_n(D)
                   \quad\text{is injective.}
\tag{2}
$$
In particular the first nonzero higher homotopy, if any, can be
detected by counting single generators. This statement concerns all
profiles together, with no induction on arity.

By Hurewicz, every class in degree n in one component is spherical.
Enlarge X to Y by adjoining free $(n+1)$-discs killing all such classes,
then discs in successively higher dimensions killing the remaining
homotopy groups. Choose cellular spheres. Each step adds only cells
of at least the indicated dimension, including in contexts. Cellular
approximation therefore proves that Y has contractible components
and the same P. These auxiliary discs need no formal boundaries.
Write $D'$ for the complex of Y. There is an isomorphism
$$
 H_{n+1}(Y,X)\ \xrightarrow{\ p\ }\ H_{n+1}(D'/D).
\tag{3}
$$
Indeed the first relative chains are new $(n+1)$-generators in
point contexts. One degree up there are just new $(n+2)$-generators
in point contexts and a new $(n+1)$-generator with one old edge
elsewhere. The latter boundaries identify contexts by elementary
moves in any of their factors, exactly passage to P-contexts. The
former then impose precisely the differential in the quotient.
This argument also covers a move to or from an identity, since the
place of the new generator stays marked.

The connecting map on the left of (3) is an isomorphism onto
$H_n(X)$, since Y has no positive homology. On the right the
connecting map is an isomorphism onto $H_n(D)$ by (1). They commute
with p. Thus (2) is even an isomorphism. It is important here that (1)
was proved for arbitrary cellular attachments.

## 4. From the skeleta to the strict operad

Here are the facts about strict ω-groupoids used below. We give some
detail because applying the free crossed complex theorem directly to
the list of operadic generators would miss cells.

* Use the Brown–Higgins equivalence with crossed complexes, and write
  $C_i G(x)$, for $i\ge2$, for the normalized groups of a strict
  ω-groupoid G. An i-cell is normalized by removing its source using
  inverses and identities down to the base object. Equivalently its
  normalized coordinate is the cell with trivial source in the
  crossed complex description. In degree two this is a crossed module
  over the path groupoid $G_1$. In degrees at least three these are
  abelian groups acted on through $\pi_1 G$. Boundaries go to the
  preceding group, with $\partial_3$ landing in the central kernel
  of $\partial_2$. Homotopy in degrees at least two is kernel modulo
  image. Vanishing of these groups and trivial vertex groups of
  $\pi_1 G$ is exactly the parallel-pair condition, by taking the
  difference of parallel cells and translating to an identity.
* For a CW space Z, let $\rho Z$ be the fundamental strict
  ω-groupoid of its skeletal filtration. One can use filtered globes
  modulo filtered homotopy rel vertices. The associated crossed
  complex has the graph groupoid in degree one and
  $\pi_i(Z^i,Z^{i-1},x)$ in degree $i\ge2$, with the usual boundary
  and change of basepoint. It is free on the characteristic cells,
  with paths to basepoints as needed. In degree two this is Whitehead's
  free crossed module theorem. In higher degrees it follows by relative
  Hurewicz on the universal covers of the skeleta. In particular
  $\pi_2(\rho Z)=\pi_2 Z$, by the pair sequence for the graph and
  2-skeleton and then killing the attaching spheres of the 3-cells.
  Sending normalized relative classes to their ordinary relative
  cellular chains is additive, forgets base paths and commutes with
  boundaries (in degree one take the edge chain of a path).
* These are the crossed complex and globular descriptions in
  Brown–Higgins, *The equivalence of ∞-groupoids and crossed complexes*,
  and Brown, *A new higher homotopy groupoid: the fundamental globular
  ω-groupoid of a filtered space*. We use ordinary **cartesian**
  products of strict groupoids. In particular projection from a
  filtered product to each factor gives a comparison
  $\rho(Z\times W)\to\rho Z\times\rho W$, with total filtration on
  the left. There is no claim that this is an isomorphism.

### A comparison map

For a cellular X as above, form a free strict operad G by the following
induction. Simultaneously construct, at each profile, a strict functor
$$
                           q:\rho X\longrightarrow G .
$$
Require that q after grafting agree with projecting to the factors,
applying q and composing in G. This is an equality of strict
functors out of the fundamental ω-groupoid of the **total** product
filtration.
In degrees zero and one take trees and moves in context.

We use that the free strict construction is unchanged through degree d
by adjoining higher generators. To see this, any truncated target
extends by putting a unique cell between each parallel pair in
successive higher dimensions. Composition and inverses extend uniquely
by their boundaries, including all operadic structure. Maps to this
extension test exactly the truncated free property.

Suppose the construction has been made below d. For each generating
d-disc take its two globular faces and apply q to their attaching
images. Adjoin a free strict d-cell between the results. We can always
give the sphere a globular CW structure and use cellular approximation
on it. Equivalently take the image of its based attaching class as
the normalized boundary. These descriptions differ just by translating
the source. Send the characteristic globe to the adjoined cell.
For its occurrences with point labels elsewhere use strict whiskering.
For a tree with at least two positive vertices send its normalized
d-generator to zero (the identity in multiplicative notation).

To check the last prescription, factor the characteristic disc as
a product of its vertex discs followed by grafting. On the boundary,
compatibility in lower dimensions computes q by projections and
composition. The normalized d-class projects to zero in every
factor, since each factor disc has dimension less than d. More
precisely its projection lies in the relative group of the factor
disc against that entire disc, so even a nontrivial attaching map
of the factor cannot contribute. Its boundary therefore maps to zero
as required. This uses a cellular parametrization of the product
disc as a globe, obtainable by cellular approximation
on its boundary and extension over a collar. The same argument with
one positive vertex gives the prescribed whiskered boundary.
Freeness of the skeletal crossed complex now gives q in degree d.

For compatibility in degree d check the normalized generators of a
product of operation spaces. With positive dimensions in two factors
both sides are zero, by projection on one side and the mixed-cell
prescription on the other. With only one positive factor the assertion
is whiskering, including when that factor itself is mixed. The choices
of base paths agree by the lower-dimensional assertion. This proves
the induction. In particular q sends each ordinary single-generator
cell to its strict counterpart and is onto on paths and on normalized
groups, allowing base paths. Indeed strict operations on tuples of
cells factor into operations varying one argument at a time, by
cartesian functoriality. More explicitly, in normalized coordinates
the product group is a direct product. Its images are generated by
the individual factors with the other **objects** fixed. In the
groupoid itself the remaining operations are composition, inverses,
identities and transport, which lift on normalized generators and
paths. Relations may of course be introduced by q.

For the formal presentations of the question this G is
$F_{\rm str}\langle\Pi\rangle$. Here is the compatibility with the
boundary convention that is needed for that assertion. Represent
a formal composite by pasting characteristic globes. Vertical pasting,
units and reversal give composition, identities and inverses in
the filtered globular groupoid. For simultaneous operadic composition,
represent the diagonal of the parameter globe in the product of
globes by a cellular approximation, respecting the already chosen
faces. Each projection is filtered homotopic to the original parameter
map. Indeed on every globular face the approximation and homotopy
can be made inside the product of the corresponding faces, inductively
relative to the boundary. The comparison just proved then gives the
strict composite. Reparametrizations of pastings give the same filtered
class. For clarity, a coherence parametrised in a pasting of
dimension strictly below its own has zero normalized top coordinate,
by factoring through that parameter complex. For interchange across
different operadic slots one can instead work in the product of
parameter complexes. Approximate the parameter homotopy cellularly
relative to its faces. After projection it is just reparametrisation
or an identity in each separate slot. Hence q gives the strict
interchange by the product compatibility, even if the homotopy
traverses a product cell of its own dimension. This computes the
two boundary images by induction on the formal pastings, using the
coherent interpretation specified in the question. In particular one
must supply actual formal boundaries. An equality in a strict quotient
alone does not specify an attaching sphere in spaces.

### The low-dimensional kernel

When $\pi_2 X=0$ we have $\pi_2 G=0$. Surjectivity on normalized
groups alone would not imply this. Let a normalized 2-cycle in G be
given and lift it to $C_2\rho X$. Its boundary in the free graph
groupoid becomes literally the identity in $G_1$, before quotienting
by any generating 2-cells. As seen in §1 the kernel here is normally
generated by the boundaries of the product squares. Multiply the lift
by transported product squares and their inverses so its boundary
becomes the identity in the graph. Their q-images are trivial. We
now have a 2-cycle in $\rho X$, hence a boundary there. Apply q.
This argument needs neither asphericity of the rewrite graph with
squares nor freeness of its fundamental group.

### Counting in the strict object

Fix a component u of a profile and an object x in it. For $i\ge2$
there is a homomorphism
$$
                       c_i:C_iG(x)\longrightarrow D_i(u)
$$
counting each generating i-cell with its sign and P-context.
It ignores base paths. For a direct verification, truncate the free
construction by taking only generators through dimension i, keeping
their cells **before** identifying any parallel i-cells. Map to the
strict operad with objects P, only identities below i above each
object, and i-loops the additive groups $D_i(u)$. Compose loops by
summing the images under their respective contexts, using the other
objects as labels. Substitution of contexts proves the operad laws.
Send each i-generator to its basis element. This defines the count
by freeness. Higher generators do not impose equalities of i-cells.
For i equal to one the same construction counts a path in $D_1$.

On normalized relative classes of $\rho X$, count after q is precisely
the ordinary cellular chain followed by p. This holds on generators
by construction, including the zero count on mixed cells, and extends
by additivity and transport. Consequently, for $i\ge 2$,
$$
               c_{i-1}\partial_i=d_D c_i .
\tag{4}
$$
This follows by lifting a normalized element and using the relative
boundary formula. In degree two the left side counts the boundary path.

If $\pi_1G$ has trivial vertex groups, then
$$
                        c_i\text{ is an isomorphism for }i\ge3 .
\tag{5}
$$
In fact a basis element gives a normalized generator in a representative
point context, transported to x. Base paths give the same result by
the action through $\pi_1G$. Changing a point label along a path in
the context has the same effect as transport along the resulting
path of composites. In the product groupoid this is just transport
of the single nonzero coordinate along identities there and a path
elsewhere, followed by the strict composition functor. Thus the lift
depends only on the P-context. Since these groups are abelian this
defines a section on the free abelian group, and its values generate
by the description of q. No injectivity assertion at i equal to two
is needed.

## 5. Proof of the equivalence

Suppose first that X has contractible components. The graph and square
argument gives trivial fundamental groups of G. The low-dimensional
kernel argument gives vanishing in degree two. For $i\ge3$ count
a normalized i-cycle. Its count is a cycle by (4), hence a boundary
by (1). Lift a bounding chain by (5). Its boundary is the given
cycle, again by (4) and injectivity in (5).

Conversely suppose G is acyclic. All components of X are simply
connected by §1. If any component has higher homotopy, take the least
such degree n across all profiles. A nonzero class there is detected
in homology by Hurewicz and then in $H_n(D)$ by (2). Represent it by
a cellular based sphere with the basepoint a vertex, viewed as a
relative n-class with constant boundary. Its image under q is a
normalized cycle in G, thus a boundary. By (4) its count is a
boundary in D. This contradicts detection, since that count is p of
the sphere's cellular chain. Whitehead's theorem finishes the proof.

The proof gives a useful variant. For *any* cellular X of §1, its
components are contractible exactly when the free strict operad built
from its attaching maps by §4 is acyclic. Hence a formal presentation
with those same strict boundaries gives the same answer to the
discreteness question. No equivalence of arbitrary operation spaces
with classifying spaces of strict ω-groupoids has been used.
