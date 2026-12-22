# Critical branchings in planar trees

This answers Q2 and Q3 of *Homotopical Squier theorem for planar
∞-operads*. Write d for dimension in an operation space. A d-fold
branching gives a generator of degree d + 1 in the question.

**Result.** For a terminating confluent linear planar system, the full
critical-branching resolution presents the discrete operad of normal
forms. In the orthogonal case the paths alone suffice. In particular
the orthogonal assertion holds at all profiles, also for nullary
operations and for rules whose right side is an identity.

We specify the resolution, including what it means to fill a higher
branching. We use the full family, without a reduction to a smaller
Anick family. As in the normalisation method of Guiraud–Malbos, one
completes the faces left by the initial moves using smaller sources.
Here products in the free operad supply some of those faces. The
argument below constructs the resolution and proves its acyclicity.
It does not assume an operadic acyclicity theorem. If a different
choice of polygraphic resolution is already known to be a resolution
in the strict sense of Q1, the comparison theorem applies to it
immediately.

## 1. Which branchings and which boundaries?

A move at a tree T specifies a rule and an occurrence of its left
side. Its support is the set of vertices occupied by that left side.
There are no empty supports. A rule on an identity could be repeated
at an edge of the same colour forever. Distinct rules at the same
position count separately. The input slots of a pattern are ordered
holes. Everything substituted in them survives once, in order, when
the rule is applied.

Take a finite nonempty **set** S of distinct moves at T. Link two of
them if their supports meet. The branching is critical if the graph is connected
and the supports cover T. Equivalently one has stripped off all common
external context and the branching cannot be factored into independent
branchings. Connectivity here is by chains of overlaps. For example
the three occurrences of the unary word aa in aaaa form a triple,
although the first and last occurrences commute. A singleton after
stripping is just a rule.

Use a cube $I^S$ for the cell at (T,S), with all-zero corner T.
Coordinates are indexed by occurrences, so all restrictions have
specified identifications. Put $I^\varnothing$ at T for the point.
Here are the boundary instructions.

1. At coordinate s equal to zero use the cell of
   $(T,S\setminus\{s\})$. This includes the indicated context and
   any product factors. Thus the axes out of T are the given moves.
2. Complete the remaining ball of the boundary, the union of the
   faces at coordinate one, by a cellular pasting on **proper reducts**
   of T, relative to its intersection with the zero faces. For a
   singleton this is the prescribed target. For a pair take any
   confluence paths from the two targets to a common reduct. For a
   triple the return disc compares the three pair completions away
   from the initial corner. In all dimensions the return pasting
   can use inverses.
3. Make the choice only for critical S on its support, once there.
   Everywhere else use grafting and products of the chosen cells.

These are cubical instructions for a polygraphic boundary, with
arbitrary normalisations in step 2. The two unions of faces of a
d-cube are closed $(d-1)$-balls with common boundary. For example,
project parallel to the long diagonal. Each fibre interval has one
endpoint on each union, and the endpoints agree on the boundary
of the projected polytope. One may thus also read the two balls as
parallel composites. Section 4 explains passage to formal globular
cells, including when part of the boundary is a commuting product.

Counting generators without prescribing their boundaries would give
a false statement. For example take four distinct unary letters
a, b, c, e, with rules a to b, a to c, b to e and c to e. There is
one critical pair and no higher critical branching. At words of
length one the graph is a diamond. Attaching the single disc with
constant boundary leaves its fundamental group infinite cyclic.
The confluence disc fills the diamond. Only the latter is the pair
filler of the question.

## 2. Factorisation and existence of the choices

Each connected component of the overlap graph has connected union
of supports. Cut it out, making all incident input edges into ordered
holes and retaining all colours. This gives one critical branching.
The different unions are vertex-disjoint. Contract them simultaneously
to marked vertices. The resulting tree, with the marked vertices
decorated by their respective branching discs and remaining vertices
by point generators, recovers (T,S) uniquely. This works even if the
output of one marked vertex is an input of another. Conversely every
tree of generating discs expands this way. The disjointness assertion
is about vertices, including in this converse.

Consequently the cells in the free cellular operad of §1 of
*Discreteness and strict acyclicity for planar presentations* are
precisely the pairs (T,S). There is no additional generator for a
disconnected S. On products, a zero face of a factor gives exactly
the factorisation for deleting that occurrence, even if this splits
its component. A face at one lands in cells whose sources are proper reducts in
that factor. After grafting, the sources are still proper reducts of T.
This uses stability of reduction in contexts and linearity at the
holes. In particular all zero faces agree on intersections by deletion
of subsets. The same calculation proves compatibility with extra
point contexts. The description refers to characteristic maps.
Different faces can have coincident images.

Write $U<T$ if a nonempty reduction takes T to U. Termination
makes this well-founded. Give T the ordinal rank
$\sup_{U<T}(\operatorname{rank}(U)+1)$. A factor cut out of T
has at most its rank, since every reduction sequence or reduction
tree of the factor lifts in context. At equal rank a proper factor
has fewer vertices. Use induction on rank, then number of vertices,
then size of S. The choice in step 2 uses only smaller rank, step 3
uses smaller factors, and step 1 uses smaller sets. This describes
the attaching maps before assembling the free operad by dimension.
They land in the required lower skeleta by cellularity. In particular
the induction does not require a finite bound on reduction lengths.

Here is the induction assertion used to justify step 2. In a profile
let L be any downward closed set of already constructed sources, and
include all cells with source in L. This is a subcomplex by the face
description. It retracts up to homotopy onto the normal forms in L.
We prove the assertion in §3 using only the face instructions.
In constructing the cells at T apply it to $L=\{U:U<T\}$.
If there is an outgoing move, L contains the unique normal form
of T and every member reduces to that same normal form, by convergence.
Its complex is therefore contractible. On the intersection of the
two boundary balls at least one coordinate is one and at least one
is zero. The given zero faces there map into this lower complex by
induction. Extend over the remaining ball by contractibility, using
cellular approximation relative to the intersection. In degree two
the two reduction paths can be used directly, parametrising each
remaining edge by a path. This supplies every choice required in
step 2. The proof of §3 applies at each induction stage, so there is
no assumption of contractibility of the complex being constructed.

## 3. Adding one source

Start with all normal forms in L. Well-order the other sources with
proper reducts first, for instance by refining rank. At a source T
let R be its nonempty set of moves. Form the CW pair
$$
 K_R=\bigcup_{S\subseteq R\ \mathrm{finite}} I^S,
 \qquad
 B_R=\{t\in K_R:\text{ some }t_s=1\}.
$$
The inclusions extend coordinates by zero. Use the weak topology,
including for infinite R. This is the union of the cubes at their
common initial corner, glued on every common zero face.

The operation space at this stage is the pushout attaching $K_R$
along $B_R$ to the previous space. Indeed every open cell outside
$B_R$ is indexed by its finite support, with the empty support
giving T. Its zero faces are precisely the subset inclusions, and
the entire rest maps into previous stages. The maps on $B_R$
agree by the zero-face rule. No injectivity on $B_R$ is required.

Choose $r\in R$. Project from the point with r-coordinate −1
and all other coordinates zero. Explicitly put
$$
 \lambda(t)=1/\max\bigl( (1+t_r)/2,\ \max_{s\ne r} t_s\bigr)
$$
with the empty maximum zero. Increase a parameter h linearly from
1 to $\lambda(t)$, sending
$$
             t_r\mapsto h(1+t_r)-1,\qquad
             t_s\mapsto h t_s\quad(s\ne r).
$$
This stays in the cube on the old support together with r and ends
as soon as some coordinate reaches one. It fixes every point of
$B_R$, since there $\lambda=1$. The formulas are continuous on
every finite cube and agree on inclusions. They define a strong
deformation retraction relative to the attaching set. It descends
through the pushout.

At limit stages use the CW union. Maps of spheres and homotopies
from compact domains are contained in finite subcomplexes, hence
in earlier stages at a limit. Thus the inclusion from the normal
forms is a weak equivalence throughout the induction, and a homotopy
equivalence by Whitehead. This proves the assertion used in §2.
Taking L to be all sources proves discreteness, and the augmentation
to normal forms is operadic since the equivalence generated by
rewriting is a congruence.

## 4. Formal fillers and the strict conclusion

For precision, here is how to use the cubical construction if the
presentation is written with globular generators. Work in skeletal
fundamental crossed complexes as in §4 of the comparison proof.
For d at least two the two boundary balls have a common sphere, with
its map into the $(d-2)$-skeleton by the face instructions. Choose
a globular parametrisation of that sphere, cellularly approximating
in its own cubical skeleta, and use it on **both** balls. Extend the
change on the boundary over collars. This gives two filtered globes
with the same globular boundary. Their classes are composites of
earlier cells by freeness of the skeletal crossed complex. In more
detail, the common lower faces specify the source data, and a
relative top coordinate is a word of transported characteristic
cells and inverses in dimension two, a sum of such translates
above two, or an edge path in dimension one. Restoring the source
by identities and composition gives the pasting. Equivalently one
can do this first in the subdivided parameter balls and then map
into the space. All these words are finite.

Apply q of the comparison proof. A characteristic cell with a single
positive vertex becomes the corresponding generator in context.
A product of independent positive cells has trivial normalized
coordinate. In degree two, for instance, the two orders around an
independent square already agree as paths. Thus the above prescription
gives parallel formal composites in the free strict operad, using
only composition, whiskering, identities and inverses. Adjoin one
generator between them for each critical S. These are precisely the
strict boundaries obtained by folding the initial faces and their
return pasting. The instructions also permit choosing the return
pasting first by formal normalisation on proper reducts and using
its cellular realisation in step 2. Only the common rim and the
restriction to proper reducts were used in §3.

For the resulting cellular operad X, §3 proves contractibility of
components. The cellular variant of the comparison theorem therefore
proves acyclicity of this free strict presentation. Applying Q1 in
the other direction proves discreteness for any coherent formal
presentation with these strict boundaries. This last step avoids
requiring a chosen globular reading to reproduce the parametrised
cubical attachments on the nose. It also explains why a strict
resolution, when available, suffices regardless of the choice of
normalisation.

## 5. Orthogonality and the proposed collapse

With no critical pairs, any two distinct moves at a source have
disjoint supports. Otherwise stripping the context of their union
gives a critical pair. Such moves commute since substitutions preserve
every hole once. This gives local confluence and hence confluence by
termination. There are no connected branchings of size greater than
one. Only points and rule intervals are adjoined.

The product characteristic maps are now literal cubes. Their zero
faces omit moves and their one faces perform them, retaining the
other occurrences at their residual positions. Ordering coordinates
by planar positions gives the usual face description, or one can
keep the occurrence labels. In particular an outer rule on f and
an inner rule on g in f(g(x)) give a product square. The free
pushout calculation in §1 of the comparison proof identifies this
complex with a model for the requested homotopy pushout.

Take r in §3 to be the innermost-leftmost redex, breaking any tie
by the planar order. The vertex T retracts along that rule interval.
For finite R the same relative collapse pairs each support S missing
r with its coface $S\cup\{r\}$, removing pairs in decreasing size
of S. All other cofaces at the source have then gone, and the faces
at one lie in the old space. For an infinite system the relative
deformation and the well-founded filtration give the homotopy
statement without assuming that a largest reducible tree exists.
This proves both parts of Q3 independently of the strict comparison.
