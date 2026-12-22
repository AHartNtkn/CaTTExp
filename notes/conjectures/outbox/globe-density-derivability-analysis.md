# Globe evaluation detects the cells but can miss a subobject

**Density (D) is independent. Collapse (C), with the invertible comparison
in the question, follows from strong initiality and localisation.**
Thus (D) implies (C) because the formers alone prove (C). The converse
fails. Neither argument needs full subobjects on points as a term
former. Section 1.3 also gives a derivation of (C) without cell
constructors.

The counterexample has just two objects and one nonidentity arrow. Give
the interval a distinguished arrow which functors must preserve. The
internal globe evaluation sees that arrow as a cell. Its image has the
entire underlying interval, but only identities are distinguished there.
There is no section even up to equivalence. Sections 2–5 verify the model,
including why the core term and **internal** evaluation behave this way.
Section 6 gives an exact additional axiom.

## 1. What collapse asks for

Write $s,t:D^{n-1}\to D^n$ for the two principal faces. Use mapping
**spaces** throughout, so a comparison of maps is an invertible cell
between them, with all its higher coherences. The assertion concerns
the fibre of
$$
 \sigma_n^*:\operatorname{Map}(D^{n-1},W)\longrightarrow
                 \operatorname{Map}(D^n,W)
$$
at $a$. It does not fix both faces during the comparison.

### 1.1 The finite comparison

Use the cellular instance of item 5 for the globe. Its fields are a
parallel pair at each height $0,\ldots,n-1$, then a cell $u:x\to y$
between the last pair. Their sources as operations are points. This is
the free globe presentation. Equivalently, start with the point and
suspend, since a map from the cylinder with its two ends separately
collapsed gives two points and a diagram in their lax hom. Iteration
gives exactly the displayed fields. In this description mapping out of
the pushouts and the lax cotensor pullbacks uses their comparisons on
the boundaries. It needs no assertion about detecting maps out of an
arbitrary object by globes.

Recall the particular force of **strong** initiality. A map from this
initial algebra to a specified diagram on $W$ is a model morphism once
one gives an invertible comparison at each generator, with the preceding
comparisons pasted into its boundary. Two such model morphisms to the
same model have an invertible comparison, also on their carrier maps.
This is the uniqueness part of item 5. It does not ask for an already
assembled invertible cell of carrier maps as input.

Take the diagram on $W$ obtained from $a$, writing $u$ also for its
principal cell. The two maps into that model are
$$
                    a,\qquad (a s)\sigma_n .
$$
The first has the tautological structure. For the second the last fields
of the image diagram are $(x,x,1_x)$. Give the strong comparison **from
this diagram to** $(x,y,u)$ as follows.

* Below height $n-1$ take identities.
* At the source take $1_x$ and at the target take $u:x\to y$.
* At the principal generator the two pastings, in the hom with lower
  boundary fixed, are $u\circ 1_x$ and $u\circ 1_x$. Use the unit
  comparisons through $u$, with the appropriate orientation.

The second bullet uses exactly the given invertibility. For the opposite
comparison convention reverse the comparisons, using the cancellation
of $u$ with its inverse in the last square. For $n=1$ this is the square
from the constant arrow at $x$ to $u$, with vertical sides $1_x,u$.
Higher $n$ use the same square inside the iterated hom. Throughout,
compose with the generator comparisons of the face and collapse maps
wherever a displayed composite is given only up to equivalence.

Initial uniqueness now supplies
$$
                      (a s)\sigma_n\simeq a.                 \tag{1}
$$
This is a finite rule in each dimension. In particular it never infers
invertibility of a lax transformation just from its object components.

### 1.2 The whole fibre, including the comparison

Let $i:D^n\to E_n$ localise the principal cell. This is item 6 with
point index. Its universal property makes $i^*$ an equivalence onto the
union of components inverting that cell. Since $\sigma_n$ inverts it,
obtain $q:E_n\to D^{n-1}$ with $qi\simeq\sigma_n$. Set $r=i s$.
Then $q r\simeq 1$ by the face law. For the other composite use
$$
             (r q)i\simeq i s\sigma_n\overset{(1)}\simeq i .
$$
Apply uniqueness of localisation, including the lift of this comparison,
to get $r q\simeq 1$. Consequently $\sigma_n^*=i^*q^*$ identifies
its domain with exactly those components. The space of pairs
$(b,\beta:b\sigma_n\simeq a)$ is contractible for invertible $a$
and empty otherwise. The argument gives all higher uniqueness at once.
It also works with parameters by substitution. For a family presented
by item 6 one extends along $1\times i$ and uses $1\times q$.

For the internal dimension index one can package the very same
equivalence. Use the globe recursion $R(A)$ starting at $A$, with
successor the fibrewise suspension. Apply it to
$$
                    I\xrightarrow{i}J\xrightarrow{q}* ,
$$
using the result at $n=1$. At index $m$ these are the positive globe,
the walking invertible top cell and the predecessor globe, respectively.
Indeed suspension takes a walking inversion to the next walking
inversion. Over a chosen pair of endpoints its mapping problem is the
original one in the lax hom, where the principal cell has dimension one
less. Taking the total spaces over pairs gives the assertion. The
composite is the recursive family of collapses. $R(q)$ is an equivalence
**over the index** because a map $A\to B$ gives the recursor to $R(B)$ with
zero constructor precomposed by that map. Identity and composition
comparisons follow by initial uniqueness. Apply this to $q,r$ and their
inverse comparisons. Thus a family given by extensions to the walking
inversions has a single finite conversion to collapsed globes. This does
not require a mark judgment of variable syntactic dimension.

### 1.3 A second derivation without cell constructors

Here one can work just with the limits, cylinder pushouts, Gray
closure and localisation of items 1–3 and 6. First take the lax and
pseudo limits $L,P$ of the **arrow diagram** $W\xrightarrow{1}W$.
In either case name the two legs in the direction of the cone cell.
Regard the universal pseudocone as lax and apply the lax limit
property to obtain $f:P\to L$. In particular $P$ here is
the limit with an **invertible cone cell**. The cartesian exponential
$W^I$ would allow arbitrary arrow objects and serves a different purpose.

The source projection $p:P\to W$ is an equivalence with section
$d$ the identity cone. Indeed, on mapping spaces from $X$ the
pseudocone consists of two maps and an invertible comparison between
them. This is the homotopy pullback of two identities on
$\operatorname{Map}(X,W)$. Over the first map the other map and
comparison vary together and form a contractible space. Concretely
the contraction uses the identity on the first leg, the cone
comparison on the other and the unit square. Apply this at $X=P$
to get $d p\simeq 1_P$. This calculation concerns comparisons
**between maps into $W$**. It has not identified any components of
the space of maps out of $I$.

Now use the lax cotensor instance of item 1. A lax cone on the
identity is just the data of a cell between two maps, so
$L\simeq[I,W]$ with its two evaluation legs. In particular
$$
 \operatorname{Map}(*,L)\simeq\operatorname{Map}(I,W).
$$
An invertible arrow $a$ defines a pseudocone $z:*\to P$. Under
this last equivalence $fz$ gives $a$ by the cone and cotensor
comparisons, and $fdpz$ gives the constant at its source.
Applying $f$ to the contraction at $z$ gives (1) at height one.
The use of the universal properties on **spaces**, including the
forgetful map on comparisons, is important here.

Section 1.2 now identifies the interval collapse as the localisation
of its arrow. To pass from height $n$ to $n+1$, write
$D^{n+1}=\Sigma D^n$ and $\sigma_{n+1}=\Sigma\sigma_n$.
For both mapping spaces of the proposed localisation, first restrict
to the two vertices. Over $(b,c)$ the comparison is exactly
$\sigma_n^*$ into $\operatorname{Hom}_W(b,c)$ by the suspension
pushout and lax cotensor. An inverse diagram there is the inverse
diagram for the top cell with its two lowest endpoints fixed.
Hence the extension fibre is contractible or empty as required.
These are maps over the same space of pairs, so this is also the
total extension fibre. This induction gives a finite derivation for
each $n$, with no recursive object required.

### 1.4 Why the strict example needs care

In the ordinary category of strict categories with discrete mapping
sets, the nonidentity isomorphism of the two-object chaotic groupoid
is distinct from any constant functor on the interval. With the
comparison asked for here it is naturally isomorphic to the constant
functor by the square in §1.1. In fact, for an isomorphism $u:x\to y$,
a comparison from the constant at $z$ is exactly $v:z\cong x$ and
$uv:z\cong y$. Between two such choices the unique compatible arrow
is $v'^{-1}v$. Requiring equality, or a comparison relative to both
endpoints, changes the question. Using discrete mapping sets while
still allowing those componentwise strong model morphisms would
already invalidate initial uniqueness for the free arrow.

There is a second issue with the unrestricted strict Gray example.
The strict Gray square maps to the square with an invertible
nonidentity filler by sending the interchanger to that filler. For
example, adjoin a strict inverse to the generating 2-cell between the
two distinct paths. The map inverts the mixed cell, but cannot factor
strictly through the cartesian square, where the two paths agree and
the filler is identity. Thus the strict equations reading also fails
the stated mixed localisation test. No strict counterexample to (C)
follows from nonidentity of invertible cells.

## 2. A model with a chosen class of arrows

Start with the coinductively complete ambient $\mathcal C$ in the
question, including its stipulated universal properties. The following
construction lifts those properties. The new objects are pairs $(A,P)$
with
$$
               P\subseteq\pi_0\operatorname{Map}_{\mathcal C}(I,A)
$$
containing the equivalences and closed under composition. In particular
the condition is invariant under equivalences of arrow diagrams.
Composition closure can be imposed on every composable pair diagram
$[2]\to A$. Intersections give a least such class containing any
specified arrows. Write $A^\flat$ for the least decoration and
$A^\sharp$ for all arrows. Being distinguished is extra structure and
has **no** implication of invertibility.

A map preserves distinguished arrows. Its mapping space is the union
of the corresponding components of the ordinary mapping space in
$\mathcal C$. Composition restricts. A functor is an equivalence here
exactly when it is an underlying equivalence and reflects the
distinction as well. Indeed an inverse then preserves the class by
transport along the inverse comparisons. Write $V$ for forgetting the
class. We have $(-)^\flat\dashv V\dashv(-)^\sharp$.

All walking shapes, including $D^n$, use the least decoration. There
are as many maps from a globe as in $\mathcal C$. We check below that
these are the actual free shapes and compute what happens for
parameters other than a point.

In the **base**, objects of $A\otimes B$
are represented, up to equivalence, by pairs. One proof uses the
colimit-generation of the base by Gray cubes and separate preservation
of colimits. On cubes the statement is the vertex formula for the
ordinary cube. In a colimit the images of the objects of the pieces
are jointly essentially surjective. Indeed the full subcategory on their
replete union receives the whole cocone by fullness, so its inclusion
has a section by the colimit property. For the cube input see Campion,
*The Gray tensor product of $(\infty,n)$-categories*, Theorem 3.14,
Corollary 3.15 and §4, <https://arxiv.org/pdf/2311.00205>. Cube
generation passes through the colimit-preserving completion. This
argument uses no generation assumption in the decorated model.

## 3. The two products and the limits

**Item 3.** For $(A,P),(B,Q)$ form the underlying Gray tensor and distinguish the
class generated by
$$
            (p,b),\quad(a,q)\qquad(p\in P,\ q\in Q)
$$
at all objects of the other factor. These are the pure arrows obtained
by tensoring with a point. Both bracketings of a triple generate the
same class, since all objects of an intermediate tensor are represented
by pairs and insertion at a point preserves composites and equivalences.
This also proves compatibility of the underlying associator and unitors
in both directions. Their coherences restrict since mapping spaces are
unions of components. The point is still the terminal unit. The
cartesian product distinguishes pairs of distinguished arrows. This
class too is generated by the indicated pure arrows, by factoring a
pair into its two coordinate steps.

For **either** Gray residual, take the full underlying residual on the
functors preserving the class, then distinguish a 1-cell when all its
object components are distinguished in the target. Use exactly this
recipe for the cartesian exponential as well. These classes contain
the equivalences and are closed under composition by evaluation.
For example a map $X\otimes A\to B$ preserves the generators from
$A$ precisely when its transpose lands in that full subcategory, and
preserves the generators from $X$ precisely when the transpose
preserves the class. This proves the adjunction on mapping spaces.
It proves the other two by changing the order or the product.
With extra slots the same argument applies after associating the
tensor, keeping each time slot in its specified position.

The comparison to the product takes the pure generators to the pure
generators. An underlying factorisation through the product therefore
preserves the class exactly when the original map does. The mixed cells
being tested are the original ones because both globe inputs have the
least decoration. Restricting the base localisation equivalence to the
specified components proves the entire mixed localisation property,
including its uniqueness.

**Cells.** A map $X\otimes (D^k)^\flat\to B$ has just the underlying
cell data with class-preserving vertex maps $X\to B$. This follows
from the pure generators, including when $k=0$. Thus the category of
maps and directed higher cells is full on the allowed maps.
Invertibility of a positive-dimensional cell between such maps is
computed in the base, since all the inverse data have allowed vertices.
This fact is different from testing whether a map of decorated objects
has a class-preserving inverse.

**Item 1.** Take an underlying finite limit and distinguish the arrows
whose projections are distinguished at every object leg. A cone lifts
exactly when its legs preserve the class. All its other cells, and
their requested lax, invertible or strict conditions, are then computed
in the base by the cell calculation. Equivalently the universal
property at a parameter $X$ restricts on both sides to the same full
subcategory on allowed vertices. This includes relative higher fillers.
For an ordinary limit the recipe works for arbitrary small diagrams.
For cotensors by arbitrary decorated objects use the residual and
exponential recipes above, including the restriction of $j$ along the
product comparison.

**Item 2.** On the underlying colimit generate the class from all the
insertion legs. The dual argument checks mapping out, including cells
by the vertex test. In particular colimits of minimally decorated
objects have the least decoration. So do their tensors. Suspension by
the pushout in the question gives the minimally decorated globes.

**Item 4.** Take the full underlying subcategory on the selected
points with the restricted class. Properties are evaluated in the
decorated model, including any test for equivalence of maps. They
select replete sets of points by substitution along equivalences.
An allowed map factors just when its points qualify. The factor
preserves the class by restriction, and all higher lifts follow by
fullness and the vertex test. This works for every indicated predicate
and their conjunctions.

**Item 6.** Take the stated pushout with minimally decorated walking
shapes. In $W\times (E_n)^\flat$ all required generators come from $W$
at the vertices or are equivalences. The vertices are already supplied
up to equivalence by $W\times (D^n)^\flat$. Thus no extra preservation
condition occurs on a map out of the pushout beyond preservation on
the original object. Inversion of the specified family is exactly the
underlying condition. The base extension spaces therefore give the
required empty or contractible extension spaces here too.

## 4. Initial algebras, including based cell operations

Here are details of item 5. Computing an initial object in the base
and arbitrarily assigning its arrows a class would not suffice.

**Presentability.** First allow an arbitrary subset of
$\pi_0\operatorname{Map}(I,A)$. This category of pairs is the pullback
of the category of sets with a subset over sets, along that accessible
functor of $A$. The category of sets with a subset is accessible
(filtered unions of finite pairs, with the evident finite
presentations). The functor out of the presentable base is accessible
since $I$ is compact at some regular cardinal. Thus the pullback is
accessible. Closing a subset under identities and composition gives
a reflector to our pairs. Identities suffice here since the base is
complete and the subsets are of components. This closure commutes
with sufficiently filtered colimits. Indeed choose one cardinal also
working for the point and $[2]$. Every generating identity or
composition diagram and the finitely many component identifications
in each finite proof of membership occur at a common stage. Conversely
all such proofs map forward. This gives accessibility of the reflective
subcategory (reflect a set of sufficiently compact generators, using
that the inclusion preserves those filtered colimits). It is complete
by §3, hence presentable.

**Adjoining operations.** Start from the product of the slices for the
sorts. At any stage let $H$ be the category of partial models. The
elementary extension needed is a choice of lift
$$
 \begin{array}{ccc}
 & & T(h)\\
 & {}^{a}\nearrow & \downarrow p_h \\
 S(h)&\xrightarrow{b_h}& B(h)
 \end{array}
 \qquad p_h a\simeq b_h .                                  \tag{2}
$$
Here $S,T,B$ are accessible, $T,B$ preserve limits, and $b$ is
specified by earlier fields. For unrestricted operations take $B$
terminal. This notation also works in a slice. The category of lifts
is accessible by pulling back the restriction from triangle diagrams to
the two given edges along the prescribed diagram functor from $H$.
Use the homotopy pullback, so morphisms carry the strong comparisons
and all their compatibilities.

Limits are created on the preceding models. At $h=\lim h_j$ the
compatible maps $S(h)\to S(h_j)\to T(h_j)$ induce the required map
to $T(h)$, and likewise the comparison to $b_h$ through $B(h)$.
For the universal property, over any fixed cone from $h'$ the
additional data are comparisons of two maps from $S(h')$ to
$T(h)$ over $B(h)$ with prescribed boundary. Their space is the
limit of the corresponding spaces at the $h_j$, since mapping out
of $S(h')$ and taking the fibres for the comparisons commute with
limits. Thus this is a limit also on morphisms and all coherences.
There is no limit-preservation requirement on $S$.

For clarity, a $k$-cell constructor with arity $S$ uses the restriction
$$
            [D^k,X]\longrightarrow[\partial D^k,X]
$$
as $p$ in (2), with boundary specified by the preceding terms. For
an invertible cell use the walking inversion in place of the disk,
by localisation and Gray closure (curry the $S$ slot first to test
invertibility between maps). These targets preserve limits as right
adjoints or limits thereof. For a sort $X\to L$ over a fixed base
we combine the boundary in $X$ and the prescribed cell in $L$
by using the restriction target
$$
 [\partial D^k,X]\times_{[\partial D^k,L]}[D^k,L].
$$
Use the same substitution of the walking inversion if appropriate.
The boundary compatibility specifies a map to this pullback.
The lift, including its comparison over the base, supplies the
companion one dimension up. More precisely these formulae are taken **over** the fixed base
cotensor $[D^k,L]$ for the total cell. Both cell and restriction
objects preserve limits there because cotensor induces a limit-preserving
functor on slices, and the boundary part is base change. The arity
carries its given map to that base. This avoids treating a constant
nonterminal object as a limit-preserving functor. For $k=0$ this is
just an operation over $L$.

Finite-limit arities are accessible, as are tensor, pushout and the
fixed cotensors used in the question. In particular the arity
$X\times_L X$ is covered. Iterating (2) gives a complete accessible
category, hence an initial model with contractible spaces of strong
model morphisms out of it. The comparison spaces in (2) use exactly
the same higher cells as the restrictions in §3. One can also apply
initiality to a specified cotensor model with its prescribed boundary.
These arguments use the general accessibility and presentability
results in Kerodon, Propositions 9.4.9.1 and 9.4.9.9 (used in
<https://kerodon.net/tag/06P5>) and Theorem 9.5.1.1
(<https://kerodon.net/tag/06NE>).

Coherent choices are possible because the space of
initial objects with their universal structure is contractible, and
similarly for the representing objects. A family of instances over a
space of parameter assignments therefore has a contractible space
of choices (take the limit of these spaces). Substitution restricts
these choices. The class operations themselves are defined by
restriction and generation, invariant under transport. No choice of
representatives of the cells of a variable object is needed.

## 5. Compute the evaluation inside this model

For a cellular signature with point sources the minimal decoration
on the base free object is initial. Every map from it is allowed and
all generator comparisons are the base ones. The same proof works
for $N$ and the recursively suspended family $U\to N$. Their
constructors on the minimal decorations are allowed since their
sources on those decorations are minimal. Every underlying recursor
from them is allowed, with exactly the same comparisons. Fibres over
the discrete index split as usual, since every distinguished arrow
lies over an identity.

The input $I^\flat$ puts no restriction on the objects of either
residual in the core pullback. Hence the underlying pullback is the
base core. A space has only one possible decoration. For any $A,B$
we consequently have
$$
 VK(B)\simeq (VB)^\simeq,\qquad
 VM(A,B)\simeq\operatorname{Map}_{\mathcal C}(VA,VB)_
                   {\text{class-preserving}} .
$$
The second assertion uses the full restriction in the exponential.
In particular all underlying globe maps occur. Over $N$ the same
computation holds fibre by fibre. In the evaluation domain each
mapping space is a space and each globe has minimal decoration.
Their product, and then the sum, are minimally decorated. It follows
that for $W=(A,P)$, evaluation lifts through the identity on $A$
$$
                            m:A^\flat\longrightarrow W .
$$
This is a mono since it includes a union of components on mapping
spaces out of any parameter. The full subobject on all points in
item 4 would inherit $P$ itself.

In fact $m$ **is** the image. Write $p:H\to W$ for the image from
item 5. To see directly that it is mono, fix $T\to W$ and consider
the space of its lifts to $H$. The constructor comparing the two
projections on $H\times_W H$ gives a homotopy between the projections
on the square of that space. Fixing one lift contracts the space
whenever it is inhabited. Conversely, for $m$ the two projections
are lifts in a contractible space, so the displayed evaluation lift
extends to an image algebra. Recursion gives $H\to A^\flat$ over
$W$. The underlying
$Vp$ is mono by testing $p$ on every $T^\flat$. Every underlying
globe lifts to $VH$ by the corresponding point of the internal
parameter space and the image constructor. Hence $Vp$ is an
equivalence by globe detection in the unadorned base. Its inverse
gives a map $A^\flat\to H$ over $W$, since the source is minimal.
The two maps are inverse by monicity. In particular, for **all** $W$
in this model,
$$
                \operatorname{Im}_W(\mathrm{ev}_W)\simeq (VW)^\flat
                \quad\text{over }W.                          \tag{3}
$$

For the failure alone even the base detection step is unnecessary.
Take $W=I^\sharp$. A section of $p$ would give a section of
$I^\flat\to I^\sharp$. Its underlying endofunctor would be equivalent
to the identity, hence would fix both objects and the edge of the
gaunt interval. That edge is distinguished in the source and cannot
be sent to itself in the target. No such map exists. This rules out
even a non-natural choice of $d_W$.

This also tests the motivating lift directly. Take $k=2$ and
$h=1_{I^\sharp}$. Every cell of dimension at least two in the
interval is invertible. Evaluation restricted to dimensions zero
and one still lifts through $I^\flat$, so its image cannot admit a
lift of $h$. A different proof of the same image formula's lifting
rule from the six formers would encounter the same counterexample.

Collapse holds here directly because maps out of minimally decorated
globes, their invertibility tests and the mapping-space fibres of
$\sigma_n^*$ are unchanged from the base. The base itself satisfies
(D) by the argument with $Vp$ above. This gives both sides of
independence. The statement in the question about identifying an image
from lifts of all globes uses base detection in an essential way.
If imposed as an axiom of every interpretation, its instance at
$C=W$ already asserts (D).

## 6. The exact extra principle

Here is a version independent of the choice of shapes. Suppose
$e_W:F(W)\to W$ is any natural family admitting images. The following
rule is necessary and sufficient for those images to be equivalences.
$$
 \frac{m:T\hookrightarrow W\quad l:F(W)\to T\quad m l\simeq e_W}
      {m\text{ is an equivalence}}.                          \tag{4}
$$
Indeed apply (4) to the universal image factorisation. Conversely
recurse from the image to $T$ using $l$ and compose with the given
inverse of the image inclusion. This gives a section of $m$, whose
other inverse comparison follows from monicity. This proof works
with terms and inverse cells. Higher naturality of inverse choices
follows by lifting the naturality squares and their coherences along
the monos, with contractible choices.

For the question, (4) says that **monos are detected by the internal
family of globes**. In mapping-object language let $G(W)\to N$ be
the family $M(U_n,W)$. With its stated mapping-space property the
premise on $l$ says exactly that $G(m)$ has a section over $N$.
Indeed a family of lifts evaluates to $l$, and conversely curry $l$
in the globe slot. The parameter family is groupoidal, so the result
lands in the core. One can equivalently test whether $G(m)$ is
an equivalence. Given a section, restrict it along $G(m)$, then
cancel $m$ on the two evaluations by monicity. Transposing back
gives the other inverse comparison. Formula (4) itself
requires no detection of equivalences fibre by fibre over $N$.

This is a weakest addition up to logical equivalence over the given
image rules. Full faithfulness of a nerve is unnecessary. Detection
on all maps by a nerve built from finite globular sums suffices when
its values on those sums are the matching limits of the globe data.
In the countermodel even all minimally decorated shapes together see
the same mapping spaces into $A^\flat$ and $A^\sharp$. Conversely
a list of lifts at *global* points is not the internal hypothesis
in (4). For instance in an arrow diagram category the diagram
$\varnothing\to *$ has no global points, although its value at the
second vertex has an object.

The countermodel interprets item 4, so the restriction without item 4
is settled as well. If cell constructors are omitted, the displayed
image signature is no longer an available expression as such.
The obstruction (4) still applies to the evaluation and to any
independently supplied images. It is specific to the image argument
for comprehension, and does not by itself exclude every other
possible construction of a particular core.

## 7. Finite checks

Run `python3 globe-density-derivability-check.py` alongside this note.
The script enumerates subobjects admitting the evaluations for all
27 pairs of nested orders on at most three points compatible with a
fixed linear order. It finds the least one in each case and tests the
reverse map, with 16 failures of section existence. A thin target
only needs interval probes since all higher cells there are identities.
It also tests the two product descriptions and currying on 128
decorated squares. Finally it enumerates both sides of the comparison
square for the 27 endomaps of a three-element set, regarded as arrows
of a one-object category. Six fibres are contractible and 21 empty.
It checks all 216 ordered pairs of objects of the inhabited fibres for
a unique compatible arrow. These are finite witnesses and controls.
The proofs in §§1–6 account for unbounded dimension and the formers.
