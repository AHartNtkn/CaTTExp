# Testing a core by a single localisation and a pullback

**Partial resolution.** Formula (1) gives the groupoid core for every
$(\infty,1)$-category in the stated higher ambient category. It also
works at every level on the suspensions and products specified below.
The proof isolates a reflection question for general inputs. The
proposed directed lift fails even without initial algebras or
localisation. This does not decide general definability or the
fallback non-definability question.

I use coinductively complete $(\infty,\omega)$-categories. All pullbacks and
colimits below are derived. Write $I=D^1$, $e$ for its generator and
$[I,Z]=Z/I$. Write $c_{k-1}Y$ for the semantic right adjoint in question.

## A finite term for each level

For a fixed positive integer $k$, form
$$
 L_kY=\operatorname{Loc}_{S_k}(Y\otimes I),\qquad
 S_k=\{a\otimes e\mid a:D^j\to Y,\ 0\le j<k\}.
$$
Here $a\otimes e$ means the top cell evaluated using the fixed map
$D^{j+1}\to D^j\otimes I$ of globes. This uses item 6 at a set of
cells. There are $k$ schemes, each the image on points of a map
$[D^j,Y]\to[D^{j+1},Y\otimes I]$ given by evaluation and restriction.
No object of points is needed. In particular $S_1$ inverts just the
edges crossing the cylinder at the objects. Inverting the entire
transformation at once would give a different construction.

Let $q$ denote localisation, $b:Y\to[I,L_kY]$ its transpose and
$d:L_kY\to[I,L_kY]$ the constant arrow map. Define
$$
 P_kY=Y\times_{[I,L_kY]}L_kY,\qquad \iota=\mathrm{pr}_1.
 \tag{1}
$$
The comparison in this pullback is an equivalence. Equivalently one
can use $[J,L_kY]$ on the right, since $J\simeq *$. The definition is
stable under substitution. Even on maps $Y\to Y'$ the selected cells
map to selected cells, so localisation supplies the induced map and
the pullback supplies its action on (1).

**Exact test.** For any $h:W\to Y$ the space of lifts through (1) is
contractible if
$$
 q(h(a)\otimes e)\text{ is invertible for every cell }a\text{ of }W,
 \tag{2}
$$
and empty otherwise. In particular (1) contains $c_{k-1}Y$ over $Y$.

Indeed the fibre is the space of extensions of $q(h\otimes I)$ through
$W\otimes I\to W$. This projection is the localisation at the family of
all $a\otimes e$. Here are details of the input used in this argument.

* Collapsing the principal cell $D^n\to D^{n-1}$ is localisation at
  that cell by completeness, first for $I$ and then by suspension.
  Suspension preserves such localisations by mapping out over two
  fixed endpoints and taking the hom there.
* Tensoring this collapse on the left with $I$ localises the two
  endpoint copies of the principal cell and the mixed top cell.
  For $n=1$ collapsing the two parallel edges in the Gray square gives
  a bigon, whose top cell is then inverted. For the induction step,
  use [Campion, Lemma 3.6 and Corollary 3.15](https://arxiv.org/pdf/2311.00205).
  In $I\otimes\Sigma B$ the two boundary paths, each a copy of
  $\Sigma B$ composed with an interval, are glued to
  $\Sigma(I\otimes B)$ along $\Sigma(\partial I\otimes B)$.
  Apply the collapse with $B=D^{n-1}$. On the paths one inverts the
  two copies, and on the suspension the induction hypothesis gives
  their whiskerings and the mixed cell. The whiskerings already
  invert since they are whiskerings of positive-dimensional cells
  in the hom. Taking the pushout combines the lists.
* A localisation at any family is a pushout of a coproduct of the
  corresponding globe collapses, by mapping out. Hence each further
  left interval tensor replaces each listed cell by its two endpoint
  copies and its mixed cell. Starting at $I\to *$ proves the claim for
  Gray cubes on the left, using their generators. Take the colimit
  over cubes mapping into $W$ by [cube density](https://arxiv.org/pdf/2209.09376).
  Localisation tests combine under colimits because extension fibres
  are empty or contractible and mapping out takes colimits to limits.
  The reverse implication holds on every globe, since
  $D^j\otimes I\to D^j$ kills the mixed top cell.

By [Gray duality, Proposition 3.1.7](https://arxiv.org/pdf/2510.10504v2),
the interval calculation also holds with the interval on the right.
If $h(a)$ is invertible in positive dimension $j$, its globe map
factors up to equivalence through the collapse to $D^{j-1}$. Tensoring
that collapse with $I$ inverts the mixed top cell.
Thus images in dimensions below $k$ pass
by definition, and invertible images in dimensions at least $k$ pass
by absorption. This proves the inclusion claim, including uniqueness
on mapping spaces.

## The precise converse to check

For $a:D^n\to Y$ call its boundary admissible when all its faces
in dimensions at least $k$ are invertible. The following is necessary
and sufficient for (1) to work at $Y$.

> For every $n\ge k$ and $a$ with admissible boundary, invertibility
> of $q(a\otimes e)$ implies invertibility of $a$.

For necessity apply (2) to $a:D^n\to Y$. Every cell of the
strict globe is a generator or a padded identity. Padding factors
through a lower globe, killing the corresponding mixed top cell.
The proper faces pass by admissibility or the definition of $S_k$.
If the top cell passes too, the globe lifts, forcing $a$ invertible
when (1) is the core.
For sufficiency, any map passing (2) with a noninvertible image at
or above $k$ has such an image of least dimension. Its boundary is
admissible, a contradiction. In detail, the map $c_{k-1}Y\to P_kY$ induces an
equivalence on the spaces of maps from each globe, since both
spaces lie over the same components of the globe space of $Y$
with contractible fibres. Globes detect equivalences by the Segal
description on pasting diagrams. This identifies the counit and
hence the right adjoint. In particular when $k=1$ the mapping-space
equivalences are
$$
 \mathrm{Map}(W,P_1Y)\simeq\mathrm{Map}(|W|,P_1Y)
 \simeq\mathrm{Map}(|W|,Y),
$$
by reflection into spaces and the lift of the universal map from a
space. The lift uses the extension in (2) and the pullback filler.
The inverse direction applies $\iota$ and extends across the
reflection. The two inverse comparisons come from uniqueness in
these contractible extension spaces.

One may test noninvertibility by mapping $Y\otimes I$ to *any* target
inverting $S_k$. This is a semantic argument only. No choice of target
enters the term.

## All $(\infty,1)$-categories, including arbitrary retracts

**Theorem.** For $Y$ an $(\infty,1)$-category, (1) gives the core
for $k=1$. For $k>1$ it gives $Y$.

Only a non-equivalence $f:x\to y$ in degree one needs detection.
Pass to the ordinary homotopy category $A=hY$, which detects
equivalences. This passage is in the proof. The cylinder map is
induced by $Y\to A$.

Suppose first that $f$ in $A$ has no left inverse. At $z$ take the
poset
$$
 E_z=\coprod_{p:x\to z}\{0<1\}.
$$
Define two diagrams $F_i:A\to\mathbf{Pos}$ for $i=0,1$. An arrow
$u:z\to w$ sends $(p,t)$ to $(up,t)$ except when $p$ has a left
inverse and $up$ does not. In this case send it to $(up,i)$.
These are monotone. Once a composite lacks a left inverse, no
postcomposition can restore one, so along a string there is at most
one change of status. This proves the identity and composition laws.

We have $F_0(u)\le F_1(u)$ pointwise. Consequently the two diagrams
admit a lax comparison with identity components and these inequalities
as squares, with the diagrams placed in the order prescribed by the
Gray square. All pasting laws hold by local thinness. At $f$ the
inequality is strict on $(1_x,0)$. This gives a map
$A\otimes I\to\mathbf{Pos}$ inverting $S_1$ and keeping $f\otimes e$
noninvertible. One can take the small full 2-category on the $E_z$.

For clarity, the comparison also defines the required map for the
derived tensor. Present $A$ as the colimit of its simplices in
$(\infty,1)$-categories. The inclusion into the ambient category
preserves this colimit since it has a semantic right adjoint.
On each string the Gray prism is the pasting of the generating squares
since tensor preserves colimits. Its long squares are the displayed
inequalities for composites by thinness. The prisms therefore agree on
all faces and degeneracies. Equivalently this is a functor from $A$
to the lax arrow object of the locally posetal target.

If $f$ has a left inverse but is not an isomorphism, it has no right
inverse. Apply the construction to $f^{\mathrm{op}}$ in $A^{\mathrm{op}}$
and use the 2-category with 1-arrows reversed as the target for $A$.
The same inequalities supply the squares since the components are
identities. This treats both sides of a proper retract. An arrow having
both inverses would be invertible.

In fact this proves more for arbitrary $Y$. Every 1-arrow of $P_1Y$
maps to an isomorphism under *every* functor from $Y$ to an ordinary
category. With higher directed cells present, this conclusion alone
does not detect equivalences. For instance, in the one-object strict
2-category with endohom the ordered monoid $0<1$ under maximum, every
functor to an ordinary category identifies the arrow $1$ with the unit
$0$, although $1$ has no inverse up to invertible 2-cells.

## Suspensions and the relationship between levels

For a bipointed suspension $\Sigma B$, the term has a useful exact
calculation. In $\Sigma B\otimes I$, inverting the two endpoint
bridges reduces the boundary paths to two parallel copies of $\Sigma B$.
The gluing map from their common interface is now an equivalence.
The remaining object is $\Sigma(B\otimes I)$. To track orientations,
apply the duality reversing even cells to the left cylinder formula
with input $B^{\mathrm{op}}$, where $\mathrm{op}$ reverses odd cells.
On the outer suspension the even dual becomes the odd dual in the
hom. The latter reverses tensor order and exchanges interval vertices.
Thus each atom over a suspended cell becomes the suspension of the
corresponding atom, with the interval ends exchanged.

For $k=1$ this proves the full converse at $\Sigma B$ for arbitrary
$B$. The atom over a crossing 1-arrow becomes a suspended interval
edge at an object of $B$, detected by projection to $I$. There are
no higher tests with admissible crossing boundary. In fact
$P_1(\Sigma B)$ is the discrete pair of endpoints.

For $k>1$ the further localisation is precisely $\Sigma L_{k-1}B$,
since suspension preserves cell localisations. Thus the converse
at $(\Sigma B,k)$ is equivalent to the converse at $(B,k-1)$.
This also gives examples at every level with genuinely directed cells
in the tested dimension.

Independently of (1), **any** definition at level $k$ gives one at
level one. Apply it to $\Sigma^{k-1}Y$ and take the indicated hom
$k-1$ times. Use the universal lift of each endpoint at the terminal
parameter. This reduction uses a definition with the explicit
universal fillers required in the question.
At each step the retained hom of $c_j(\Sigma B)$ for $j\ge1$
is $c_{j-1}B$ because dimensions shift by one and the entire inverse
problem for a higher cell lies in that hom. Suspensions here are
finite cylinder pushouts with the ends collapsed (choose the order
giving forward hom $B$), and homs are fibres of interval evaluation.
The inclusion is obtained by taking the same homs of the counit.

## A second test in unbounded dimensions

A useful sufficient condition on a cell $a$ of dimension $n\ge k$ is
that a functor
$$
 r:Y\to Z(s,t)
$$
takes $a$ to a noninvertible cell, takes every object to an equivalence
$s\to t$ in $Z$, and takes the positive-dimensional cells below $k$
to invertible cells. Indeed use
$$
 Y\otimes I\longrightarrow\Sigma Y\longrightarrow Z,
$$
where the last map is adjoint to $r$. The first map collapses the two
copies of $Y$ separately, by [Gepner and Heine, Theorem 3.1.9](https://arxiv.org/pdf/2510.10504v2).
It takes each mixed globe to its suspension. This can be checked on
the classifying globe before applying $a$, since collapsing the ends
there leaves the suspended generating cells. The composite therefore
inverts $S_k$ and detects $a$.

For example take any commutative monoid $M$ and $Y=B^nM$, the strict
category with one cell in each lower dimension, $M$ in degree $n$
with every composition given by addition, and only identities above.
Use $Z=B^{n+1}M$ and the identity on its endohom $Y$. For $1\le k\le n$
the term gives $B^n(M^\times)$, retaining the entire group of units.
This includes the case $n=1$. The calculation needs no comparison
between strict and derived tensors on arbitrary operands.

More generally take a product $\prod_{n\ge1}B^nM_n$. A noninvertible
$n$-cell projects to a nonunit in degree $n$, since every other factor
has only identity $n$-cells. Apply the detector to that projection.
Thus (1) works simultaneously at all levels for these unbounded
examples. The infinite product specifies an input, not an operation
of the term.

One cannot replace every detector by this suspension argument. If
$f$ is a split monomorphism, its image between equivalence arrows
under any such $r$ is already invertible. In the homotopy 2-category,
a split mono $u:p\Rightarrow q$ with retraction $v$ has
$uv=\lambda*1_q$ for a scalar $\lambda:1_t\Rightarrow1_t$,
since whiskering by the equivalence $q$ is fully faithful.
Interchange gives $u(\lambda*1_p)=(\lambda*1_q)u=u$. Composing
with $v$ proves $\lambda*1_p=1_p$, so $\lambda=1$ by faithfulness
at $p$. Hence $uv=1_q$. This explains the need for a different test
even in the ordinary retract example.

## What happens to the suggested invariant

The proposed lift from a point at $*$ fails even for a map-functorial
construction with a point over every object. Use (1) for $k=1$.
For every space $G$ every map $G\to Y$ lifts uniquely up to
contractible choice by (2). Yet $P_1(I)$ is two discrete points,
so the generating transformation between $*\to I$ has no such lift.
In degree $k$ the analogous obstruction is $P_k(D^k)$, by iterating
the suspension calculation starting at $I$. Its two parallel
$(k-1)$-faces survive and there is no $k$-cell between them.

Even with neither item 5 nor item 6 the literal version with only
a point at $*$ as premise fails. Take
$\operatorname{Full}(Y;y.\ Y\text{ is 1-groupoidal})$.
In fact one can require surjectivity on points as well.
Let $H$ be the residual of maps $Y\to I$, a poset under pointwise
order. Indeed maps to $I$ are monotone assignments on objects,
with contractible coherence when the inequalities hold. For the
residual one applies this description to Gray prisms. Their edges
are generated by the edges in each variable, so all conditions are
pointwise. Use the full subobject of $Y\times H$ on $(y,q)$ such that
$$
 q(y)=1,\qquad \forall p\in H,\quad p(y)=1\implies q\le p.
$$
This is finite point syntax. To test a point condition $E$ for
emptiness use the 1-groupoidality of $E\times I$. For inhabitedness
use emptiness of the full subobject of $*$ selected by that emptiness
test. Test $p(y)=1$ by inhabitedness of the hom from $1$ to $p(y)$,
and $q\le p$ by inhabitedness of the hom in $H$. Quantification
is emptiness of the full subobject of counterexamples. These tests
also work when the original category is empty.

There is exactly one such label, the indicator of the points
reachable from $y$ by a 1-arrow. It is monotone by composition and
is the least possible by functoriality of each $p$. An arrow from $y$
to $z$ lifts iff the label at $y$ lies below that at $z$, equivalently
iff there is also an arrow back. When it lifts the label arrow is
unique, and all higher cells between retained arrows lift. Thus the
object over $Y$ is naturally the disjoint union of the full
subcategories on the strongly connected components. In particular
its semantic action on maps is functorial since maps preserve return
arrows. At $I$ this again gives two discrete points. On posets it
gives the core. On the one-object monoid of natural numbers under
addition it retains every arrow. This refutes the proposed general
invariant even in a fragment, without giving a negative definability
theorem for that fragment.

## Checks and remaining problem

The accompanying `groupoid-core-definability-check.py` verifies the
two elementary calculations by enumeration. Run with Python 3 and
assertions enabled. It checks both functor laws and the pointwise
inequality for every probe, compares the arrows missed by both
orientations with independently enumerated two-sided inverses, and
constructs the least labels from all cuts. All 390 labelled preorders
on zero through four elements pass. In the full category on sets of
sizes zero through three there are 60 arrows. The probes leave 10
isomorphisms, while the point labels retain 57 arrows. The example
includes 8 arrows with only a right inverse and 11 with only a left
inverse. These checks concern ordinary categories.

For unrestricted $Y$, a missing step is to separate each noninvertible
$a$ with admissible boundary by a map out of $Y\otimes I$ that inverts
$S_k$. For instance the ordinary argument assigns labels to individual
arrows $p$ using their left inverses. A directed 2-cell $p\Rightarrow p'$
does not supply an order relation between the two disjoint summands
of $E_z$. One cannot apply the diagrams to the ordinary category of
arrows modulo **invertible** 2-cells, since there need not be a
functor from $Y$ to this category. The second test via a hom of equivalence arrows
cannot distinguish proper split arrows either. These are limitations of the
proofs, not counterexamples to (1). Failure of (1) would itself
leave the other possible terms to consider.
