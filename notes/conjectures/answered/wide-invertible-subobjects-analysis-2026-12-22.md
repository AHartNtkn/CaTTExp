# Wide invertibility profiles by images of families of globes

**Answer to Questions 1–3.** All upward-closed profiles and all low
profiles have finite terms. More generally, the exact condition on
$S$ is that $S$ itself be definable as a subobject of the discrete
positive integers in the same language. There is one uniform construction
with that subobject as a parameter. Both the graded cylinder localisation
and its right adjoint are definable. For the $k$-core there is a much
shorter term, using just the globes below $k$.

The proposed reflection statement fails for **every** $k\ge2$.
The unit of the walking adjunction gives the failure at $2$.
The companion *Why the localised cylinder misses the unit of an
adjunction* proves this separately. None of the constructions here
uses reflection.

Work in the coinductively complete $(\infty,\omega)$-categories
$\mathcal C$ of the question. All mapping spaces, slices, limits and
colimits are derived. Write $*$ for the terminal object, $I=D^1$,
$e$ for its arrow and $[I,Z]$ for the right adjoint to $-\otimes I$.
We use the given groupoid core term
$$
 K(B)=B\times_{[I,B\otimes I]}[I,B\otimes I]^\natural ,
 \qquad M(A,B)=K(B^A)\simeq\operatorname{Map}(A,B),
$$
where the exponential is cartesian. Thus $M$ is an available object
term. All uses of groupoids below include their higher paths.

## 1. A finite image construction

Given $v:A\to B$, use the following strictly positive signature with
carrier $p:X\to B$ over the fixed parameter $B$.

* Give $s:A\to X$ over $B$, using $v$ on $A$.
* Give one invertible comparison
  $r:\operatorname{pr}_1\simeq\operatorname{pr}_2$
  **in the slice over** $B$ on $R_p=X\times_B X$.

Write $\operatorname{Im}_B(v)\to B$ for the initial algebra. In
ordinary diagram notation the second constructor gives an invertible
cell between maps $R_p\to X$ and an invertible higher cell identifying
its projection with the specified pullback comparison
$p\operatorname{pr}_1\simeq p\operatorname{pr}_2$. The first constructor
includes the triangle $ps\simeq v$. Equivalently the second operation
picks a path in $\operatorname{Map}_{/B}(R_p,X)$ with the indicated
ends. This expands the slice notation into finite limits and cells.
The only recursive arity is a finite pullback of the carrier over a
fixed parameter. The output is in the carrier with specified boundary.
In particular there is no exponential with recursive domain in the
signature. This uses item 5 for positive signatures with cell
constructors, with the comparisons invertible as in the question.

**Proof of the image property.** For every $t:T\to B$ and two
lifts $a,b:T\to X$ over $B$, pull $r$ back along $(a,b):T\to R_p$.
This supplies paths from $a$ to every $b$, coherently in $b$.
Fixing $a$ contracts the whole lift space when it is inhabited.
Thus $p$ is mono. Conversely, for a mono $p$ the space of such $r$
is contractible, since both projections exist. The space of $s$ is
contractible precisely when $v$ lifts, and empty otherwise. For a
map over $B$ between models all preservation comparisons and their
coherences are contractible by the same argument in the target.
So the models are exactly the subobjects of $B$ through which $v$
factors, with their inclusion order. Initiality gives the least one.
This proves the claim even for a base with nontrivial automorphisms.
The requirement on the projection of $r$ matters there.

Here is a useful consequence. Suppose we know semantically a mono
$C\to B$, and $v$ factors through it and supplies every globe of $C$
up to equivalence. That is, every $D^n\to C$ over $B$ is represented
by some $D^n\to A$ over $B$. Then
$$
                     \operatorname{Im}_B(v)\simeq C \quad\text{over }B.
                     \tag{1}
$$
Indeed initiality gives the map to $C$. On each globe space it is
mono and surjective on components, hence an equivalence. Globes
detect equivalences by the Segal presentation on globular sums.
The same proof works if the given globes generate all the others
by precomposition. This is a statement about images in $\mathcal C$.
No pointwise formula for the image of an arbitrary functor is needed.

## 2. The short answer for the $k$-core

For $k\ge1$ take the structure map to $Y$ of the initial model in §1
with the following input.
$$
 \boxed{\displaystyle
 c_{k-1}Y=\operatorname{Im}_Y\left(
      \coprod_{0\le j<k} M(D^j,Y)\times D^j
                 \xrightarrow{\ \mathrm{ev}\ } Y\right).}         \tag{2}
$$
In particular for $k=2$ just use the object space and the arrow
space with their evaluation maps. In fact one can use only
$M(I,Y)\times I\to Y$ in this case, since the identity arrows
already supply the objects. The same simplification works with
$D^{k-1}$ in general, since every smaller globe is a retract of it.

Every summand maps into the semantic $k$-core. Indeed it has only
invertible cells from $k$ on. Conversely the evaluations supply all
globes below $k$. A globe of the core in dimension $n\ge k$ factors
up to equivalence through $D^n\to D^{n-1}$ by completeness. Repeat
down to $k-1$. This proves (2) by (1), including $k=1$. In particular
a functor $h:W\to Y$ lifts with contractible choice precisely when
it sends all cells in dimensions $\ge k$ to invertible cells. On
$(\infty,k-1)$-categories $W$ this is automatic, giving the claimed
right adjunction.

The rest of the argument supplies unbounded families of globes for
the other profiles and for the graded cotensors.

## 3. Finite syntax for dimensions and point tests

Let $N$ be the discrete natural numbers given by the zero and successor
algebra. Equality, order and any fixed cut in $N$ are given by ordinary
recursion (for instance, iterate predecessor with a zero floor to form
truncated subtraction). We use a discrete subobject $S\hookrightarrow
N_{>0}$, either a term or a parameter.

**The globe family.** For $E\to N$ form $H(E)\to N$ by collapsing the
two ends of $I\otimes E$ separately to copies of $N$, using
$E\amalg E\to N\amalg N$. This is a finite pushout. It computes
suspension fibre by fibre. We take the convention of Campion, Lemma 3.8.
Using the dual convention throughout the globe recursion gives the
same globes and principal collapses up to isomorphism. Over a discrete
base, an object splits as the coproduct of its fibres, as is seen
on every connected globular sum in the nerve. Tensor preserves
coproducts. This justifies the fibre calculation without a new
family former.

Take the initial algebra over $N$ for
$$
             E\longmapsto *_0\amalg \mathrm{succ}_!H(E).
$$
Here $\mathrm{succ}_!$ just composes the structure map with successor.
The result $U\to N$ has $U_n=D^n$. Indeed the family starting at
$*$ and iterating suspension is initial, since a model map is forced
at zero and at every successor with contractible choices. Equivalently
use the initial algebra isomorphism on fibres. This is one finite
positive signature.

We will also use the family of collapses
$\sigma_{n+1}:U_{n+1}\to U_n$. Apply exactly the same recursion to
an arrow over $N$, starting at $I\to *$ and suspending the arrow at
each step. In expanded form there are two carriers over $N$, an arrow
between them, base and successor constructors on each, and the two
invertible comparisons for the base and successor squares. The source
family starts at $I$, so is the successor reindexing of $U$. The
target starts at $*$. The same induction on model maps verifies the
identifications, or these families may be used directly as the positive
and predecessor globes. By completeness, precomposition with
$\sigma_j$ identifies $M(D^{j-1},B)$ with the components of
$M(D^j,B)$ whose principal cell is invertible. This follows first
for $I\to *$ and then in the hom between the two suspension points.

**Variable domain.** For $P\to N$ and fixed $B$ the space with fibres
$M(P_n,B)$ is the finite pullback
$$
 N\times_{M(P,N+1)} M(P,(N\times B)+1).
                                                               \tag{3}
$$
The right map forgets $B$. The left map at $n$ labels the fibre at
$n$ by $n$ and all other fibres by the extra point. This map exists
by decidable equality on $N$ and currying. On the selected fibre,
evaluation lands in $B$, and off it the datum is contractible.
This supplies the evaluation map on the fibre product with $P$.
The formula also works for a target $Q\to N$ varying with $n$ by
using $Q+1\to N+1$ on the right. For several numerical indices,
reindex the families by projections to the common product of copies
of $N$ and use its decidable equality. This implements all the
variable mapping spaces below. Alternatively a fibre at a generic
point inside a point predicate is just a pullback.

**Quantifiers on points.** The test that $E$ is empty is the
1-groupoidality of $E\times I$. A point of $E$ would exhibit an
arrow projecting to $e$. Negation of a test is emptiness of the
full subobject of $*$ cut out by it. Thus existence is the negation
of emptiness, and a universal condition is emptiness of the full
object of counterexamples. These are nested finite uses of item 4.
An invertibility test in variable positive degree $j$ on
$b:D^j\to B$ is inhabitedness of the fibre over $b$ of
$\sigma_j^*:M(D^{j-1},B)\to M(D^j,B)$. All these tests are invariant
under paths. In particular no test requires a syntactic cell variable
whose dimension is itself a variable.

## 4. Any definable profile

In (3) with $P=U$ take the full subspace $G_S(Y)$ of pairs $(n,b)$
passing
$$
 \forall m\in S\ \forall d\in M(D^m,D^n),\qquad
                       b d\text{ has invertible principal cell}.       \tag{4}
$$
This checks every required face as well as the top. Put
$$
 \boxed{\displaystyle
 Y_S=\operatorname{Im}_Y\left(G_S(Y)\times_N U
                       \xrightarrow{\ \mathrm{ev}\ }Y\right).}       \tag{5}
$$
By the defining property of the semantic wide subcategory, (4) says
exactly that $b$ lands in it. The whole evaluation factors there,
since mapping a space times a globe into an object is giving a family
in its globe space, and the selected subspace is a union of components.
Every globe of the wide subcategory occurs. Now (1) proves (5).

In particular $S=\{1,\ldots,p\}$ gives the low core. The empty
profile gives $Y$ and the full profile gives $K(Y)$. Boolean
combinations of fixed cuts, periodic profiles and all sets given by
a finite point test on numbers are included.

**Maps and uniqueness.** For any $h:W\to Y$ satisfying the cell test,
the family of *all* globes of $W$ maps by postcomposition into
$G_S(Y)$. Evaluation followed by the constructor $s$ therefore lifts
that family to (5). More explicitly, pull (5) back along $h$. This
mono over $W$ is a model of the image signature for the evaluation
of all globes of $W$, with $r$ inherited by pullback. Apply the
recursor and the inverse of (5) for the empty profile of $W$ to
obtain a section. Projection gives the lift with its comparison to
$h$. Invertible comparisons between lifts, coherently in all parameters,
come from $r$. Conversely any lift passes (4) on every globe.
The same argument applies to (2) and to the cotensor below. All
constructions use parameter substitution, and functoriality on maps
preserving the tests follows by this unique lifting property.

## 5. Graded cylinder localisations

For $m\in S$ take as index the space of triples
$$
 (m,a,t),\qquad a:D^m\to X,\qquad t:D^{m+1}\to D^m\otimes I .
$$
Denote it by $V$. It is given by (3), using $U\otimes I$ over $N$
and the successor family. Use the single finite pushout
$$
 Q_S X=(X\otimes I)\amalg_{V\times_N U_{+}}(V\times_N U),
 \quad (U_+)_m=U_{m+1},                                      \tag{6}
$$
with maps $(a\otimes I)t$ by evaluation, and the family
$\sigma_{m+1}$. For the first map, evaluate $t$ into
$V\times_N(U\otimes I)$, use the inverse of the comparison
$(V\times_N U)\otimes I\to V\times_N(U\otimes I)$, and apply
evaluation of $a$ tensored with $I$. The comparison is an equivalence
on each fibre since tensoring preserves colimits and a space times
an object is its copower by that space.

Here using **every** $t$ avoids a choice of a principal generator in
variable dimension. The strict Steiner cylinder $D^m\otimes I$ has
only one generating $(m+1)$-cell. Every cell in that degree is built
from it and identities by compositions and whiskerings. Thus testing
all $t$ is equivalent to testing the single mixed generator. The
strict shape computes this derived tensor and is gaunt, so its globe
maps really are its strict cells. Mapping out of (6) gives a space
of extensions along the collapses. For a fixed $F:X\otimes I\to Z$
the fibre at $(m,a,t)$ is contractible if $F(a\otimes I)t$ has
invertible principal cell and empty otherwise. For fixed $(m,a)$
every $t$ passes exactly when $F(a\otimes e)$ is invertible.
A family with contractible fibres has a contractible space of sections,
including when the index has monodromy. Hence
$$
 \operatorname{Map}(Q_S X,Z)\simeq
 \{F:X\otimes I\to Z\mid F(a\otimes e)\text{ invertible for }
                                  \dim a\in S\}.                \tag{7}
$$
This uses finite colimits of object families. It does not posit a
localisation operation at an external collection of cells.

## 6. The graded pseudo cotensor

Set $B=[I,Z]$. Take the full subspace $G$ of (3) for $P=U$,
retaining $(n,b)$ just when the transpose $b^\flat:D^n\otimes I\to Z$
satisfies
$$
 \forall m\in S,\ d:D^m\to D^n,\ t:D^{m+1}\to D^m\otimes I,
 \qquad b^\flat(d\otimes I)t\text{ has invertible principal cell}.
                                                               \tag{8}
$$
Take the image of its evaluation.
$$
                    B_S^{\mathrm{mix}}
     =\operatorname{Im}_B(G\times_N U\longrightarrow B).         \tag{9}
$$
We verify representability, since closure under composition is
essential for this image argument.

In the complete Segal nerve on $\Theta$, at a globular sum $T$ take
the union of components of $\operatorname{Map}(T,B)$ passing (8)
with $T$ in place of $D^n$. This is a subpresheaf by precomposition.
It is Segal. Indeed it suffices to check the mixed cells of the
generators of $T$ in dimensions in $S$. For a composite
$d:D^m\to T$, factor through the subcomputad generated through
dimension $m$. Its tensor with $I$ is free on endpoint copies and
the mixed generators. Its only generators in degree $m+1$ are
the mixed generators on $m$-generators. Thus the mixed image of
$d$ is built out of these and identities, with arbitrary lower
whiskerings, all of which preserve invertibility in degree $m+1$.
This argument uses the strong Steiner description for globular sums,
their generator skeleta and their interval tensors. The skeleton
step ensures that endpoint copies of higher generators play no role.
The condition therefore glues exactly along the globes of a Segal
presentation, including their common faces.

Completeness also descends here. In the flagged Segal category each
Rezk or coinduction map is a suspended collapse $L\to D^j$ with a
section. For a map from $L$ into the subpresheaf, extend in $B$
and restrict along the section to see that the extension already
lands in the subpresheaf. More precisely the candidate is the given
map precomposed with the section. Its pullback is equivalent to the
original map in $B$, hence also in the subpresheaf by monicity.
This gives the inverse on mapping spaces. Thus the subpresheaf
represents a mono in $\mathcal C$. Its globes are exactly (8), so
(1) identifies it with (9).

By the fully faithful nerve a map $X\to B$ lands there precisely
when all its globe restrictions pass (8). Taking $d$ to be the
identity gives necessity for each mixed cell, and precomposition
gives sufficiency. With (7) this gives natural equivalences
$$
 \operatorname{Map}(X,B_S^{\mathrm{mix}})
       \simeq \operatorname{Map}(Q_S X,Z).
$$
Evaluation and transposition are those of the ordinary Gray adjunction
followed by the unique extensions in (7) and (9). For $S=[k,\infty)$
this is $[I,Z]^{(k)}$. For $S=[1,p]$ it is the low version.
Pulling (9) back along $Y\to[I,Y\otimes I]$ recovers (5), since
$b\otimes e$ is invertible exactly when $b$ is, by the cylinder
collapse test of the question.

## 7. Why the condition on $S$ is exact

Suppose a closed finite construction $C(Y)\to Y$ defines $Y_S$.
To read off membership even when lower levels are selected, form
for a generic $n>0$ the object $T_n$ from $D^n$ by inverting every
positive cell of dimension less than $n$. This is the pushout (6)
with indices $(m,d)$ for $0<m<n$, $d:D^m\to D^n$, using $D^m$
and $D^{m-1}$ and evaluation of $d$ without a cylinder. Denote the
map by $b_n:D^n\to T_n$.

Its principal cell is still noninvertible. Map $D^n$ to the strict
$B^n(\mathbb N,+)$ with one cell below $n$ in each dimension and
only identities above $n$, taking the generator to $1$. This factors
through $T_n$ since every lower positive cell goes to an identity,
and $1$ has no additive inverse. All cells of $D^n$ above degree
$n$ are identities. Consequently
$$
 n\in S\quad\Longleftrightarrow\quad
 \operatorname{fib}_{b_n}\big(M(D^n,C(T_n))\to M(D^n,T_n)\big)
                    \text{ is empty}.
$$
This is a finite point predicate on $N_{>0}$ by §3 and substitution
in $C$. It gives the required subobject of the integers. Together
with (5) this is an equivalence of definability problems, with no
claim that arbitrary external subsets have finite names. In a
countable closed syntax they cannot all have names. With $S$ supplied
as an object parameter, the uniform term works for every subset.

## Structural references

* Richard Steiner, *Omega-categories and chain complexes*,
  <https://arxiv.org/pdf/math/0403237>, Theorems 5.5 and 6.1 and
  Proposition 7.2 for generation by atoms and the tensor on strong
  Steiner shapes.
* Timothy Campion, *The Gray tensor product of $(\infty,n)$-categories*,
  <https://arxiv.org/pdf/2311.00205>, Definitions 1.27 and 1.33,
  Example 3.2, Corollary 3.5, Lemmas 3.6 and 3.8, and Corollary 3.15.
  These give the completeness maps, strong Steiner calculation,
  suspension and transfer to coinductive completion used above.
* David Gepner and Hadrian Heine, *Oriented Category Theory*,
  <https://arxiv.org/pdf/2510.10504v2>, §§2.4–2.5 and §3.1,
  especially Proposition 3.1.7 and Theorem 3.1.9 for changing
  tensor order and collapsing the cylinder.
