# All maps over the base and two different lax constructions

Write $L(A,Z)$ for the right adjoint in $Z$ to $A\boxtimes-$, and
$O(K,Z)$ for the right adjoint to $-\boxtimes K$. Write $[A,Z]$ for the
cartesian functor category. We work with derived mapping spaces, pullbacks
and colimits throughout, enlarging universes for $U$.

| Question | Result |
|---|---|
| 1(a), objects of the hom | Yes, including composition and arbitrary change of base. |
| 1(a), the full hom | No for $L(S,U)$. Yes for Loubaton's enhanced Gray product. |
| 1(b) | No. Even the proposed comparison on objects of the hom can fail to exist. |
| 2, gluing total spaces over an oriented colimit | No, even for the identity fibration. |
| 2, pointwise left Kan extension | Yes with the product marking on the comma construction. |
| 3 | Strong comparison of the **cones** gives descent at all heights. A limit using only cocartesian homs for the comparisons need not even be defined. See the companion on right morphisms. |

The first counterexample needs a directed edge in the base. The second needs
a directed cell mixing a piece with the index. These are different tests.
Question 4 is conditional. Both failures occur with bases and fibres of
dimension at most two and the classifier specified in the question.

## 1. Which straightening theorem applies?

Use [Loubaton, *Categorical Theory of (∞, ω)-Categories*, v2](https://arxiv.org/pdf/2406.05425v2),
denoted by L. Write $\flat$ for minimal marking and $\sharp$ for full
marking. The product $\ominus$ of L, Construction 2.3.1.17 and §3.1.2,
is the **enhanced** Gray product. Put
$$
 H(S,Z)=\operatorname{Hom}_{\ominus}(S^\flat,Z),\qquad
 \operatorname{Map}(T,H(S,Z))=
 \operatorname{Map}_{\rm marked}(S^\flat\ominus T^\sharp,Z^\sharp).
$$
For a globe parameter this uses the underlying $S\ominus D^j$ by L,
Proposition 3.1.3.5. For an ordinary simplex $[n]$ it uses exactly
$S\boxtimes[n]$. In particular the comparison on a base arrow $a:s\to t$
is $G(a)r_s\to r_t F(a)$. This fixes the order of every cylinder below.

Here is the translation of L, Theorem 4.1.4.2, to the question.

* Over $S^\sharp$, mark the distinguished cells of a cocartesian fibration.
  The left cancellation square of L, Definition 3.2.2.15, is the hom
  pullback for a cocartesian edge. The opposite cancellation square is the
  cartesian one. Theorem 3.2.2.24(5) and (5)' alternate these tests in
  successive homs. Lifts with the indicated end fixed are unique up to
  contractible choice by the hom pullback. The squares are squares of
  marked homs as well, since whiskering preserves the distinguished
  classes and the induced equivalence over the base identifies lifts.
  Conversely the marked lifts with the cancellation property exhaust the
  universal ones by uniqueness. Equivalently one can identify the underlying
  classified objects directly. By L, Corollaries 4.1.2.18 and 4.1.2.23–24,
  the universal family is the slice under the point in $U$, since
  $U(1,-)\simeq\mathrm{id}$. Its underlying slice uses $-\boxtimes I$
  (L, §§3.1.2, 3.2.2). This is precisely the universal cocartesian
  fibration of [Gepner–Heine, *Colimits in Oriented Category Theory*](https://arxiv.org/pdf/2608.02592),
  hereafter C, Theorem 1.8.2 and Corollary 1.8.3. Pulling it back identifies both
  assignments on objects over every base.
* Use **classified** left cartesian fibrations over $S^\flat$, obtained
  by pulling back from $S^\sharp$. Over the minimally marked base the
  total marking is minimal by L, Proposition 3.2.2.5. In particular all
  over-base functors are allowed. The adjective “classified” matters
  because every map with minimal markings is left cartesian over this
  marked base.
* By L, Definition 3.2.6.6 and Remark 3.2.6.7 the test of a hom on $T$
  is a map from $E\times T^\flat$ to $E'$ over the marked base.
  Indeed a map of the two products over $S^\flat\times T^\flat$ has
  its second coordinate prescribed. This gives exactly the cartesian
  slice hom of the question. It suffices to check globular sums $T$ by
  density.

Consequently the theorem gives
$$
 H(S,U)(F,G)\simeq [E,E']_S.                                      \tag{1}
$$
This is an equivalence on homs induced by an equivalence of higher
categories. It respects units, composition, and whiskering in both
variables. Its naturality in the marked base includes every $S'\to S$ with
minimal markings. Naturality along $S^\flat\to S^\sharp$ identifies the
restriction from ordinary natural transformations with the inclusion of
cocartesian functors by L, Corollary 4.1.4.3. In particular L, Corollary
4.1.3.30 for **all** $[n]$ already gives the assertion on maps and their
composites for the unenhanced product.

An equivalent prescription requiring only ordinary Gray cylinders and
cartesian products is to test the corrected hom on $K$ by the space of
lax transformations
$$
                     F\times\Delta K\ \Longrightarrow\ G .
$$
Indeed $E\times K\to S$ classifies $F\times\Delta K$. Apply the assertion
on maps and use cartesian currying. The test is natural in $K$ and simultaneous
parameters compose using products. In particular this prescription fixes
all boundaries, including nonconstant ones.

## 2. Where the unenhanced hom differs

Put $P=S\times_{U\times U}O(I,U)$ using $(F,G)$ and evaluation at the two
ends. There are two functors of points
$$
\begin{aligned}
 \operatorname{Map}(K,L(S,U)(F,G))
    &\simeq\operatorname{Map}_{/S}(S\boxtimes K,P),\\
 \operatorname{Map}(K,[E,E']_S)
    &\simeq\operatorname{Map}_{/S}(S\times K,P).
\end{aligned}                                                     \tag{2}
$$
For the first, maps out of $\Sigma K$ with fixed vertices compute a hom.
Use the suspension pushout of L, Proposition 2.3.3.6, collapsing the two
ends of $K\boxtimes I$ separately. Tensor on the left by $S$ and curry
the last $I$. For the second, use the assertion on maps over $S\times K$
for the two pulled-back families. This also gives a direct comparison
by restriction along $S\boxtimes K\to S\times K$.

For constants $F=\Delta A$, $G=\Delta B$, the two homs are therefore
$L(S,[A,B])$ and $[S,[A,B]]$. Take $A=1$, $B=D^2=(f\Rightarrow g)$ and
$S=I$. Each hom has four objects $1_0,1_1,f,g$. In the first there is an
arrow $g\to f$ with identity components, filled by $f\Rightarrow g$.
In the second there is none. In fact the first has **14** arrows and the
second **10**, counted up to equivalence with variable endpoints.
For bottom and top $r,s$ and sides $u,v$ the two tests are
$$
                         su\le vr,\qquad su=vr
$$
in the local posets of $D^2$. There are no identifications to take in these
counts. All component equivalences are identities, and an invertible
square needs an invertible filler. Equivalently the spaces of squares
are discrete by the free square presentations and the absence of
nonidentity equivalences in $D^2$. This rules out even a permutation of
the objects of the hom.

**Dimension check.** A groupoidal $S$ gives no discrepancy in (2), since
both products preserve colimits and agree on the point. Even for arbitrary
$S$ there is no discrepancy if every $G(s)$ is an $(\infty,1)$-category.
Here are details. A mixed cell of positive bidegree in $S\boxtimes K$ has
dimension $d\ge2$ and projects to a degenerate $d$-cell in $S$. In $O(I,U)$
its sides are thus equivalences and its filler is a $(d+1)$-cell of $U$,
a $d$-cell of a hom $[F(s),G(t)]$. This is invertible by the dimension
bound. The arrow and mixed-cell lemmas proved in the companion show that
the image in $P$ is an equivalence and the map factors essentially uniquely
through $S\times K$. The projection constraint survives factorization
by uniqueness. Thus the edge and target height two are minimal in directed
dimension, with terminal source fibre.

## 3. An unmarked arrow with the smallest free nontrivial source piece

Use the diagram $I\to 1$ indexed by a single unmarked arrow. In the order
of the question its oriented colimit is
$$
       S=(I\boxtimes I)\amalg_{I\boxtimes\{1\}}1 .
$$
Indeed mapping out gives the leg on $I$, the vertex, and a lax arrow
from the leg to the constant vertex. We use the forward transport
convention of the question throughout. In the weighted description
the weight on the source is an interval and the weight on the target
is its endpoint, attached at $1$ for this convention.
Write $a:0\to1$ for the bottom edge and $p:0\to2,\ q:1\to2$ for the two
edges to the cone point. The filler is
$$
                             p\ \Longrightarrow\ qa.
$$
This is the free directed triangle. The description by maps out of the
pushout suffices, so no comparison of strict and derived pushouts is needed.

Take $E=S$, $E'=S\times D^2$. A global map is a map $S\to D^2$.
Both transports are identities after change of base. Choose
$$
                      a\mapsto g,\quad p\mapsto f,\quad q\mapsto 1_1.
$$
The generating filler maps to $\alpha:f\Rightarrow g$. The two legs
give $g$ and the vertex $1$. A cartesian comparison with the prescribed
sides would require $f\simeq g$. Thus the actual cone restriction does
not land in the proposed descent data. Forgetting the sides and choosing
another comparison cannot give an equivalence either.

For clarity, the counts with variable legs are as follows.

| Vertex images in order | Directed triangles | Cartesian triangles |
|---|---:|---:|
| $000,111$ together | 2 | 2 |
| $001$ | 3 | 2 |
| $011$ | 3 | 2 |
| Total | 8 | 6 |

For each nonconstant row choose $p$ and $qa$ among $f,g$. One of $q,a$
is an identity. There are three ordered pairs with $p\le qa$ and two
equal pairs. The other vertex assignments are impossible. As in §2 all
these choices are distinct in the core. This disproves 1(b) on objects
of a hom with cartesian comparisons throughout. Keeping both pieces equal
to $I$ and taking the identity transition gives the 14 versus 10 square
as a second version.

The conclusion is independent of a possible convention for opposites
in the weight. With the endpoint attached at $0$, collapse the bottom
edge instead. The directed triangle then tests $su\le v$, and product
gluing tests $su=v$. The choice $s=f,u=1_0,v=g$ separates them, with
the same counts. The constant square needs no choice of collapsed end.

**Size and the role of the index.** Here size is measured by free generating
cells and directed height. The empty and discrete indices give products
of homs. A single unmarked arrow is the first possible index. For an
arrow $A\to B$, the colimit is $(A\boxtimes I)\amalg_A B$. If $A$ is
groupoidal, the cylinder is $A\times I$ and the one-edge collage
calculation applies in families. More explicitly, pullbacks of $E$
preserve this pushout by C, Theorem 4.7.3. Over $A\times I$ its total
space is the ordinary collage of the transport over $A$, computed
pointwise over the space $A$ and then assembled by its groupoid action.
Mapping out of that pushout, also after product with any parameter,
gives exactly the stated cartesian comparison. An empty target piece
forces an empty source. The displayed example uses one generating edge
in $A$ and just a point in $B$.

Conversely, if $A$ has a noninvertible arrow, the base for this single
unmarked transition necessarily has a noninvertible 2-cell. Collapse
the two ends of $A\boxtimes I$ separately and map $B$ constantly to the
second vertex. This gives a map from the pushout to $\Sigma A$. The
mixed cell on the chosen arrow maps to that very arrow in the forward
hom $A$. More generally, if $A$ has only invertible 1-arrows but has a
noninvertible higher cell, the same argument detects its suspension.
Thus a base of height at most one cannot produce the failure for this
index.

For this first index the target height is also minimal. To see this
without a constancy hypothesis, test maps by $F\times\Delta K\Rightarrow G$
as in §1. Since $-\boxtimes I$ preserves the pushout, these are compatible
lax maps on the legs with one square in $L(A,U)$, by associativity of
$\boxtimes$. Its filler is an arrow of
$L(A,U)(F_0\times\Delta K,h^*G_1)$ for $h:A\to B$. By (2) and the
dimension check this is exactly the cartesian comparison if target fibres
have height at most one. The space of such fillers with fixed boundary
is preserved, since (2) is natural and agrees on objects and their
composition. Vary $K$ to obtain the hom statement. In particular
a nontrivial mixed 2-cell in the base, with terminal source fibre and
height-two target, suffices already at the first index. No ordering of
arbitrary presentations by total number of cells is presumed.

## 4. Total spaces and pointwise Kan extensions

**Gluing over the specified oriented base fails.** Keep the triangle of
§3 and take just $1_S:S\to S$. Cartesian gluing would require a map
$I\times I\to S$ with the prescribed legs and sides. There is none,
as witnessed by the functor to $D^2$ in §3. Even allowing a new projection
cannot give the asserted total space. Forgetting to $V$ would give
$(I\times I)\amalg_I1$, with six maps to $D^2$ instead of eight.
For this last argument the forgetful functor creates the pushout and
forgets an over-base product cylinder to the ordinary product cylinder.
This obstruction uses only **point fibres**. In a strict slice the
structure maps of the legs need not even admit a comparison over $S$.
Allowing the projection to vary along the given cone still encounters
the displayed obstruction.

The absolute cartesian-enriched lax colimit of a diagram $F:A\to U$
**is** $\int F$ by (1) with constant target, also L, Example 4.2.3.12
and C, Theorem 3.4.6 with empty marking. Here the base is the index
$A$. C, Remark 3.4.2 and Proposition 3.4.3 distinguish that operation
from taking an oriented colimit of varying bases. Interchanging them is
exactly what fails in the triangle.

**Pointwise left adjoint.** Use the slice $B_{/b}$ classified
contravariantly by $B(-,b)$, formed with $O(I,B)$ and target $b$.
Put $W_b=A\times_B B_{/b}$ and $X=\int_A F$. Then
$$
 (f_!F)(b)\simeq
 (X\times_A W_b)[M_b^{-1}]
 \simeq\int^{a\in A} B(fa,b)\times F(a),                          \tag{3}
$$
where a positive cell belongs to $M_b$ iff its $X$ projection is
distinguished for $X\to A$ **and** its $W_b$ projection is distinguished
for the cartesian fibration $W_b\to A$. This is the marking of the
pullback. Equivalently invert the distinguished lifts in $X\times_A W_b$
over the distinguished cells of $W_b$. A rule looking only at the
$X$ projection would also invert cells internal to the weight.

For the first equality, mark $X$ by its distinguished cells and compose
with $f^\sharp$ to obtain a marked object over $B^\sharp$. Take its
left cartesian replacement there. Mapping from the replacement to a
left cartesian fibration is mapping from the original marked object,
hence by pullback adjunction gives exactly maps of fibrations from $X$
to the restriction. L, Construction 4.1.4.4, supplies the higher adjunction.
L, Construction 3.2.5.19, equation (3.2.5.20), computes the fibre of
this replacement by localizing the marked pullback along the slice at
$b$. The marked slice is the right cartesian representable (dual of L,
§3.2.2 and Corollary 4.1.2.18). Pullback along $f$ gives precisely $M_b$.
This proves the formula in every degree.

Independently, the cartesian enriched coend in (3) exists by
cocompleteness and separate cocontinuity of product. Its universal
property gives the adjunction directly. For $J:B\to U$, take the end
over $b$ of the cartesian hom from the coend to $Jb$. Currying and
interchanging ends gives
$$
 \int_{a\in A}
 \left[F(a),\int_{b\in B}[B(fa,b),Jb]\right]
 \simeq\int_{a\in A}[F(a),J(fa)]
$$
by enriched Yoneda. This also identifies the two formulas naturally
in $b,F$ by uniqueness of the adjoint. For $A=1$ at $0$ in $D^2$,
$W_1=I$, whose distinguished cells over the point are equivalences.
Thus the value is $I\times X$. Taking $X=1$ already detects the error
of inverting all arrows of the comma category.

The companion **Right morphisms and invertible cone comparisons** supplies
the cell lemmas used in §2 and the answer to Question 3. The accompanying
Python check enumerates the finite examples. The general arguments here
are mathematical proofs using the stated results, independent of that
enumeration.
