# Why the localised cylinder misses the unit of an adjunction

**Counterexample.** Let $A$ be the walking adjunction, with
$f:x\to y$, $u:y\to x$, unit $\eta:1_x\Rightarrow uf$ and
counit $\epsilon:fu\Rightarrow1_y$. Use composition from right to
left, with a dot for vertical composition. For every map
$$
                      H:A\otimes I\longrightarrow Z
$$
inverting the two object bridges and the squares on $f,u$, both
$H(\eta\otimes e)$ and $H(\epsilon\otimes e)$ are invertible.
In particular this holds for the universal $q$ defining $L_2 A$.
The unit and counit in $A$ are noninvertible and their boundaries
are admissible for $k=2$. Suspension gives a failure for each
$k\ge2$.

We work throughout with the derived lax Gray tensor in coinductively
complete $(\infty,\omega)$-categories. The essential argument takes
place in homotopy categories of iterated homs. A 3-cell between
parallel 2-cells is invertible exactly when it is an isomorphism in
the homotopy category of the corresponding twice iterated hom.
Thus equations of 3-cells below are taken modulo invertible 4-cells.
All changes of bracketing, unit comparisons and transports used in
such equations are invertible. We keep track of which *directed*
3-cells occur.

## 1. Normalising the two squares

Take $G$ to be the free category on the two arrows $f,u$ with their
endpoints, mapping to $A$. It suffices to work with the map out of
the pushout
$$
             (A\otimes I)\amalg_{G\otimes I}G                  \tag{1}
$$
where the second leg is projection. Indeed $G$ is obtained by
gluing intervals at vertices. On a vertex the projection inverts
the bridge. On an interval, $I\otimes I\to I$ first inverts the
mixed square, giving $I\times I$, and then inverts the two bridges.
The latter assertion follows by currying in the cartesian structure,
since equivalences of functors are pointwise. Equivalently, use
$I\times I\to I\times J$ with $J\simeq *$. These are localisations
on mapping spaces, so the spaces of extensions on the graph pieces
are contractible and glue, since tensor preserves colimits. This
proves the factorisation through (1).

Accordingly both endpoint diagrams can be read on the **same**
$x,y,f,u$ with the comparison on their free graph identified with
the constant one. This only requires a chosen equivalence on the
graph. Concretely, mapping
(1) into $Z$ gives the two diagram data with a path identifying the
restriction on $G\otimes I$ with the pullback from $G$. Transport
all boundaries along that path. Under this identification the
two endpoints give two adjunction structures on $f,u$, denoted by
$(\eta_i,\epsilon_i)$, $i=0,1$. In particular each satisfies both
triangle identities up to invertible cells.

The two mixed cells now read
$$
             t:\eta_0\longrightarrow\eta_1,\qquad
             s:\epsilon_0\longrightarrow\epsilon_1              \tag{2}
$$
in their respective hom-categories. One can exchange the two
indices simultaneously if the reverse cylinder convention is used.
Transport preserves and reflects invertibility here. Before transport
the source and target are pastes with the object bridges and the
two boundary squares. Those bridges are equivalences and those
squares are invertible, so the changes are by equivalences of homs
and invertible boundary comparisons.

## 2. The actual triangle comparison

Put $\mathcal E=h(Z(x,y)(f,f))$. Its objects are 2-endomorphisms
of $f$, its arrows are classes of 3-cells, and vertical composition
of 2-cells makes it monoidal. Write $\mathbf 1=1_f$ for its unit.
There is a pairing on the analogous homotopy categories of counits
and units,
$$
                       P(b,a)=(b f)\cdot(f a)\in\mathcal E .
$$
The first triangle in $A$ implies that the following composite is
an **isomorphism** in $\mathcal E$:
$$
 P(\epsilon_0,\eta_0)
 \xrightarrow{\ P(\epsilon_0,t)\ }
 P(\epsilon_0,\eta_1)
 \xrightarrow{\ P(s,\eta_1)\ }
 P(\epsilon_1,\eta_1).                                        \tag{3}
$$
Both ends are isomorphic to $\mathbf 1$. It would be insufficient
just to know this fact about the ends.

Here is the cylinder calculation giving (3). For a 2-generator
$a:g\Rightarrow h$ the oriented cellular differential is
$$
 \partial(a\otimes e)=(h\otimes e)-(g\otimes e)
                          +(a\otimes1)-(a\otimes0).
$$
Read the boundary in the Gray prism. One route uses the square
on $g$ and the copy of $a$ at 0, the other the copy at 1 and the
square on $h$. After (1) these yield (2). For a whiskering by
a graph edge, the extra square on that edge is constant and the
3-generator is whiskered by the edge. For two vertically composable
2-cells, their prisms paste along the middle square. With the graph
constant the resulting 3-cell is the vertical composition functor
applied to the pair of comparisons. Explicitly for $b\cdot a$ it
first changes $a_0$ to $a_1$ under $b_0$, then changes $b_0$ to
$b_1$ over $a_1$. Interchange gives the other order as well.

These rules can be computed before substitution on the free
whiskering shapes and the vertical two-globe pasting shape.
They are strong Steiner shapes. In the strict tensor the mixed
cell on the composite pastes the two prisms with their common
square, as given by the two sources and targets above. Equivalently
its top chain is the sum of the two mixed atoms, with the prescribed
globular boundary, which determines the cell in Steiner's tableau.
The same computation with one whiskering edge has one top atom.
The tensor on these shapes is the derived tensor by Campion,
Example 3.2 and Corollaries 3.5 and 3.15. Thus substitution into
$A$ and application of $H$ gives these pastes up to invertible
comparisons, without assuming a strict tensor calculation on $A$.

**Check of the pastings.** Write $c'$ for $c\otimes e$, $c_j$ for
the endpoint copies, and $*_k$ in traversal order (first the left
argument, then the right). For $l:w\to x$, $g,h,i:x\to y$,
$r:y\to z$, $a:g\Rightarrow h$, $b:h\Rightarrow i$, the identities
before making the graph constant are
$$
\begin{aligned}
 (a*_1 b)' &=
 (a' *_1 (b_0 *_0 y')) *_2 ((x' *_0 a_1) *_1 b'),\\
 (l*_0 a)' &= (l' *_0 g_1) *_1 (l_0 *_0 a'),\\
 (a*_0 r)' &= (a' *_0 r_1) *_1 (h_0 *_0 r').
\end{aligned}
$$
Lower cells are padded with identities. The accompanying Python 3
check, `wide-invertible-subobjects-check.py`,
computes the left sides by applying the three composite globe
maps to the universal prism and the right sides by composing
tableaux. It checks every row, including composability at the cuts.

Apply this to $(\epsilon f)\cdot(f\eta)$. Its globe in $A$ is
equivalent to the identity 2-cell on $f$. Tensoring the equivalent
globe maps with $I$ identifies the mixed cell up to equivalence
with that of an identity, which is invertible. The paste just
computed is (3), proving the assertion.

## 3. The middle object is tensor-invertible

For each $i$, taking mates gives mutually inverse equivalences
between $\mathcal E$ and $\mathcal U=h(Z(x,x)(1_x,uf))$,
$$
 L_i(\theta)=(u\theta)\cdot\eta_i,
 \qquad R_i(a)=(\epsilon_i f)\cdot(fa).
$$
For clarity, $R_iL_i(\theta)$ is naturally isomorphic by interchange
to $\theta\cdot(\epsilon_i f)\cdot(f\eta_i)\simeq\theta$.
For $L_iR_i(a)$ slide $a$ past $\eta_i$ to get
$(u\epsilon_i f)\cdot(\eta_i u f)\cdot a\simeq a$.
The slides are natural on 3-cells by functorial composition in the
homs, and the contractions use the two triangles. The corresponding
equivalence from $\mathcal V=h(Z(y,y)(fu,1_y))$ to $\mathcal E$
is $b\mapsto P(b,\eta_i)$ with inverse
$\theta\mapsto\epsilon_i\cdot(\theta u)$, by the same two
slides.

Set $D=P(\epsilon_0,\eta_1)$. By interchange
$$
                 R_0 L_1(\theta)\cong\theta\cdot D.
$$
Thus right multiplication by $D$ is an equivalence. It follows
that $D$ is tensor-invertible. Indeed choose $D'$ with
$D'\cdot D\cong\mathbf 1$ by essential surjectivity, and cancel
the final $D$ from $(D\cdot D')\cdot D\cong\mathbf 1\cdot D$
by full faithfulness. This step uses the two *different* adjunction
structures. It does not assume their units equal.

## 4. Splitting between invertible objects

In any monoidal category a split mono $i:P\to Q$ between
tensor-invertible objects is an isomorphism. To see this, take
$r:Q\to P$ with $ri=1_P$. Since $-\otimes Q$ is an equivalence,
$i r=\lambda_Q$ for a scalar $\lambda:\mathbf 1\to\mathbf 1$
acting on the left, with unitors understood. Naturality gives
$i\lambda_P=\lambda_Q i=i$. Cancel $i$ to get $\lambda_P=1_P$.
Faithfulness of $-\otimes P$ gives $\lambda=1$ and hence $ir=1_Q$.

The first arrow of (3) is split monic since the composite is
invertible. Its source and target are tensor-invertible by the
triangle and §3. So it is an isomorphism, and then so is the second
arrow. The first is $R_0(t)$ and the second is the counit mate
of $s$ for structure 1. Both mate functors reflect isomorphisms.
This proves invertibility of $t$ and $s$ in the original higher
category, as claimed.

## 5. Failure of reflection at all the requested levels

In the walking adjunction $\eta$ is noninvertible. For example take
the unique functor from $[1]$ to $*$ left adjoint to the choice of
the terminal point. Its unit at 0 is the nonidentity arrow of $[1]$.
Dually $*\to[1]$ choosing the initial point is left adjoint to the
unique functor, with noninvertible counit. These are strict
adjunctions and hence witnesses for the walking example.
The localisation defining $L_2 A$ meets the hypotheses of §1.
Thus $q(\eta\otimes e)$ is invertible, although $\eta$ is not.
The two 1-faces have dimension below 2. Equivalently the unit
globe lifts to $P_2 A$ by the cylinder test, but cannot lift to
$c_1 A$.

For completeness, the shift to $k>2$ only requires the following
direction of the suspension calculation. In
$(\Sigma B)\otimes I$ invert the two bridges at the poles. The
result, with its mixed atoms, is $\Sigma(B\otimes I)$, with the
interval ends exchanged in the inner cylinder under the usual
right-cylinder convention. Indeed Campion's Lemma 3.6 for the left
cylinder exhibits two outside paths glued to $\Sigma(I\otimes B)$
along $\Sigma(\partial I\otimes B)$. After inverting the pole
bridges each outside path reduces to one suspended copy, so the
map from the gluing interface to their union is an equivalence.
For the right cylinder apply even duality, which reverses tensor
order and induces odd duality in the suspension hom. The latter
reverses order back and exchanges interval ends. The atom
identification follows on each globe by the same prism decomposition.
In particular the atom over a suspended $j$-cell becomes the
suspension of its cylinder atom, including $j=0$.

Apply this to the quotient defining $L_{k+1}(\Sigma B)$.
In the hom between the two resulting poles we obtain a map
$B\otimes I\to L_{k+1}(\Sigma B)(s,t)$ inverting all cylinder
atoms of input dimension $j<k$, so it factors through $L_k B$.
Hence if the mixed cell of $a$ becomes invertible at level $k$,
that of $\Sigma a$ does at level $k+1$. Suspension reflects
invertibility of positive cells in the crossing hom. Taking
$$
         Y=\Sigma^{k-2} A,\qquad a=\Sigma^{k-2}\eta
$$
gives a noninvertible $k$-cell, with no proper face at or above
$k$, passing the proposed test. This settles the entire range
$k\ge2$. The separate $k=1$ reflection problem is unnecessary for
these answers. The groupoid core and the $k$-cores are given by
the image formula in *Wide invertibility profiles by images of
families of globes*.

For the tableaux and their tensor see Richard Steiner,
*Omega-categories and chain complexes*, <https://arxiv.org/pdf/math/0403237>,
§2, Theorem 5.11 and Proposition 7.2. The shape computations use Timothy Campion,
*The Gray tensor product of $(\infty,n)$-categories*,
<https://arxiv.org/pdf/2311.00205>, §3, and David Gepner and Hadrian
Heine, *Oriented Category Theory*, <https://arxiv.org/pdf/2510.10504v2>,
Proposition 3.1.7 for tensor reversal.
