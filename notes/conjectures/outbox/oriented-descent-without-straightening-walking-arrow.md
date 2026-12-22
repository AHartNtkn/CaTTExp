# Relative descent over the Gray square

Take \(B=I\), \(S=B\otimes I\), and \(P_X=S\times_B X\).
For cocartesian fibrations with \((\infty,1)\)-categorical fibres, the
relative collage over \(S\) is \(P_X\amalg_X Y\), with the attachment at
the \(1\)-end given by the transport \(t:X\to Y\) over \(B\).
Maps into such a fibration also have the comparison description in
the question. The proof uses the [enriched cosieve formula](oriented-descent-without-straightening-cosieves.md),
the Gray square, and the hom cancellation properties of cocartesian
and cartesian lifts. It uses no straightening. Section 5 proves C2
over \(I\), without a dimension bound on the fibres, using a Gray
cotensor calculation in the same model.

Write \(U\) for the path from \((0,0)\) to \((1,1)\) that crosses
the cylinder first, and \(L\) for the path that crosses last.
The mixed hom between these vertices is the walking arrow
\(\sigma:U\to L\). Between any other pair of comparable vertices the
hom is terminal. All homs in the reverse direction are empty.

## 1. Transport data in the square

Over an ordinary walking arrow, a cocartesian fibration with fibres
\(A_0,A_1\) and transport \(f:A_0\to A_1\) has mixed hom
\(A_1(fa,a')\). Precomposition with the cocartesian lift gives the
equivalence of homs, including the actions of the two fibres.
The coend formula with the representable \(A_0(a,-)\) exhibits the
total category as \((I\times A_0)\amalg_{A_0} A_1\).
This argument uses cartesian cocartesian-lift families, which are
given by the marked cotensor adjunction of CF-1. It works for higher
fibres as well.

Use notation \(X=(A_0,A_1,f)\) and \(Y=(D_0,D_1,g)\) for the ends
of a cocartesian \(F\to S\). Its transports along the two vertical
edges are \(t_0:A_0\to D_0\) and \(t_1:A_1\to D_1\).
Given \(a\in A_0\) and \(d\in D_1\), the fibres of
\(F((a,0),(d,1))\to (U\to L)\) are

\[
          D_1(g t_0a,d)\quad\text{and}\quad D_1(t_1 fa,d).
\]

Indeed composites of cocartesian lifts are cocartesian, so the
upper and lower path lifts cancel in the hom formula. Both displayed
fibres are spaces. Cartesianness of the hom projection now says that
a mixed arrow from \(u\) over \(U\) to \(l\) over \(L\) is a path
from \(u\) to \(\sigma^*l\) in the fibre over \(U\). In particular,
the lift at the lower composite with \(d=t_1fa\) defines

\[
                  \delta_a:g t_0a\to t_1 fa .
\]

Whiskering a cartesian lift with an arrow in \(D_1\) remains
cartesian. Thus \(\sigma^*l\simeq l\delta_a\). The same calculation with
precomposition in \(A_0\) gives naturality in \(a\), with coherent data
given by the lift functor and whiskering. In the non-diagonal homs
there is only one path, so the cocartesian lifts alone give the hom
equivalences. In particular the transport over \(B\) is the map \(t\)
with components \(t_0,t_1\) and connecting transformation \(\delta\).
The arrow of \(Y\) which \(t\) assigns to a chosen lift of \(f\) is
the \(g\)-lift followed by \(\delta_a\). This description allows a
noninvertible \(\delta\).

## 2. The collage

There is a canonical map \(P_X\to F\) over \(S\), with endpoints
\(\mathrm{id}_X,t\). Away from the diagonal the mixed arrows factor
through a single vertical lift. On the diagonal an arrow of \(P_X\)
in either fibre of \((U\to L)\) is \(w\in A_1(fa,a')\). Send the
lower one to \(t_1(w)\), and the upper one to \(t_1(w)\delta_a\)
in the hom descriptions from §1. Send the generator over \(\sigma\)
at \(w\) to the cartesian lift at \(t_1(w)\). The module actions are
respected by the functoriality of \(t\) and preservation of cartesian
lifts under whiskering. In particular, precomposing a bridge at \(1\)
with the bottom lift lands over \(L\), where the comparison sends the
postfactor to its image under \(t_1\). Postcomposing a bridge at \(0\)
with a top arrow over the base edge lands over \(U\). The equality of
its two expressions is the factorisation of the image under \(t\) of
an arrow over that edge, with postfactor \(\delta\) at a chosen lift.
For the higher coherences one can use the
cartesian hom formula directly: the mixed mapping spaces are
equivalent to paths in the upper fibre with the lower element
transported, and the proposed filler is the identity there. This is
natural in the entire mapping space \(A_1(fa,a')\).

Consider the enriched upper-end module of \(P_X\) at a fixed bottom
object \(a\in A_0\). As a right-action covariant module on \(X\), it is

\[
   X(a,-)\amalg_{j_!A_1(fa,-)} j_!(I\times A_1(fa,-)),
   \qquad j:A_1\hookrightarrow X .
\]

Here \(j_!\) is extension by the empty hom on \(A_0\). The attachment
uses \(U=0\) in \(I=(U\to L)\). To check the formula, at an upper
object in \(A_0\) the hom is \(A_0(a,-)\), and at one in \(A_1\)
it is \(I\times A_1(fa,-)\). Postcomposition along a base edge at the
\(1\)-end takes a path through \(A_0\) into \(U\). This gives the
indicated action on the pushout. If instead the bottom object is
\(a\in A_1\), the module is \(X(a,-)=j_!A_1(a,-)\).

By the cosieve formula, the mixed hom of \(P_X\amalg_X Y\) is the
coend of this module with \(Y(t-,d)\). The coend preserves the
displayed pushout, and enriched co-Yoneda gives, for \(a\in A_0\),

\[
  Y(t_0a,d)
    \amalg_{Y(t_1fa,d)}
  \bigl(I\times Y(t_1fa,d)\bigr).
\]

The attaching map into \(Y(t_0a,d)\) composes with \(t\) of the
cocartesian \(f\)-lift. If \(d\) lies in \(D_0\), the attaching
object is empty and the result is \(D_0(t_0a,d)\). If \(d\) lies
in \(D_1\), the attaching map is
\[
       D_1(t_1fa,d)\xrightarrow{\delta_a^*} D_1(g t_0a,d).
\]
The pushout is the cartesian collage of this map over \(U\to L\).
For example, the cross hom from \(u\) to \(l\) in that pushout
is the path space from \(u\) to \(\delta_a^*l\), by the same
representable coend used for \(I\times A_0\) in §1 with the
interval reversed. This is precisely the mixed hom of \(F\).
For \(a\in A_1\) the coend is \(Y(t_1a,d)\).

The induced map \(P_X\amalg_XY\to F\) is the identity on the ends.
Under the above coend calculations, its diagonal comparison sends
the interval arrows to the chosen cartesian lifts. The action of
\(Y\) and hom cancellation give exactly the path-space equivalence
of §1. It is therefore fully faithful and essentially surjective.
This proves the relative pushout for the square.

## 3. Maps into the collage

Use \(F_0=(C_0,C_1,h)\), \(F_1=(D_0,D_1,g)\), with transport
\(v=(v_0,v_1,\delta)\). Let the prescribed bottom map \(r:X\to F_0\)
have coherence \(\rho:h r_0\to r_1 f\). A candidate top map
\(s:X\to F_1\) has coherence \(\xi:g s_0\to s_1 f\).
The remaining data of a map \(P_X\to F\) with these ends are
two transformations and a homotopy:

\[
\begin{gathered}
    \eta_0:v_0r_0\to s_0,\qquad \eta_1:v_1r_1\to s_1,\\
    \xi\circ g\eta_0
       \simeq (\eta_1 f)\circ v_1\rho\circ(\delta r_0)
       \quad\text{in }\operatorname{Map}_{\operatorname{Fun}(A_0,D_1)}
             (g v_0r_0, s_1 f).
\end{gathered}
\]

Here the homotopy is chosen as part of the data. The two
transformations are the maps over the vertical bridge at each object
of \(B\), by cancellation of the target cocartesian lift. To verify
that the homotopy describes the entire remaining mapping space, use
the two endpoint actions of the mixed module of \(P_X\). The free
module on the bridge at \(0\) is obtained by composing its
\(A_0\)-hom with \(X\)-homs on the two sides, using co-Yoneda over
\(A_0\). At a pair \(a\in A_0,a'\in A_1\) this gives
\(A_1(fa,a')\) at \(U\). For the bridge at \(1\), co-Yoneda over
\(A_1\) gives the same module at \(L\). On a pair with both objects
in one fibre, only that fibre's bridge contributes. Attach
\(I\times A_1(fa,a')\) at the two diagonal modules over \(U,L\),
using the empty module off these pairs. This describes every hom
and action of \(P_X\).

A map out of the diagonal attachment is a family of arrows in the
cartesian hom fibration of \(F\) with the now specified endpoints.
By cartesianness it is a family of paths in the upper fibre. The
module \(A_1(fa,-)\) is representable in its second variable, so
equivariance lets us evaluate it at the identity of \(fa\).
Equivariance in \(a\) is naturality over \(A_0\). At this identity
the upper endpoint is \(\xi\circ g\eta_0\). The lower endpoint
factors as \((\eta_1 f)\circ v_1\rho\), and its pullback along
\(\sigma\) precomposes with \(\delta r_0\). This gives exactly
the homotopy displayed above, with its mapping-space coherences.

The same calculation for \(P_X\to P_{F_1}\) over \(S\), with bottom
map \(v r\), gives identical data. Its diagonal pullback is the
identity in the target coefficient and the bottom map's coherence is
\(v_1\rho\circ(\delta r_0)\). The two descriptions agree with
restriction to \(s\) and may be integrated over all choices of \(s\).
They also agree with cartesian parameterization. Indeed one can replace
each source fibre \(A_i\) by \(A_i\times K\) and \(f\) by
\(f\times K\) for any parameter \(K\). The representable-module
argument is enriched and applies with this replacement even if
\(K\) has higher cells. The target hom fibrations and their
cartesian cancellation are the same. This proves the asserted
comparison on cartesianly parameterized mapping objects.

## 4. The edge with an attached target base

For \(h:B\to C\) put \(C_h=(B\otimes I)\amalg_{B\times\{1\}} C\).
Pseudo universality along the given cocartesian fibration over \(C_h\)
identifies its total category with the pushout of the two restrictions.
When the cylinder satisfies the hypotheses above, substituting §2
and pasting the pushouts gives
\(P_{E_x}\amalg_{E_x} E_y\), where the attaching map is the transport
followed by the projection \(h^*E_y\to E_y\).
Its maps into \(E'\) over \(C_h\) are compatible maps over the two
pieces. Applying §3 to the cylinder restriction of \(E'\) turns its
cylinder-piece map into the comparison over \(B\) with bottom end
\(v r_x\) and top end \((h^*r_y)t\). This is the unmarked-edge
formula in the question for the walking-arrow source base.

## 5. Fibrewise localisation for the walking-arrow base

Here use the model-level **mixed-cell test** for invertible cells of
Gray cotensors. A cell of either Gray cotensor at \(K\) is invertible
if its values at vertices and its mixed cells with positive cells
of \(K\) are invertible. For \(K=I\) use the two ends and the
connecting arrow in the hom formula for the cotensor. In degree one
the sides must be invertible and the filler must be invertible, as
can be seen by transporting along the sides and composing with its
inverse. The hom formula iterates this test in higher degrees.
For a Gray cube iterate over its interval factors. For general
\(K\), evaluate on the dense diagram of cubes, where equivalences
are detected pointwise. Individual mixed tests are necessary by
restriction along globes, using their iterated cube presentations.
The two orientations use the dual hom formulas. See Theorem 2.2.29
and Corollary 2.3.24 in
[Fibrations in Oriented Category Theory](https://arxiv.org/html/2607.18418v1),
and Proposition 2.3.3.6 in
[Categorical Theory of \((\infty,\omega)\)-Categories](https://arxiv.org/pdf/2406.05425v2).

As a consequence, tensoring a localisation in one variable by \(K\)
is tested by inverting its specified cells at the \(K\)-vertices
and all their mixes with positive \(K\)-cells. This follows by
currying and using the test on the images of the specified cells.
It also shows that a mix with an invertible input cell is invertible
in the Gray tensor, by currying the identity of the tensor.

Write \(J\) for the cylinder interval, to distinguish it from the
base \(B=I\). For a product \(X=B\times A\) consider the natural map

\[
       (B\times A)\otimes J \longrightarrow (B\otimes J)\times A .
\]

It is the localisation at the vertical mixes \(a\otimes j\).
To prove this, start with \(B\otimes A\otimes J\). Factoring through
\((B\times A)\otimes J\) requires the \(B,A\) mixes at the two
ends of \(J\) and the triple mixes \(b\otimes a\otimes j\) to be
invertible, by C1′ and the cotensor test. Now also invert the
\(A,J\) mixes at the \(B\)-vertices. The cotensor test shows that
these and the triple mixes already inverted give a factorisation
through \(B\otimes(A\times J)\). Swap the factors of the cartesian
product \(A\times J\).

From \(B\otimes J\otimes A\), this factorisation sends all
\((B\otimes J),A\) mixes to invertible cells. The \(B\)-edge at
each \(J\)-end uses the \(B,A\) test. Each \(J\)-edge uses the
\(J,A\) test. The mixed square of \(B\otimes J\) uses the triple
mix, now the mix of \(b\) with the invertible \(J,A\) mix in the
cartesian product. These edges and that square generate the
positive cells of the Gray square. The tests extend to the two
composed paths by the composition rule of the Gray cotensor
(their mixed cells are pastings of the edge tests). The remaining
tests are identities or equivalences. C1′ now gives the stated
factorisation through \((B\otimes J)\times A\). All the
factorisations here are universal properties of localisations,
so apply to mapping spaces. In the reverse direction a map out of
the cartesian product inverts the prescribed mixes. Its factor
through \(B\otimes(A\times J)\) is the one constructed above by
the same universal properties. This proves the claim for the
product.

For any cocartesian \(X\to I\) with fibres \(A_0,A_1\), §1 expresses
it as \((I\times A_0)\amalg_{A_0}A_1\) over \(I\). Tensoring with
\(J\) preserves that pushout. Base change of the pushout along
\(I\otimes J\to I\) also preserves it, by exponentiability from
the two-colour calculation. Its base change is

\[
       ((I\otimes J)\times A_0)\amalg_{J\times A_0}(J\times A_1).
\]

The vertical mixes in the two object fibres give C1′ at the
attaching and target terms, and the product calculation at the
cylinder term. The pushout property assembles the three localisation
properties, with compatible maps from the attaching term. Thus the
base change is the localisation at the mixes from the two object
fibres. If vertical cells also include higher cells over identities
of the positive-dimensional base arrow, those mixes already go to
invertible cells. Indeed their base mixed cell is degenerate, and
their projection to \(X\) is degenerate in the tensor direction.
Equivalences are detected jointly by the two projections of a
pullback. Adding these mixes therefore gives the very same
localisation.
