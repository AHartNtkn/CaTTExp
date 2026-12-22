# A different descent test at the first high cut

Write $H(h)$ for the test in dimensions $\geq2$ on $h:W\to Y$. The useful change from the low-cut calculation is to use **pseudo** triangles and groupoidal fibres. We get a test by a class of fibrations and a colimit closure result. The colimit argument gives a semantic object under extra hypotheses. A finite term for this high cut is still needed.

## 1. A sufficient witness for passing

For each $a:G\to Y$ with $G$ groupoidal put
$$
 B_a=G\times_{a,Y,0}Y^I,\qquad
 L_a(h)=W\times_{h,Y,1}B_a,
$$
where $Y^I$ uses the cartesian product. Think of the extra datum as an arrow $a(g)\to h(w)$ varying by pseudo squares.

Suppose for every $a$ there is a cocartesian fibration $P\to W$ with a map $u:P\to L_a(h)$ over $W$ inducing an equivalence on pullback along each groupoidal point $z:X\to W$. There is **no** preservation assumption on $u$. Then $H(h)$ holds.

Indeed, $X\times_W L_a(h)$ is groupoidal. Its two endpoint parameters are groupoidal. A positive cell projects to invertible cells there, hence has endpoint diagrams factoring through the groupoid core of $Y$. Its top mixed cell is invertible by product localisation. Equivalently the map into $[I,Y]$ lifts into $A_1(Y)$, since both endpoint diagrams come from groupoidal parameters. Apply (A2), then reflection by $Y^I\to[I,Y]$, which is mono by mixed localisation. These checks detect invertibility in the pullback. To see the latter assertion, mapping spaces into a pullback are pullbacks of spaces and restriction along a globe collapse is monic in each. The path identifying the projections therefore lifts. The known groupoid rule now applies.

Fix $w:X\times D^n\to W$, $n\geq2$, with poles $x,y$, and use $G=X$, $a=h x$. Lift the identity section at $x$ to $P_x=X\times_W P$. The transport of this section along $w$ is a map
$$
 X\times D^{n-1}\longrightarrow P_y
$$
over $X$. As in the transport calculation of the low-cut note, this is the graph transition for the suspension cylinder applied to the section. Since $P_y$ is groupoidal it is equivalent over $X$ to a constant diagram in the globe coordinate, evaluated at a vertex. Denote the resulting section by $s_y$. Here precomposition by projection from a globe is an equivalence on maps into a groupoid, by the interval definition and induction on the suspension pushout. The relative conclusion follows by taking fibres of the corresponding equivalences for $P_y$ and $X$.

There is a section of $w^*P$ extending the initial section. On the cylinder over $X\times D^{n-1}$ take the two pulled back sections and the invertible comparison just obtained. This is a map of families from the identity fibration. Its end components are preserving, being pullbacks of sections between groupoidal objects over $X$. Use cocartesian map gluing on the lax arrow, then glue with the pole sections by map gluing at the pseudo pushout. The comparison in the first gluing supplies the overlap identifications for the second.

Composing with $u$ supplies a pseudo transformation to $hw$ from a diagram factoring through $G$, with component at the source pole an equivalence. Therefore the principal $n$-cell of $hw$ is invertible. In detail, in the globe-times-interval prism all positive mixed comparisons are invertible. The two top routes compare the source diagram's principal cell whiskered at the target pole and the target diagram's principal cell whiskered at the source pole, each pasted with whiskered comparisons of the faces. The former principal cell is invertible since the source diagram factors through a groupoid. Whiskering the latter by the source component reflects invertibility since that component is an equivalence. Cancelling the invertible comparisons gives the assertion. This is the usual mixed-generator boundary computation, with no requirement on the component at the target pole. Equivalently the source diagram is constant up to equivalence in the globe coordinate, and naturality at the principal cell cancels the initial equivalence. This proves the witness test.

## 2. Getting the witness on pieces

Here is a formulation that specifies the extra input needed for a converse.

**(E)** A positive globe in $Y^I$ whose endpoint evaluations are invertible is invertible, uniformly with groupoidal parameters, whenever its source endpoint diagram factors through a groupoid.

The dimension-one instance follows from (A2). Both endpoint **globe maps** have to lift into $\operatorname{Core}(Y)$ to apply (A2) directly. In dimension one this follows by collapse of the two endpoint arrows. In higher dimensions invertibility of the principal target cell alone says nothing about its faces. Accordingly we keep (E) as a separate hypothesis in higher dimensions. It holds with the usual pointwise test for equivalences of higher cells of cartesian functor objects. In §1 both endpoint diagrams already factor through groupoids.

Assume (E). If $H(h)$ holds, $L_a(h)\to W$ satisfies the bare criterion with equivalences for the pseudo comma comparisons at every stage. Here are the details.

* At level zero the input is a chosen arrow $a(g)\to h(w)$ and a step $w\to w'$. Use composition with its image to lift. The space of such pseudo squares with the given input is contractible. The moving $G$-coordinate is equivalent to the constant one at its input. The remaining choice is a new arrow with an invertible identification to the composite. This is a mapping-space computation with arbitrary parameters $K$, using the same square in the cartesian functor object by $K$. In particular it gives an equivalence of the objects of the comparison.
* At depth $j\geq1$, fix the relative boundary as in the low-cut calculation. The relative hom in the pullback is a pullback of the corresponding relative hom of $B_a$ over that of $Y$. The projected base arrow family in the latter hom is pointwise invertible by $H(h)$ in dimension $j+1$. Any lift projects to an invertible arrow in the relative hom of $B_a$, by (E), the groupoidal parameter and collapse with boundary fixed. To pass from the fixed-boundary arrow to the original principal cell use the quotient $(I\otimes D^j)\amalg_{I\otimes\partial D^j}\partial D^j=D^{j+1}$ under the boundary, as in (A2).
* For arbitrary pseudo families the projected arrows in both homs are therefore equivalent to constant arrows by item 6. More explicitly, evaluation at the chosen end is an equivalence from the subspace of invertible arrow diagrams to the space of objects, in each of the two homs. The same holds relatively over the parameter by taking fibres. Pulling back this square of equivalences says precisely that the space of lifts over the given base arrow family and prescribed end is contractible. It works with either end prescribed.

Thus the comma comparisons are equivalences. All arrows at each stage are universal, so the whiskering conditions follow. We may take $P=L_a(h)$ and $u=1$.

## 3. Colimits

Under (E), $H$ is closed under finite pseudo colimits over $Y$. For a graph presentation use the actual $L_a(h_i)$ on each piece, which are fibrations by §2. Glue by item 7 to $P\to W$. There is a map $u:P\to L_a(h)$ with the desired restrictions. Indeed by pseudo base change the total $P$ is a colimit of the restricted totals. Their maps into the displayed pullback agree, so they glue by the ordinary mapping-out property. This avoids presuming that $L_a(h)$ is a fibration before proving the test.

Take the full restriction of $W$ on the points where the pullback of $u$ is an equivalence. This is the map test of item 4. Every piece factors through it, hence the pseudo colimit does, since the comparison paths lift through the mono. Apply §1. Finite coproducts and pushouts suffice for finite simplicial diagrams.

If small dense presentations and filtered closure hold as in (D) and (F) of the low-cut note, this time with $H$ in place of $L_d$, the colimit of the passing probes is a semantic 2-core by the same terminality argument. The construction uses **all** of the chosen dense probes. It does not identify that object with any of the finite high-core candidates.
