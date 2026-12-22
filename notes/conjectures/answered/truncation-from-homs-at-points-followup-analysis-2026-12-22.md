# The globe test, the point test and the two variances

**Partial result.** There is a distinction in follow-up question 3 which affects the finite-dimensional case. For targets with a finite groupoid bound, (G) is equivalent to a point test on *cartesian* cylinders. The point test is an extra step even when the induction on mixed cells terminates. I give a case of higher-cell detection from items 1–6 without either test. It implies that a bounded object with all its ordinary positive cells invertible is already 2-groupoidal. Only dimension one can separate the two notions of groupoid on bounded objects. A separation forces the Gray suspension of a 2-groupoidal object to have noninvertible parameterized cells in arbitrarily high dimensions.

For question 1 I give a sufficient condition on just one cartesian family of maps in the swap argument. I do not have a derivation of this condition or of the point test in full generality, or a countermodel. Thus the global swap remains open.

## 1. Conventions and inputs

Use $I=D^1$. Say $Z$ is bounded if it is $m$-groupoidal for some finite $m$. An ordinary cell has parameter $\top$. Write $R$ for the right adjoint of $\iota$. In particular $R[A,Z]\simeq[A,RZ]$ for the lax cotensor, by the monoidal adjunction. Mapping spaces, pushouts and fibres are derived.

I use the following background facts from the prompt. A groupoid tensor factor gives a product by item 6. Also $\iota$ preserves the products of globes, as in the generated-object sketch. The latter is needed below to test cartesian cylinders on globes. The groupoid argument in the prompt says that a mono into a groupoid receiving all points is an equivalence. When using that result one can replace groupoidal points by ordinary points in the following test.

**(P)** If $b:W\times I\to Z$ collapses the interval after restriction along every $U\to W$ with $U$ a groupoid, it collapses the interval over $W$.

Indeed restriction to any such $U$ gives a map $U\to Z^I$ for the cartesian exponential. Pull back $Z\to Z^I$ along it. This is a mono since the projection of the interval is a localization, and it receives all points if the ordinary test holds. More explicitly, precomposition on spaces of maps with $U\times I\to U$ is the composite of the constant-arrow inclusion in maps out of $U\otimes I$ with the lift through product localization. The constant-arrow inclusion is monic by completeness in the right adjoint of $U\otimes\iota(-)$. The same reasoning works for arbitrary parameters. This use of a mono over a groupoid does not give (P) over arbitrary $W$.

## 2. What (G) needs in finite dimensions

**Proposition.** For all bounded targets together, (G) is equivalent to (P). For unrestricted targets, (G) still implies (P).

*Necessity.* Given $b$ in (P), restrict its Gray cylinder along $U\otimes D^k\to W$. In the right adjoint $R_U$ of $U\otimes\iota(-)$ this is the restriction of a map
$$
  D^k\times I\longrightarrow R_U Z .
$$
Here one uses preservation of $D^k\times I$ and the groupoid product rule. Its interval edges at the vertices are equivalences by (P)'s premise. In $\mathcal C$ the cartesian arrow is then an equivalence by pointwise detection for strong transformations. Consequently the restricted Gray cylinder collapses. Apply (G), then use monicity on mapping spaces of restriction along $W\otimes I\to W\times I$.

*Sufficiency for bounded targets.* Fix $Z$ with bound $m$. Let $G_j(Z)$ be (G) with $D^j$ in place of $I$ and collapse onto $D^{j-1}$. It holds for $j\ge m$. Suppose it is known in every degree above $j$. A cell satisfying its premise restricts to an invertible cell on every parameter $U\otimes\iota A\to W$ with $A\in\mathcal C$. Indeed $A$ is a colimit of globes and the space of collapse factorizations with comparison is empty or contractible. This last fact follows by working in the right adjoint of the parameter tensor, where the globe collapse is a localization. It gives coherent gluing.

Write $D^j$ as $I\otimes D^{j-1}$ with $I\otimes\partial D^{j-1}$ collapsed to $\partial D^{j-1}$. The resulting cylinder is
$$
 h:W\otimes I\longrightarrow [D^{j-1},Z].
$$
Its boundary in $[\partial D^{j-1},Z]$ is constant in the interval. Collapse of $h$ is equivalent to collapse of the original cell. For the reverse implication the identification along the boundary descends through the constant-arrow mono.

Here is the mixed test for $h$. In the ordinary ambient, an $s$-cell in $[D^t,Y]$ is invertible if its top $s$-cell evaluated against every atom of $D^t$, including the vertices, is invertible. Only the case of globes is needed. For the interval this is the [walking square lemma, §2](https://github.com/AHartNtkn/CaTTExp/blob/e0e10c81304d97d5ef70ae03e7c4b138f6af26c9/notes/conjectures/answered/invertibility-cores-definability-r5-squares-2026-12-22.md). For $t>1$ write $D^t$ as the suspension of $D^{t-1}$, with the interval last. Then
$$
 [D^t,Y]=[D^{t-1},[I,Y]]
      \times_{[D^{t-1},Y]^2}Y^2 .
$$
Apply induction to the first factor. For each atom of $D^{t-1}$ the interval lemma asks for its two end evaluations and its mixed evaluation. At the ends, vertices give the pole tests and positive atoms become degenerate. The mixed evaluation is the test on the suspended atom. The second factor uses just the two poles. These projections detect invertibility because the space of collapse factorizations is empty or contractible and limits commute with mapping spaces. This test is applied in $\mathcal C$, with $Y=R_X Z$, so it does not require detecting arbitrary maps of $\mathcal K$ by their globes.

Fix $a:X\otimes D^i\to W$. Test the mixed $(i+1)$-cell of $a$ and the generating edge of $I$ in $[D^{j-1},R_X Z]$.

* Evaluated against any proper face of $D^{j-1}$ it is invertible, because the interval collapses on this entire boundary. Indeed the top mixed atom of $D^i\otimes I$ projects to an identity on the top $i$-cell. Lower faces in the $D^i$ direction may still vary.
* Against the top of $D^{j-1}$ it gives an $(i+j)$-cell over $X$. After precomposing $X$ with $U\otimes D^k$, the original cell has been restricted along a parameter of shape $U\otimes(D^k\otimes D^i)$. Hence the interval of the curried cell collapses there and the displayed atom is invertible. Apply $G_{i+j}(Z)$ over $X$.

The ordinary test just given now makes the $(i+1)$-cell invertible. This avoids identifying invertibility on a boundary with constancy of the entire diagram on it.

For item 6 one must include $v:D^l\otimes Y\to I$ with arbitrary $Y$. Having tested the generating interval against $a$, the diagram on $D^i\otimes I$ extends to $D^i\times I$ provided all its mixed generators invert. This holds by the preceding argument applied to every positive face of $a$ as well. Here the ordinary Gray product of the two globes is localized to their product at the crossing atoms, in $\mathcal C$. Apply this in the right adjoint of $X\otimes\iota(-)$ with target $[D^{j-1},Z]$, then transpose using product preservation. Now precompose with $v$ using
$$
 D^i\otimes D^l\otimes Y
   \longrightarrow (D^i\times D^l)\otimes Y
   \longrightarrow D^i\times I .
$$
The last map pairs the first projection with $v$ on the other coordinates. After transposing the $Y$ parameter to the target, the $D^i\otimes D^l$ diagram therefore factors through the product, as required.

Thus item 6 gives a cartesian cylinder. Its components on groupoidal points collapse. To finish one uses **(P)** for $[D^{j-1},Z]$. This is still bounded since $R_X[D^{j-1},Z]=[D^{j-1},R_X Z]$ for every $X$, and lax functor categories into an $(\infty,m-1)$-category are $(\infty,m-1)$-categories. Equivalently use the globe prism, in which each atom meeting the top cell of a $k$-globe has dimension at least $k$. This completes the downward induction.

In particular the induction alone does not exclude a bounded counterexample to (G). At $m=2$ the mixed test is automatic by item 6 with $p=q=1$. What remains is exactly (P). The definition of a groupoid in item 2 already quantifies over arbitrary parameters, so it does not supply this point test.

For 2-groupoidal targets the two orders of (G) agree. Both interval tensors have the product mapping property into such a target by item 6. Both probe shapes agree with $U\times D^k$ by the groupoid factor rule. The two orders also give the same notion of invertibility for any globe with parameters in such a target, by applying the same argument before and after collapse.

The implication from the reversed (G) to (P) uses the same argument with the product factors interchanged. For the reverse induction in that order one must use a bound in the reversed order too. Item 2 as written specifies the parameter on the left.

## 3. A higher-cell test from items 5 and 6

There is a direct way to get one dimension further than the point test would suggest on a restricted class of parameters. Fix $p\geq2$. Suppose the ordinary cells of $W$ in degrees $1,\ldots,p-1$ are invertible, and $Z$ is $(p+1)$-groupoidal. Then

$$
 W\otimes D^2\longrightarrow Z
 \quad\text{collapses its top cell if it does so at every point of }W .
$$

No bound on the parameter and no hypothesis (G) or (P) is needed. To give a proof independent of any choice indexed by points, let $V\to W$ be the groupoid core from item 5. It contains the points. The top cell collapses over $V$ by the groupoid mono argument applied to the pullback of $[I,Z]\to[D^2,Z]$. This map is a mono by the mapping-space argument in §1. Alternatively take the restriction over $V$ as premise, which avoids this use of the groupoid sketch.

By item 6 with $(p,1)$ the given map factors through $W\times D^2$. Put
$$
  L=(W\times I)\amalg_{V\times I}V .
$$
Every ordinary cell of $L$ in degrees $1,\ldots,p-1$ is invertible. To see this without a claim about points of pushouts, factor the whole cocone through $\operatorname{Sub}(L;\{1,\ldots,p-1\})$. On $W\times I$ the only degree needing attention is one. An arrow of the product factors as a horizontal arrow followed by a vertical arrow. The horizontal one is invertible by assumption and the vertical one collapses since its $W$-coordinate is a point which lifts to $V$. For degrees at least two the two projections are already invertible. These assertions about ordinary cells can all be made in $R(W\times I)=RW\times RI$, with $RI$ having invertible higher cells by the generated interval result. The leg from $V$ passes the same tests. The comparison on the overlap lifts by monicity. The resulting section of the subobject proves the assertion.

Now take the composite
$$
 (W\times I)\otimes I
 \longrightarrow W\times(I\otimes I)
 \longrightarrow W\times D^2\longrightarrow Z ,
$$
using the quotient which collapses the two horizontal sides of the square. Over $V$ this factors through $V\otimes I$, since collapsing the resulting 2-cell retains the second interval. Thus the composite extends to $L\otimes I$. Apply item 6 again with $(p,1)$, this time to the mixed cell of
$$
 W\otimes I\to W\times I\to L
 \quad\text{and}\quad 1_I .
$$
The result says exactly that the original 2-cell over $W$ is invertible. Indeed precomposition by $W\otimes I\otimes I$ in the display gives the square quotient with parameter $W$, whose principal atom is the original 2-cell. Using arbitrary parameters in item 6 is essential in this step.

**Consequence.** If $Z$ is bounded and every ordinary positive cell of $Z$ is invertible, $Z$ is 2-groupoidal. Choose $p$ large enough for the bound and use $W=[D^2,Z]$ with the universal 2-cell. The ordinary cells of $W$ are invertible since $RW=[D^2,RZ]$ and $RZ$ is a space. So the universal 2-cell collapses. The collapse equivalence propagates by suspension as in the swap reduction.

More generally, in a bounded $Z$ the wide subobject imposing invertibility of all ordinary positive cells is 2-groupoidal. It suffices to impose the finitely many degrees below the bound. A mono reflects invertibility by restricting a proposed factorization to a face and lifting its comparison by monicity. Thus the subobject inherits the bound, and the preceding consequence applies. Every map into $Z$ sending all ordinary positive cells to invertibles factors through this subobject.

### The suspension obstruction

Let $Y$ have all its ordinary positive cells invertible. It need not have a bound. Then
$$
 Y\text{ is a groupoid}
 \quad\Longleftrightarrow\quad \Sigma Y\text{ is bounded},
 \qquad
 \Sigma Y=(Y\otimes I)\amalg_{Y\amalg Y}(\top\amalg\top).
$$
In the forward direction $Y\otimes I=Y\times I$ is 2-groupoidal. All legs factor through $\operatorname{Sub}(\Sigma Y;\varnothing,2)$, and their comparisons lift by monicity. Hence the whole suspension is 2-groupoidal.

For the converse write $s,t$ for the poles. For **any** $Y$, the adjoint of the quotient
$$
 \eta:Y\longrightarrow \operatorname{Hom}_{\Sigma Y}(s,t)
$$
has a left inverse. Here are details of this use of item 3. Glue a cocartesian fibration $F$ on the suspension with pole fibres $\top,Y$. Over the cylinder the two end families are the product families with these fibres. Use the transition $Y\to Y\times Y$ given by the diagonal over $Y$. This is allowed by the arbitrary-map clause of graph descent. From the free fibration $s\downarrow\Sigma Y$ there is a preserving map to $F$ taking $1_s$ to the chosen point over $s$. Take its fibre at $t$ to get $\rho:\operatorname{Hom}_{\Sigma Y}(s,t)\to Y$. In the free fibration, transport of $1_s$ along the quotient cylinder gives $\eta$, since transport is postcomposition. In $F$ the same transport gives $1_Y$ by the specified diagonal. The invertible comparison of the preserving map along the graph arrow is therefore $\rho\eta\simeq1_Y$ as maps with parameter $Y$. This avoids a test on points of $Y$.

In fact $F$ itself has the free property. For any cocartesian $T$ over $\Sigma Y$, a preserving map $F\to T$ consists by descent of a point $z$ of $T_s$, a map $f:Y\to T_t$ and an invertible comparison between $f$ and the transition of $T$ applied to the constant family $z$ over $Y$. This follows by pulling the two pole maps back to the cylinder ends, where the source transition is the diagonal. For fixed $z$ the space of the remaining data is contractible. Thus $\rho$ is an equivalence, though only the retraction is needed here.

Now suppose $\Sigma Y$ is bounded. Take $p$ large enough for the bound $p+1$. For every $u:X\otimes I\to Y$, item 6 with $(p,1)$ says the quotient inverts the mixed cell of $u$ and $1_I$. Both horizontal edges of this square are constant. Thus its principal cell is precisely $\eta u$ read as a 2-cell with prescribed poles. Collapse of that 2-cell is collapse of $\eta u$ as an arrow in the hom, since the 2-cell collapse preserves both poles. Composing with $\rho$ gives collapse of $u$. This gives the groupoid condition, using propagation from the interval by suspension.

In particular, if the condition on ordinary cells holds but $Y$ is not a groupoid, even the single map $Y\otimes I\to\Sigma Y$ cannot factor through **any** bounded object. Such a factorization would invert the same mixed cells by item 6. Taking the cap of the suspension therefore cannot repair this approach to detection.

**An exact special case of question 3.** The following statements are equivalent across the objects of a given model.

1. (G) holds for bounded targets and parameters $W$ with all ordinary positive cells invertible.
2. Every 2-groupoidal object $Y$ whose ordinary arrows are invertible is a groupoid.
3. For every 2-groupoidal $Y$ whose ordinary arrows are invertible, its interval-last suspension $\Sigma Y$ has some finite groupoid bound.

The equivalence of 2 and 3 was just proved.

For $2\Rightarrow1$, let $h:W\otimes I\to Z$ meet the tests in 1. By item 6 it comes from $W\times I$. This latter map sends all ordinary positive cells to invertibles, by the product argument for $L$ above. On the vertical arrows use the point tests on $h$. Thus it factors through the 2-groupoidal wide subobject just constructed. By 2 this is a groupoid, so $h$ collapses.

For $1\Rightarrow2$, take the universal arrow with parameter $W=[I,Y]$. Here $RW=[I,RY]$ is a space. Every ordinary arrow of $Y$ collapses. The same holds over groupoidal points by the groupoid mono argument. Since maps into $Y$ out of an interval tensor factor through the product, the calculation in the necessity part of §2 verifies every globe test on the universal arrow. By 1 it collapses, proving 2. This shows exactly what a failure in this restricted class would have to produce. The reduction has no assumption that $W$ is generated by its cells.

This conclusion is about invertibility. The argument does not contract the space of parallel invertible cells.

## 4. Application to the universal parameter in the swap argument

For bounded $C$ under the hom hypothesis, let $E=[\partial D^{n+2},C]$ and let $J\to E$ impose invertibility of the ordinary positive cells as in §3. The object $E$ is bounded, since it is a finite limit of bounded globe cotensors with a common bound. The two universal $(n+1)$-cells **are invertible over $J$**, even without (G).

Indeed ordinary $(n+1)$-cells of $C$ are invertible by the hom hypothesis and suspension. For $j=n+1\ge2$ use
$$
 D^j=(D^2\otimes D^{j-2})
       \amalg_{D^2\otimes\partial D^{j-2}}\partial D^{j-2}.
$$
This is the iterated suspension of $D^2$. Read either universal hemisphere over $J$ as a 2-cell in $[D^{j-2},C]$ with boundary constant in $D^2$. Its restriction to every point collapses. Apply §3 with $W=J$ and $p$ sufficiently large. Collapse descends together with the fixed boundary as in §2. This proves the assertion. The same argument works over any parameter with only invertible ordinary positive cells, whether bounded or unbounded.

Two limitations matter. $J$ need not be all of $E$, since an ordinary arrow in $E$ can vary a pole along a noninvertible arrow. And even over $J$ the two collapses need not agree relative to their common boundary. A homotopy of the swap would also settle this second issue.

## 5. The source variable under (G)

Here is a smaller sufficient representability condition than exponentiability of both cartesian fibrations against every target. Use (G) in the original order and the detection argument in the follow-up.

Fix a groupoidal target $y:U\to C$ and put $S=C\times U$. Let $A=E_y$ and $D=B_y$ be the restrictions to this target, considered over $S$. Write $a:A\to D$ for restriction, $b$ for its section and $e=ba$. They are over $S$, and $e^2\simeq e$. Over every groupoid mapping to $S$, $e$ is homotopic to the identity over that groupoid by the fixed-pole hypothesis with groupoid parameters.

It suffices to have the following **one object and one endomorphism**, for each $y$.

* The functor on the slice over $S$ sending $L$ to
  $\operatorname{Map}_{\mathcal K}(L\times_S A,A)$
  is represented by a cocartesian fibration $N\to S$.
* The endomorphism $e^*$ of $N$ induced by precomposition with $1\times e$ preserves cocartesian cells at every level.

The target of the mapping space is the total object $A$, with no constraint over $S$. Neither an object classifying all cartesian fibrations nor a natural family of such representing objects in the target is required.

To prove sufficiency, restrict to a groupoidal point $u:G\to S$. For $L\to G$, maps over $G$ into $u^*N$ classify maps $L\times_G u^*A\to A$. Thus $u^*e^*$ is an equivalence because $u^*e$ is. By cocartesian detection in the prompt, $e^*$ is an equivalence. It is idempotent, so it is homotopic to the identity. Apply this to the section classified by $1_A$ to obtain $e\simeq1_A$ as an ordinary map. This is enough, since $ab\simeq1_D$. It follows that $r_y$ is an equivalence. Applying cocartesian detection to $r$ over the target variable now proves $\sigma\simeq1$.

In fact the single case $U=\operatorname{Core}(C)$ with its inclusion suffices, by pullback. The proof never requires the reversed (G).

The missing representability condition is substantial. For example it implies that every colimit of $L_i$ over $S$ gives an equivalence
$$
 \operatorname{Map}((\operatorname{colim} L_i)\times_S A,A)
 \longrightarrow \lim_i\operatorname{Map}(L_i\times_S A,A).
$$
Conversely, this condition on spaces for small diagrams gives representability by presentability, but the cocartesian assertions would still need proof. Item 3 supplies the underlying pullback exactness for a cocartesian $A\to S$. Here that projection is cartesian. Thus the argument cannot use that clause directly.

## 6. What remains

The two conditional steps are distinct. Even proving the point test (P) for every bounded target would only settle the bounded part of (G) by §2. The descent proof in the follow-up uses a cylinder pushout tested against arbitrary targets. And with (G) granted, one still needs source-variable detection, for instance by verifying the two conditions of §5. I have neither a proof from 1–6 that these steps always work nor a model demonstrating failure.
