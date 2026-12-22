# What bare comma descent forces on individual cell decorations

There is a converse to the base-change counterexample. In a broad class of models, descent for **all** fibrations passing the recursive comma test forces exactly the visibility of higher marks needed by the endpoint and boundary constructions. In particular, varying the number of independent marks, even allowing infinitely many colours in each degree and mixing the colours under suspension, cannot give a negative answer in this class.

This result is about the bare comma reading. In the fibre-part reading a map used in the proof can be excluded from the fibrations. That is how the examples in *A one-sided tensor separates detection from definability* escape the result.

## 1. Scope and theorem

Here are explicit hypotheses to delimit the class. These are additional structural hypotheses on the models under study.

* Over the ordinary ambient, a positive $n$-cell $a$ has a weight $w(a)$ in a complete lattice $L_n$, constant on equivalence classes of diagrams. Equivalences have top weight. For each threshold $v\in L_n$, the cells of weight at least $v$ are closed under composition and arbitrary lower whiskering. All such assignments are allowed. Maps weakly increase weights, with the ordinary mapping components. Thus one mark uses the two-element lattice, no mark the one-element lattice, and sets of independent marks use powersets.
* Products and pullbacks use meets and full restrictions inherit weights. The ordinary colimits in use have the ordinary underlying colimits with generated weights. Cartesian exponentials test at vertices by meets. The tensor has the ordinary underlying object and the right residual by a least-marked globe or boundary has the ordinary underlying object. The ordinary globe family is least-marked. Groupoids have forced weights.
* In a tensor with a least-marked globe, a positive cell of weight $v$ in dimension $n$ tensored with a $j$-cell contributes at least
  $$
       a_{n,j}(v)\in L_{n+j},\qquad
       a_{n,0}=1,\qquad
       a_{n,j}=a_{n+j-1}\cdots a_n\quad(j>0).
  $$
  Here $a_n:L_n\to L_{n+1}$ preserves joins, with right adjoint $b_n$. In the residual by that globe the weight of a positive cell is the greatest $v$ passing just these evaluation tests against all cells of the globe. In particular in $[I,Z]$ it is the meet of the two endpoint weights with $b_n$ applied to the mixed weight. No assumption on the other tensor order is used. These rules include propagation of sets of marks by direct image along relations and the corresponding universal tests on residuals. The composition formula is the usual one for generator rules depending only on degrees, by associating a product of intervals. It is included explicitly to avoid assuming it for more general tensors.

Suppose that pseudo base change holds for every fibration passing the recursive pseudo comma tests, with the interval-last hom of the question. Then

1. every $a_n$ is surjective, equivalently $a_n b_n=1$,
2. $\mathrm{DET}_d$ holds for every $d$, already without $Q_*$,
3. the terms $B_k$ and $T_p$ of the question have the lifting rule for all cuts.

In fact the tests for part 1 use only a pseudo pushout of two objects along a point and a map which is the identity underneath. There is no need to classify fibrations with general lattice weights.

## 2. A failed surjection gives a forbidden base change

Fix $r\ge2$ and abbreviate $a=a_{r-1}$ and $b=b_{r-1}$. If $a$ is not onto there is some $t\in L_r$ with
$$
                 u=ab(t)<t,\qquad b(u)=b(t).
$$
Indeed $ab\le1$ and $bab=b$ by adjunction. Conversely $ab$ fixes the image of $a$. No linear order is used.

Let $K(M)=B^rM$ for the strict object with only identities in lower degrees, commutative additive monoid $M$ at height $r$, and identities higher. Give each nonzero $r$-cell of $K(\mathbb N)$ and $K(\mathbb N^2)$ weight $t$, and identities top. Take the pseudo pushout
$$
             B=K(\mathbb N)\amalg_*K(\mathbb N)
$$
and map $q:B\to K(\mathbb N^2)$ by the two axes. Thus $w_B(c)\le t$ whenever $q(c)\ne0$. The two generating cells have weight exactly $t$ by the legs and this bound. The same holds for their composite of value $(1,1)$ by threshold closure. In making that composite transport along the point comparison if necessary. We do not compute the derived pushout as a strict monoid.

Retain every weight of $B$ except for this change at height $r$:
$$
 w_E(c)=
 \begin{cases}
 w_B(c) & q(c)\text{ is diagonal},\\
 w_B(c)\wedge u & \text{otherwise}.
 \end{cases}
$$
All equivalences map to zero. A lower whisker leaves the value unchanged. If a composite is off the diagonal at least one of its factors is off the diagonal, so every common lower bound for the changed weights is still a lower bound for the changed composite. This gives a valid object. The identity underneath defines $p:E\to B$.

**First comma comparison.** All underlying 1-arrows of $B$ are equivalences. Indeed this holds on the pieces. The ordinary low core with cut one receives each leg by the ordinary lifting rule, and the comparisons lift by monicity. The section of that core furnished by the colimit proves the claim. In the underlying pseudo arrow object a cell thus has equivalent endpoint diagrams. One can also just evaluate in $K(\mathbb N^2)$, where the pseudo comparison with identity interval sides identifies the two $r$-values. In the comma object the weight of an $r$-cell is
$$
 w_E(c_0)\wedge w_B(c_1),
$$
and in the pseudo arrow object upstairs it is $w_E(c_0)\wedge w_E(c_1)$. They agree since both endpoints have the same diagonal status. Other dimensions are unchanged. The first comma comparison is therefore an equivalence, which supplies in particular its required adjoint.

**Hom comparisons.** In degree $r-1$ the mixed test on $c$ is unchanged. Indeed on a changed cell
$$
 b(w_B(c)\wedge u)=b(w_B(c))\wedge b(t)=b(w_B(c))
$$
since $b$ preserves meets and $w_B(c)\le t$. No other mixed test changes. For variable endpoints $x,y:T\to E$ the endpoint weights are both at least the weight of the parameter cell in $T$, so their meets with that parameter weight have no effect. Thus the comparison on fibred homs is an equivalence over $T$, also when $T$ carries arbitrary weights. All further hom tests follow from equivalence. Whiskering stability is inherited from the identity underneath, and the comparison maps preserve weights by construction. This verifies the bare tests with generalised endpoints.

**Failure.** In either pullback to a piece, every cell with nonzero $q$-value has weight at most $u$. This persists in the pushout of the pullbacks. To see it without any assumption on distributivity or a formula for generated joins, give $K(\mathbb N^2)$ weight $u$ on **all** nonzero cells at height $r$. The two restricted maps and their comparison still land in this object. Hence their pushout maps there. If the base-change map were an equivalence, $q$ on $E$ would preserve these weights by composing with an inverse. But the cell of value $(1,1)$ still has weight $t$ in $E$. This contradicts $t\not\le u$. Part 1 follows.

## 3. Reconstructing weights

Write $b_{n,j}$ for the right adjoint to $a_{n,j}$. By part 1 the composite is surjective, and
$$
                   a_{n,j}b_{n,j}(w)=w .
$$
The following computations are valid for every weight, even if different thresholds are not comparable.

**Degrees through the cut.** A $j$-cell $c$ of weight $w$ determines an arrow in the fixed hom of its two $(j-1)$-faces. Its weight is $b_{1,j-1}(w)$. Indeed the boundary is constant in the arrow parameter, so all proper-face evaluations are equivalences. The remaining test is precisely $a_{1,j-1}(v)\le w$. In the endpoint factorisation object the canonical arrow has the same weight, by the vertex formula for the cartesian exponential. Its outer components are identities and its middle component is that arrow in the fixed hom. Tensoring with the principal $(j-1)$-cell therefore supplies a preimage of weight at least $w$ under the endpoint evaluation. The evaluation itself cannot lower weights, so equality holds. This works also at $j=1$ with no shift.

**Degrees above the cut.** For $n>d$ regard $c$ as a cell of dimension $m=n-d$ with fixed $d$-boundary by the pushout calculation of (A2). Its weight in $A_d$ is $b_{m,d}(w)$, by exactly the proper-face calculation above. Tensoring with the principal $d$-cell gives a preimage of weight $w$. If the low faces pass the invertibility test the curried cell lies in the full restriction $L$, with unchanged weight.

Now let a mono into $W$ receive the tests of $\mathrm{DET}_d$. The ordinary evaluation gives an underlying equivalence by ambient globe detection. The other two computations force its inverse to preserve every weight. This proves part 2. More generally, a mono over the ambient core receiving just the applicable preimages is an equivalence to that core with restricted weights. The reason is that a lift of a cell of weight $w$ from a preimage of weight $w$ forces weight at least $w$ on its unique underlying lift.

For $B_k$ apply the first computation in degrees below $k$. In higher degrees the retained cells are equivalences, hence have top weight, and their underlying lifts come from collapse. The endpoint domains evaluate into the ordinary high core since they are tensors of families of intervals or points with the preceding globe. For $T_p$ use the second computation above $p-1$. In lower positive degrees the retained cells are equivalences and are obtained by padding with identities. The evaluation lands in the ordinary low core since the boundary is groupoidal in the parameter and the only other mixed cells have degree above the cut. Thus image recursion and ambient globe detection identify the two images with the corresponding restricted cores. The ordinary lift of any passing map automatically preserves those weights. This proves part 3.

## 4. Consequence for the model search

In this class one cannot hide a weight by starting a new colour at degree $r\ge2$, or by merging or branching colours so that the previous hom loses information. If information is lost, the same two-axis pseudo pushout detects it. The hypothesis responsible is the demand that the identity-underneath comparison of §2 qualify for base change. The stronger fibre-part requirement excludes exactly such examples because a lift of an axis generator of weight $t$ would have to retain weight $t$.

The proof relies on individual cell weights, freely available threshold assignments and the specified residual computation. Items 1–7 as stated do not supply such a presentation of arbitrary objects or monos. This is a positive result for a class of interpretations and does not complete the universal quantifier in Question 1.
