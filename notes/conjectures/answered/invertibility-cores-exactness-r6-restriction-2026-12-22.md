# A walking triangle obstructs restriction to lax families

**Result.** The structure with a freely chosen class of marks in each positive degree and the tensor marking a generator when either positive input is marked does **not** satisfy item 7 of round six. Nor does the version with just arrow marks and vertex tests. In particular the previously proposed marked example does not establish independence of density under the five readings in this question.

The obstruction concerns **restriction of an existing fibration** to a lax presentation. It uses neither essential surjectivity of gluing nor pseudo base change to compute a colimit. It persists even if one tries to choose different transitions for restriction. All categories used below are finite strict categories of height at most two with no nonidentity equivalences.

## 1. The test in any interpretation

Write $I$ for the ordinary walking arrow. Given a fibration $p:E\to B$ and a cell $c:K\otimes I\to B$ with constant ends $s,t$, suppose $E_s$ is terminal and write $A=E_t$. By stability and restriction, the pullback along $c$ yields a map of the two end families
$$
 K\times E_s\longrightarrow K\times E_t
$$
over $K$, hence a map $K\to A$. For each point $k$ of $K$ at which there is a preserving section of the pullback along $c_k:I\to B$ starting at the given source, the resulting value at $k$ is equivalent to the endpoint of that section.

Indeed restriction to $k$ is restriction of this transition, by naturality on presentations. The section is a cocartesian map from the identity fibration on $I$. Its restricted map of families gives an **invertible** comparison on the single edge. The transition of the identity fibration is unique. Thus the endpoint assertion is forced even without stipulating a formula for the transition of $p$. End identifications may equivalently be included in this argument. This test also applies when $K$ has no prescribed presentation by globes.

## 2. The fibration

Take $B$ with objects $s,t$, two arrows $f,g:s\to t$ and one cell $\alpha:f\Rightarrow g$. Only identities are marked as arrows. For marks in all dimensions mark **all** cells of degree at least two. This is allowed since no marked-boundary condition is imposed. For marks only on arrows ignore all higher markings.

Take $E$ with objects $x,a,b$ and data
$$
 l:x\to a,\qquad u:a\to b,\qquad r:x\to b,\qquad
 \beta:ul\Rightarrow r .
$$
Use the same marking prescription. Define $p$ by $x\mapsto s$, $a,b\mapsto t$, $l\mapsto f$, $u\mapsto1_t$, $r\mapsto g$, $\beta\mapsto\alpha$. The fibres are a point and the **least-marked** interval $a\to b$. This is the ordinary total for the action that selects $a$ at $f$, $b$ at $g$, and $u$ at $\alpha$.

Here is a direct check of the bare criterion, to avoid assuming that ordinary straightening respects the decoration.

**First comparison.** Choose $l,r$ and identities for the lifts. In the pseudo comma the objects are $(x,1),(x,f),(x,g),(a,1),(b,1)$. The comparison from the pseudo arrow object forgets only the choice of the output of the given lift and its vertical factor. More explicitly it sends
$$
 1_x,l,r,1_a,1_b,u,ul
 \quad\text{to}\quad
 (x,1),(x,f),(x,g),(a,1),(b,1),(a,1),(x,f)
$$
respectively. Use the first five as the chosen representatives. A commuting square in the base with a specified input arrow upstairs induces the commuting square between the representatives using the unique possible output arrow. To check existence, for a step within the $s$ fibre the input is $1_x$ and the two crossing base arrows must agree if both are crossing. For a step within the $t$ fibre use the input itself. For a step from $x$ to the $t$ fibre and a crossing initial horizontal, the input is over that horizontal, hence factors uniquely via its chosen lift. For an identity initial horizontal take the input followed by the chosen target lift.

On 2-cells use the same commuting rule. In particular when the initial horizontal is crossing, a change of input from $ul$ to $r$ cannot occur over the identity of that horizontal. With identity initial horizontal the output cell is the corresponding whisker of the input. For precision, with horizontal $1_x$ at the source, and crossing horizontal at the target, the input side is $1_x$, the far side is the fixed target horizontal and there is no change between parallel squares. With horizontal $1_x$ at the source and identity horizontal at the target, the output side is the input, and the change is $\beta$ if nontrivial. Thus the above assignment on representatives is a 2-functor. Equivalently it is the ordinary lift adjoint from the classified action just described.

The unit is the identity. The counit at $u$ and $ul$ has output side $u$, and elsewhere is the identity. These squares commute strictly and on chosen lifts the triangle is the identity. One can also check the counit by the ordinary unique factorisation through a chosen lift. In the marked comma every marked arrow has identity input and identity far side, hence is an identity since the square comparison is invertible. The chosen lift map therefore preserves arrow marks. All higher marks in the pseudo comparison are tested on the two sides, which have maximal higher marks. The pseudo unit, counit and triangle lift since a pseudo time parameter tests just the maps at its vertices. The counit components need not be marked.

**Homs.** On the pairs $(x,a),(x,b)$ the comparisons are respectively
$$
 \{f\}\longrightarrow (f\to g),\qquad
 (ul\to r)\longrightarrow(f\to g).
$$
These are the inclusion of the initial point and an isomorphism. The first has all cartesian lifts into its only object, and the second has all lifts. Other nonempty homs are points over points, and empty domains need no lifts. For the all-degree marking, the fixed homs have maximal marks in every positive degree. Indeed a positive cell tests identity ends and the mixed cell upstairs, which is marked in degree at least two. The same is true with just vertex tests. Higher homs reduce to points or empty objects.

For arbitrary parameter $P$ the two boundary maps to $E$ take marked arrows to identities. Thus in a relative hom the only mark constraint is the projection to $P$. At degree one the parameter arrow, when marked, has identity endpoint components, and the remaining square cell is in degree two. At higher degrees all additional tests are automatic. This argument repeats at deeper homs, with the new parameter in place of $P$. The ordinary relative lifts are the pointwise ones. For example an arrow into the $f$ object over the hom interval can only start at $f$. Over $(x,b)$ take the unique inverse comparison. In the relative pseudo comma these choices are functorial since the hom fibres are discrete with at most one object over a specified base arrow, and the lifted arrows between them over a given change are unique when they exist. Equivalently use the ordinary recursive criterion for the action of the walking 2-cell on the interval, whose hom fibrations are the representables $\operatorname{Hom}(F(-)x,y)$ in that interval. The relative adjoints are over the parameter, so they preserve the marks just computed. Whiskering preserves cartesian lifts, since all available arrows in the displayed hom fibrations are cartesian. The nontrivial postwhiskering by $u$ sends the point over $f$ to $ul$ over $f$. These checks give (CF-hom) and (CF-wh) without a condition on the marking of $u$.

There are preserving sections over $f$ and $g$, selecting $l$ and $r$. On the ordinary interval these maps are allowed because the interval has least markings, and their higher preservation conditions on universal cells are identities.

## 3. Contradiction

Let $K=I^\sharp$, the interval whose edge is marked. There is a map
$$
 K\otimes I\longrightarrow B
$$
collapsing the two $K$ ends separately to $s,t$ and sending the two time edges to $f,g$ and the square to $\alpha$. Order the two edges as required by the direction of the Gray square. Either order gives **distinct** time edges. This map preserves marks. The marked pure edges collapse and the mixed generator, if marked, goes to a marked cell. These are all the necessary tests. The tensors in question have the ordinary underlying square.

Section 1 requires a map from $I^\sharp$ to the least-marked interval $a\to b$ with different endpoint values. There is none. A marked arrow must go to an identity there. This contradicts item 7. There is no dependence on a sign convention for the square or on a noncanonical automorphism of either fibre.

## 4. Consequences

The check uses only the following small part of the proposed marked calculus.

* The ordinary and marked intervals are available, with the expected maps.
* The marked square collapse exists.
* The marked walking triangle above passes the comma criterion, including the relative tests.

It therefore excludes also the countable rule of the companion example, which changes no arrow markings on these finite directed shapes. In the model with marks at every level the obstruction uses **marked** $\alpha,\beta$. The lift of $\alpha$ in the cartesian hom is then marked as required. Its boundary factor $u$ in degree one remains unmarked.

In classifier language, selecting fibre markings and requiring transport functors to preserve them gives no marking condition on the component at $x$ of the transformation of transports for $\alpha$. But that component is exactly what a transition on the marked interval would have to preserve. A proof by lifting classifying cones can start with allowed transitions and still miss the reverse direction, namely restriction of every bare fibration. This is where the earlier argument for the all-degree example needs correction.

This does not prove density. It removes the proposed witness against it, and gives a necessary test for any replacement. Nor is the walking triangle a failure of exactness in an interpretation of all seven items.

## 5. Rigidity of independent cell weights

In the freely assignable weight setting of round three this has a stronger consequence. Suppose the ordinary underlying theory is the ambient of the question. Use the following hypotheses to specify the scope precisely.

* Every positive $j$-cell has a replete weight in a complete lattice $L_j$. Equivalences have top weight, every threshold is closed under composition and lower whiskering, and every assignment satisfying these conditions is allowed. Maps weakly increase weights, with the corresponding mapping components. Limits use meets and colimits use generated weights.
* The cartesian exponential tests weights of cells at vertices, with the full restriction on allowed maps. For a least-marked interval, the underlying tensor and residual are ordinary. The tensor with that interval is generated by pure copies, the least interval edges, and mixed contributions $a_j(w)$ in degree $j+1$ from cells of weight $w$ in degree $j$. Each $a_j:L_j\to L_{j+1}$ preserves joins. Its right adjoint $b_j$ gives the mixed test in the residual, met with both endpoint weights. Use the analogous iterated tests in homs.

**Then item 7 forces every $L_j$ to be a singleton.** For $L_1$ use the triangle with bottom on nonidentity arrows of $E,B$, top in higher dimensions, and top on the edge of $K$. In (CF-1) a nonidentity comma arrow has at least one nonidentity side, so its weight is bottom. Higher tests are automatic. In relative homs the mixed test gives top since $b_j$ preserves top, and the endpoint weights dominate the parameter weight. The square collapse respects weights since the pure $K$ edges collapse, the time edges have bottom and the mixed cell has top in $B$. Hence the forced transition sends a top edge to a bottom edge or has the impossible orientation. Thus top equals bottom in $L_1$.

For completeness here is the higher-degree step of the pseudo base-change argument in the simpler case now needed. Suppose $L_{r-1}$ is trivial but $L_r$ is not, with $r\ge2$. Take the pseudo pushout
$$
 B=B^r\mathbb N\amalg_*B^r\mathbb N
$$
of two maximally weighted deloopings. Use the two axes to map its underlying object by $q$ to $B^r(\mathbb N^2)$. Each leg generator and their composite have top weight. Use the vertex comparison of the pushout to transport before composing. The composite has value $(1,1)$.

On the same underlying object make $E$ by retaining all weights except that in degree $r$ give bottom to every cell whose $q$-value is off the diagonal. This is allowed. Equivalences map to zero, lower whiskering leaves the value unchanged and a sum of diagonal values is diagonal. The identity underneath gives $p:E\to B$. Its pseudo comma comparison is an equivalence. In degree $r$ it tests the source in $E$ and the target in $B$, whereas the arrow object tests both in $E$. The two endpoints have the same $q$-value by the pseudo comparison, since the interval sides map to identities and the mixed cell is invertible. Thus the weights agree, and the other degrees stay unchanged. In any relative hom over a parameter the endpoint tests are absorbed by the parameter. The only altered mixed values are tested by $b_{r-1}$ with singleton codomain. Thus the hom comparison over the parameter is an equivalence already on objects of homs, and the remaining tests and whiskering follow from the underlying identity. So $p$ is a bare fibration.

Give the target of $q$ bottom weight on all nonzero $r$-cells and top elsewhere. The pullbacks of $E$ to the two legs both map there by $q$, because a nonzero axis value is off the diagonal. Their comparison agrees too. Pseudo base change would make their pushout $E$, forcing the same map on $E$. This loses weight on the composite of value $(1,1)$. The contradiction proves the induction step.

It follows that in this entire class the structure reduces to the ordinary ambient, where both comparisons hold by the completion calculation. The argument uses the freedom to choose the triangle's markings and the modified pushout weights. It does not imply a classification of arbitrary interpretations of the seven items.
