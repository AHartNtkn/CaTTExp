# The two auxiliary invertibility assertions

The endpoint assertion (A1) and the fixed-boundary assertion (A2) have different proofs. I use the groupoid core with its stated lifting rule, the usual finite globe and mixed-cell conventions of the question, and spaces of maps. There is no step here detecting an arbitrary mono by its globes.

## 1. Collapse and the boundary calculation

Use $D^0=*$ and $\partial D^0=\varnothing$. In the interval-last convention
$$
 D^{a+1}=\Sigma D^a,\qquad \partial D^{a+1}=\Sigma\partial D^a .
$$
For the second formula include the two poles even when the suspended object is empty. These formulas are presentations by finite pushouts. Mapping out says that after prescribing the two outside vertices the remaining data are the corresponding diagram in the fixed-endpoint lax hom. This is also the recursive globe presentation by cell constructors.

We use collapse in its **absolute** form. For $m>0$ the map from the predecessor globe induced on mapping spaces by $\sigma_m$ identifies its domain with the components of the invertible principal cells. To recall the argument at height one, a pseudocone on the identity consists of two maps and an invertible comparison. Projection to the first map has contractible fibres, with section the identity cone. Forgetting to lax cones compares any invertible edge to the constant edge on its source. The projection $I\to *$ therefore exhibits the walking inversion up to equivalence. Equivalently, take the walking inversion of $I$ by localisation, compare its universal arrow with the constant at its source by this argument, and use localisation uniqueness to get inverse maps between it and $*$. For higher globes apply the preceding mapping-out description in the fixed-endpoint hom over the two outer vertices and then take the total spaces. With space parameter $X$, curry into the cartesian exponential by $X$ or use the indexed walking inversion. All these identifications include the comparisons. They do not collapse an arrow relative to both ends.

Two consequences will be useful.

* Any mono reflects invertibility of a positive cell. Compare the image of the cell with the collapsed source face. Both diagrams lift, so the comparison lifts by full faithfulness on paths of the mapping spaces. The lifted comparison identifies the cell with the collapsed face.
* If a space of parameters supplies an equivalence between two diagrams of globes then invertibility of the principal evaluation is the same for both. This also applies to an evaluation on a specified mixed atom, by precomposition.

For any $M$ set
$$
 R_d(M)=(M\otimes D^d)
       \amalg_{M\otimes\partial D^d}\partial D^d ,
$$
where the second map forgets $M$. There is a natural equivalence **under the displayed boundary**
$$
 R_d(M)\simeq\Sigma^d M .
$$
Indeed $R_0(M)=M$. To map $R_{d+1}(M)$ into $Z$, first fix the two pole values. The two $M$-families at the ends are then constant with their comparisons. By associativity and the residual adjunction what remains is a map $M\otimes D^d$ into the crossing hom, with a map on $\partial D^d$ and the same comparison on $M\otimes\partial D^d$. This is precisely the mapping problem for $R_d(M)$ in that hom. The argument by mapping spaces includes the boundary homotopies and is natural in $M$. It proves the formula by induction without asserting that suspension is fully faithful on arbitrary objects.

For $M=D^m$ the mixed principal generator maps to the principal generator of $D^{m+d}$, by the same recursion moving one interval into the crossing hom at a time. The induced map $R_d(\sigma_m)$ is $\sigma_{m+d}$ under these identifications and is the identity on the copy of $\partial D^d$. The last assertion uses $m>0$. In particular the square comparing the two restrictions to the boundary commutes with its specified comparison.

## 2. Derivation of (A2)

Write $B=\operatorname{Core}([\partial D^d,Y])$. For any groupoidal $X$ a cell in question is a point of
$$
 \operatorname{Map}(X\otimes D^m,A_d(Y)).
$$
The projection to $\operatorname{Map}(X\otimes D^m,B)$ can be replaced by projection to $\operatorname{Map}(X,B)$ using constant diagrams. This is an equivalence since $B$ is groupoidal. For example $[I,B]\simeq B$ by definition, and the suspension pushout gives $[D^m,B]\simeq B$ inductively, using the constant diagram map. Explicitly in the induction the pullback for $[\Sigma K,B]$ uses $[K,[I,B]]$ and the two constant endpoint restrictions from $B\times B$ to $[K,B]^2$. For $K=D^{m-1}$ these two restrictions together are an equivalence.

Over a fixed $b:X\to B$, the fibre of the replaced mapping problem is therefore
$$
 \operatorname{Map}(X\otimes R_d(D^m),Y)
 \times_{\operatorname{Map}(X\otimes\partial D^d,Y)}
 \{\,\widetilde b\,\},
$$
where $\widetilde b$ is the uncurried underlying boundary. Indeed tensor preserves the pushout, and the comparison with the constant boundary is precisely the gluing comparison. The original mixed test is unchanged under this replacement by the second observation of §1.

Now apply the calculation of $R_d$ to heights $m$ and $m-1$. Before taking fibres the collapse comparison is exactly precomposition by $X\otimes\sigma_{m+d}$, so is an equivalence onto the components passing the top test. It is a map **over the same boundary space**. Taking the fibre over $\widetilde b$ preserves that description, because an inclusion of components pulls back to the inclusion of the corresponding components. This is why ordinary absolute collapse suffices even with the boundary constraint. Taking the total space over $b$ proves precisely that the given cell factors through $X\otimes\sigma_m$. This proves (A2) for every $m>0$, including $m=1$.

## 3. From pointwise invertible edges to a pseudo family

Here is a proof of the instance needed for (A1). Under the convention that item 6 localises $X\times I$ at the arrows indexed by $X$ by $X\times I^{\rm inv}$ and tests each of those arrows, the result is immediate from that instance. The following argument spells out the finite mixed-cell proof to avoid assuming a pointwise detection theorem for arbitrary lax transformations.

Let $u:X\to A^I$ have invertible edge at every point, and suppose its source $s:X\to A$ factors through $\operatorname{Core}(A)$. Then its target $t$ also factors through $\operatorname{Core}(A)$.

Indeed for a groupoid-parametrised $m$-cell $c$ of $X$ take the naturality cylinder $D^m\otimes I\to A$ with this parameter. Its vertical arrows at vertices are equivalences by hypothesis. Every positive mixed comparison is invertible by the product localisation. The principal comparison relates $s(c)$ and $t(c)$ whiskered by the lower comparisons and composed with the comparisons on the two $(m-1)$-faces. Hence $s(c)$ invertible implies $t(c)$ invertible.

For clarity, the boundary rule used here is the elementary globe cylinder rule. In $D^m\otimes I$ the top boundary consists on each side of one endpoint copy of the $m$-generator and one $(m-1)$-face times the edge. Starting at cut zero one attaches the appropriate vertex bridge to the endpoint copy, then at successive cuts attaches the comparison on the appropriate face of dimension $1,\ldots,m-1$. The other side uses the opposite faces, exchanging the endpoint order with parity. This is the iterated source and target formula for the mixed cell, obtained recursively by the lax cone rule (in the Steiner notation $\partial(c\otimes e)=\partial c\otimes e+(-1)^m c\otimes(1-0)$). For the explicit cylinder conventions see Ara–Maltsiniotis, *Joint et tranches pour les $\infty$-catégories strictes*, Appendix B, Proposition B.1.6, with the order of the slots adjusted. Only the **boundary** of the mixed generator is needed here. No freeness or strict equality of pastings in the target is used. At the last cut cancel composition with the invertible face comparison. At each lower cut whiskering by an equivalence reflects invertibility, since whiskering by its inverse undoes it up to the unit and counit comparisons in the iterated hom. Equivalently, composition with an equivalence induces an equivalence of the relevant homs, hence also of their successive homs. This gives the claimed implication in either orientation, also for $m=1$ where only the two vertex bridges occur. The groupoid lifting rule now applies to $t$.

Together the two endpoint lifts give a map
$$
 X\longrightarrow A_1(A)=[I,A]\times_{A\times A}
             \operatorname{Core}(A\times A).
$$
Here the ordinary core preserves products by its lifting rule. Every positive cell of $X$ has invertible top mixed evaluation under this map, again by the product comparison. By (A2) it becomes invertible in $A_1(A)$, hence in $[I,A]$. Since $A^I\to[I,A]$ is mono by localisation, §1 shows it was already invertible in $A^I$. Thus $u$ factors through $\operatorname{Core}(A^I)$.

To finish, inside this last core take the full restriction $K$ to the points with invertible edge. It is groupoidal. Indeed the mono reflects invertibility, and the groupoid lifting rule applied to its identity gives the assertion (the core is groupoidal and the object is a retract of it). The map from $X$ lands in $K$ by fullness. The generic edge parametrised by $K$ is invertible by its point test with groupoidal parameter. Collapse it by §1. Equivalently, the condition of being invertible at a point of the space of arrows can be presented by the mono of collapsed arrows into that space, with contractible extension space on its image. Pulling this comparison back to $X$ identifies $u$ with the constant edge on its source in $A^I$, over that source. This last comparison can be normalised at the source by composing with a constant equivalence. In particular the first edge of any such pseudo family is uniformly invertible as an arrow of $A^X$.

## 4. Derivation of (A1)

Write $D=G\times_{A^I}A^{[2]}$, where $[2]$ is two composable arrows with their composite and the map selects that composite. There is a section $l$ of $J\to G$ given by $(1,f)$. In the generic triangle on $J$ the first edge $u$ is pointwise invertible since both designated factorisations have this property, as does any point equivalent to either. Its source factors through the space $G$. Section 3 therefore applies, with $X=J$.

For any $X$ over $G$, the space of triangles in $D$ above the specified map from $X$, with uniformly invertible first edge, is contractible. Work in $A^X$ by cartesian closure. With $a$ the first vertex, the choice of the middle vertex and an equivalence out of $a$ is contractible by collapse. For this choice, precomposition with that equivalence is an equivalence on arrows to the final vertex, with inverse precomposition by an inverse. Its fibre at the prescribed long edge is contractible. This includes the comparison of the composite to that edge. Equivalently use the finite spine pushout for $[2]$ and the cartesian exponentials.

At $X=J$ this gives a comparison over $G$ between the inclusion and the section followed after projection. It lifts to $J$ by monicity of the full restriction. Together with the section law this proves $J\simeq G$. At no point is a bijection on points being used to infer an equivalence of arbitrary objects.
