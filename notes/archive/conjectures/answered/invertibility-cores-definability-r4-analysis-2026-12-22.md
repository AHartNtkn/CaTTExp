# Round four. Two presentations of the walking 2-cell

**Answer as stated.** For every profile $S$ take $Y$ with $1_Y$. In conjunction with the other formers, item 7 forces $\varnothing\simeq\top$. The low-cut initial algebra is sound too. This is a defect in object-level descent at a **lax index 2-cell**. It persists with all the restrictions on maps and higher cells of families in the question. Consequently the rules in the question exclude the intended ambient.

The particular phrase that matters is “When $v$ is lax, $E_v$ is any cell over $\gamma(v)$.” Over a constant point diagram, for $v$ a 2-cell, this allows any cell of maps $A\to Z$, that is, any $A\otimes I\to Z$. The pseudo version would use $A\times I\to Z$. No noninvertible comparison of a **map of families** will be used.

I use the ordinary universal-property reading of the question in two places.

* The unqualified cell between maps is lax, as in the question's own example of a comparison at an unmarked arrow. For the family over the point the relevant cell is between maps of the two fibres. All conditions about being over the specified base cell are automatic.
* Descent at a lax colimit is on cocartesian maps. A compatible cocartesian map glues to a cocartesian map, and a cocartesian map restricts with invertible comparisons. Section 2 uses both directions, only for the two elementary maps displayed there. A one-way extension principle producing a map with no guarantee on its behaviour on lifts would be weaker.

These conventions are also explicit in the directed reading and the cocartesian filler clause of the statement of descent at <https://github.com/AHartNtkn/CaTTExp/blob/5782e06201abdc3fe488e3bf491bad43ea968f4f/spec/09-ordinary-math.md#L188-L237> (§9.2, descent-data shape and DESC-cc), with the cell convention in its opening discussion. The proof below uses no straightening theorem in the abstract structure.

## 1. A space of fibrations computed twice

Let $J$ denote a copy of $I$, write $B=D^2$, and fix objects $A,Z$. Consider the space of cocartesian fibrations over $B$ with specified equivalences from their two pole fibres to $A,Z$, respectively. Use equivalences respecting the identifications, including the comparison paths. Write $F(A,Z)$ for its set of components. These are external classes of data. No classifier object is needed. Put $[U,V]_0=\pi_0\operatorname{Map}(U,V)$.

We spell out the use of descent. On objects **and equivalences**, restriction to a colimit diagram and gluing are inverse up to equivalence. Existence with the restriction comparison is the object clause. To compare two gluings, glue the equivalence of data and its inverse. Essential uniqueness for maps identifies both composites with identities. Equivalences preserve the universal cells, so this works also at lax colimits. One can keep identifications on the pieces throughout, or take the homotopy fibre over the prescribed restrictions before taking components. This last detail prevents quotienting by automorphisms of $A$ and $Z$.

**First presentation.** Take the all-lax colimit of the point over
$$
 x,y,\qquad f,g:x\to y,\qquad v:f\Rightarrow g .
$$
This is the walking 2-cell by mapping out. The two pieces of a family are $A,Z$ over the point. Every object over the point is a fibration, as in item 7. The two arrows supply maps $a,b:A\to Z$. At $v$ the base transport is the identity, so $E_v$ is an arbitrary lax cell $a\Rightarrow b$. Thus
$$
 F(A,Z)\cong [A\otimes I,Z]_0. \tag{1}
$$
Indeed the space of two maps together with that cell is the space of maps out of the Gray cylinder, with both ends free. With the pole identifications fixed, the invertible comparisons along $f,g$ identify the ends, and the invertible comparison at $v$ identifies the cells after that transport. These are exactly paths in this space. Equivalently, use the residual for $A\otimes -$ and the space of arrows of that residual. An invertible comparison of parallel arrows is a path with boundary fixed by the globe collapse in item 6. This also explains why using the whole comparison at $v$ is important.

**Second presentation.** Use the defining pseudo pushout of the suspension
$$
 B=\Sigma J=(J\otimes I)\amalg_{J\amalg J}(\top\amalg\top).
$$
The two copies of $J$ are the ends in the last variable. Mapping out gives the same two poles, two arrows and one 2-cell. The map $B\to I$ collapsing that cell restricts to the last projection on the square.

On $J\otimes I$ use the all-lax colimit of the constant diagram $J\xrightarrow{1}J$. This presentation follows by mapping out, since a lax cocone is two maps from $J$ and a cell between them. With the pole fibres fixed, the two pieces here are identified with the product fibrations $J\times A,J\times Z$ over $J$. These identifications are exactly the overlap data of the pseudo pushout. The remaining datum on the square is **any map over $J$**
$$
 J\times A\longrightarrow J\times Z.
$$
In particular it is a map on a product. No preservation requirement on this map has been added. The comparison for an equivalence between such data, relative to the pieces, is an invertible comparison of the maps over $J$, hence a path. Conversely each such path gives an equivalence of the data. We obtain
$$
 F(A,Z)\cong [A\times J,Z]_0. \tag{2}
$$
Concretely a map in (2) gives the gluing on the square, then gluing with the two pole objects. An equivalence on the square respecting its end identifications glues with the identities at the poles. This accounts for the overlap homotopies even if the unframed pole objects have automorphisms.

## 2. Identifying the comparison

A bijection of two sets of components alone would be insufficient. Write $T_{A,Z}$ for (1) followed in the direction of (2), identifying $J=I$. For $h:A\otimes I\to Z$, $k:Z\to Z'$ and $l:A'\to A$, we have
$$
 T_{A,Z'}(kh)=kT_{A,Z}(h),\qquad
 T_{A',Z}(h(l\otimes I))=T_{A,Z}(h)(l\times I). \tag{3}
$$

Here is the verification, since there is no assumed operation pushing a fibration forward along a map of fibres. On the first presentation take the map of families from $h$ to $kh$ with components $1_A,k$. All comparisons, including at $v$, are identities up to the canonical invertible constraints. All functors over a point preserve universal cells, since these are equivalences at each stage of the tower. Thus this is a cocartesian map of data and the lax map clause glues it. Restrict the resulting cocartesian map to the square. Its components at the two ends are the pullbacks of $1_A,k$ by the pole identifications. The invertible comparison along the arrow of the second presentation is precisely the first equality in (3), as a path of maps over $J$. For the second equality use the map from $h(l\otimes I)$ to $h$ with components $l,1_Z$.

In this argument restriction of a cocartesian map is cocartesian. Indeed lifts pull back by pairing the lift with the given base cell, first for the pseudo comma and then in the relative homs. Their universal property is preserved by the pullback, and any two lifts at the given input are equivalent. Comparing transport before and after a preserving map therefore gives an invertible comparison. This is the restriction direction of descent on cocartesian maps. We never glue an arbitrary lax square of maps, or infer that a map glued from arbitrary maps at a pseudo pushout preserves lifts.

We also need the constant case
$$
 T_{A,A}(\operatorname{pr}_A:A\otimes I\to A)
       = [\operatorname{pr}_A:A\times I\to A]. \tag{4}
$$
Use the product fibration $B\times A\to B$. In (1) its two transports are identities with identity cell. In (2) its transport between the two constant families is the identity over $J$. These statements follow by taking the lifts constant in the fibre coordinate, also in the homs. This proves (4) without identifying the transports of a general fibration in the two descriptions.

Set $u_A=T_{A,A\otimes I}(1_{A\otimes I})$. By (3), $T_{A,Z}(h)=hu_A$. Hence
$$
 u_A:A\times I\longrightarrow A\otimes I
$$
is an equivalence. In detail, surjectivity for $Z=A\times I$ gives $w$ with $wu_A=1$, then injectivity for $Z=A\otimes I$ gives $u_Aw=1$. All equalities here are in the homotopy category.

Let $c_A:A\otimes I\to A\times I$ be the actual product localisation. Its two projections after $u_A$ are
$$
 \operatorname{pr}_A u_A=\operatorname{pr}_A,\qquad
 \operatorname{pr}_I u_A=u_\top\operatorname{pr}_I.
$$
The first follows from (4) and postcomposition. For the second apply precomposition in (3) to $l:A\to\top$ and $h=1_I$ under the unit identification. Thus $c_Au_A=1_A\times u_\top$ is invertible. **The canonical localisation $c_A$ itself is an equivalence.** This argument allows even a change of parameter by an automorphism of the interval.

## 3. Consequences

Only $A=I,\top$ are needed above. Since $c_I$ is an equivalence, the mixed square generator in $I\otimes I$ is invertible by item 3. Its image under the quotient to $\Sigma I$ is the generating 2-cell. Indeed the quotient fixes the two ends to the poles and retains the two crossings and their comparison. This is the case $m=d=1$ of the boundary calculation in (A2). Thus $1_{D^2}$ factors through $\sigma_2$ by item 6. The collapse has a face section, so it is an equivalence. Suspending gives the same conclusion for every higher collapse.

Already this gives the simple answer $1_Y$ when $1\notin S$ and the known $\operatorname{Core}(Y)$ when $1\in S$. In fact one can dispense with the known core theorem entirely.

* The same point diagram as in (1), now with just $v$ pseudo, has the **same** colimit with the same cocone. The only extra condition on a cocone is invertibility of its 2-cell, which now holds automatically. Equivalently its representing localisation is $\sigma_2$, just shown invertible. A fibration over this base must therefore restrict with invertible $\kappa_v$ by item 7. This is the very same comparison as for the all-lax presentation, since restriction uses the same cocone and lifts. Marking changes the condition on that comparison. It does not change the transport.
* Take $A=\top$, $Z=I$, $a,b$ the endpoints and $E_v$ the generating arrow of $I$. The all-lax object clause glues this family. By the preceding paragraph its comparison is invertible, and the comparison is $E_v$ itself since the diagram is constant at the point. Invertibility is unchanged by the invertible identification of the restricted family with the original data. Hence $1_I$ factors through $\sigma_1:I\to\top$. Again there is a face section, so $I\simeq\top$.
* In the lax colimit of the point over a single arrow, take $\varnothing$ at the source, $\top$ at the target, and the unique functor. Both pieces are fibrations over the point. Their gluing over $I$ has equivalent fibres at the two endpoints since the endpoints are equivalent. Thus $\varnothing\simeq\top$. Cartesian closure gives $Y\simeq Y\times\top\simeq Y\times\varnothing\simeq\varnothing$ for every $Y$.

The last step is included to make clear the strength of the problem with the axioms. For the lifting rule it suffices that all $\sigma_n$ are equivalences. For any groupoidal parameter $X$, tensoring with $X$ preserves those equivalences. Thus every cell passes every required test by item 6. The identity is wide and monic and the space of lifts of any map along it is contractible. The term is uniform under substitution for **all** $S$, including both families. Every cell of the indicated low-cut initial model maps to an invertible cell, for every cut. In fact its structure mono receives a section by the introduction result in the question applied to $1_Y$, or directly by the last paragraph.

## 4. Where the intended ambient differs

Over the point diagram, the two functors at $f,g$ are objects of the **cartesian** functor category $Z^A$ in the ordinary classifier of cocartesian fibrations. A lax index 2-cell can give a noninvertible arrow of that category. Its naturality in $A$ is still pseudo. These are different requirements. Requiring the arrow to be invertible only for pseudo $v$ leaves the problem at lax $v$ untouched.

Here is a direct check in the intended ambient. Take $A=I$, $Z=D^2$, with parallel arrows $r,s$ and $\beta:r\Rightarrow s$. Use the two functors selecting the parallel arrows, in the order giving the lax square with identity components and filler $\beta$. They give valid family data in (1). There is no pseudo square with those sides. The only endomorphisms at the two vertices are identities and $r,s$ are not isomorphic in the crossing hom. In (2) restriction at the two vertices of $J$ gives exactly the two arrow transports, since the two crossings in the quotient are $f,g$. The incompatibility is already visible before any high-dimensional or decorated example.

The accompanying Python check enumerates the four sides of each square in this example. It finds **14** lax squares and **10** pseudo squares. These are also counts of components because there are no nonidentity equivalences. With the convention bottom after left $\Rightarrow$ right after top, the example has top $s$, bottom $r$ and both verticals identities. This finite calculation checks the example only. Sections 1–3 are a proof by universal properties.

One necessary repair is to use $A\times I\to Z$ for the family cell in this constant-point case. This still allows noninvertible components. The issue is at the object clause, independently of the strong comparison requirement on maps of families. The argument gives no solution for a revised descent axiom using the classifier's actual higher data. In particular it gives no reason to eliminate a core former in the intended nondegenerate theory.
