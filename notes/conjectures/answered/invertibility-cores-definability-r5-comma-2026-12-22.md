# Testing low cuts without higher transport in a classifier

There is a replacement for hypothesis (T) in the low-cut argument. It works **one hom at a time**. There is no need to identify the transition of a whole suspension with a representable's action on higher cells. In particular the new argument never invokes straightening and never constructs the large object of categories.

The finite shape convention is the walking square of the endpoint note, with the ordinary composition of composable edges and the cartesian commuting square. All arguments below use these diagram universal properties, including paths of diagrams. To make the dependence clear, §§1–2 give the detection argument with just the indicated comma fibrations. Section 3 spells out the comma calculation and its shape conventions. If the finite shape identifications are left unspecified, the result of §§1–2 can instead be used with the comma calculation as an explicit hypothesis.

## 1. Lowering the dimension of a fibre test

Let $p:P\to W$ be cocartesian and $b:P\to E$ any map. Assume every positive cell through degree $r$ vertical over a point of $W$ is taken to an invertible cell by $b$. A vertical cell with parameter $G$ means that its projection factors through $G$, with the identification included. The hypothesis refers to all groupoidal $G$.

Fix $x,y:G\to P$ and an arrow $f:px\to py$ over $G$. In the hom fibration at $x,y$ consider the fibre at $f$. The induced hom map of $b$ sends every positive $m$-cell of this fibre with $m+1\leq r$ to an invertible cell. This holds also for the dual starting variance.

**Proof.** Such a cell is a diagram of arrows from $x$ to $y$ over the fixed $f$, parametrised by $D^m$ in the **lax** hom. We suppress $G$ throughout. Form the hom in the pseudo comma $P\times_W W^I$ from $(x,f)$ to $(y,1_{py})$. The cell supplies a cell in that hom. Its first part is the given diagram and its second part is constant on the commuting square from $f$ to $1_{py}$ with sides $f,1_{py}$. These agree on the overlap, with the given identification over $f$. This uses only a hom in a pullback. In particular the original lax diagram of arrows has not been turned into a pseudo diagram.

Apply the lift map $\ell$ of (CF-1), landing in $P^I$. Evaluation at the input recovers the given diagram up to the unit. Evaluation at the output is a diagram with fixed ends over the identity of $py$. Its principal cell as a cell of $P$ has dimension $m+1$, and is vertical. Hence after $b$ it is invertible. The comparison of the two evaluations is a pseudo transformation on the $(m+1)$-globe, with final component the lift of an identity, an equivalence. In such a prism one can cancel this component to deduce invertibility of the input principal cell. Indeed the two top pastes use the input principal cell whiskered at the final vertex and the output principal cell whiskered at the initial vertex. The other factors are whiskered mixed comparisons, all invertible by product localisation. Whiskering at the final vertex reflects invertibility since that component is an equivalence. This proves the assertion by collapse in the fixed hom.

The dimension-zero observation about this argument is useful too. For an arrow $z:x\to y$ over $f$ it gives an invertible comparison
$$
 z\simeq v\lambda_f(x)
$$
where $v$ is vertical and $\lambda_f(x)$ is the chosen lift. Therefore if $r\geq1$ and $b$ preserves universal lifts into a second fibration over a map of bases, the image of **every** such $z$ is universal. In the cartesian case use the square from $1_{px}$ to $f$ in the dual comma, apply the right adjoint, and exchange input and output. The identity lift is now the initial component. All of the above works with variable points over a groupoid, by taking the same relative homs and pulling the parameter back along the chosen points.

## 2. Applying the dimension shift

Use a lax comma of $F:A\to Z$ and $J:B\to Z$. Its objects are $(a,b,u:Fa\to Jb)$. Assume $A$ groupoidal and project to $B$. Use the following two properties.

1. This projection is cocartesian and the universal arrows are those with invertible comparison $Jg\,u\Rightarrow v\,Ff$.
2. In the hom from $u$ to $v$ the fibration is the cartesian comma with objects
$$
 (g,f,\theta:Jg\,u\to v\,Ff)
$$
in the crossing hom of $Z$. Its groupoidal side is the hom of $A$. The analogous assertions hold for projection to the first factor with the second factor groupoidal. They continue in the fibred hom tower.

Suppose the functor on the nongroupoidal side reflects invertibility of principal cells, also in the iterated homs. Suppose $h:W\to B$ and a preserving map from $P\to W$ into this fibration over $h$ are given. Write $b:P\to E$ for its total-space map. Assume all points of $P$ go to objects whose $u$ is invertible and $b$ inverts vertical cells through degree $d-1$. **Then every $d$-globe in $W$ whose source pole has a lift to $P$ is sent to an invertible cell by $h$.** In the cartesian case require a lift at the target pole.

At $d=1$ take the universal lift from that pole. Its image is universal. The comparison is invertible and $u,v,Ff$ are equivalences. This proves invertibility of $Jg$, hence of $g$ by reflection. We use $J=1$ initially. Subsequent maps on the nongroupoidal side are induced on homs and composed with whiskering by an equivalence, so they have the required reflection. In the dual statement the corresponding hypothesis is on $F$.

For $d>1$, regard the globe as a $(d-1)$-globe in the hom between its poles. Choose the lift of its target arrow by lifting that arrow universally from the given source lift. This gives the second endpoint in $P$ and the required **target** lift in the cartesian hom. The map of hom fibrations preserves universal cells by hypothesis. All points of the source hom map to invertible comparisons $\theta$ by the dimension-zero observation of §1. The new vertical bound is $d-2$ by §1. Finally the map on the nongroupoidal side is $g\mapsto Jg\,u$, which reflects the required invertibilities since $u$ is an equivalence. Apply induction. For a cartesian starting projection take the source arrow by lifting to the given target lift and use the cocartesian hom. The reflecting map is then postcomposition with the equivalence at the other pole, after applying the old reflecting map on homs. The fixed-hom calculation converts the conclusion back to the original globe.

For a groupoid parameter $G$ run this induction in the fibred homs over $G$. The groupoidal sides stay groupoidal. Indeed a hom of a groupoid is a pullback using its constant-arrow equivalence, and the parameter is groupoidal. Relative principal cells and their images can be tested after forgetting the projection to $G$, by taking the fibre of the collapse comparison over the constant diagram in $G$. Additional groupoidal parameters are handled by substitution.

**Use in the low-cut proof.** For a test $d$-globe with source pole $x:G\to W$ take $A=G$, $F=h x$, $J=1_Y$ and $U$ the full restriction on equivalence arrows. The identity arrows give the required starting point over $x$. Use $R$ equal to the previous low core of $U$ as in the low-cut note. In its restriction lemma transport along equivalences preserves $U$, by the comparison of property 1. The gluing proof up to the identification of $P_z$ with $R_z$ for every groupoidal point $z$ is unchanged. Consequently the glued preserving map projected to $E$ sends all points into $U$ and inverts the required vertical cells through degree $d-1$. There is a lift over $x$ of the identity section by that fibre identification. Section 2 now gives invertibility of the image of the globe. This replaces both transport implications in (T), including their use on the lax graph at cut one.

## 3. The comma properties used above

Here are details of the computation for the walking lax square, with the direction $Jg\,u\Rightarrow v\,Ff$. Use relative arrows in a slice by requiring the base diagram to be constant in the arrow variable. A relatively groupoidal side here has constant-arrow equivalence over the parameter, also in the ensuing relative homs. A groupoid over a groupoid has this property. This convention also covers the relative hom of the groupoidal side after arbitrary change of parameter.

**The pseudo comma adjunction.** Given $u$ and an arrow $g:b_0\to b_1$ use the arrow with fixed $a$ and with values $J(g_{0t})u$, where $t$ runs over $I$. Here $g_{0t}$ is the arrow from the initial value to the current value. As a family of arrows it is obtained by precomposing $g$ with minimum on $I\times I$. This connection is the commuting square with three zero vertices and one unit vertex. The dual connection is maximum. The formula specifies a map to the pseudo arrow object on arbitrary parameters. For example with parameter $K$ the time-dependent arrows in $Z$ are evaluated on $(K\times I)\otimes I$, using product comparison for the prefix of $g$. Ordinary composition of two such diagrams is defined by the two-edge pushout. The input comparison is the unitor.

For an original arrow with values $(a_t,b_t,u_t)$ the counit square is given by
$$
 (s,t)\longmapsto (a_m,b_t,J(b_{mt})u_m),\qquad m=\min(s,t).
$$
At $s=0$ this is the constructed lift and at $s=1$ it is the original arrow. At $t=0$ it is constant. The interval from $m$ to $t$ is represented by the map $(s,t,z)\mapsto\min(t,\max(s,z))$. These are cartesian time coordinates. In a parameter $K$ first pull back the given arrow along $K\times I^2\to K\times I$ at $m$ and use the displayed segment in the base. Compose in $[I,Z]$ as above. Hence this is a **pseudo** counit with pseudo-square components, including its parameter naturality. On a chosen lift the comparison reduces to $b_{mt}b_{0m}\simeq b_{0t}$ with the same $a$ throughout, giving the required invertible triangle. This comparison is a comparison of diagrams since subdivision is the family of composable pairs given by $0\le m\le t$ in the interval.

For the cartesian projection use the suffix of the first leg and the fixed terminal $u$. The unit uses $m=\max(s,t)$ and the arrow from $t$ to $m$ followed by $u_m$. The segment is $(s,t,z)\mapsto\max(t,\min(s,z))$. This supplies the dual half-adjoint data.

**Recognising lifts.** A chosen lift has identity filler up to unitors. Conversely the vertical factor of the counit at $t=1$ has groupoidal side $f$ and filler the original comparison, up to unitors. Indeed its moving arrow is $J(b_{s1})u_s$, the pasting of the given square with the suffix triangle for $b$. If the comparison is invertible this vertical factor is an equivalence by the degree-one case of the lax detection lemma in the endpoint note. The two side arrows are then an equivalence and an identity. It follows that the original arrow is equivalent to the chosen lift. The dual calculation uses the unit at $t=0$.

**Homs and whiskering.** Taking a hom of the pullback defining the comma and using (1) of the endpoint calculation gives property 2. At the next step the sides exchange roles. Thus the preceding adjunction calculation gives the required alternating lift tests at every finite depth.

For whiskering, the two operations on a square filler $\theta$ are application of a hom functor and composition with the filler of the fixed square, whiskered by a side. For example postcomposing by $(p,q,\beta)$ gives
$$
 (f,g,\theta)\longmapsto
 (pf,qg,(\beta\,Ff)\cdot(Jq\,\theta)).
$$
On an arrow of this comma the new comparison is obtained from the old comparison by applying $Jq$ on the left, composing with $\beta$ whiskered by the new end side, and pasting the interchange of $\beta$ with the change of $Ff$. That interchange is invertible. It is the product square for composition of two homs, evaluated at the fixed $\beta$ and the varying side. The occurrence of $\beta$ itself there is a **whisker** of the comparison, so $\beta$ need not be invertible. Precomposition gives the other order, with the fixed filler whiskered by the varying $Jg$. This proves preservation of universal arrows of the hom projection.

To iterate, take homs between two fixed input squares in the displayed formula. The functor on the new crossing hom applies the old hom functor and whisks by the fixed end value of the added filler. The adjustments of the two legs are the identity on one side and the just described product interchange on the other, up to associativity. On the next comparison this applies a functor, whisks by those fixed end adjustments and pastes their naturality comparisons. Those are again invertible because the interchange comes from a product diagram in the two inputs. In detail, when the varying side is an $m$-cell, the comparison used is the mixed cell of that $m$-cell and the fixed filler in the product of the composable homs, hence invertible by item 3. This accounts for the adjustments at every depth. The calculation is relative in the fixed parameters, so no naturality along an independently varying extra base direction is required. Together with the same two whiskerings performed inside each successive comma this gives (CF-wh).

The calculation uses the product composition of fixed-endpoint homs. On parameter maps it is ordinary composition of arrows with common parameter, by tensoring the composable-edge pushout on the left. Thus the invertible interchange here is in the homs of an object. It does not assert an invertible Gray interchange of two arbitrary cells between maps.
