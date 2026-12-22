# The source variable by fibrewise localisation

**Answer to follow-up 1.** Yes, assuming (P) as in the second revision. I use item 7, including base change and functoriality. The main step is that pullback along an *arbitrary* map of bases, followed by taking the total space, preserves colimits of **cocartesian fibrations and preserving maps**. Apply this to the free fibration functor. It gives the missing base change for cartesian fibrations. Taking a right adjoint on the category of cocartesian fibrations gives the variance change, including preservation on maps.

Consequently the point-hom hypothesis implies $\sigma\simeq1_H$ under (P). For follow-up 2, §6 reduces the smallest case to one with an initial object. I do not derive (P) here. The answer about the source variable is a result in presentable models. In particular it uses a bar construction and is not a finite term.

## 1. Conventions

Write $I=D^1$, $K=\mathcal K$, $B_S=K_{/S}$ and $F_S$ for the $(\infty,1)$-category of cocartesian fibrations over $S$ and maps preserving lifts at every level. Write
$$
  L_S:B_S\rightleftarrows F_S:U_S,\qquad L_S(q)=q\downarrow S .
$$
The analogous free cartesian fibration is $R_S(q)=S\downarrow q$. We use both free properties in item 3. In particular the two underlying comma constructions use the **same** lax arrow object, with opposite choices of projection. This is the all-dimensions reversal (coop) of the revised question. The tensor order never changes. All the spaces of maps below include their comparison paths.

I use the usual elementary lift calculus implicit in item 3. Pullbacks, composites and limits over a fixed base with preserving transition maps have the indicated lifts. For limits take compatible lifts, whose choices with their universal comparisons are contractible, and take the limit of the comparison maps. Hom objects are pullbacks of cotensors and commute with these limits. For a composite first lift in the intermediate base, then in the total space, and repeat on the hom maps. A lift of an identity is an equivalence. With fixed parameter the hom tower uses cells **vertical in that parameter**. A map over a fixed base being preserving is a property, so its mapping space is a union of components of the space of maps over the base.

We use cartesian products with $I$ for pseudo transformations. Products preserve colimits separately by item 3 over the terminal object. We use the generated interval calculations in the prompt, in particular $[I,I]=\iota[2]$, with fibre at target zero the single constant arrow, and the ordinary interval connections. A map to $I$ from a Gray cylinder factors through the product by item 6. The two-element chain and the walking span used below are 2-groupoidal by the generated-object calculation. A discrete coproduct of terminal objects is a groupoid, also directly by item 5 applied to the coproduct legs with tail starting at 1.

## 2. Extension from the zero end

Here are details for the cylinder in §2.2 of the project note on truncation from homs. The project’s [independent check, §2](https://github.com/AHartNtkn/CaTTExp/blob/59250f7b66843d056677d195d32655d89cdca156/notes/reviews/truncation-from-homs-points-only-check-2026-12-22.md) gives another proof of (1). One needs control at **varying** interval coordinates. Checking just the two constant coordinates would be insufficient.

For $t:X\to I$ put $X_0=X\times_I\{0\}$. There is an object $P(A)\to I$ representing $X\mapsto\operatorname{Map}(X_0,A)$. Indeed take the cocartesian fibration classified by $A\to\top$ under graph descent. A map into it from $X$ over $I$ is a preserving map from $t\downarrow I$. By descent this is just a map from the fibre at zero to $A$. That fibre is $X_0$ by the interval calculation. In particular $X\mapsto X_0$ preserves colimits.

We record two computations. Write $\star$ for either $\otimes$ or $\times$. For $h:X\star I\to I$ put $D=(X,h_0)_0$ and $B=(X,h_1)_0$, so $B\to D$. Then
$$
 (X\star I)_0 \simeq D\amalg_B(B\star I).                         \tag{1}
$$
The gluing uses the start of the cylinder. In particular, for an interval constant over $t$, the answer is $X_0\star I$.

Here is a proof of (1). In a cocartesian $p:T\to S$, a lift of $a:X\star I\to S$ is equivalently a lift $u$ of $a_0$ and a vertical $X\star I$-arrow over $a_1$ starting at $a_!u$. The correspondence uses transport on the full lax comma
$$
 p\downarrow S\longrightarrow T
$$
given by the counit of $L_S\dashv U_S$. This transport is unital and associative with coherent comparisons, by the free property (on free objects it is composition). To spell out the factorization, send a lift $f$ to
$$
 k_t=(a_{t1})_! f_t .
$$
The inverse pastes the prefix lift $(a_{0t})_!u$ with $k$. These are formulas on diagrams. For example the segment from $s$ to $t$ uses the interval map $v\mapsto\min(t,\max(s,v))$ for $s\le t$. Use the product comparison on the time coordinates before applying $X\otimes-$ in the Gray case. The triangle on $0\le s\le t\le1$ with value $(a_{st})_!f_s$ has diagonal $f$ and other sides the two displayed pieces. Conversely applying suffix transport to the pasted diagram gives the constant diagram on $a_!u$ on the prefix by associativity, and $k$ on the second piece by the unit. This verifies both composites naturally on spaces, using the composable-edge pushout. The case of a product cylinder uses the same formulas with products.

Apply this to $P(A)$ and $h$. The vertical $I$-cotensor of $P(A)$ over $I$, for either choice of $\star$, is the fibration classified by $[I,A]_\star\to\top$, where the subscript denotes the appropriate right adjoint to $-\star I$. Here is a check specifically for this base, to avoid a pointwise assumption on functor objects.

Write $V$ for that vertical cotensor. It has unital associative transport $V\downarrow I\to V$. Given $v:X\star I\to P(A)$ over $b:X\to I$ and an arrow $b\Rightarrow b'$ on $X$, pull the arrow back along $X\star I\to X$ and apply transport in $P(A)$ to $v$. The output is over $b'$. The unit and composition comparisons are those in $P(A)$ evaluated on the same pulled-back data.

Such transport supplies the pseudo arrow lift criterion. On the universal pseudo comma take the prefix lift. On a pseudo arrow $f$ over $a$ the comparison from the prefix lift to $f$, with pseudo time $r$, is
$$
           (a_{\min(r,t),t})_! f_{\min(r,t)} .
$$
This is a square over the constant family of base arrows $a$, with start edge constant. It is defined on the product of the parameter and both time coordinates, by the segment formula above. At $r=0$ it is the prefix lift, at $r=1$ the given arrow. On an input which is itself a prefix lift the composition comparison identifies it with the constant square. This gives the counit and the lift triangle, with the unit supplied by identity transport. There is no higher lifting obstruction for this base. Every relative hom of $I$ is groupoidal over its parameter, so lifts there are lifts of equivalences, obtained by transport along the inverse equivalence, and the same holds at subsequent levels. Thus $V\to I$ is cocartesian. Evaluation preserves the specified lifts by the formula for transport. Its fibres are $[I,A]_\star$ and $\top$, proving the assertion by item 3.

Thus for $P(A)$ the datum $u$ is a map $D\to A$, and $k$ is a map $B\star I\to A$ with start $u|_B$. For the start identification restrict the prefix to $B$, where $h$ is constantly zero. This is exactly restriction along the canonical map from the pushout in (1), proving (1) by Yoneda. In the constant-base case the formula also iterates over Gray cubes, and hence passes to globes by retraction and to their boundaries by colimits.

For $E\to S$ let
$$
 C(E)=(S\times I)\times_{P(S)}P(E).
$$
Here the map into $P(S)$ is the identity on the zero end. Maps over $S\times I$ from $X$ into $C(E)$ are maps $X_0\to E$ over $S$. This formula is stable under arbitrary change in $S$.

**Lift check.** If $E\to S$ is cocartesian so is $C(E)\to S\times I$, functorially for preserving maps. In the pseudo arrow comparison, a source lift is given on $D$. By (1) the remaining lifting problem is exactly the one in $E$ on $B\times I$ with the prescribed source on $B$. Use its lift there. The comparison with an arbitrary lift is the identity on $D$ and the comparison in $E$ over $B\times I$. These agree at the start. This also gives the pseudo counit and its triangle, since an extra product parameter commutes with (1). For the hom check fix endpoints over $V$. Over a base arrow between their images, a lift in the hom is a lift in the hom of $E$ on the part of $V$ where the **target** coordinate is zero. This follows from the Gray version of (1), since the map on $D$ is already fixed by the source. For a varying test $V'\to V$ use the inverse image of that same part. Further vertical intervals commute with that restriction by the constant-base case of (1), for both the pseudo comparisons and the lax hom objects. Inductively the dual lifts, their comparisons and triangles are precisely those on this restriction. For whiskering, restrict to where the final target lies over zero. There all intermediate coordinates lie over zero and the operation is whiskering in $E$. This proves the lift check at all heights.

For a preserving $a:E\to F$ over $S$ set
$$
 M(a)=(F\times I)\times_{C(F)} C(E)\longrightarrow S\times I .
$$
The map from $F\times I$ is restriction to the zero end and preserves the lifts by the same calculation. This is a limit of cocartesian fibrations with preserving maps. Its ends are $E,F$. There is a preserving map $E\times I\to M(a)$ with ends $1,a$. Thus the transport in the $I$ direction is $a$. A square of preserving maps commuting up to equivalence induces a preserving map of these constructions, by the pullback formula. For $a=1$ the result is the product.

## 3. Colimits on total spaces, universally in the base

**Lemma.** $F_S$ has small colimits. For every $q:Q\to S$ the functor
$$
 T\longmapsto Q\times_S U_ST \quad (F_S\to K)
                                                               \tag{2}
$$
preserves them. There is no fibration condition on $q$.

It suffices to construct coproducts and pushouts and check their preservation. Take $J$ a discrete graph or the span with arrows $0\to1,0\to2$, and a diagram $E_j$ in $F_S$ of this shape. Build
$$
                       M\longrightarrow S\times J
$$
using $M(a)$ on each edge and $E_j$ on each vertex. This uses ordinary colimit descent in item 3, since product with $S$ preserves the graph presentation. It works after arbitrary change of $S$. Both composites to $S$ and $J$ are cocartesian. As a fibration over $J$ this has exactly the given total spaces and transition maps, by the preserving maps from the product cylinders in §2. Indeed a lift over $J$ is obtained by first keeping $S$ fixed and then lifting in $M$. The same description applies after base change to $Q$.

Mark the universal family $w$ of these $J$-lifts with $S$ fixed. Explicitly the parameter is
$$
 W=M\times_{J,\mathrm{ev}_0}J^I ,
$$
with the cartesian arrow object. Lift the universal arrow with constant $S$ component to get $W\times I\to M$. This family is vertical over $S$. It is stable under $S$-transport. Indeed transporting the input in the $S$ direction and lifting the same $J$ arrow gives the transported arrow, by the commuting square in the product base. Both routes lift the same composite, with the canonical invertible comparison of universal lifts. This argument is on the whole parameter of the square, by applying transport to its diagram, so gives the stability datum in item 7. After any $Q\to S$ the pulled-back marking is again the universal family for the projection to $J$, by the formula for $W$.

Form $L=M\amalg_{W\times I}W$. By item 7 it is cocartesian over $S$, the unit preserves lifts over $S$, and pulling back its total space to $Q$ gives the identical localization construction there.

**Underlying colimit.** For any $Z$, maps $L\to Z$ are maps $M\to Z$ inverting $w$ as a family. Equivalently they are preserving maps over $J$ to $J\times Z$. Indeed in dimension one the chosen lifts for $M\to J$ are precisely $w$ with substitution and equivalence, and the lifts in the product have invertible $Z$-component. At higher levels the distinguished cells project to invertible cells since $J$ is 2-groupoidal, so they are already invertible. The localization imposes exactly the required family condition, since factoring through $W\times I\to W$ is a property. Graph descent now identifies these maps with the limit of the spaces $\operatorname{Map}(E_j,Z)$ with transition by precomposition. The cocone uses the vertex inclusions and the trivializations of the lifted edges. The same proof over $Q$ gives the underlying colimit there. In particular this argument does not need a formula for the total space of a lax collage as a pushout.

**Colimit in $F_S$.** The cocone legs preserve lifts over $S$, by composition of the vertex inclusions with the unit. For a test $N\in F_S$ it suffices to show that a compatible cone of preserving maps $E_j\to N$ induces a preserving map $L\to N$. Indeed we already have the mapping-space equivalence in the slice, and preservation specifies unions of components on both sides.

On each edge use the square from $a$ to $1_N$ supplied by the cone. By §2 and descent this gives a preserving map $M\to N\times J$ over $S\times J$. Its composite to $N$ preserves lifts over $S$ and inverts $w$. To apply functoriality in item 7, equip $N$ with the family of identity arrows indexed by $N$. The invertible comparison with that family is exactly the collapse of the image of $w$. The localization of $N$ is $N$, so the induced map $L\to N$ preserves lifts. It represents the given cone, including its edge comparisons, by construction on the edges. This proves the lemma. Only pushouts and coproducts are needed here, by the usual generation of small colimits by these operations in an $\infty$-category.

**Two consequences.**

* $F_S$ is presentable. Indeed $U_S$ is conservative and preserves colimits, the latter by the lemma with $Q=S$. A small set of $\kappa$-compact generators of $B_S$ for a sufficiently large regular cardinal $\kappa$ gives, under $L_S$, a small set of $\kappa$-compact objects detecting equivalences. For clarity, each $T$ is the realization of the free simplicial resolution $(L_SU_S)^{\bullet+1}T$, since after $U_S$ the augmentation is split. Thus the free objects on the generators generate under colimits. Equivalently close them under $\kappa$-small colimits and retracts and take the $\kappa$-Ind completion. Its comparison is fully faithful by compactness and essentially surjective by generation.
* Pullback along $R_S(q)$ preserves colimits. For $l:L\to S$ there is the natural equality of comma descriptions
$$
 L\times_S R_S(q)\simeq l\downarrow q\simeq U_SL_S(l)\times_S Q.       \tag{3}
$$
Use (2) and the left adjoint $L_S$. Any cartesian fibration $X$ is a retract over $S$ of $R_S(U X)$, by the unit into the free object and evaluation. Thus pullback along $X$ preserves colimits too. This retraction is in the slice. Its section need not preserve cartesian cells.

## 4. The change of variance

For $Z\in K$ let $D_Z(X)$ represent
$$
             l\longmapsto\operatorname{Map}(L\times_S X,Z)
$$
on $B_S$, for cartesian $X\to S$. It exists by §3. We need more than representability.

**Claim.** $D_Z(X)$ is cocartesian over $S$, and a cartesian-preserving map $X\to Y$ induces a cocartesian-preserving map $D_Z(Y)\to D_Z(X)$.

First let $X=R_S(q)$. By (2) and presentability the functor in (2) has a right adjoint $H_q$. Then
$$
\begin{aligned}
 \operatorname{Map}_{B_S}(l,U_SH_q Z)
 &\simeq\operatorname{Map}_{F_S}(L_S l,H_q Z)\\
 &\simeq\operatorname{Map}(U_SL_S(l)\times_S Q,Z)\\
 &\simeq\operatorname{Map}(L\times_S R_S(q),Z).
\end{aligned}
$$
Thus the representing object is underlying a cocartesian fibration.

Crucially this works for **all preserving maps between free cartesian fibrations**. A map $R_S(q)\to R_S(q')$ of this kind corresponds by freeness to a map $b:Q\to Q'$ together with a lax arrow $\beta:q\Rightarrow q'b$. Its extension acts by postcomposition on the incoming arrow. For each $T\in F_S$ there is a natural map
$$
      U_ST\times_S Q\longrightarrow U_ST\times_S Q',
      \qquad (v,x)\longmapsto ((\beta_x)_!v,bx).
$$
In this formula use the map to $U_ST\downarrow S$ classifying $(v,\beta_x)$ followed by the free counit. Hence naturality is naturality of the counit on $F_S$, including the coherences. On $L_S(l)$ the formula is postcomposition and agrees by (3) with the prescribed map on $L\times_S R_S(q)$. Taking mates gives the required preserving map $H_{q'}Z\to H_q Z$. The displayed representing equivalence identifies its underlying map with precomposition. This works on mapping spaces. In particular we can use the canonical precomposition diagrams, since the preserving mapping spaces are unions of components.

Finally resolve $X$ by the free cartesian adjunction with forgetful functor $U$, taking the augmented simplicial object
$$
               X_i=(R_SU)^{i+1}X\longrightarrow X.
$$
All face and degeneracy maps between free terms preserve cartesian cells. The underlying augmented diagram in $B_S$ is split by the adjunction unit. Consequently it remains a colimit after every $L\times_S-$, without a colimit theorem for cartesian fibrations. It follows by the representing property that
$$
                D_Z(X)\simeq\lim_{[i]\in\Delta} D_Z(X_i).
$$
The right side is a limit of cocartesian fibrations with preserving maps. The same resolution applied to a preserving map proves the assertion on maps. This use of the split resolution avoids treating the section of the retract in §3 as a preserving map.

## 5. Detection and the swap

Assume (P). Apply the prompt's cocartesian detection, recalled below, to $D_Z(Y)\to D_Z(X)$. Indeed over $u:G\to S$ its representing property on $l:L\to G$ is the same formula with $u^*Y$ and $u^*X$. Thus an equivalence $u^*X\to u^*Y$ induces an equivalence there. Detection gives the global equivalence. On sections it gives
$$
                  \operatorname{Map}(Y,Z)\simeq\operatorname{Map}(X,Z)
$$
by precomposition, for all $Z$. This proves cartesian detection. In particular the representing object asked for in the prompt is $D_A(A)$ and the endomorphism is preserving by §4.

For completeness, the cocartesian detection uses (P) as follows. Take a preserving map $a:E\to F$ in $F_S$ which is an equivalence over every groupoidal parameter. Choose $V\to S$ to be a coproduct of a small collection of such parameters sufficient for the hypothesis of (P). For instance use the points, by the groupoid mono calculation in the prompt applied to the constant-arrow mono. Alternatively use all $\kappa$-compact groupoidal parameters for sufficiently large $\kappa$. Groupoids are an accessible localization class, by testing the globe collapses tensored with a small generating set, and their inclusion preserves sufficiently filtered colimits. Restriction over the coproduct is an equivalence by descent.

By (P) the pushout
$$
             (S\times I)\amalg_{V\times I} V \longrightarrow S
$$
is an equivalence. Over $V$ the cylinder $M(a)$ identifies with the constant product cylinder of $F|_V$ by §2. Glue by descent to see that $M(a)$ is a product cylinder over $S$. The preserving map $E\times I\to M(a)$ from §2 then has equivalent ends after identifying the two output fibres. Indeed in a product the lift of the pure interval direction is constant in the family coordinate, uniformly with parameter $E$. The ends of the map are $1_E$ and $a$, so $a$ is an equivalence. This proves the cocartesian detection needed above with just (P). Applying §4 proves its cartesian counterpart.

Now assume the hom hypothesis. Use $E=[\partial D^{n+2},C]$, $B=[D^n,C]$ and $r:E\to B$ as in the prompt. For $y:U\to C$ groupoidal, over $S=C\times U$ the map $r_y$ is the restriction between the fibrewise cotensors of the incoming comma by $\partial D^{n+1}$ and $D^{n-1}$. It is cartesian-preserving in the source. These are the variance and cotensor calculations of the reduction in the prompt. Over every groupoid mapping into $S$ it is an equivalence by the result for two groupoidal poles. Hence by the preceding detection $r_y$ is an equivalence. Now $r$ over the target pole is cocartesian-preserving, so a second detection gives $r$ an equivalence. In particular both projections $H=E\times_B E\to E$ are inverse to the diagonal and the swap fixes that diagonal. Thus
$$
                           \sigma\simeq1_H .
$$
By the split-map reduction $C$ is $n$-truncated. No preliminary bound on $C$ entered the proof.

## 6. The point test without assuming (P)

Here is a separate application of item 7. It narrows the smallest case in follow-up 2. For this section suppose $S$ is 2-groupoidal and **all ordinary arrows** of $S$ are invertible. No assumption (P) is in force.

**Claim.** Let $p:A\to S$ be cocartesian and suppose each point of $S$ has a lift to $A$. Then
$$
               (S\times I)\amalg_{A\times I} A \simeq S .        \tag{4}
$$
In other words, to test collapse of a cartesian cylinder on $S$ it suffices to restrict along such a $p$. In particular one may use the disjoint family of outgoing slices from points. In fact (4) persists after arbitrary base change $X\to S$, even when $X$ has noninvertible ordinary arrows.

**First shift the interval up one dimension.** Let $V\to S$ be a coproduct of points with chosen lifts to $A$, hitting every point up to equivalence. Write
$$
 P_1=(S\times I)\amalg_{V\times I}V,\qquad
 P_2=(S\times D^2)\amalg_{V\times D^2}(V\times I).
$$
Here the last leg collapses the top cell. Every ordinary arrow of $P_1$ is invertible. Indeed the cocone factors through $\operatorname{Sub}(P_1;\{1\})$. An ordinary arrow in the product is a composite of a horizontal arrow, invertible by assumption, and a vertical arrow at a point, inverted over $V$. The comparison lifts by monicity. Also $P_2$ is 3-groupoidal, by factoring its cocone through $\operatorname{Sub}(P_2;\varnothing,3)$, using the generated globe bound.

As in the previous response, the square quotient collapsing the horizontal sides gives
$$
 (S\times I)\otimes I\to S\times(I\otimes I)
               \to S\times D^2\to P_2 .
$$
It extends over $P_1\otimes I$, since over $V$ the quotient retains only the second interval after collapse. Item 6 with $(2,1)$ inverts the mixed cell of $S\otimes I\to S\times I\to P_1$ and $1_I$. This is precisely the top cell of $S\times D^2\to P_2$ with parameter $S$. The comparison $S\otimes D^2\to S\times D^2$ is epic by item 6, so the collapse descends to the product by taking a face as section. Collapse factorizations are unique when they exist, since precomposition with a globe collapse is monic on mapping spaces. Thus
$$
                              P_2\simeq S\times I.              \tag{5}
$$

**Return to dimension one using a free fibration.** Write $s,t$ for the poles of $D^2$ and $R=s\downarrow D^2$. Its fibres are $\top,I$, and the transition on the suspension cylinder is the identity of $I$. These are the free fibration calculations for the suspension of $I$. In the fibration
$$
 S\times R\longrightarrow S\times D^2
$$
mark $A\times I\to S\times I$ in the fibre over the pole $t$, using $p$ on the first coordinate. The mark is vertical. It is stable under transport because the outgoing slice from $t$ in $D^2$ is terminal and $p$ provides transport of the index $A$ along $S$. The terminal slice assertion holds with arbitrary parameters by the generated-object calculation, or by graph descent for the free fibration with initial fibre at $s$ and terminal fibre at $t$.

Let $N$ be the localization of this fibration by item 7. Its source family is $S$ and its target family is
$$
                     L=(S\times I)\amalg_{A\times I}A
$$
by base change. Over $V$ the projection $N\to S\times D^2$ is an equivalence. Indeed $A_V\to V$ has a section, so the target family there is terminal over $V$. The source family already is terminal. Descent on the suspension, tensored by $V$, now applies to the projection. Here $V$ is groupoidal, so those tensors are products. Thus $N$ glues with the terminal family over $V\times I$ to a cocartesian fibration on $P_2$. By (5) it comes from $S\times I$ along the top-cell collapse.

To see what this says about $L$, pull back along $S\otimes D^2\to S\times D^2$. Use the suspension presentation with middle piece $(S\otimes I)\otimes I$ and ends collapsed to copies of $S$. Graph descent reads the transition as a map over $S$ from $S\otimes I$ to $L$, since the source family is terminal. Before localization this map is the product comparison into $S\times I$, by the identity transition of $R$. The unit preserves lifts, so after localization it is the composite
$$
                      S\otimes I\to S\times I\to L .
$$
Since the fibration is pulled back from the collapsed globe, this transition factors through $S$. Indeed the collapse forgets the first of the two interval coordinates and the transition is pulled back from the resulting single edge. By item 6 the product comparison is epic. Hence $S\times I\to L$ itself collapses, which proves (4). To see the asserted stability, apply item 7 directly over $S$ to $S\times I$ with the arrows indexed by $A$. The transport of the indices is again provided by $p$. This identifies the base change of (4) with the same localization for $X\times_S A\to X$.

**Consequence for the smallest case.** Suppose a 2-groupoidal $Y$ has all ordinary arrows invertible but fails to be a groupoid. Take $S=[I,Y]$. This is again 2-groupoidal with all ordinary arrows invertible. Indeed the arrow cotensor has the same bound by the walking square calculation and its ordinary category is the arrow category of a space. Its universal evaluation is a cartesian cylinder by item 6 and does not collapse. Apply (4) with $A=\coprod_{z} (z\downarrow S)$, indexed by representatives of the points of $S$. This is cocartesian by the coproduct calculation of §3, with the identity arrows giving the required lifts. Thus the evaluation still fails to collapse on some $z\downarrow S$.

Set $T=z\downarrow S$. It is 2-groupoidal as a pullback of the arrow cotensor and has only invertible ordinary arrows. It has an initial point $1_z$ by the slice calculation (the space of arrows to $f$ specifies an arrow together with an invertible identification with $f$, also with parameters), and its space of points is contractible, since on ordinary cells it is the outgoing slice of a space. If $T$ were a groupoid it would be terminal by the groupoid mono test applied to $1_z:\top\to T$. The cylinder would then collapse there. Hence $T$ is another counterexample, with an initial point and contractible space of points. Equivalently it would suffice in this smallest case to show that every such outgoing slice is terminal.

**Scope.** Sections 1–5 answer the source-variable question. The change of variance uses item 7 on one-dimensional marks only. It does not require cartesian descent or a density theorem for globes. Section 6 does not prove (P). The cocartesian condition on $A\to S$ in (4) matters because the marking has to be stable under transport. For instance the coproduct of points alone need not supply that transport. I have no proof or countermodel for the unconditional assertion in items 1–7.
