# Outgoing lax commas with a variable source

This note supplies the fibration and uniqueness calculations used in the revised cut-one argument. We use items 1–7 of the revised question, including the standard Gray presentation in item 3. Write $u:P\to C$, $v:R\to C$. Denote by
$$
 D(u,v)=(P\times R)\times_{C\times C}[I,C]
$$
the lax comma, with comparison on an arrow $(h,k)$ directed from $v(k)f$ to $f'u(h)$. We use the convention in which the target projection of an outgoing comma is cocartesian. No groupoid hypothesis on $P$ will be needed.

## 1. Lifts

The projection to $R$ is a cocartesian fibration. A universal arrow has **both** its $P$-side invertible and its square filler invertible. The same description continues in each hom with the sides and variance interchanged. In particular a map of such comma diagrams induced by functors and invertible identifications of the legs preserves universal cells. A full restriction on objects closed under the displayed object transport inherits the calculation.

Here are details of the argument, especially the changes needed when $P$ is arbitrary. The pseudo lift out of $(p,r,f)$ along $k$ keeps $p$ fixed and postcomposes $f$ by $v(k)$. To specify its whole pseudo interval use the prefixes $k_{0t}$ obtained by the minimum connection. On a given arrow with time values $(p_t,r_t,f_t)$ the counit is the commuting square
$$
 (s,t)\longmapsto (p_m,r_t,v(r_{mt})f_m),\qquad m=\min(s,t).
$$
The segment uses $(s,t,z)\mapsto\min(t,\max(s,z))$. All time coordinates here are cartesian. On an arbitrary parameter first pull back at the indicated times, then compose the arrows on the last lax interval using the composable-edge pushout. This gives a pseudo counit, with unit the input unitor and the invertible triangle given by composition of successive prefixes. For the first projection use suffixes, maximum and the segment $(s,t,z)\mapsto\max(t,\min(s,z))$, giving the dual adjunction.

The lift has the two asserted invertibilities. Conversely if both hold the output side of the counit is an equivalence. Indeed its $P$-side is the original $h$, the $R$-side an identity, and the filler the given filler up to unitors. The degree-one square test says that a square with equivalence sides and invertible filler is an equivalence of the lax arrow object. This follows by collapsing the two equivalence sides, then applying collapse in the fixed hom. Pullbacks detect equivalences on their projections by uniqueness of factorisation through the collapse. This proves the converse, including the dual case. In particular one may not omit the $P$-side test for a variable source.

For clarity about the recursion, the hom between two triples is itself the comma of the two maps
$$
 R(r,r')\xrightarrow{\,v(-)f\,}C(up,vr')
 \xleftarrow{\,f'u(-)\,} P(p,p').
$$
The projection to the first displayed input is cartesian. This formula follows by tensoring the walking square presentation on the left by a test parameter and fixing the two horizontal edges. The remaining 2-cell with its assigned paths is an arrow in the crossing hom by suspension. It is a relative formula with products over the parameter and arrows constant in that parameter. The dual computation exchanges the legs again. Iterating shows that at every positive dimension a universal cell is characterised by invertibility of the same-dimensional component on the side off the base and the principal mixed cell one dimension up. To pass through the fixed hom at each step use $\sigma_{j+1}=\Sigma\sigma_j$ for $j>0$ and the principal atom of the reassociated prism. For a family of universal arrows in a relative hom the same conditions can be checked at groupoidal points for **pseudo** families. Indeed the comparison to the chosen lift is the vertical side of the pseudo counit or unit. Its pointwise invertibility gives the invertibility of that entire side by item 6, also over the parameter by taking the fibre at the prescribed constant projection.

For whiskering, postcomposition by a fixed square $(h',k',\theta')$ sends the filler $\theta$ to
$$
 (\theta' u(h))\cdot(v(k')\theta).
$$
The off-base side is acted on by a functor. On arrows of the hom comma the new comparison is the old comparison acted on by $v(k')$, whiskered by the fixed end value of $\theta'$, and pasted with interchange of $\theta'$ and the change of $u(h)$. This last comparison is invertible by the cartesian composition of homs. On taking another hom the adjustments to the two legs are that interchange and an identity. The same reasoning repeats, since for an $m$-cell of the varying side the adjustment is the mixed cell in the **product** of the two composable homs. Thus it is invertible in every degree by item 3. Precomposition uses the fixed filler on the other side. This proves preservation through the tower, without requiring the fixed filler to be invertible. These calculations apply on relative homs since the fixed data can be pulled back from the parameter. This verifies (CF-wh). The fuller finite shape calculation with a groupoidal off-base side is in *Testing low cuts without higher transport in a classifier*, §3, <https://github.com/AHartNtkn/CaTTExp/blob/6c327faffc4dc558b8ecd959e4db2d6c02e214bb/notes/conjectures/answered/invertibility-cores-definability-r5-comma-2026-12-22.md>.

For a full restriction stable under the chosen lifts the adjunction restricts. Indeed the lift family and the counit have all their vertices in the restriction, and the hom objects at retained ends are unchanged by fullness with arbitrary parameters. In the application we restrict to $f$ invertible and $v$ sends arrows to equivalences.

## 2. Uniqueness for an endomorphism of a free outgoing comma

Let $A=D(u,1_C)$ over $C$, with projections $p:A\to P$, $z:A\to C$, universal arrow $\alpha:up\Rightarrow z$ and identity section $j:P\to A$ over $u$. Suppose $r:A\to A$ preserves universal cells at every level, lies over $P\times C$, and is equipped with $rj\simeq j$ over $P\times C$. Then
$$
                         r\simeq1_A\quad\text{over }P\times C .
$$
This needs only uniqueness for a map **into the same comma**. We do not assume existence of arbitrary extensions out of a free fibration.

Consider the radial family $H:A\otimes I\to A$ from $jp$ to the identity. Its $P$ projection is constant in time and its base projection is $\alpha$. For its defining square in $C$ use
$$
 A\otimes I\otimes I\longrightarrow A\otimes(I\times I)
 \xrightarrow{1\otimes\min} A\otimes I\xrightarrow{\alpha} C.
$$
The two interval variables are radial time and the comma arrow. Every component of $H$ at a point is a chosen lift. For **every** positive globe of $A$ the top mixed cell with radial time is universal as well. Its off-base component is degenerate and its filler is the other mixed cell, using both intervals. The latter collapses since the two-interval comparison goes to an identity under the connection. More explicitly on the square atom $D^2$ the connection factors through $\sigma_2$, and after tensoring by the parameter globe the top product atom maps to a degenerate cell by the standard globe tensor formula. Section 1 now gives the claim, including after groupoid parametrisation. This argument does not assert that the radial family is pseudo.

Apply $r$. Read the defining square of $rH$ in $C$ with parameter $A$. Its two routes are $\alpha$ composed with the value at $rjp$ and the arrow of $r$ composed with the constant source side. Use $rj\simeq j$ to identify the first route with $\alpha$. We claim the filler is invertible as a 2-cell **over the whole parameter**. At a vertex it is invertible by preservation on arrows. On every positive globe of $A$ its principal mixed atom is invertible by preservation on the corresponding mixed universal cell of $H$ and the criterion in §1.

Here is the uniform collapse argument for that last inference. Read the filler on $A\otimes D^2$ as a cylinder on $A\otimes I$ in $[I,C]$ by the suspension quotient $I\otimes I\to D^2$ with the two ends of the first variable collapsed separately at the outer vertices. Equivalently it is an arrow with parameter $A$ in the fixed-outer-vertex hom. Consider its components and all its mixed cells with time in $[I,C]$. Their two endpoint principal cells are degenerate because each endpoint family is constant in the time direction. The lower faces can still vary over $A$. The mixed principal atom in $C$ is the one just tested. Thus these cells in $[I,C]$ are invertible by the lax detection lemma in *Endpoint detection from the walking square*, §2, <https://github.com/AHartNtkn/CaTTExp/blob/6c327faffc4dc558b8ecd959e4db2d6c02e214bb/notes/conjectures/answered/invertibility-cores-definability-r5-squares-2026-12-22.md>. Its square and prism hypotheses are included in item 3 here. Item 3 extends the cylinder with parameter $A$ to the product, and item 6 collapses it. The fixed ends are retained, since the constant-diagram inclusion is monic on mapping spaces by those same two items. Equivalently pull back the collapse comparison to the prescribed ends. This identifies the two routes by an invertible comparison with their given endpoint data. The comma pullback gives the required homotopy of $r$ to the identity.

In using this argument the homotopies over $P,C$ can be kept as part of all the diagrams. Transport along them first, so the projection of the square to the $P$ side is the constant cylinder, and its base side is the specified $\alpha$. No path between the two projections is discarded.
