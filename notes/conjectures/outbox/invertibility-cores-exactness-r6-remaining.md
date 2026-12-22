# Cut one reduces to a single source comparison

Continue the notation and hypotheses of *One-step absorption at cut one*. Write
$$
 B=D^e(t,t),\qquad A=[I,T],\qquad h:A\longrightarrow B .
$$
These are over $T\times T$, with projections in the order source, target. Write $B_{XT},B_{TX},B_{XX}$ for replacement of the indicated entries by $X$ along $q$, and likewise for $A$. We have proved $h_{XT}$ invertible. The subscripts distinguish two **different** pullbacks of $h$.

## 1. Moving the remaining comparison

The base change still needed in the arrow arity of the question is
$$
 c_{V\times_{Y_1}X}:\quad Q(B_{XX},i_1)\longrightarrow B_{TX}.       \tag{4}
$$
Here $i_1$ advances the source and the crossing is transported along the cocone path. Write $i_2$ for the target shift. If (4) is an equivalence so is
$$
                 Q(B_{XT},i_1)\longrightarrow B.                     \tag{5}
$$
Indeed for both choices of the first entry, the pullback along the target is a cocartesian fibration by the outgoing-comma calculation. Pseudo base change along it gives
$$
 Q(B_{XX},i_2)\simeq B_{XT},\qquad Q(B_{TX},i_2)\simeq B .
$$
Take $Q$ in the second variable of (4) and interchange the coequalisers. This interchange only uses commuting colimits. The square between the shifts is the canonical one from acting on independent coordinates over $Y$ with their specified paths. Thus the induced comparison is the actual (5). By the grid lemma it is also the comparison (C-bd), after identifying the diagonal colimit with the iterated one.

## 2. Why (5) alone suffices, even for monicity

It suffices in fact to have a section $l:B\to A$ of $h$ **over $B$**, with the specified comparison $hl\simeq1$. To get it from (5), pull $h$ back along $B_{XT}\to B$. The pullback is $h_{XT}$, an equivalence. Thus the space of lifts of this leg through $h$ is contractible. The coequaliser path along $i_1$ lifts with contractible choice too, by the same statement on the edge domain. By (5) the lifts give $l$. This step uses no monicity of $t$. It also shows that a sufficient weakening of (5) is that restriction along (5) **reflect existence of sections of $h$**. The restricted section is already supplied by the preceding proof.

Put $r=lh$ over $T\times T$. There is an identification $rj\simeq j$ for the identity-arrow section $j:T\to A$, with the endpoints fixed. Indeed both are lifts of $hj$ through $h$. Over the cocone $q:X\to T$ the lift space is contractible by $h_{XT}$, since the first endpoint is $q$. On the shift edge the same is true. Mapping out of the presentation of $T$ shows the lift space on the whole of $T$ is contractible.

To apply radial uniqueness to $r$, its preservation condition can be checked directly. As a map of outgoing commas over the target, $r$ leaves the off-base side fixed and its crossing projection after $t$ agrees with the original one by $hr\simeq h$. Therefore the invertible fillers of universal cells stay invertible by reflection of principal cells proved in §5 of *One-step absorption*. This holds for all degrees and groupoid parameters, hence for pseudo lift families by item 6. Equivalently apply this argument only to the radial mixed cells used in §2 of the outgoing note. Thus $r\simeq1$ and $h$ is an equivalence.

Pulling $h$ back to the collapsed crossing in $Y$ gives
$$
                       T\xrightarrow{\Delta}T\times_Y T
$$
as in the proof of (2), since $t$ reflects invertibility on all globes. This gives monicity. The projection $X\times_Y T\to X$ is already an equivalence by (2) and commutes with shifting $X$. Its $Q$ is therefore an equivalence to $T$. Projection $T\times_Y T\to T$ is now an equivalence too, so $c_T$ is an equivalence. Thus **(4) implies all four requested comparisons**.

There is also a direct low-core conclusion from the section condition alone. By monicity and $h$ invertible the tautological crossing on $B$ lifts with both its boundaries. The zero constructor gives evaluation, and $t$ passes. The low-cut reduction in the question gives the lifting rule for $T$. This conclusion does not recover (4) just from existence of a section.

## 3. A second sufficient condition and the variance issue

One can instead ask for detection of this **particular** map $h$ by restriction along $q$ in the first coordinate. Both source projections $A,B\to T$ are cartesian fibrations by the dual comma calculation, with the equivalence restriction stable under precomposition since $t$ passes $L_1$. The map $h$ preserves their cartesian cells. Its pullback along $q$ is an equivalence. It is even an equivalence over every groupoid-parametrised source point, by the zero evaluation and the first paragraph of §5 of the absorption note. Detection for preserving maps of cartesian fibrations at groupoidal points would thus already give the low-core conclusion. For (4) itself, just pseudo base change along the source projection $B_{TX}\to T$ suffices. Both conclusions follow, in particular, with the corresponding opposite-variance descent rule.

The variance issue persists even over a base with all arrows invertible. In the ordinary strict example $T=Y=B^2\mathbb N$, $t=1$, fix the target at the unique point. The source projection of the incoming comma has only one object upstairs. Its arrows are indexed by $\theta\in\mathbb N$ (the square filler), and over a base 2-cell $k$ the relation on these arrows, in the convention of the outgoing note, is $\theta'=\theta+k$. This is the coslice of $0$ in $B\mathbb N$, projecting to $B\mathbb N$. It lifts from a given source, but there is no lift into $\theta'=0$ over $k=1$. Hence the hom projection is not cartesian and the original projection is not cocartesian. This computation is about the proposed reason to apply item 7. It does not refute (4).

## 4. What the passing variant changes

The statement (b′) for all passing graded sequences is equivalent to unrestricted (b) by taking $Y=\top$. Likewise (a′) tests base change along every $Z\to T$ whenever $L_1(1_T)$ holds, by taking $Y=T$. In particular after §1 of the absorption note there is no need to extract information about $t$ beyond the identity test on $T$ to phrase the remaining pullback problem. This does not imply that an arbitrary $L_1(t)$ makes $1_T$ pass.

The distinction between a comparison into an arity and a lift of the tautological cell is important here. The argument of §2 goes from a section of the **unrestricted** comparison of lax arrow objects to monicity, prior to any use of the mono $m$ in the prompt. Mere existence of the stage lift of $e$ through $m$ would not supply such a section.
