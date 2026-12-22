# Synchronising two internal sequences

The common grade in the kernel comparison is harmless. This can be proved **inside** the finite calculus, even when the natural numbers object does not split externally into standard grades. It reduces the comparison to ordinary base change of one particular pseudo coequaliser along two maps. For the first low cut the boundary comparison reduces to base changes of the same coequaliser.

Use the index and change-of-index results of §§1–2 of the internal sequence note. Write $Q(A,i)$ for the pseudo coequaliser of $1,i$ and $s$ for successor. All diagrams can be taken over an additional fixed base, with the indicated comparisons over that base.

## 1. The grid lemma

Let $P$ have grades $(n,m)$ in $N^2$ and two commuting shifts $h,v$ advancing the first and second index respectively. Include the invertible square $vh\simeq hv$ over the index square. Let $D$ be the restriction to $n=m$, with shift $w=hv$ on it. There is an equivalence
$$
 Q(D,w)\longrightarrow Q\big(Q(P,h),\bar v\big),               \tag{1}
$$
using the route $v$ then $h$ for the diagonal path. Here $\bar v$ uses the given square. In particular the result concerns the comparison with its actual path data.

The order splittings below are finite coproduct splittings. For detail, use three labels $<,=,>$ in a coproduct of points. Define the row at $m=0$ with value equal at zero and greater on successors. To pass to the next row prepend less and keep the old row on successors. This is recursion into $3^N$ as for the equality test. Its equality summand is the diagonal by the same test. The row at $sm$ has less part the union of the less and equal parts at $m$. To check the identity of the two Boolean functions, the zero row follows by splitting the first input into zero and successor. At the induction step both sides are true at zero and the old identity applies on successors. The transposed labels interchange less and greater. For this last identity use induction on $m$ with the assertion on the entire row. The zero column and zero row satisfy the rule by the recursion, and on pairs of successors the identity reduces to the previous row. These inductions can use item 4 on equality of functions, testing the pullback of the diagonal of the label object. Its diagonal is a summand by distributivity and disjointness. All the partitions pull back to arbitrary graded objects by the splitting over groupoids.

Mapping the right hand side of (1) to a test object gives a map on the vertices $P$, paths along horizontal and vertical edges, and a homotopy between the two composite paths around each square using the specified comparison. This description follows by mapping twice out of a pseudo coequaliser. In particular one must retain a **space** of square comparisons.

## 2. One triangle

Keep the vertices $n\leq m$, the horizontal edges starting at $n<m$, the vertical edges starting at $n\leq m$, and the squares starting at $n<m$. For this triangle first form the row coequaliser $R$ over the second index. Its two maps are inclusion and $h$ from the strict part into the weak part. The inclusion of the final vertices
$$
 D\longrightarrow R
$$
is an equivalence over $N$.

To prove this, take the full restriction of $N$ where this map on the row is an equivalence, using the relative test of item 4. These coequalisers pull back along groupoid parameters. At zero there is only the final vertex. In the row at $sm$, split off the final vertex. In the rest, both the vertices and internal edges have the indexing of the row ending at $m$, **with coefficients still taken at second index $sm$**. Thus the induction must allow arbitrary coefficients. Here is how to implement that strengthening without quantifying over objects.

Keep the actual second index $a$ as a free variable in $N$. For a cutoff $m$, take vertices $n\leq m$ and edges $n<m$ of $P(n,a)$ for **all** $a$, forming the row coequaliser over $(m,a)$. The test at $m:G\to N$ is that inclusion of the last vertices is an equivalence over $G\times N$ with $a$ free. This is one map test. At $sm$ the new coequaliser is the pseudo pushout
$$
 R_{m,a}\amalg_{P(m,a)} P(sm,a)
$$
with legs the last inclusion and $h$. Indeed the newly added edge has domain exactly the old last vertex and the other edges already occur in the old row. Mapping out gives that pushout, including its path. The induction hypothesis makes the first leg an equivalence and proves the new test. As the full restriction is groupoidal we can apply successor at its generic parameter and use initiality. Now specialise to $a=m$ by groupoidal base change. This proves the assertion for $R$.

The vertical edges and squares specify a path of maps out of $R$. Its ends are given by the identity and the map induced by $v$ from each row into the next, using the given commuting squares. In fact the edge domains and their horizontal comparisons have exactly the same row presentation. Under $D\simeq R$ the latter endomorphism identifies with $w$. On a final vertex it first takes the vertical step into the next row, and the last horizontal edge in that row identifies its value with the new last vertex after $hv$. Hence the triangle cocone space restricts by the diagonal route $v,h$ equivalently to maps out of $Q(D,w)$. This proof also identifies the restriction path, since it uses exactly the horizontal path of the row cocone.

## 3. Putting the two triangles together

The opposite triangle gives the same result using the other route $h,v$, with the end identified using the given square. The triangles overlap only in vertices of $D$. All edges are accounted for, each once. The missing squares are precisely those starting at $n=m$. Their data are homotopies between the two diagonal paths relative to their prescribed ends. Thus the full cocone space is the homotopy pullback of the two triangle cocone spaces over the diagonal cocone space. Indeed, first identify the vertex maps on $D$ and then identify their diagonal paths over that identification. This is exactly a path between the two diagonal cocones. Both maps to the diagonal cocone space are equivalences by §2. This proves (1) by Yoneda. Dropping the diagonal squares would give an incorrect gluing over just the vertex maps.

## 4. What base changes suffice

Write $q:X\to T$ for the cocone of $Q(X,i)$ over $Y$ in the internal construction. Given $Z\to Y$, denote the following comparison by $c_Z$,
$$
 Q(X\times_Y Z,i\times 1)\longrightarrow T\times_Y Z.
$$
Use (1) on $P=X\times_Y X$ with the independent shifts. Its diagonal restriction is exactly $K_N(X)$, retaining the path of grades. The first comparison of the internal note is the composite under (1)
$$
 Q\big(Q(X\times_Y X,i\times 1),\overline{1\times i}\big)
 \xrightarrow{Q(c_X)}
 Q(T\times_Y X,1\times i)\xrightarrow{c_T} T\times_Y T ,
$$
with factors permuted for the last map. Naturality of $c_X$ in the second entry supplies the comparison for $Q(c_X)$. The diagonal path is the pair of the two cocone paths, since the two orders in a product over $Y$ agree by the specified square over $Y$. **It suffices to prove base change for $Z=X,T$.** In particular if $Y$ is groupoidal these base changes hold by item 7. For arbitrary $Y$ the unconditioned product calculation always works by cartesian closedness.

At cut one use $P=(X\times X)\times_{Y\times Y}V$. Its diagonal-grade restriction is the boundary arity. The same argument asks for $c_Z$ first for $Z=V\times_{Y_1}X$ over $Y_0$, then for $Z=T\times_{Y_0}V$ over $Y_1$, where the subscripts indicate the two endpoint maps from $V$ to $Y$. This suffices for the entire second comparison, stronger than the lifting test actually needed.

For $d\geq2$ put $S=\partial D^d$. Here $N\to[S,N]$ is already an equivalence. Indeed the boundary is two $(d-1)$-globes glued on their boundary. The two globe cotensors give $N$ and the previous boundary gives $N\times N$ for $d=2$, with diagonal maps, or $N$ thereafter. The diagonal is monic since it is a coproduct summand. Thus the graded arity is $[S,X]\times_{[S,Y]}V$ after forgetting the index. In this case it suffices to preserve the shifted coequaliser of $[S,X]$ under pullback along $V\to[S,Y]$ and to have
$$
 Q([S,X],[S,i])\longrightarrow [S,T]
$$
an equivalence. This follows directly by factoring the second comparison through the pullback of this last map.

The grid calculation uses no extra commutation with limits. It explains exactly where a stronger base change argument would help. Item 7 gives the displayed base changes for cocartesian fibrations. The two structure maps to $Y$ in the first comparison have only been shown to pass the low tests, which gives no such lifting data by itself.
