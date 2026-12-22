# The boundary test propagates through all finite cuts

Here is a replacement for the tensor-generation assumption in the low-cut argument. It uses the lifting rule at the preceding cut, the finite pseudo colimit argument, and naturality of the transition of a fibration on a lax cylinder. In particular it does not require a description of the cells of an arbitrary tensor as composites of pairs of globes.

Write $L_j$ for passing through degree $j$, with $L_0$ vacuous. Write $B_j$ for the following assertion.

> A diagram $K\otimes D^j\to Y$ passes $L_j$ if its restriction to $K\otimes\partial D^j$ does and its principal $j$-cell at every groupoidal point of $K$ is invertible.

Use fullness on homs over parameters, as in the low-cut note, and the lax detection lemma of the walking square calculation. We specify which part of the descent argument is needed to avoid a circular induction.

## 1. A transition respects simultaneous collapse

Let $p:E\to Y$ be any cocartesian fibration. A map $b:X\otimes I\to Y$, with transpose $\widehat b:X\to[I,Y]$ and ends $b_0,b_1$, supplies a transition
$$
 t_b:X\times_{b_0,Y}E\longrightarrow X\times_{b_1,Y}E
$$
over $X$ by restriction of $b^*E$ to the graph $1_X$. There is no preservation hypothesis on $t_b$. Let $U\hookrightarrow E$ be a full restriction stable under transport along equivalences, and let $R\hookrightarrow U$ have the $L_r$ lifting rule. For $r=0$ use $R=U$.

Suppose that all components of $b$ at groupoidal points are equivalences and that $\widehat b$ passes $L_r$. Then $t_b$ carries the pullback of $R$ at $0$ into its pullback at $1$.

For the point condition pull back the graph along each groupoidal point and use stability of $U$. For a cell of degree $1\leq m\leq r$ in the smaller source, put $M=G\otimes D^m$, $M'=G\otimes D^{m-1}$, $s=G\otimes\sigma_m$. The cell specifies $z:M\to X$ and $e:M\to R$ with $pe\simeq b_0z$, writing $e$ also for its image in $E$. We need not have any factorisation of $z$ through $s$. Instead the **pair**
$$
 (\widehat b z,e): M\longrightarrow [I,Y]\times_{0,Y,p} E
$$
factors through $s$. Each entry does by its passing property, and the matching path lifts by monicity on mapping spaces of restriction along $s$. Denote the resulting entries by $\widehat b',e'$.

The transition over $M$ is the pullback of $t_b$ along $z$. It is also the pullback of $t_{b'}$ along $s$, since $b(z\otimes I)\simeq b'(s\otimes I)$ as whole cylinders. These comparisons retain the specified identifications at the ends. For this naturality one restricts the same transport along a map of the two identity graphs. Chosen lifts pull back by pairing with the new base cell, and the relative hom lifts pull back in the same way. The comparison of choices is invertible and natural under the substitution, as in the cylinder argument for detection of maps between fibrations. Thus the output diagram in $E$ is $t_{b'}(e')$ precomposed with $s$, up to the end identifications. It has invertible principal cell. Applying the rule for $R$ gives the assertion.

This is the reason one need not compare $X\times_K P$ with a tensor on the total space $P$ when $X$ is itself a cylinder over $K$.

## 2. Raising the cut on a cylinder

Fix $d=r+1$. Use the inductive assumptions of the finite low-cut gluing argument at $d$. Concretely one needs the following.

* Over each passing piece $h_i$ the inclusion of the pullback of $R$ in that of $E$ is a preserving map between fibrations, for the tests used at $d$. This uses the preceding lifting rule and $B_r$ for $r>0$.
* A glued preserving map to the pullback of $E$ whose restrictions over groupoidal points are the prescribed inclusions detects the degree $d$ test. This is the last step of the finite gluing proof, either by (T) or by the dimension shift for commas.
* The finite gluing argument works at all smaller positive cuts.

Then for arbitrary $X$,
$$
 L_d(b_0),\ L_d(b_1),\quad
 b\text{ pointwise invertible},\quad L_r(\widehat b)
 \quad\Longrightarrow\quad L_d(b:X\otimes I\to Y).             \tag{1}
$$

Indeed, over the graph $1_X$ take the two restricted fibrations and the transition of §1. The inclusions are preserving and form a map of families with invertible comparison. Apply lax graph gluing. For the resulting map, form the full restriction of $X\otimes I$ on the two relative fibre equivalence tests in §4 of the low-cut note. It contains both end diagrams. Fullness over $X$ lifts the tautological arrow between them. Thus the identity factors through that restriction. The degree $d$ test follows. For the lower degrees repeat the argument at the smaller cuts, whose hypotheses follow by weakening. Merely gluing the two ends through a mono would not suffice here, since this is a **lax** colimit.

For $d=1$ this proves $B_1$ directly. Notice that §1 in this case uses the point condition alone.

## 3. The induction

Suppose $r>0$ and $h:K\otimes D^{r+1}\to Y$ satisfies the hypotheses of $B_{r+1}$. Write $X=K\otimes D^r$ and let
$$
 b:X\otimes I\longrightarrow K\otimes D^{r+1}\xrightarrow{h}Y
$$
use the suspension quotient. The ends factor through the two pole diagrams on $K$, hence pass $L_{r+1}$. Put $X_\partial=K\otimes\partial D^r$.

1. **Point condition.** The components of $b$ on $X_\partial$ are invertible since the corresponding cylinder maps through the boundary of $h$. The full restriction of $X$ on points with invertible component therefore contains $X_\partial$. The identity of $X$ lifts through it. Indeed a diagram on $K\otimes D^r$ with its boundary in a full restriction lifts by applying fullness to the two outer vertices over $K$ and using the equivalence of their fibred homs on the remaining $D^{r-1}$ diagram. This works also for $r=1$.
2. **Boundary of the transpose.** On $X_\partial$ the transpose $\widehat b$ passes $L_r$. For each $m$-cell there, $1\leq m\leq r$, its endpoint $m$-cells and its mixed $(m+1)$-cell are invertible since all are evaluated in the boundary diagram of $h$ and $m+1\leq r+1$. Use the lax detection lemma in degree $m$.
3. **Principal cells of the transpose.** For each groupoidal point of $K$ the endpoint $r$-cells are constant in the globe variable. The mixed $(r+1)$-cell is the principal cell of $h$ at that point, by the suspension quotient. It is invertible by hypothesis. Lax detection in degree $r$ gives invertibility of the principal $r$-cell in $[I,Y]$.
4. **Apply $B_r$ to $\widehat b$** with target $[I,Y]$. Steps 2 and 3 give exactly its two hypotheses. Thus $L_r(\widehat b)$, and (1) proves $L_{r+1}(b)$.
5. The suspension quotient is the pseudo pushout of $X\otimes I$ and $K\amalg K$ along $X\amalg X$. The pole diagrams pass and the cylinder passes. Finite pseudo colimit closure at $r+1$ therefore proves $L_{r+1}(h)$.

This proves $B_{r+1}$. The order at each cut is important. First restrict the test fibrations using **only the previous boundary test**. Next prove finite pseudo colimit closure and (1), then the new boundary test. Only after those finite steps use a completion argument to get the new low core. The telescope note gives a sufficient completion criterion. Thus the general tensor-generation condition in (B) can be omitted in that induction. The argument retains the parameterised meaning of fullness, as distinguished from a bare membership test for maps on points.
