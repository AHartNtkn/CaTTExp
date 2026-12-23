# Boundary comparisons by taking the principal cell of a prism

Use items 1–8. Write $L_d$ for the passing test and $q:X\to T$ for a graded telescope with shift $i$. The theorem here does not use any constructors of $X$.

## 1. Keep a separate map for the test

Take fixed maps $T\xrightarrow{t}Y\xrightarrow{v}Z$, and assume $L_d(vt)$. For $u:U\to Y$ put
$$
 B_d^v(u)=[\partial D^d,U]\times_{[\partial D^d,Y]} V_d^v,
 \qquad V_d^v=[D^d,Y]\times_{[D^d,Z]} V_d(Z),
$$
where $V_d(Z)$ is the full restriction in the question. Thus the top cell is supplied in $Y$, but invertibility is tested only after $v$. Write $B_{d,N}^v$ for the constant-grade version on $X$ and $a=tq$. We prove
$$
                   Q B_{d,N}^v(a)\ \simeq\ B_d^v(t).                 \tag{4}
$$
All $Q$ maps in this note are the canonical comparisons. The extra generality in $v$ is essential to the induction. For example the object of the two poles in a stage need not pass any test itself.

Here are two cases of (4).

* Set $Y=Z=\top$. For $d\ge2$ the boundary is connected and the grade condition is automatic. This gives (b) for **every** graded telescope.
* Set $v=1_Y$. For $d\ge2$ this gives the entire arity comparison in the question. In combination with the first case, it gives separately the requested base change along $V\to[\partial D^d,Y]$. Indeed the composite of that base change with the pullback of (b) is (4).

We will also use
$$
                         Q[D^j,X]\ \simeq\ [D^j,T]                    \tag{5}
$$
for every $j$, without a test.

## 2. First move the two poles

In (4) allow just the two outer poles of $B_d^v(t)$ to come from $X$ at a common grade, retaining the rest of the boundary in $T$. Write $C_n$ for this object at grade $n$ and $S=X\times_N X$ for the total of the two poles. Then
$$
                            Q_n C_n\simeq B_d^v(t).                  \tag{6}
$$
The same is true with an entire arrow of $T$ between the poles and no prescribed cell in $Y$.

Here are details. Independently replace the two pole inputs by $u:U\to T$ and $w:W\to T$. The resulting functor preserves the required pseudo colimits separately. For the source, include the problem with source $u$ into the problem with an extra arrow $u(-)\to z$ in $T$ and the original diagram starting at $z$. Insert an identity. Retract by precomposition at the source pole, using $t$ on the $Y$ diagram. For the target, adjoin $z\to w(-)$ and use postcomposition. These are maps of diagrams for arbitrary parameters. Whiskering a globe at a pole is obtained by pasting the extra edge onto the globe, with its induced whiskering on the boundary, and tensoring that pasting on the left by the parameter. For $d=1$ the single crossing is composed in $Y$. For $d>1$ the two parallel faces are whiskered together. The images of the extra edges in $Z$ are equivalences by $L_1(vt)$, so the restrictions are respected. Insertion and retraction are natural with the paths of the input maps by the unit and composition comparisons. The enlarged problems preserve the colimit by the separate comma rule in §1 of *Homs of an internal telescope*. So the original comparisons are retracts of equivalences. Take the two coequalisers and apply the grid lemma to synchronise the grades. This proves (6).

It proves (4) for $d=1$, since there are no further boundary data. For the arrow version of (6) we have (3) of the hom note for its common-grade input. In the notation of (1) of that note take $P_{n,m}$ to be the arrows in $X_m$ with both poles advanced from $n$ to $m$. Horizontal edges advance the given poles and retain the arrow. Vertical edges apply $i$ to the arrow. The vertical calculation is (3), with $k=m-n$. The last-vertex calculation gives precisely $Q[I,X]$. This proves (5) for $j=1$.

For $j>1$, $D^j$ is a retract of $D^{j-1}\otimes I$ by its principal atom and the quotient to the suspension. The quotient takes the atom to the globe generator. Thus (5) follows by induction from the arrow case on the graded object $[I,X]$, using
$[D^{j-1}\otimes I,X]\simeq[D^{j-1},[I,X]]$.
Here $[I,N]\simeq N$, so the new diagram has the required grading. The case $j=0$ is the given telescope.

## 3. Lower the cut, retaining the diagrams of the poles

Suppose $d=m+1$ with $m\ge1$. At common poles in $S$ use the graded object $H_k$ of (3) and its colimit $H$. Put
$$
    Y'= S\times_{Y\times Y}[I,Y],\qquad
    v':Y'\longrightarrow [I,Z],\qquad t':H\longrightarrow Y'.
$$
The two maps from $S$ into $Y$ are given by $a$ on the respective poles. The map $H_k\to Y'$ uses the comparisons $ai^k\simeq a$. The maps $H_k\to H$ are over $S$ and over $Y'$.

We have $L_m(v't')$. Indeed the underlying diagram of a $j$-globe in $H$ for $1\le j\le m$ gives a $D^j\otimes I$ diagram in $T$, with groupoid parameter understood. Its two principal side cells and its principal mixed cell go to invertibles by $L_d(vt)$. Hence the $j$-cell in $[I,Z]$ is invertible. This is the lax detection lemma of *Endpoint detection from the walking square*, §2, <https://github.com/AHartNtkn/CaTTExp/blob/6c327faffc4dc558b8ecd959e4db2d6c02e214bb/notes/conjectures/answered/invertibility-cores-definability-r5-squares-2026-12-22.md>. The lemma uses the square and prism convention of item 3. Thus the induction hypothesis applies and gives
$$
 Q_k B_{m,N}^{v'}(H_\bullet\to Y')\ \simeq\ B_m^{v'}(t').             \tag{7}
$$
The index in this use of $B_{m,N}$ is $k$, independent of the original pole grade $n$. In particular for $m=1$ the two ends have the same $k$. Products over the pole object $S$ have **not** been pulled through this colimit.

## 4. The retraction of (7)

Let $R_{n,n+k}$ consist of poles $x,y$ of grade $n$, a $d$-boundary in $X$ of grade $n+k$ with poles $i^kx,i^ky$, and its prescribed $Y$ cell passing the test after $v$. Then
$$
                  Q_k R_{n,n+k}\ \longrightarrow C_n                \tag{8}
$$
is a retract of (7), with $n$ still a free grade. Here and in (8) take totals over $n$. All the maps remember $n$ since the prism's diagram in $S$ has constant grade. We verify the retraction on both the stage and the colimit side.

Write $J=D^m$, $K=\partial D^m$. A diagram in the left arity of (7) at $k$ consists of

1. a $J$ diagram $(x_s,y_s)$ in $S$ from the prescribed $Y'$ cell,
2. a $K\otimes I$ diagram in $X$ whose ends are $i^k x_s,i^k y_s$ on $K$,
3. a $J\otimes I$ diagram in $Y$ agreeing with the image of 2 on $K\otimes I$ and with the images of the two end diagrams of 1 on $J\otimes\{0,1\}$.

These are diagrams after tensoring on the left by any test object, including all identification paths. The grade $k$ can itself vary with the parameter. The constant-grade condition on $K$ and $[J,N]\simeq N$ supply exactly the grades in this description. For the end diagrams in 1 use the given $k$ on the whole parameter. On the right of (7) use $T$ and $qx_s,qy_s$ in 2.

**Insertion.** A diagram of $R$ gives these data by pulling its boundary and cell back along the quotient
$$
                        J\otimes I\longrightarrow \Sigma J
$$
and using constant diagrams at $x,y$ in 1. The test in $[I,Z]$ holds. With the outer vertices fixed, removing them identifies a positive cell of the hom with the suspended cell and its collapse with the suspended collapse. The same applies to the positive faces. Thus the required cells are invertible in the fixed hom, hence in $[I,Z]$. On the right insert $C$ in the same way.

**Retraction.** Use the principal atom $D^{m+1}\to J\otimes I$. Its boundary is in
$$
 (K\otimes I)\ \amalg_{K\otimes\{0,1\}}\ (J\otimes\{0,1\}).
$$
This is the boundary paste of the principal mixed generator in the standard globe presentation. On this entire paste there is an $X$ diagram. The lateral part is 2 and the two end faces are obtained by **applying $i^k$ to 1**. Read out the $d$-boundary there and the $d$-cell from 3. The chosen poles in $S$ are the first coordinate at the initial vertex and the second coordinate at the final vertex of $J$. Their advanced values are exactly the two poles of the atom. For $m=1$ this reads the two composites around a square. In higher dimensions it includes the pastings with the two end $m$-cells. The positive boundary cells pass after $v$ since they are cells of $X$ mapped by $va$. The top passes because collapse of the $m$-cell in $[I,Z]$ inverts its principal mixed atom in $Z$, by the prism collapse formula. On the right use $q$ in place of $i^k$ and $vt$ in place of $va$.

The quotient after the atom is the identity on $D^{m+1}$ under its boundary. Thus the retractions after the insertions give the identity, with the paths on the boundary. Everything commutes with $k\mapsto k+1$ and the comparison to $T$. On the end faces this is exactly $i i^k\simeq i^{k+1}$ and $qi^k\simeq q$, with the successor comparison in the slice. On the lateral part it is the shift on the given diagram. Since they agree on the overlap these are comparisons on the paste. This proves (8) as a retract of an equivalence.

The use of $Y'$ here matters. Replacing it by $[I,Y]$ would leave out both $J$ diagrams in $S$ needed for the end faces. Testing all cells of $Y'$ itself for invertibility would impose an unwarranted test on those diagrams.

## 5. Put the poles back

Apply (1) to $R_{n,l}$ for $n\le l$, with $k=l-n$. The horizontal step advances the poles only, retaining the boundary at $l$ and the prescribed cell. The vertical step applies $i$ to the boundary and transports the cell by the comparison over $Y$. Their square uses the iterate comparison over $Y$. By (8) the vertical colimit gives $C_n$. On the horizontal edge domain it gives the same object by deleting the initial term. The induced map is the shift on $C_n$, since applying $q$ to a retained boundary keeps that boundary and transports its poles by the cocone path. Thus the result is $B_d^v(t)$ by (6). By last vertices it is $Q B_{d,N}^v(a)$, since at $n=l$ the poles are the actual poles of the given boundary. The diagonal route advances the boundary once. Both calculations use the original maps into $B_d^v(t)$, proving (4).

In particular (4) does not invoke preservation of general pullbacks. The two places with arbitrary coefficients are the free outgoing comma calculation of §2 and the total-space calculation in the hom note.
