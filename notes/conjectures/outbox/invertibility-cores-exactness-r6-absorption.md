# One-step absorption at cut one

Use the revised question's graded algebra at $d=1$. Write $a=tq:X\to Y$, where $q:X\to T$ is the cocone. Write
$$
 D(f,g)=(P\times R)\times_{Y\times Y}[I,Y],\qquad
 D^e(f,g)=(P\times R)\times_{Y\times Y}V
$$
for $f:P\to Y$, $g:R\to Y$. A superscript $e$ requires equivalence of the crossing arrow at points. It puts **no** invertibility condition on the squares. When the target is $T$ use the same notation with $T$ in place of $Y$.

**Claim.** With the outgoing-comma calculations in the companion note we obtain the following equivalences.
$$
 D(q,1_T)\longrightarrow D^e(a,t) \tag{1}
$$
$$
 X\longrightarrow X\times_Y T,\qquad x\longmapsto(x,qx) \tag{2}
$$
$$
 c_X,\qquad c_{T\times_{Y_0}V} \tag{3}
$$
Here (1) is over $X\times T$, so the source of the crossing arrow can vary over a **whole stage object**, including non-groupoidal parameters. No hypothesis of compactness of a globe is used. The other two base changes asked for at cut one do not follow just by exchanging source and target in this proof.

## 1. Two preliminaries

**Absorbing a comparison.** Given two diagrams $u,v:W\to X$ with a specified identification of grade and of image in $Y$, the kernel constructor gives an identification of $iu,iv$ over the shifted grade and over the given identification in $Y$. Consequently $qu,qv$ are identified over that identification, by using the two cocone paths. This holds for any $W$, in particular a whole cylinder. It makes no assertion that the comparison restricts to a prescribed path on a subdiagram. Below a comparison produced one shift later will be used to build a path on the whole cylinder. Its endpoint paths may require a further correction.

In particular $q$ takes a stage cell of any positive dimension with invertible image in $Y$ to an invertible cell. Compare its globe diagram with its restriction along a section of the collapse followed by the collapse. The grades agree since $N$ is discrete and the image diagrams agree by the collapse hypothesis. Use absorption. Since $t$ passes $L_1$ by the question, $q$ passes $L_1$. Finite pseudo colimit closure over **$T$** applied to the cocone therefore shows $L_1(1_T)$. At a higher cut with the earlier lifting rules the same argument shows $L_d(1_T)$.

**Internal iteration.** We use $i^n x$ with its coherent comparison $qi^n x\simeq qx$. To be precise, regard $i$ as an endomorphism in the slice over $T$ using the specified cocone path. Its space of endomorphisms is represented for groupoid parameters by
$$
 \operatorname{Core}(X^X)\times_{\operatorname{Core}(T^X)}\{q\}.
$$
This is a monoid under composition with the paths included. Recurse from the unit by left multiplication by $i$. Right multiplication by $i$ on this recursion and precomposition by successor are both recursions from $i$ by left multiplication by $i$. Uniqueness gives
$$
 i^n i\simeq i\,i^n
$$
**in the slice**, as well as the recursion comparison. Grades are the ordinary sums by the same recursion. For instance one may recurse in the pullback also recording the induced grade endomorphism of $N$, starting at the identity and advancing by successor. The induced map at grade $r$ is $r+n$ by induction. Addition is commutative by the zero and successor identities and induction on functions, using cartesian exponentials. Coherences of grade identities are unique since the diagonal of $N$ is a summand. This argument uses neither an external splitting of $N$ nor recursion into a universe.

## 2. A section at a pair of stages

Put $A=D(q,1_T)$ and $B=D^e(a,t)$ with projection to the **target** $T$. Denote (1) by $h$. Both projections are cocartesian, and $h$ preserves the universal cells, by §1 of *Outgoing lax commas with a variable source*. The restriction for $B$ is stable since $t$ passes $L_1$. Pull back to the target $q:X\to T$. We get
$$
 A_X=D(q,q),\qquad B_X=D^e(a,a).
$$
The two $X$ entries here have independent grades. Below the first entry $x$ has grade $r$ and the second $y$ grade $n$.

On all of $B_X$, advance the endpoints to
$$
                   i^n x,\qquad i^r y .
$$
Use the above comparisons in $T$ and their images in $Y$ to transport the given crossing diagram, including all its mixed cells. These maps to $X$ have the common grade $r+n$, so the constructor applies. Let $F:B_X\otimes I\to X$ be its output, of grade $r+n+1$. Its endpoints are $i i^n x$ and $i i^r y$. After $q$ and transport of endpoints this gives a map
$$
 s:B_X\longrightarrow A_X
$$
over $X\times X$ with $h_Xs\simeq1$ there. This is a map on the **whole comma** by the arity of the constructor.

The map preserves universal cells over the second $X$. Here are the tests. The off-base side is unchanged. For a universal cell of dimension $j$ the principal mixed $(j+1)$-cell of the output in $T$ has invertible image in $Y$ and was supplied by the stage diagram $F$. It is invertible in $T$ by §1. Transport of the two ends uses equivalences of diagrams and preserves this conclusion. Thus the comma criterion for universal cells in every degree applies. For a pseudo family at a hom level the point tests give the uniform test by item 6 as explained in the outgoing note. This step uses the **actual stage representative**. Conservativity of $t$ has not yet been proved.

## 3. Making the comparison over the shift

Write $b_2$ for shifting just the target in $B_X$. Use the canonical identification of its crossing image in $Y$. We compare $F b_2$ with $i F$, implicitly tensoring by the identity on the interval. They have common grade $r+n+2$ and canonically identified images in $Y$. On their two ends there are preferred paths already in $X$ from §1, using the recursion comparison on the first and commutation with $i$ on the second. These paths agree over $T$ with the endpoint identifications used for $s$, including the cocone path at $y$. Use the comparison of the base cylinders obtained from their common original crossing diagram. Its restrictions at the ends are the images of those preferred paths, with their specified identifications. This follows by transport in the pullback defining $B_X$, using the iterates in the slice.

The kernel constructor gives a path between the **shifted** cylinders over that comparison. We require its two end paths to agree with the shifts of the preferred paths. The following argument supplies the necessary homotopies and avoids treating the contraction as relative to a boundary.

* Compare one actual end path and its preferred path. They are paths between the same two maps to $X$, over the same path of grade and $Y$ maps. Their difference is a loop in a homotopy fibre of
$$
 \operatorname{Map}(W,X)\longrightarrow\operatorname{Map}(W,N\times Y)
$$
with $W=B_X$. The two end calculations use separate copies of $W$.
* The shift sends every such fibre to the fibre at the shifted value by a map homotopic to a constant whenever the fibre has a point. Apply the kernel constructor to the universal pair and fix the second argument at that point. This is a homotopy of maps of spaces because the constructor is a path on the pullback object. In particular it kills the loop in the fundamental group at its actual basepoint, regardless of the track of that basepoint.
* Shift the path of cylinders once more. Now its two restrictions are homotopic to the prescribed paths over the base, and the two homotopies can be chosen separately. This is exactly the path data in the pullback imposing the two ends and the specified $Y$ diagram.

Composing with $q$ and transporting along the cocone paths yields a comparison of $s$ along the shift of the target. It is over the source $X$, and after $h$ it is the comparison of the identity of $B$, with the specified identification $h_X s\simeq1$. In detail, the source paths for $iF$ and $F b_2$ agree over $T$ after the identifications with $qx$, and the target paths there are the cocone path at $y$. Further shifts cancel by naturality of $qi\simeq q$. This is why the prescribed boundary correction was needed.

The pseudo presentation of $T$ is the graph of the two arrows $1,i$ from $X$ to $X$. Use $s$ on both pieces, the identity on the first edge and the comparison just constructed on the second. There are no compositional coherence cells to choose in the index. Item 7 on preserving maps gives a preserving map $l:B\to A$ over $T$. It lies over the first $X$ and satisfies $hl\simeq1$ over $X\times T$. For the extra identifications one may either take fibres of the map comparison of descent or use pseudo base change for $B\to T$. The latter presents $B$ as the colimit of the restricted totals, so all the specified underlying paths over $X$ and after $h$ glue as paths by mapping out. The underlying comparison agrees with the preserving one by uniqueness on the unrestricted mapping spaces.

## 4. The other composite

On the identity section $j:X\to A$ the composite $lh$ is identified with $j$ over $X\times T$. Evaluate the stage construction on the diagonal pair $(x,x)$ with the identity crossing. Here the two advanced endpoints agree. Compare its output cylinder with the constant cylinder there. Their $Y$ diagrams agree by the constructor comparison and both prescribed end paths are given by the common endpoint identification. The boundary correction of §3 gives the desired comparison after $q$. Evaluation on this pair really computes the restriction of $lh$ because the target of $j$ is $q$.

By §2 of the outgoing note, $lh\simeq1$ over $X\times T$. This proves (1). Note the asymmetry. We only used pseudo descent to glue in the **target**. The source stayed in $X$.

## 5. From the lax comparison to the genuine pullback

First every groupoid-parametrised point $z:G\to T$ is equivalent to one of the form $qx$. Choose $x$ by the zero-dimensional globe in the initial evaluation at $tz$. Its identity crossing lifts by (1) to an arrow from $qx$ to $z$, and every such arrow is invertible by §1.

Consequently $t$ reflects invertibility of the principal cell of every positive globe. For arrows this is §1. For dimension $j>1$ take the hom between the two poles over the groupoid parameter. Change the first pole to $qx$ by the preceding observation. By (1) the comparison on the fixed hom identifies it with the restriction of the $Y$ hom to equivalence arrows. That restriction is monic, so reflects collapse. Removing the outer vertices changes the principal cell to degree $j-1$ and its collapse is the corresponding collapse in the hom. This proves reflection without requiring lower faces of the cell to be invertible.

Now restrict (1) to crossing diagrams in $Y$ which are **invertible as cells between maps**, with arbitrary parameter $W$. Given the lift in $T$, every positive mixed cell of its cylinder is invertible by reflection, since its image is in a collapsed cylinder. Item 3 gives a cartesian cylinder, and item 6 collapses it by §1. Conversely collapsed cylinders remain collapsed. The argument is on mapping spaces since extension along the collapse is unique up to contractible choice. Equivalently take the pullback of (1) along constant arrows $Y\to V$. On the $T$ side the same restriction is given by $T\to[I,T]$. The resulting comparison is exactly (2). In particular we have not identified the full restriction on equivalence arrows with the pseudo pullback.

## 6. The two base changes

For $c_{T\times_{Y_0}V}$ the projection of the pullback to $T$ is the target projection $D^e(t,t)\to T$. It is cocartesian by §1 of the outgoing note, so item 7 applies directly.

For $c_X$ we also need the calculation of the source of the comparison. It is valid at every cut independently of (1). Write the first grade, held fixed, as $r$ and let the second grade $n$ advance on $X\times_Y X$. Discard the part $n<r$ in the telescope. To justify this internally, split the cocone problem into the prefix $n\le r$ with edges $n<r$ and the tail $n\ge r$ with edges $n\ge r$. They overlap at the vertex $n=r$. Inclusion of that last vertex into the prefix colimit is an equivalence by the row induction of *Synchronising two internal sequences*, §§1–2, <https://github.com/AHartNtkn/CaTTExp/blob/6c327faffc4dc558b8ecd959e4db2d6c02e214bb/notes/conjectures/answered/invertibility-cores-definability-r5-grid-2026-12-22.md>. Its free coefficient index is $r$ before specialising the cutoff to $r$. Thus the tail inclusion induces an equivalence on $Q$.

Reindex the tail by $n=r+k$. The order splitting gives this parametrisation internally. For fixed $r$, addition of $r$ identifies $N$ with the indices at least $r$ by induction from $N=1+N$, with the equivalence tested on the whole row by item 4. The projection of this tail to $X\times N$ remembering $x,k$ has a section $(x,k)\mapsto(x,i^k x)$. Both commute with the shifts. The transition on the tail is homotopic to projection followed by shift and section, by the kernel constructor on the moving entry and $i^k x$ at their common grade. The path is over the fixed entry and uses the specified pullback identification. The split-pair lemma of *Internalising the sequence*, §6, <https://github.com/AHartNtkn/CaTTExp/blob/6c327faffc4dc558b8ecd959e4db2d6c02e214bb/notes/conjectures/answered/invertibility-cores-definability-r5-internal-2026-12-22.md> gives an equivalence on $Q$. Finally $Q(X\times N,1\times s)\simeq X$ by cartesian closedness and recursion. Indeed a map out of $Q(N,s)$ is a sequence with successive paths and evaluation at zero is an equivalence by initiality of $N$ applied to the identity endomorphism with prescribed initial point.

Hence projection $Q(X\times_Y X,1\times i)\to X$ is an equivalence. The target of the comparison also projects equivalently to $X$ by (2), proving $c_X$ with factors exchanged.
