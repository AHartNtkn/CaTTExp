# From the top comparison to the lifting rule

Fix a cut $d\ge1$ and assume the earlier low cuts have their lifting rules. Use the specific $X,i,q,T,t$ of the question, with its two globe-family inputs. Hence $L_d(t)$ holds by the given passing theorem. We prove monicity and the lifting rule together. In particular none of the arguments below assumes monicity when extending the successor operation.

## 1. The identity of $T$ passes

If a stage globe has invertible image in $Y$, compare its diagram with the one obtained by restricting to a section of the collapse and then pulling back along the collapse. The images in $Y$ are identified by hypothesis, and so are the grades. The kernel constructor identifies the shifted diagrams over this comparison. Applying $q$ shows that the original globe becomes invertible in $T$. Thus $L_d(q)$ holds. Finite pseudo colimit closure at this cut, applied over $T$ to the cocone $q$, gives $L_d(1_T)$.

## 2. The successor operation on the entire arity

Let $D=D^d$, $L=[D,X]$, $M=B_N(X)$ and
$$
             f:L\longrightarrow M
$$
be boundary and image. It is defined by passing. Let $u,w$ be the shifts on $L,M$. The successor operation is a map $b:M\to L$ with $fb\simeq w$ including the boundary and image comparisons. We prove
$$
                              Qf\text{ is an equivalence}.             \tag{9}
$$

Here is a useful coherence detail. Put $c=u^2 b$. There are paths
$$
                 fc\simeq w^3,\qquad cf\simeq u^3
$$
such that after precomposing the first with $f$ and postcomposing the second with $f$ they agree, using the shift squares. For the first path shift the constructor comparison twice. For the second start on the whole $L\otimes D$. The diagrams $bf$ and $u$ have specified matching $Y$ images and grades and prescribed comparisons of their boundaries from $fb\simeq w$. The kernel gives a path $ubf\simeq u^2$ over the specified shifted image. On $L\otimes\partial D$ its restriction and the shifted prescribed path differ by a loop in the fibre of
$$
 \operatorname{Map}(L\otimes\partial D,X)\longrightarrow
 \operatorname{Map}(L\otimes\partial D,N\times Y).
$$
This is one comparison on the whole boundary, including all intersections of faces. One more shift kills this loop. Indeed on any such pointed fibre the shift is homotopic to a constant by fixing the second argument of the kernel contraction at the point. The track of the point acts by change of basepoint and still sends the trivial loop to the trivial class. Thus the shifted restriction is homotopic to the prescribed path over the given base comparison. The $Y$ part was already prescribed, and the correction was made in its fibre. These two observations give exactly the agreement in $M$ asserted above.

For completeness, map into any $Z$ and put $U=\operatorname{Map}(M,Z)$, $V=\operatorname{Map}(L,Z)$, $p=f^*$, $s=c^*$. Write $A=w^*$ and $B=u^*$. We have $sp$ acting on $U$ and $ps$ acting on $V$, with
$$
                sp\simeq A^3,\quad ps\simeq B^3
$$
compatibly after applying $p$. Over a point $(z,\gamma:z\simeq Bz)$ of the homotopy equaliser for $B$, the fibre of the map of homotopy equalisers is the homotopy equaliser for the endomorphism $h$ of $\operatorname{fib}_z(p)$ obtained by applying $A$ and transporting back along $\gamma$. This follows by writing out the path in $U$ over $\gamma$. Its third power is homotopic to a constant. Indeed the map of fibres before transporting back is, by the compatibility just proved, induced by the square $(sp,ps)$ on $p$. That square factors through the identity map of $V$ by the squares $(p,1_V)$ and $(s,ps)$, using the canonical identification of the composites. More explicitly the first square goes from $p$ to $1_V$ by $p$ on top and $1_V$ on the bottom. The intermediate fibre is contractible. The resulting fibre is inhabited by transporting $s(z)$ back using $ps\simeq B^3$ and the three successive paths.

For a space with an endomorphism whose third power is homotopic to a constant, the homotopy equaliser with the identity is contractible. For example take the inverse tower with that endomorphism as bonding map. Passing to every third term gives a tower homotopic to one with constant maps, with contractible limit. Taking the homotopy equaliser commutes with this limit. On the tower of homotopy equalisers the bonding map is homotopic to the identity by the tautological path, so its limit is the original homotopy equaliser. This calculation concerns only spaces of witnesses. Alternatively the third power sends all components to one fixed component, on which the induced homomorphisms are nilpotent up to change of basepoint. The twisted loop action is transitive there by solving $g=h_0 h_*(g)$ by three substitutions for each loop $h_0$, and the fixed subgroups are trivial. In degrees above one $1-h_*$ is invertible by the finite geometric sum. The path fibration sequence gives the same conclusion. No tower is required in the object language. This proves (9).

By (4) and (5) of *Boundary comparisons by taking the principal cell of a prism*, (9) gives the actual equivalence
$$
         h_d:[D^d,T]\ \xrightarrow{\ \sim\ }\
           [\partial D^d,T]\times_{[\partial D^d,Y]} V_d(Y).          \tag{10}
$$
In particular the assertion is on arbitrary diagrams with a prescribed boundary.

## 3. Descend on the dimension at groupoid parameters

Write $h_j$ for the corresponding comparison in dimension $j$ and $h_0=t$. For $0\le j<d$ we prove that $h_j$ induces an equivalence **on maps out of every groupoid**. The starting case is (10). We do not claim $h_j$ is an equivalence of whole objects for intermediate $j$.

First the spaces of lifts at level $j$ are empty or contractible. Given two lifts over a groupoid $G$, including their prescribed paths, their path space in the fibre is the space of invertible $(j+1)$-cells between them over the prescribed identity comparison in $Y$. To see this, use the two-face pullback for $\partial D^{j+1}$ and the equivalence of collapsed diagrams with diagrams on $D^j$ by item 6. The two face maps on a collapsed diagram are the diagonal on $j$-cells over their boundary. Taking its fibre with the assigned identification downstairs gives the path space just described. Every such $(j+1)$-cell upstairs is invertible by §1. The prescribed comparison in $Y$ has invertible positive faces by the test at $j$, and is itself invertible. Hence the result at $j+1$ makes that space contractible.

For $j>0$ use the full restriction of $[\partial D^j,T]$ at the following predicate on a boundary with groupoid parameter $G$. Take cores of domain and codomain of $h_j$ and pull them back to $G$ over the core of the boundary object. Require the induced map over $G$ to be an equivalence. This is item 4's map test. By the preceding paragraph it suffices to supply lifts after every groupoid reparametrisation. Indeed both objects are groupoids, so testing all maps out of groupoids suffices by Yoneda within groupoids.

Every boundary given in a stage satisfies the test. Given the prescribed $Y$ globe, use the grade-zero evaluation to realise it. A globe with invertible principal cell and positive faces passes the low test, since it collapses successively to a point over the parameter. Advance this realisation to the boundary grade. Compare its entire boundary to the given one by the kernel operation over the prescribed identification in $Y$. After $q$ this gives the desired identification of boundaries with the required image. No extension relative to a smaller preassigned boundary is needed. For $j=1$ one can have two independent pole grades. Advance both poles to their sum before making the comparison, using the iterate paths.

The full restriction therefore contains the entire boundary object. For $j\ge2$ use (4) with terminal coefficient to present that object as the telescope of the stage boundaries. The leg factors through the full restriction by the test just verified on groupoidal points of the leg. Its path lifts by monicity. For $j=1$ use the two independent telescopes presenting $T\times T$ by cartesian closedness, with the same argument. This proves existence and completes the induction at $j>0$. At zero the evaluation of points gives existence directly. We conclude
$$
                        \operatorname{Core}(T)\simeq
                        \operatorname{Core}(Y).                       \tag{11}
$$

## 4. Arbitrary passing diagrams

Let $b:W\to Y$ pass $L_d$. We claim
$$
                         p:W\times_Y T\longrightarrow W
$$
is a cocartesian fibration. Here are the recursive checks.

At depth $j$ the hom object with prescribed lower boundary and arbitrary parameter is computed by $[D^j,-]$ with that boundary imposed. Arrows vertical in the parameter are used in the next hom. This follows successively by suspension, also after tensoring on the left by a test object. The map at depth $d$ is an equivalence by (10). In fact every base $d$-cell in that lifting problem has passing image at groupoidal points by $L_d(b)$, so the full restriction $V_d$ imposes no further condition. All deeper maps are therefore equivalences.

At $0\le j<d$ the pseudo arrow comparison of the hom projection is an equivalence, in either variance. Fix a pseudo arrow family downstairs and the lift at the specified end. Its image in the relative $Y$ hom is an invertible family. At groupoidal points this is $L_d(b)$ in degree $j+1$, by collapse with the lower boundary retained. Item 6 gives the assertion on the whole pseudo family, also relatively by taking the fibre at the constant parameter. Similarly **every** possible $T$ part of a lift is invertible by §1 and item 6. Evaluation at either end on invertible pseudo arrows is an equivalence to objects, with inverse the constant arrow. In the pullback describing lifts, apply this observation to both $T$ and $Y$ with the prescribed lower boundaries. The space of lifts with that end is contractible. This computes the pseudo comparison on arbitrary parameters, including its paths. In particular no monicity assumption on $t$ was used. The inverse comparisons give the half-adjoint data, and every cell at the appropriate level is universal, so whiskering preserves them.

Over a groupoidal point $G\to W$ the total $G\times_Y T$ is groupoidal. Cells through level $d$ are invertible on the projections by §1 and groupoidality of $G$, hence in the pullback by uniqueness of collapse. In higher degrees use the equivalence of hom maps from depth $d$ onwards, removing the first $d$ layers of boundary. Thus the groupoid-core lifting rule applies to the identity of the total. By (11) the projection over $G$ is an equivalence.

Finally the map $p$ into the identity fibration is preserving. It is an equivalence over every groupoid-parametrised globe. Induct on the ordinary globe dimension, presenting the next globe as the suspension of the preceding one. On its cylinder use item 7 for the single lax arrow, where the end comparisons are equivalences by induction. Then glue at the pseudo pushout with the poles. Products by the groupoid parameter preserve these presentations. To apply the question's detection lemma with a single object, use the all-globe evaluation into $W$ restricted on its groupoidal index to those diagrams on which $p$ pulls back to an equivalence. This restriction exists by item 4's relative map test on the pullback to the globe family. At its own groupoidal index the test says precisely that the comparison on this restricted evaluation total is an equivalence. All ordinary globes with groupoid parameters lift to that evaluation by the preceding induction. This avoids any external enumeration of the grades of $N$. Detection now gives $p\simeq1_W$ over $W$.

Taking sections proves the lifting rule. Taking $W=T$ proves monicity of $t$. For $W=X$ the projection $X\times_Y T\to X$ is an equivalence as well. Thus $c_T$ follows by taking its telescope and comparing the two projections to $T$. For $c_X$ the source projects equivalently to $X$ by the kernel telescope in *One-step absorption at cut one*, §6, <https://github.com/AHartNtkn/CaTTExp/blob/6f45371bc1e04f69c0a88eeaf56f0877993ba75c/notes/conjectures/outbox/invertibility-cores-exactness-r6-absorption.md>. That computation uses only the kernel constructor. Its target projects equivalently by the case $W=X$, so $c_X$ follows too.
