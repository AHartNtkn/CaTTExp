# Marked gluing II. Relative completion and the clock

Keep the notation of Part I. There are two separate questions. Does the clock hold in $C$? Can one interpret it **over a derivation** while keeping $C$ as the home of the syntax?

## 1. The absolute test fails

Use the bit category $B$ from *Invertibility certificates*, round 3, “A bounded clock rules out every tower”, dropping the grading and all height bounds.
<https://github.com/AHartNtkn/CaTTExp/blob/7e1e5b6b91e22cbb0ec0182c3bd9721f772a3a6a/notes/conjectures/answered/invertibility-certificates-r3-2026-11-23.md>

Its objects are bits. A cell on a parallel boundary has any bit label bounded by both faces, unique with that boundary and label. Identities retain the label and all compositions take meet. An isomorphism in the strict sense forces equality of both face labels and the cell label, hence is an identity. Its discrete strict nerve is univalent at each level. The Gray multiplication takes join on pairs of faces, with unit 0. On generators the boundary inequalities follow from monotonicity, compatibility with subdivision from distributivity of join over meet. Associativity and the unit follow on triple and single faces. This gives the multiplication also for the inductive tensor by its comparison to strict Gray (or evaluate on pairs of labelled cubes).

Use the regular action in the oriented category of higher categories, in the slot making word multiplication precomposition. In detail curry multiplication with variable first and parameter last, so the map at $a$ is $z\mapsto z a$ in diagrammatic order. The action preserves all the indicated composites by associativity. Evaluation at 0 retracts it. Put $s=0$, $t=x=1$, take $u,v$ the zero-labelled arrows between the bits and $f$ the zero-labelled 2-cell on the identity of 1. Then $u;v$ is the identity of 0, action by 1 makes the other three tests identities, and the single prefix 0 satisfies the recurrence strictly. The conclusion retracts to $f$, which is not an equivalence. Thus even the ambient endomorphism example fails. Absolute $Q$ validates all the rules by the assumed soundness, but loses the required reflection in general.

## 2. A factorization system

Write $L$ for the $\infty$-surjections of ORW, i.e. existence of lifts up to homotopy against every globe boundary. Write $R=L^\perp$ with **contractible** diagonal spaces. The following facts explain the choice of displayed objects.

* There is an accessible orthogonal factorization $(L,R)$. Both classes are stable under pullback.
* $L$ is preserved by cartesian product and Gray tensor on either side. Hence $R$ is preserved by the corresponding internal homs in the result variable.
* $p:A\to B$ is in $R$ just when a reversal tower in any iterated hom of $A$ whose entire image consists of equivalences in $B$ has an equivalence as root. Only the entries of the tower are tested, with its ambient boundary fixed.

Here are details. Use ORW §5, in particular Corollary 5.5, Lemmas 5.20, 5.27–28, Proposition 5.29 and Lemma 5.38 through Corollary 5.40.
<https://arxiv.org/abs/2603.11005>

Generate an orthogonal system by the collapse $E\to *$ of the free walking reversal tower and all its suspensions. Both orientations of the two cancellations work, by reversing a localized triangle in the two-stage calculation and iterating the suspension pushouts. The collapse is localization at all its positive generators. Thus the induced map of mapping spaces is mono with image exactly the diagrams of equivalences. On suspending, apply the same assertion in a fixed hom, then vary the poles. This gives the right-hand lifting test above, since one can start at **every** subtree. The generating maps are $\infty$-surjections. Their left saturation stays in $L$ by Corollary 5.5, including folds needed for uniqueness (the generators are epimorphisms, so their folds are equivalences). Equivalently use the accessible orthogonal small object argument in the presentable category $C$. Pullback stability of $L$ follows by pulling back the matching tests. It has the cancellation $u,vu\in L\Rightarrow v\in L$ by lifting the two objects up to equivalence and repeating on their homs, inductively through each finite test.

To see that the generated left class exhausts $L$, a map in $L$ passing the tower test reflects equivalences. Lift the free reversal tree on an equivalence in the target starting with the given cell, with all entries mapping to equivalences, by successive boundary lifting. Now restriction to equivalence groupoids at every pair of ends, including the object space, is surjective on components and recursively so on path spaces by reflection and $L$. It is an equivalence of spaces. This proves equivalence on globes and hence equivalence. Apply this to the second factor of any map in $L$, using cancellation. This proves the assertions on factorization. In particular a map with coinductively complete **domain** is right, regardless of target.

For Gray stability it suffices by colimits and saturation to tensor a generating collapse with a globe. The result is a $Q$-equivalence by monoidality of completion (Campion, §§1, 3).
<https://arxiv.org/abs/2311.00205>

Its target is a tensor of globes of finite height, hence complete. A $Q$-equivalence with complete target is in $L$ by Proposition 5.29. For cartesian products one can just use pullback. The internal hom assertions now follow by adjunction. In particular right maps are closed under weighted limits of diagrams of right maps by the end formula. We use here that the right class is closed under limits in the arrow category, composition, and cancellation $v,vu\in R\Rightarrow u\in R$.

For a base $B$ use the reflective presentable category of right maps to $B$. Reflection is factorization over $B$, has unit in $L$, and commutes with every change of base by stability and uniqueness. This is the localization used below.

## 3. The clock relative to syntax

Take the oriented category $E_D$ presented by a syntactic context, allowing parameters. Its local equivalences are exactly the marks up to representation. We first need the following strengthening **in this base**.

> For any based hom $m$-cell $q$ at $y:a\to b$, $m\ge2$, if $tq$ is marked, every prefix $wq$ of the finite clock is marked. Based means both boundaries are the iterated identity on $y$.

Here and below the assertion about semantic entries means equivalence. All the data can be represented by terms with the displayed faces and evidenced comparisons by Part I. In particular one can choose the finitely many words once, build their composites and lift the recurrence at these faces.

To see the strengthening use the unmarked lax limit of the constant diagram at $b$ indexed by the $(m-2)$-disk $K$. At $a$ its cone hom is the lax diagram hom on $K$ in $E_D(a,b)$, with the parameter on the side given by the cone convention. The comparison to cones is an equivalence there. Indeed a cone or a relative cone cell on this finite free index has representatives by successive boundary lifting. The lift and comparison rules give relative surjectivity at each boundary (insert the given endpoint comparisons and cancel them). A cell whose projection is an equivalence is marked by lifting that marked cell and using the inverse comparison and UP-inv. This gives the equivalence test of Part I. Equivalently work throughout with the cone operations on actual terms.

Use the constant cone $Y$ at $y$. Make a 2-cell on $1_Y$ by assigning identities on all proper index faces and $q$ on the mixed top generator. In the strict Gray grid $K\otimes D^2$ (or the reversed order), both top boundaries after collapsing the constant sides are iterated identities. In a weak labelling use the identity and composition pads from those sides. To detail this construction, start with the entire constant grid at $y$ and omit just the mixed top atom. The two pastes bounding the omitted atom are canonically identified with iterated units by the constant grid coming from the point. Transport $q$ between them. The grid is free on the face pairs with these attaching pastes, so this is the entire extension problem. It gives a term by the finite cone lift with the two identity faces fixed. This construction commutes with precomposition at $a$ up to the structural comparisons, by the cone action and the unit comparisons. In particular no interchange of two parameter slots is required.

A positive cell of the lax diagram hom is an equivalence exactly when its top-parameter entries on **all** index generators are equivalences. Necessity is absorption. For sufficiency one may split the parameter into its two successive inverse tests and solve for the inverse diagram on the index skeleton. At a new generator the boundary mates are fixed, and its remaining square asks for the inverse of the top comparison after conjugation by the previously inverted faces. The two cancellation extensions are the corresponding cancellation pastes. Equivalently use the generator test for the Gray internal hom in the proof of (4) of *Lax straightening, all functors*, Response 2.
<https://github.com/AHartNtkn/CaTTExp/blob/7e1e5b6b91e22cbb0ec0182c3bd9721f772a3a6a/notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md>

Consequently $t$ applied to the packaged 2-cell is marked by UP-inv and the cone comparison. Apply the original finite clock at this new codomain, then project the mixed top and remove the pads. This proves the strengthening. The packaging uses former 2 alone in addition to the core. It does not require any rule declaring an arbitrary diagram of towers invertible.

Now let an oriented interpretation project to $E_D$ with right maps on homs. Suppose the clock premises hold upstairs as equivalences and project to the indicated syntactic clock. Its conclusion holds upstairs. The point to check is that the **whole** tower, including the new cancellations, projects to equivalences.

Use the split calculation in *Invertibility certificates*, round 3, “One clock letter pays for one reversal step”, linked in §1. We recall the construction to distinguish the finite and infinite parts. For any based $q$ with $tq$ invertible, the strip of $u,v$ on $q$ gives

$$
             sq\xrightarrow{D'}c\xrightarrow{E'}sq
$$

with $c,tD',tE'$ invertible and $D';E'\simeq1$. Indeed the middle is $tq$ whiskered by the two sides. The composite tile comes from $u;v$, the two $t$-tiles from $tu,tv$, which are equivalences by the two composite tests. Conjugate along the equivalence $u_y;v_y\simeq 1$ and its successive unit cancellations, then correct the return tile by the inverse of the composite. This uses only actual equivalences. Whiskering the result by left and right inverses of $c$ gives cancellations for $sq$, each a split contraction

$$
 A:z\to 0_m,\qquad B:0_m\to z,\qquad A;B\simeq1_z,\qquad tA,tB\text{ invertible},
$$

where $0_m$ is the iterated unit. For such a pair the defect $d=B;A$ is based one dimension higher with $td$ invertible. Split $sd$ as above. If $h$ is a left inverse of its middle, the candidates for $sA$ are $h;(sB)$ and $sB$. The first law contracts $h;(sd)$ by a new split contraction, the other is already an equivalence. Prefix comparisons act by paths of whole disks (conjugate successively in the fixed homs), so one transports the whole candidate-and-laws package over those paths. Iterating gives an actual free tree in the inductive hom.

In the projection, for **each** split pair, $w(B;A)$ is an equivalence by the strengthened clock at $d$. Also $w(A;B)$ is an equivalence. Thus both prefixed legs project to equivalences. The root projects to one by the original rule. Every child is now accounted for, and the opposite candidates project to equivalences as well by their laws. Choose the ordinary towers of the already invertible children using genuine equivalences. This proves the right-map test, including after transport. It explains why merely observing that the root is marked downstairs would not justify a relative completion argument.
