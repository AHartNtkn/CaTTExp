# Low cuts via transport and closure under colimits

**Conditional theorem.** In any interpretation of items 1–7 satisfying (T), (B), (D) and (F) of §2, the **specific finite initial algebra** of the question is sound and has the lifting rule for every low cut. For cut one the tensor condition in (B) can be omitted. The finite descent argument in §§3–5 is separate from the external completion in §6. No density statement about the ordinary globes is assumed.

Use $L_d(h)$ for the assertion that $h:W\to Y$ inverts the positive cells through dimension $d$, with all the groupoid parameters of the question. Put $L_0(h)=\mathrm{true}$. All the classes $L_d$ are closed under precomposition.

## 1. Transport on one globe

For a cocartesian fibration $p:E\to Y$ and a globe
$$
 c:G\times D^j\to Y,\qquad j\geq 1,
$$
write $a,b:G\to Y$ for its poles. There is a transport map over $G$
$$
 t_c:E_a\times D^{j-1}\longrightarrow E_b,\qquad E_a=G\times_{a,Y}E .
$$
For $j=1$ this is the ordinary change of fibre. For arbitrary $j$ use the quotient to $G\times\Sigma D^{j-1}$ of
$$
 (G\otimes D^{j-1})\otimes I.
$$
Pull the fibration back to that cylinder. Its restrictions at the two ends are pulled back from $G$ and the graph transition is a map over $G\times D^{j-1}$ between these two pullbacks. Forgetting the redundant $D^{j-1}$ coordinate of the target gives the claimed formula. There is a product in the source because the two end families are pullbacks. For a preserving map of fibrations the corresponding square of transports commutes up to an invertible comparison, by the graph rule for maps. This construction only uses the hypotheses of round five.

Here and below, when $e:G\to E$ is over $a$, write $t_c(e)$ for the composite from $G\times D^{j-1}$ to $E$, using the section of $E_a$ defined by $e$.

## 2. Explicit sufficient hypotheses

The following are extra hypotheses on an interpretation. The external size conditions in (D) and (F) are unnecessary for the finite colimit result in §4.

* **(T) Transport tests.** For each $a:G\to Y$ with $G$ groupoidal there is a cocartesian fibration $p:E\to Y$, a full restriction $U\hookrightarrow E$ on a point predicate, and $e:G\to U$ over $a$. Transport along equivalences preserves the predicate. For every $c$ with source pole $a$ require the following implications.
  * If $j=1$ and $t_c(e)$ lands in $U$, then $c$ is invertible.
  * If $j>1$ and $t_c(e)$ is an invertible $(j-1)$-cell in $E$, then $c$ is invertible.
* **(B) Boundary test.** For $r\geq1$ a diagram $K\otimes D^r\to Y$ satisfies $L_r$ if it does on $K\otimes\partial D^r$ and its principal $r$-cells at groupoidal points of $K$ are invertible. Here $K$ is arbitrary. The test is only about cells in the tensor through degree $r$. Use fullness in the usual sense that the hom comparison at specified endpoints in a full restriction is an equivalence, also with parameters. If fullness is specified only by the point-test rule, include this hom property in (B). Use the fixed-boundary globe calculation of the question in the recursive hom criterion.
* **(D) Presentations.** The underlying $(\infty,1)$-category has small colimits and a small full dense subcategory $\mathcal D$, in the sense that $W$ is the colimit of the domains over $\mathcal D/W$, naturally in $W$. The relevant mapping spaces are small.
* **(F) Filtered closure.** For each $Y,d$, $L_d$ is closed under small filtered colimits in the slice over $Y$. A sufficient condition is that the tests can be made with a collection of compact shapes $G\times D^j$. Indeed a map from a compact shape factors through a stage up to a path. Alternatively one can replace (F) by the graph rule's object and preserving-map descent for all small pseudo colimits, with the point test of item 4. The proof in §4 then works directly for those colimits.

(T) is motivated by the ordinary representable fibration. In the intended ambient take the family of outgoing lax slices of $a(g)$, with the source parameter in $G$, and take $U$ on equivalence arrows. Start with the identity arrows. Under representable straightening the action is postcomposition, so evaluating the action of $c$ on the identities returns its crossing hom diagram. A positive cell of that diagram is vertical over the fixed poles. Invertibility in the total category implies invertibility with these fixed parameters by the collapse calculation in the fibre. This explains both tests. The ambient input here is representable straightening and the suspension description of the hom, as in Gepner–Heine, arXiv:2607.18418, §§2.2 and 4.3. **(T) does not ask for a classifier of all fibrations.** For (B), in a model with tensor generation by pairs of globes the assertion follows by counting dimensions. A generator meeting the top atom of the right factor has dimension at most $r$ only at a vertex of the first factor. The other generators are on the boundary. This uses generation up to composition, whiskering and equivalences, including the stated parameter tests.

(D) allows probes carrying additional structure. For instance small dense generators in a presentable category need not be its undecorated globes. No preservation of images or creation of initial algebras by an underlying category functor occurs in the following argument.

## 3. Restricting a testing fibration

Work by induction on $d\geq1$. Assume the low lifting rule at $r=d-1$ for all objects, using the identity for $r=0$. Fix one test (T) and put
$$
 R=U_{\{1,\ldots,r\}}\hookrightarrow U\hookrightarrow E .
$$
Thus a diagram lands in $R$ exactly when its points are in $U$ and it passes $L_r$ in $E$. For the second test one can use $E$ in place of $U$ since a mono reflects invertibility by collapse. The section $e$ lands in $R$.

**Restriction lemma.** If $h:W\to Y$ passes $L_d$, then
$$
 W\times_Y R \longrightarrow W\times_Y E
$$
is a preserving map between cocartesian fibrations over $W$.

Here are details of the comma test. Use the lifts of the right hand side. The task is to restrict them to the left. A mono gives uniqueness of all such restrictions, including the paths. At hom depth $j$ fix a boundary in the left total object with arbitrary parameter $T$. The relative objects are computed by $[D^j,-]$ with that boundary fixed over $T$, as in the low-cut reduction. This follows by successive use of the quotient of $I\otimes D^j$ under the boundary to $D^{j+1}$, also after tensoring by a test parameter.

At depth $r>0$ identify the relative hom map of the inclusion as follows. A family in the right hand side gives a diagram $K\otimes D^r\to E$ with boundary in $R$. Restrict the right relative hom object to the full subobject on principal $r$-cells invertible in $E$. On this restriction (B) gives the lift to $R$. Conversely all the principal cells from $R$ are invertible. Thus at this depth one must use a **full restriction on points**, which need not be the entire relative hom object. At depth zero when $r=0$ use $U$ itself.

In particular all hom levels *above* $r$ are unchanged. At each $0\leq j\leq r$ the image in the corresponding relative hom of $Y$ of every base arrow to be lifted is invertible at groupoidal points. This is exactly $L_d(h)$ in dimension $j+1$, by collapse under the prescribed boundary. Project a chosen universal lift in the pullback to the relative hom of $E$. It is universal over an equivalence, hence invertible there. Indeed one can lift the inverse and use composition and uniqueness of universal lifts in both orders. This applies also for cartesian lifts.

To restrict the entire lift operation, use its universal parameter $K$, the appropriate pseudo comma object for the smaller total. The projected lift in the relative hom of $E$ is a **pseudo** arrow family, so item 6 identifies it with the constant family at its given end. The identification is relative over the parameter since the family there is constant. The given end is in the relative hom of $R$, hence the whole projected family lifts. Combining with the unchanged $W$ data gives the lift operation on the smaller total. This argument uses the projection to $E$. The lift in the pullback over $W$ itself need not be invertible.

For clarity, the noninvertible counit in the cocartesian variance also restricts. Project its universal pseudo square to the relative hom of $E$. The edge given by the chosen lift is invertible uniformly as just proved. The edge comparing the two input objects is invertible by the invertible unit and triangle. The original arrow opposite the lift is already in the restricted hom. A pseudo square with these two adjacent equivalence edges is equivalent as a diagram to the square obtained from the original arrow by repeating its source and using the arrow on both outgoing routes to the final vertex. To see this, work in the cartesian functor object of the parameter. The two equivalences identify the three vertices at their common corner and the invertible square filler then identifies the two remaining arrows. The space of a further arrow together with an identification to a specified arrow is contractible. Equivalently use the presentation of the commuting square by two triangles with common diagonal. Thus the entire projected square lifts, including its parameter, and one combines it again with the unchanged base diagram. In the cartesian variance repeat the target instead and use the pseudo unit. The invertible comparisons and the triangle restrict by monicity. Finally whiskering preserves universality because the chosen lifts are restrictions of those on the larger total, and universal cells are their equivalence closures. This proves the lemma using the bare criterion.

## 4. Finite pseudo colimits

**Claim.** Under (T), (B) and the preceding inductive hypothesis, $L_d$ is closed under finite pseudo colimits over $Y$.

Take first a graph colimit $W$ with legs $W_i$, and $h:W\to Y$ passing on every piece. For any test from §2 use the restriction lemma on the pieces. The restricted fibrations $W_i\times_Y R$ agree on the overlaps by pullback. Their inclusions into $W_i\times_Y E$ are preserving, with invertible comparisons. Item 7 gives a fibration $P\to W$ and a preserving map
$$
 u:P\longrightarrow W\times_Y E
$$
restricting to those inclusions. This uses the last reading in item 7 on cocartesian maps also at a pseudo presentation.

It is important that we do **not** yet have a map to $R$ on all of $P$. We need only its restriction at groupoidal parameters. At a generic point $z:H\to W$ put $B_z=H\times_Y E$, $R_z=H\times_Y R$ and $P_z=H\times_W P$. Test that both projections
$$
 P_z\longleftarrow P_z\times_{B_z}R_z\longrightarrow R_z
$$
are equivalences. These are the two relative $(-2)$ tests of item 4. On each piece they hold by monicity of $R\to E$ and the prescribed restriction of $u$. The full restriction of $W$ on their conjunction therefore receives every leg. The legs glue into that mono by uniqueness of the paths over $W$. Thus the full restriction is all of $W$. We have the equivalence over $B_z$ for every $z$, with its parameter. No choice of lifts at separate global points is involved.

Now take a $d$-globe of $W$ with parameter $G$ and poles $x,y$. Use the test for $a=h x$. At $x$ the section $e$ lifts through $u$ by the fibre identification at $x$, since $e$ lands in $R$. Transport this section along the globe in $P$. By §1 and preservation, its image is $t_c(e)$ for the image globe $c$ in $Y$. The fibre identification at $y$ shows that this whole $G\times D^{d-1}$ diagram in $E$ factors through $R$. For $d=1$ this gives membership in $U$. For $d>1$ it gives invertibility in degree $d-1$. In either case (T) gives invertibility of $c$. Lower levels pass because the $L_r$ lifting rule identifies the passing legs with maps into a mono, and these glue over a pseudo colimit. This proves the claim for graphs. Finite pseudo colimits follow by finite coproducts and pushouts, or by attaching the finitely many simplices of a finite indexing simplicial set.

## 5. The first boundary test follows by graph descent

For $r=1$ the tensor assertion of (B) follows from (T) in dimension one and fullness on homs over parameters. This gives a useful distinction between the first step and the higher ones.

Suppose $h:K\otimes I\to Y$ has passing ends $h_0,h_1$ for $L_1$ and its components at groupoidal points of $K$ are invertible. Repeat §4 with $W=K\otimes I$, this time using the **lax** graph presentation $1_K$. Use $R=U$. There are two extra checks.

1. The transition of the large fibration sends the small source into the small target. Indeed at a groupoidal point of the small source its action in $E$ is transport along the corresponding component of $h$, which is invertible. This follows by restricting the cylinder along that point. Membership in $U$ is preserved by this transport, and item 4 now gives the entire map. It need not be preserving. The two inclusions give a cocartesian map of families since they are preserving by §3 and the comparison with this transition is invertible. This is exactly the variance of the two map conditions of the graph rule.
2. The full restriction $W'\to W$ given by the two fibre tests in §4 contains the two end diagrams $K\to W$. To lift the lax comparison, use fullness at these two $K$-parametrised endpoints. Explicitly the map of fibred homs over $K$ is an equivalence, so the section given by the tautological $K\otimes I$ lifts. Hence the identity of $W$ factors through $W'$. This step avoids assuming that all points of a Gray cylinder are supplied by the two ends.

The remainder of §4 at $d=1$ gives $L_1(h)$. In particular **the first low-cut algebra** needs only the one-dimensional transport tests, parameterised fullness and the external completion step below. Generation by tensor atoms can be left out entirely in that case. For the general induction the boundary hypothesis at $r$ is used for the signature of cut $r$ and for the restricted homs at cut $r+1$.

## 6. From closure to soundness of the finite term

With (D) and (F), the finite pseudo colimit claim of §4 extends to all small colimits. A small indexing simplicial set is the filtered union of its finite simplicial subsets. A colimit over it is the filtered colimit of the colimits over those subsets. Indeed mapping to any target gives the compatible spaces of cones, since both a cone and its higher identifications are specified on the simplices with their common faces. This computation also takes place in the slice.

Let $\mathcal J\subseteq\mathcal D/Y$ be the full subcategory on the passing maps. Form in the slice
$$
 q:Q\to Y,\qquad
 (Q,q)=\operatorname*{colim}_{(D,f)\in\mathcal J}(D,f).
$$
Then $q$ passes. It is terminal among passing maps. In detail, for each passing $h:W\to Y$, the presentation by $\mathcal D/W$ maps into $\mathcal J$ by postcomposition. The colimit cocone induces $s_h:h\to q$ naturally in $h$ in the slice. This is a natural transformation from the inclusion of passing maps to the constant diagram at $q$, since postcomposition composes the indexing functors and preserves their domain diagrams. At the objects of $\mathcal J$ these maps are exactly the structure maps, by the final identity object of $\mathcal D/D$. Consequently $s_q$ is homotopic to the identity by the colimit property, including the compatibility on the whole indexing diagram. Naturality on the mapping space from $h$ to $q$ now contracts that space to $s_h$, since it identifies $s_q\circ(-)$ with the constant $s_h$. For a map failing the test the lift space is empty by precomposition. Thus $q$ is monic with the lifting rule. This argument uses density of $\mathcal D$ only in the external proof.

The object $Q$ models the specified low-cut signature. The evaluation passes since it factors through the sound ordinary globe image stipulated in the question. Hence it lifts, and the kernel pair contracts by monicity. For the boundary operation put $K=B_q^0$. The tautological $K\otimes D^d\to Y$ passes by (B), since on the boundary it factors through $Q$ and at the parameter points its principal cell is invertible. Lift to $Q$ and transport its boundary to the supplied one by monicity. These are all the fields. Initiality at the invertible level alone now gives a map of the initial carrier to $Q$ over $Y$. Thus the initial carrier is sound, and the low-cut reduction in the question gives its lifting rule. This completes the induction. The term is the finite one in the question, with no reference to $\mathcal D$ in its syntax.

## 7. Scope

This gives an obstruction to low-cut countermodels among interpretations admitting transport tests, boundary generation, small dense presentations and filtered closure. For $d=1$ the finite closure proof already applies with no smaller core construction, and (B) is only used there for fullness. The argument does not supply (D) or (F) from finite initiality. In particular a class of diagrams closed under the finite colimits exhibited in §4 need not have a specified colimit of all its small probes by any of the stated rules. I have also kept (T) and (B) explicit to avoid importing ambient straightening and tensor generation into arbitrary structures. The proof needs a *lower* cut on $U$ to test dimension $d$. For a high cut the analogous induction would need control of the unbounded tail and the lower boundary cells need not be invertible. The argument gives no high-cut lifting rule.
