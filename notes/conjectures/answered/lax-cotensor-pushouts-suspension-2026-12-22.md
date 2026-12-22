# The suspension square reduced to naturality in dimensions one and two

**Convention.** As in `lax-cotensor-pushouts-followup-2026-12-22.md`, we use ordinary CaTT in each fixed hom and directed Gray composition across objects. The distinction affects which pastes have structural comparisons.

This note uses the groupoid $G_W$ of **marked** paths modulo marked 2-cells from `lax-cotensor-pushouts-change-2026-12-22.md`. In particular, an isomorphism of two maps in this groupoid is an actual term with the judgment required by the question.

## Result and conventions

Write $K=D^j$, $T=I\otimes K$, $B=C_KY$, $S=C_{j+1}Y$, $Q=C_TY$, $D=C_EY$ and $V=C_{E\otimes K}Y$. Put $P=Q\times^h_V D$, with projections $\pi_Q,\pi_D$. Let $u:S\to P$ be the comparison. Use coherent index marks. The following results separate the roles of the hypotheses.

1. **Without extra marks** the comparison has a left inverse up to a marked cell, for all $j$. It therefore remains only to solve the existence half of the cone rule in §6 of the first analysis.
2. For the **canonical** probe comparison of rule 4, the existence half at $W$ follows from two local comparisons, (1) of the companion note at $W$ and (D) in §5. The former uses **both inputs marked 1-cells**. The latter tests the action on the comparison for a constant diagram. At $W=P$ it gives the other inverse law.
3. A restricted use of the marked-positive-factor clause suffices for these two tests, by §6. The general proof in `lax-cotensor-pushouts-gluing-2026-12-22.md` uses the full clause and dispenses with the probe assumption.

We specify the canonical probe map below. If rule 4 is read as an abstract equivalence between two objects with no requirement on the comparison that exhibits it, the assertion used in part 2 is an additional hypothesis. No inference from an arbitrary object equivalence to invertibility of a given map is valid. All the comparisons of restrictions here use the square witness obtained by restricting the universal cone and pasting the map comparisons, without an extra automorphism.

## 1. A split injection before using the probe comparison

Let $q:T\to D^{j+1}$ be the quotient. Let $s:D^{j+1}\to T$ select the top cylinder atom. Then $qs=1$ in strict shapes. Indeed $q$ sends the atom to the top globe generator and a map out of a globe is determined by the image of that generator. In particular the two paths in the square for $j=1$ are the **composites** around the square. There is no claim that $s$ includes a subcomputad.

Set $v=s^*\pi_Q$. The marked map comparison for $u$ at the $Q$ vertex gives $\pi_Q u\simeq q^*$. Also $s^*q^*\simeq1_S$. To check the latter, start with the map comparison for $s^*$ whiskered by $q^*$. Restrict the map comparison for $q^*$ to the chosen globe. This uses only the action of **pasting within one hom** on a componentwise marked change of diagrams, as in §2. Its resulting cone is the universal globe cone up to a marked change, since the strict composite is the identity. Lift with prescribed endpoints. Thus
$$
                            vu\simeq1_S .
$$
There is no application of an unmarked universal cone to an arbitrary marked path here. Given $uv'\simeq1_P$ for some $v'$, the two whiskerings of these laws identify $v$ and $v'$ by a marked cell. In particular one can use $v$ for both laws.

The argument also works in Q1 whenever either structural map $K_i\to K$ has a strict section of shapes. Use the corresponding projection and section in the same formula for $v$. Restriction of the map comparison along that section is ordinary prism substitution, as in §3 of the gluing note before the evaluation argument. No assumption on a section of the overlap inclusion is involved.

## 2. The single-hom calculations used below

In a fixed hom $\mathcal K(W,Y)$ the diagrams and prisms in this proof are ordinary weak categorical data. We record the precise transport facts needed to avoid importing any mixed marking principle.

* A change of a $K$-diagram is a diagram on $I\otimes K$ with all interval prisms marked. Pasting such changes, restricting to a face or a composite cell, and reversing them can be done with marked comparisons. In particular a change with one end fixed can be extended across a presentation by more generators, supplying the unknown opposite generators and their marked prisms.
* An arrow between $K$-diagrams is a diagram on $T$, without marks. A marked change of this whole diagram with end changes $p_0,p_1$ gives a componentwise marked 2-transfor between the two arrows pasted with the $p_i$ on the appropriate sides. The comparison is on the two **parallel pastes**. One cannot simply ignore the changes of the ends.
* Suppose the two end $K$-diagrams of such an arrow have been identified by given marked changes with constant diagrams at $x_0,x_1$. Then there is a $(j+1)$-cell with those object ends whose restriction along $q$ recovers the arrow up to a marked change inducing the specified changes on its ends, up to marked comparisons.

Here are details of the justification. Useful inputs are the ordinary CaTT relative coherence theorem for strong Steiner contexts and the independent-top proof for adjoining marked prisms in *Base-fixing equivalence of Gray cocone decorations*, §§1–2.

<https://github.com/AHartNtkn/CaTTExp/blob/b76a0d6b82bda64d03e43520f56755645ca27f56/notes/conjectures/answered/gray-catt-base-fixing-decorations-analysis-2026-12-22.md>

<https://github.com/AHartNtkn/CaTTExp/blob/b76a0d6b82bda64d03e43520f56755645ca27f56/notes/limits-free-soundness.md>

Work over a **generic** ordinary diagram, before substituting the actual terms. For a cylinder on a globe, a product of globes, or a face subcomplex, adjoining a second end and a marked prism over each atom in face order gives a presentation whose collapse to the strict first diagram lifts every disk at prescribed faces. One way to see this is to add formal inverse candidates and cancellation cells recursively on the marked prisms. Selecting either face of a disk with top so decorated is a trivial cofibration in the ordinary weak-category presentation, by lifting the equivalence and then the two independent inverse packages. At an atom with previously changed boundary compare the two attaching faces before adjoining the prism. After collapse of the lower changes, with **both** endpoint atoms present, the target is the lower complex with the last atom doubled. Doubling a last atom keeps the strong Steiner order. The two attaching faces reduce to the two atoms by the interval augmentation. The comparison of the two spans attaching the marked disk therefore reduces to the elementary decorated disk inclusion. This is exactly the two-top argument of the first reference, with only one native hom. Gluing the cellular inclusions and using rigidity of the strict target gives the prescribed-face lifting assertion. The same argument works for just the end faces of $T$, followed by the transversal atoms one at a time.

There is an important additional check on the marks of the extracted terms. The ordinary generators in this argument survive as atoms under collapse, including each of the two copies before identification. The prisms and the entire inverse forests over them are marked. A positive-dimensional term whose strict image is an identity is marked here. Indeed a top-dimensional composite with zero top chain only uses top entries of zero chain, by positivity. Induct on the term. A structural coherence is marked, and the operation case is pasting of the marked top inputs with lower whiskers in a **single hom**. There is no tensor atom with two positive factors from distinct homs. Each finite forest fragment used in a term is supplied by the destructors of rule 3. Thus this extraction does not turn a semantic inverse tower in an arbitrary hom into a mark.

For example to extend a given change on a subcomplex, start with the whole first diagram and only the prescribed second face and its prisms. The collapse has the lifting assertion just proved. For each remaining atom lift the same strict atom at its new boundary and then the identity at the resulting prism boundary. The latter is marked by the check above. To paste, or to convert a square of diagrams to a comparison of parallel pastes, use the same construction on the generic diagram with the given marked changes adjoined. After collapse the two pastes are the same arrow and the requested top components are identities. This also proves the assertion for reverse changes. Relative pastes of a marked comparison with other cells can be constructed by the same argument over the generic pasted string of diagrams, using the product of the string with the globe. Restriction to a composite uses the prism over that composite, with its boundary constructed first.

For the third fact first extend the prescribed end changes this way. Now substitute the literal chosen constant diagrams into the two ends of the new cylinder. The only independent remaining generators besides $x_0,x_1$ are the transversal atoms $i\otimes z$ with $i$ the interval edge. Under the collapse they are the suspended atoms, with the faces of the suspension (use the sign convention of $q$). This is an ordinary globe presentation with possibly padded attaching terms. Relative coherence applies to this presentation since its strict polygraph is the globe. Select the top cell. Compare its restriction with the given diagram by lifting identity prisms with the end components prescribed to be units. Only transversal variables and the two objects are free at this step. The degenerate end entries are terms, so no unmarked variable has been declared to have identity image. This proves the claimed relative form. The same reasoning compares brackets or substitutions with identical strict images in §1.

## 3. Folding a cylinder and its changes

Write $F$ for evaluation under the universal $K$-cone of $B$. It sends maps to $K$-diagrams, 1-cells to arrows of diagrams and 2-cells to 2-transfors. We need the following limited compatibility.

* It preserves the unit and binary composition of 1-cells up to componentwise marked comparisons. It commutes in the same sense with precomposition by a **map**.
* Given a componentwise marked end change, the prescribed-boundary lift gives a marked path $p$ in $B$, with a componentwise marked comparison of $F(p)$ to the given change. One can also lift its reverse separately. In using a reverse as the inverse of $p$ one must check the two cancellations. Pasting the two comparisons, using the first bullet, and lifting the two resulting marked 2-transfors gives those marked cancellations.

For the first bullet take the generic pasted pair in the first hom and the globe in the second. On each globe face first make the comparisons at lower faces. With those inserted the two parallel pastes at the given face have identical strict Gray image by functoriality on the pasted pair. Both use the entire generic pair and the face globe. The coherence case over this pasting arity gives a marked comparison. For the unit use the arity of a map and the face globe, with the same check. For precomposition add the preceding map. This argument compares the operations on the universal legs. It never marks the individual directed crossings of the 1-cells with those legs.

For maps $a_i:W\to B$, an arrow $T_0:F(a_0)\to F(a_1)$ lifts to $f:a_0\to a_1$ by the cell rule. Keep its marked comparison. Suppose another such arrow, with different ends, is related by a marked change of the entire cylinder, and $p_i$ are lifts as in the second bullet of its end changes, with the specified comparisons. Then
$$
                         f;p_1\simeq p_0;f' .                     \tag{2}
$$
Indeed §2 gives the relative 2-transfor between the pastes. Insert the lift comparisons and the composition comparisons of $F$ to obtain the required 2-transfor with exact faces $F(f;p_1)$ and $F(p_0;f')$. Lift it with rule 2 and mark it by rule 3. This is a comparison between **arbitrary** arrows $f,f'$, not necessarily marked.

Use this also when a cylinder has given marked identifications of its ends with $F(a_i)$, first transporting the cylinder to those ends by §2. Two such transports with the same prescribed end identifications give (2) with identity verticals, by pasting one change with the reverse of the other and using their cancellations. This describes folding with specified ends. In particular:

* The canonical map $g:Q\to C_I B$ takes the universal cylinder, uses the two restriction maps $r_i:Q\to B$ as ends, transports by their map comparisons, lifts the arrow, and applies the map lift for $C_I$. Its end identifications are the map comparison of that last lift.
* Evaluated at any $W\to Q$, this represents the fold of the corresponding cylinder with those end identifications. This follows by prewhiskering the very same comparisons. A lift with a given comparison need not be definitionally the chosen lift. Equation (2) with fixed ends suffices.
* The usual reverse map $e:C_I B\to Q$ evaluates the universal arrow by $F$ and takes the cylinder map lift. There is a marked $ge\simeq1$. In fact at the universal arrow the map comparison of $e$ is a marked change of cylinders. Lift its two end changes after inserting the restriction comparisons. Apply (2) and then the prescribed-boundary lift for $C_I$. This supplies the stated law without claiming that evaluation sends arbitrary marked paths to componentwise marked changes.

Thus if rule 4 gives the canonical comparison in either direction as an equivalence, $g$ is an equivalence. In the reverse direction use $ge\simeq1$ and an inverse to $e$. No appeal to a cancellation law for arbitrary endomorphisms is involved.

## 4. The groupoid calculation

Assume (1) from the companion note and (D) below at the test apex $W$. Throughout this section use $G=G_W$. Postcomposition acts functorially, with the associativity and unit isomorphisms. For the structural isomorphisms naturality follows directly by the coherence case over the string of maps and a single positive cell. For **arbitrary marked** map comparisons we use (1). Thus $G(g)$ is fully faithful and essentially surjective, and $G(V)$ is identified up to equivalence with $G(B)^2$. For the latter, separate the two constant diagrams. The comparison to the binary product is an equivalence by concatenation of cones, and on the binary product the groupoid calculation is immediate from the lifts at dimensions 0, 1 and 2, since there are just vertex components. Denote the two components of the map out of $D$ by $d_i:D\to B$. They classify constant $K$-diagrams on the two selected vertices up to the map comparisons.

The components of $G(P)$ are precisely the isomorphism classes of triples
$$
       (a:W\to Q,\ z:W\to D,\ \gamma_i:r_i a\longrightarrow d_i z
                      \text{ in } G(B)).
$$
Indeed a pseudo cone has a third vertex with two marked legs. Compose one leg with the inverse of the other. Conversely take the third vertex equal to one of the images. A change of triples gives the two outside paths and the middle path obtained by conjugating by a leg. The two required edge squares are exactly equality in the marked-path groupoid of the middle object, using full faithfulness of the product identification. Lift this modification with prescribed endpoints. In the opposite direction the image of a marked path in $P$ is marked over both edges by the coherent index marking. This proves the statement about components, without asserting that the groupoid of the pullback is an ordinary iso-comma groupoid on automorphisms.

Replace $a$ by $ga$ and its two restrictions by the corresponding endpoints. This preserves and reflects isomorphism classes of triples. Indeed $G(g)$ is an equivalence, and its two endpoint comparisons are **natural on marked paths by (1)**. For $C_I B$ one has the following elementary calculation. An arrow $f:b_0\to b_1$ with end identifications $\gamma_i:b_i\to d_i z$ represents, over the same $z$, the arrow
$$
                 f^*=\gamma_0^{-1}\,;\, f\,;\,\gamma_1
                 :d_0z\longrightarrow d_1z.
$$
Use marked representatives for the $\gamma_i$. The square with verticals $\gamma_i$ is marked by reassociation and cancellation. The interval cell lift realizes it, with its prescribed endpoints up to marked 2-cells. In this description a point in $C_I B$ is read by its actual universal arrow, and conversely a raw arrow is represented by its map lift **with the endpoint identifications from its map comparison**. Omitting these identifications would change the calculation.

It remains to show that the triple just obtained is in the image of $u$. Evaluate $f^*$ by $F$. Its ends are $F(d_i z)$, with the specified marked changes to constant diagrams on the vertices of $z$. Apply §2, third fact. Obtain a globe cell and lift it to $w:W\to S$ with its map comparison. The two vertices supply the comparison $\pi_D u w\simeq z$ by the two-vertex lift. The cylinder of $\pi_Q u w$ is compared with $F(f^*)$ by the following chain of marked changes:

1. the $Q$-component of the comparison construction, **read as a cone comparison**,
2. the restriction of the globe map comparison along $q$,
3. the relative change constructed in §2.

For step 1 one must take care with the map lift into $P$. More precisely, first represent $uw$ by the **input pseudo cone** of that lift, prewhiskered by $w$. Its comparison already gives an isomorphism of triples. Its outside map is $q^*w$, so step 1 is exactly the map comparison defining $q^*$ whiskered by $w$. This avoids evaluating a possibly bad marked cell in $Q$.

Fold that chain by (2). On the two ends choose the lifts of the actual end changes of the chain, including the changes used in defining $g$. Their classes are the joining legs of the comparison triple followed by the changes induced on the two vertex maps. To make this identification precise, one can use the following convention for the last vertex change. The input map to $D$ is the endpoint restriction $z'$ of $w$. Choose the path $z'\to z$ by lifting the two vertex comparisons. Its images under $d_i$ must be compared with the lifts of the corresponding constant-diagram changes. This requires the compatibility in §5 below. With that identification, (2) gives a marked arrow square with exactly the required vertical classes. Lift in $C_I B$ to obtain the isomorphism of triples. Since replacing $a$ by $ga$ reflects the isomorphism classes, this proves the required surjectivity.

## 5. Checking the end identifications

We need one more explicitly identified square. First write the test for the degeneracy $d:Y\to B$, write
$$
                   E:F(d)\simeq \operatorname{const}(1_Y)
$$
for its map comparison. At $p:x\to y$ marked in $\mathcal K(W,Y)$ the requirement (D) is a componentwise marked 2-transfor
$$
             F(dp)\,;\, E_y \ \simeq\ E_x\,;\,\operatorname{const}(p).
$$
For the actual maps in §4 use the following precise version. Put $y_i:D\to Y$ for the vertex projections. Use the comparisons $E_i:F(d_i)\simeq\operatorname{const}(y_i)$ obtained from the two restriction comparisons, and require the displayed square for $d_i,E_i$ with $p:z'\to z$ in $G_W(D)$ represented by a marked path and $\operatorname{const}(y_i p)$ on the right. This formula is precisely what permits using $d p$ for the end lift in (2), with the given comparison. It concerns **only the comparison of the constant diagram**, not evaluation of arbitrary marked paths into $B$. With (D), the three changes of §4 at an end compose as follows. First use the defining lift comparison of the joining leg of $u$, whiskered by $w$. Next use (D) for the path $z'\to z$, using the vertex comparison of its prescribed lift. The result after $F$ is the change from the restricted end to the constant end of $z'$, the constant change on the selected vertex, and the reverse of the identification of the end of $f^*$ with that constant end. This is exactly the prescribed boundary of step 3 after steps 1 and 2. All cancellations here are between the chosen changes and their reverses in the single hom of diagrams of §2. This argument compares classes by (2) at fixed endpoints. It does not apply $F$ to an equality modulo marked 2-cells and assume it remains marked.

## 6. A sufficient marking test on two blocks

For this route to Q2 it suffices to use (F) of the gluing note on operations in the following generic calculations, with the resulting judgments stable under substitution.

* Use an interval followed by an interval for (1).
* Use an interval followed by $I\otimes D^r$ for $0\le r\le j$ for (D).

In both cases the first interval's edge is marked and so are the transversal entries of the second diagram. This is a restriction on the **instances** of the clause, without any claim of strict logical weakness. Its soundness follows from that of (F).

For (1) take the crossing. For (D) form the square of diagrams with shape
$$
                       I\otimes I\otimes K
$$
using the parameter path $p$ first and the comparison $E_i$ second. Work on the face globe of each $z$ of $K$. The two adjacent homs are the parameter interval and the ordinary cylinder of that globe. Both and their tensor are strong Steiner, so the free two-block lifting of §1 of the gluing note applies directly by HSS. On the two parameter ends take the prewhiskered comparisons. On the two comparison ends take the actions of the parameter on the end diagrams. Lift the strict square generator over $z$ at the faces already supplied. Its strict top chain consists of the parameter edge times the comparison prism over $z$. The top-chain test there gives the mark even for a lift containing structural units or previously formed composite-hom operations.

The action on the first end is identified with $F(d_i p)$ by the associativity comparison over a parameter interval, a map and the face globe, as in §3. On the other end the action on the constant diagram is identified with the constant change on $y_i p$. To see this, substitute the collapse of the face globe to a point. Before substituting the actual parameter and vertex map, the two resulting pastes agree strictly in the generic interval followed by a map. Their comparisons are structural, or equivalently identity lifts there, with at most one positive nonstructural slot. Thus these identifications do not require any further instance on two positive factors.

Finally convert the square to a 2-transfor between the two boundary pastes in one hom. On the ordinary square times the face globe, lift the square cell at the prescribed pasted boundaries. In degree $|z|+2$ only the square over $z$ occurs, already marked. This gives (D).

The left inverse in §1 and the reduction in §§2–5 need none of the extra instances in this section. To use the reduction at the pseudo pullback apex under the original rules one still needs (1) and (D) there, or a replacement for those steps. A directed square does not certify the required mark.
