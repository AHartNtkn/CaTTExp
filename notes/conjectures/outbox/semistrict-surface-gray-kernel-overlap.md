# Two orders of a shared boundary

This argument uses the variable rule. There are two obstructions without unit equations.

* $A,I_a,I_c$ with $0<a<c$.
* $I_a,I_b,I_c$ with $0<a<b<c=b+1$.

Write $d=c+1$, $n=d+1$. The failing type is in dimension $n+2$. The argument uses the mixed exchange at the highest common cut, even in the second example. The second example also uses the ordinary equal-height exchange there.

**Convention on (ii).** I use the displayed axiom on an application $\operatorname{coh}_{P,w\to w'}[\sigma]$ for the accepted pair, with a well-typed tuple in the theory in which the application is formed. In particular one application below has a tuple typed by conversion. All instances of (i) needed below, and all substitutions used to generate further equalities from equality proofs, can be taken kernel-typed. If (ii) *itself* is restricted to kernel-typed tuples, the last argument does not establish these two negative rows for that restriction. This is separate from allowing arbitrary ill-typed substitutions, which we never do.

## 1. Two contexts

Juxtaposition in a formula with a specified cut means binary composition there. Write $s_l,t_l$ for faces. Take independent $d$-globes $u,v$, replacing each top by a parallel pair $u_0,u_1$ and $v_0,v_1$. They are put in consecutive positions along cut $a$ as detailed below. All lower faces within a globe are the ordinary distinct globe faces, subject only to the specified gluing. Write $u^-,u^+$ for their common $c$-ends, and similarly for $v$. Call the resulting globular context before adding changes $G$.

**Associative case.** Insert another globe $g$ of dimension **$c$** between the two at cut $a$. Adjoin the two $n$-variables
\[
 X:u_0 *_a g\longrightarrow u_1 *_a g,\qquad
 Y:g *_a v_0\longrightarrow g *_a v_1 .
\]
The following are two pairs of rows in execution order, each pair to be composed at $c$:
\[
 H=(X *_a v^-,\ u^+ *_a Y),\qquad
 K=(u^- *_a Y,\ X *_a v^+).
\]
The intermediate $c$-faces agree by A, as do the two outer $c$-faces across the orders. These are ground equations on $G$.

**Three exchanges.** Glue the two pairs directly at $a$. Write $L_e(z)=z *_a v_b^e$, $R_e(w)=u_b^e *_a w$, where $u_b^-,u_b^+$ and $v_b^-,v_b^+$ are the $b$-ends. Adjoin
\[
 X:L_-(u_0)\longrightarrow L_-(u_1),\qquad
 Y:R_-(v_0)\longrightarrow R_-(v_1).
\]
Use
\[
\begin{aligned}
 H&=(X *_b R_+(v^-),\quad Y *_b L_+(u^+)),\\
 K&=(Y *_b L_+(u^-),\quad X *_b R_+(v^+)).
\end{aligned}
\]
Here and below the ground equalities on $G$ are
\[
 L_-(z)*_b R_+(w) = R_-(w)*_b L_+(z)
\]
for $z,w$ the indicated $c$-faces or $d$-cells with at least one $c$-face. These are $I_a$, since $c=b+1$. In particular they match the intermediate and outside $c$-faces as required.

**The four sides.** In either case write $H=(p,q)$ and $K=(p',q')$. Each gives a square. Its four corners are the $c$-products of one $d$-face of each row. Its edges are the $c$-products of one moving row and one face. Index the corners by $(i,l)$ for $u_i,v_l$. Call the two routes $P$ (change $X$ then $Y$) and $Q$ (change $Y$ then $X$), composing at $d$.

The corresponding edges of the two squares are opposite orders of an exchange, modulo the indicated ground equations. In the first case the $X$-edge compares the orders of $X,v_l$ at $a$, using $u^\pm *_a (g *_a v_l)=(u^\pm *_a g)*_a v_l$. The $Y$-edge uses $u_i,Y$ and the other reassociation. In the second case the $X$-edge compares the orders of $X,R_+(v_l)$ at $b$. For instance the stationary partner
$R_-(v_l)*_b L_+(u^+)$ is $L_-(u^+)*_b R_+(v_l)$ by the ground equation. For the $Y$-edge take $Y,L_+(u_i)$, using the reflected equation. In both cases the two moving inputs of each edge comparison are **raw composable**, of dimensions $n,d$, exchanged at $c=d-1$. The four corner equalities are the same exchanges with the moving $n$-variable replaced by its $d$-face. Include these ground corner equalities in both examples. This exhausts the needed lower equations.

## 2. Making those seams exact

Here is a way of doing the calculation at a convenient lower presentation without changing the eventual query. Use $H_0$ for the free raw algebra functor. Let $M$ be the algebra over $G$ of terms allowing the preceding **ground** word equations by conversion. Include the equations on faces and their restrictions to subdiagrams, retaining the words with their particular variables. We give details of what is needed of $M$ to avoid any global strictification assumption.

In this example every ordinary strict position tree on $G$ embeds in $G$. Indeed at the bottom of each iterated hom there is a globe with alternative parallel tops, and the only concatenation of columns is the indicated line at $a$. A positive-dimensional choice in each globe is a single generator or identity there. There is no composable pair of successive nonidentity arrows within a globe at any level. The same assertion holds in every positional subtree. The specified word equations have identical positions on the two sides. On a subtree containing those positions each is still an instance of the word axiom, with its actual variables.

One explicit construction of $M$ is to work simultaneously on these subtrees and $G$. Use variables and all raw operations on tuples matching modulo the ground equations. Allow in addition a generic coherence on a subtree between any two already constructed parallel terms of identical strict value using the entire subtree, applied at the inclusion of this subtree. Take the least closure by formation. Compare expressions by the ground equations and constructor congruence, keeping the extra generic heads fixed. One may use typed tuples with all their lower components displayed. All these terms evaluate in the surface by induction, including the extra heads, whose generic types are formed on their own tree. The same induction gives an interpretation in surface terms after adjoining $X,Y$. Only inclusions of subdiagrams are needed for these extra heads. Equality of their instances requires no replacement of the generic type.

Every term restricts to the subtree of its ordinary positions. For raw operations this follows by union of the argument positions, as in §2 of *Wide associativity and units by separate composition cuts*. For an added coherence it is true by its support condition. A ground equation preserves this union, so every equality restricts as well. More explicitly each step in a subexpression uses only variables of that subexpression, and the entire positional subtree of a tuple entry is included in that of the application. Thus matching of a restricted tuple is preserved. On a common face the restrictions are literally the restrictions of the same written expressions modulo the restricted equations. It follows that parallel equal-image terms in $M$ have comparisons both ways with identity image. Start with a raw representative of any strict cell on $G$ and fit its boundaries by these comparisons in increasing dimension. This is the arity lifting argument of the A,U note, so $M\to F(G)$ is a raw trivial fibration. In particular $H_0(G)\to M$ is a weak equivalence.

Let $Z$ be the free raw extension of $M$ by $X,Y$ with the displayed attaching maps. The map
\[
                       H_0(\Gamma)\longrightarrow Z
\]
is a weak equivalence by left properness, pushing out along the two free boundary attachments. The inputs here and for the return below are identified in §8 of the A,U note. The algebra $Z$ maps to surface terms modulo conversion on $\Gamma$ by the preceding interpretation and freeness. For this last map only a **raw** algebra on surface terms is needed. At each fixed interpreted type take surface terms at that type modulo the relation, transporting along convertible types. To apply a raw head choose representatives of the tuple at the prescribed types, using conversion. Congruence on the components makes the result independent of the choices. Raw generic type formation and substitution into a surface tuple use only the raw constructors. Equivalently one can evaluate expressions of the free extension recursively by the same instructions.

## 3. Two paths and their images

In $Z$ all the rows in §1 fit literally at the level of algebra elements. Use the generic $I_c$ **comparison head** on the two $n$-discs glued at $c$, oriented from $P$ to $Q$ in both cases. Call the resulting $(n+1)$-cells $H_*,K_*$. Use the generic mixed comparison heads of §1 to relate corresponding edges of the two squares from $H$ to $K$. They have the correct faces in $Z$ by the ground equations. Whisker and compose them in route order to get
\[
                 P_*:P_H\longrightarrow P_K,\qquad
                 Q_*:Q_H\longrightarrow Q_K.
\]
All comparisons exist as raw heads, since their cuts are positive and the two orders use their full generic paste. The two parallel cells of interest in $Z$ are
\[
                      H_*;Q_*,\qquad P_*;K_* .
\]

In the surface, corresponding edges are definitionally equal by (i) on the raw tuples of §1. Hence $P_H\approx P_K$ and $Q_H\approx Q_K$. The edge comparisons are identities by (ii). After this conversion $P_*,Q_*$ each compare in both directions to the identity of their route. Indeed over two composable $n$-discs the composite of whiskered identities compares to the identity of the composite by a full-support coherence. Apply it to the two route edges. The two tiles themselves are convertible to each other by (ii), each equalling the identity on its $P$-route. This last use concerns the actual tuple of rows, matched by the lower conversions. It suffices that the two tiles have the same converted source and the same converted target. There is no need to infer equality of the boundaries of an identity by inversion of term equality. Whisker the two comparisons for $P_*,Q_*$ and use the ordinary temporal unitors to obtain a surface comparison of the displayed cells. Here the unitors are cells, with no unit axiom assumed.

## 4. A raw separating model

Here is a direct way to check the obstruction, including at nonconsecutive cuts in the associative example. Use ordinary strict labels in the free strict category on $\Gamma$, projecting Gray values to cartesian ones. In an $n$-label there is at most one occurrence of each of $X,Y$. They cannot occur in two different factors of any composition at a cut **below $c$**. We verify both facts.

* In the associative example project the hom line at $a$ onto its middle column. That column is a globe of dimension $c$ in global degrees. Each change requires the top $g$ there. Two disjoint factors below $c$ cannot both contain it. At cut $a$ this follows by the intervals of the line, above $a$ by restriction to the middle globe, and below $a$ by suspension. More formally send the changes to identities on their common middle projection, collapsing the other columns and identifying their alternative tops. For the count of $X$ project instead onto the first column, taking $u_0\to u_1$ as a single generating $n$-disc, and similarly use the last column for $Y$. A top disc occurs at most once.
* In the three-exchange example the same two outer projections count $X,Y$. Each uses **both** columns at $a$. Between $a$ and $b$ both require the transition through the same lower globe boundaries in each column. At $b$ the two column states form the directed square of pairs of signs. A factor containing $X$ must traverse the first step from $(-,-)$ to $(+,-)$ and one containing $Y$ must traverse the first step to $(-,+)$. Whiskering can extend either path but cannot start either required step after the other. To formalize this test, evaluate through dimension $b+1$ in the ordinary product of the two globe columns, identifying alternatives above that dimension. On the two-column interval the hom at $b$ has just those four objects with the coordinatewise order. The two indicated steps persist in every containing path by composition, with higher compositions preserving the $b$-endpoints. There is no further cut below $c=b+1$.

Keep the strict labels below $n$. At $n$ give a label also a serial order of its changes. At $n+1$ allow any integer between two such orders of the same strict label. Above this use identities only. There are no generating strict cells above $n$. Interpret an $n$-head by reading its ordinary positions in a fixed recursive order, with temporal concatenation in execution order. Within a position use the input order. A single change has unique order. For two changes put $e(XY)=0$, $e(YX)=1$.

The following rule defines the integer of an $(n+1)$-head. Sum the input integers over its ordinary $(n+1)$-positions. Add
\[
                \epsilon\,(e(\mathrm{target})-e(\mathrm{source})),
\]
where $\epsilon=1$ precisely if there are two changes in **distinct** $n$-tracks of the generic tree, separated at cut $c$ with $X$ in the first and $Y$ in the second. In all other cases the extra summand is zero. A track identifies $n$-positions joined by $(n+1)$-generators. Use the ordinary tree after projection. The tracks have distinct occurrences, irrespective of equality of the assigned cells.

For clarity, the checks that this defines a model are as follows. In an ordinary tree a track is obtained by descending through the ordered columns $n$ times and then taking the connected string of objects. Every higher cell has the same tracks on its two $n$-faces. The input changes on one track are constant since each $(n+1)$-input has identical strict endpoints. Two tracks have a well-defined first separating cut, the depth of their first different ordered columns. It cannot be below $c$ by the preceding factor test, and at cut $d$ the temporal order is forced. At cut $c$ its spatial orientation is unchanged on restricting to any subpaste containing both. These assertions follow also by decomposing an ordinary tree into products of hom columns one level at a time.

For a substituted expression over this tree the integer is the sum on its strict $(n+1)$-positions plus the same correction computed on the ambient tracks. Indeed grouping positions adds the integers by strict multiplicity. If the two changes are together in a substituted $n$-track, all variation in their serial order occurs inside that track. The successive inner corrections telescope along its string of $(n+1)$-steps. The external correction is then zero. If separate, no inner term with only one change contributes a correction and the separating cut and orientation are preserved by flattening. If both belong to a single original track there is no correction at all. This proves the formula by induction, including identities and a track carrying both changes from the outset. For an $(n+2)$-head the two sums agree because in the ordinary tree each generating $(n+2)$-position equates the integers on its two parallel $(n+1)$-faces, and composition adds these equalities. The corrections have the same endpoints and same track data. Thus the two integers are equal, as required. Higher heads are forced.

The lower interpretation extends over $M$ since all its data come from $G$, with no changes, so the extra orders are empty, all integers zero and the ground equations hold. Therefore we have a raw map from $Z$ into this model. The four edge comparisons have value zero since they see a single change. Their whiskerings and pastes contribute zero as well because changes added by a temporal neighbour have separating cut $d$. The two tiles both go from $XY$ to $YX$. The first has the spatial order $X,Y$ and contributes one. The second has spatial order $Y,X$ and contributes zero. Temporal composition of comparisons just adds. Hence the displayed two cells have distinct integers and admit no higher comparison in either direction.

## 5. Return to the requested kind of type

For precision, the weak equivalence of §2 suffices even though it need not lift cells on the nose. One can use the following standard model-category argument. Factor it as a trivial cofibration into $B$ followed by a trivial fibration onto $Z$. Retract the trivial cofibration using fibrancy of the free raw algebra. Lift the entire parallel pair in $Z$ into $B$ by the trivial fibration, including its common boundary. Project by the retraction to get a raw parallel pair. A raw filler would give a filler between the lifted cells up to invertible transport, since the inclusion followed after the retraction is homotopic to the identity on $B$. Projecting to $Z$ contradicts §4.

Here is the transport detail in both directions. A homotopy of the two maps on $B$ gives an equivalence of the two diagrams of the **parallel pair**, by precomposing with its free cofibrant globular arity. It remains an equivalence after mapping into any fibrant target. Existence of an extension to the next globe is constant on components of this diagram space since restriction from the globe is a fibration on derived mapping spaces using a right frame and the free sphere cofibration. Vertices are actual maps. Apply this first in $Z$, then in the raw algebra of surface terms. The latter has the extension by §3, so it has one on the image of the projected raw pair. Its type is exactly the image of the old raw type. A representative gives a surface term there by conversion. This proves failure in dimension $n+2$ over the specified finite $\Gamma$ without presuming that a surface tuple already had literal kernel seams.

The two-order construction is motivated by the middle-wire example of Response 3 in <https://github.com/AHartNtkn/CaTTExp/blob/a4b0818cd4f077c799ec08b70ae57daafda9148c/notes/conjectures/answered/relative-coherence-all-dimensions-r6-2026-11-20.md>. The integer calculation replaces the geometric separation for these examples.
