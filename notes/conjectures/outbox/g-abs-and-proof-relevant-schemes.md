# A test for eliminating (G-abs) with proof-relevant schemes

Revision 8cb9a15ad8c70f5cd3b309023dd36371d68bb728. Argument on paper, unreviewed.

**Claim, relative to the diagram semantics specified in §2.** With the user schemes of §3.9 of the specification, even the object lift and its β cell in §6.10 are not admissible in the other rules. The obstruction is already present for a product projection. It concerns the full rule in arbitrary contexts. It leaves open eliminating particular applications that ask only for inverse evidence.

**What can be eliminated now.** Section 7 removes both uses in the derivation of (EQ-pt). It gives the whole lifting rule when the section map is fully faithful, independently of the separation argument.

## 1. A legal premise

Write $1$ for the terminal object. Declare these two schemes in order, on a generic map $v:A\to B$ and $a:A\to B$ respectively.
$$
 Q(v) = (\exists w:A\to B),\qquad
 P(a) = (\forall u:A\to B,\ u\text{ carries }Q).
$$
Here $w$ is data with no further mark. At each suspension replace “map” by a cell parallel to the subject. These are ordinary disk schemes. Neither uses a former in the declaration, neither is recursive, and no parameter is marked. No property certificate or introduction of a universal clause is requested.

Take the context
$$
 \Gamma=(G:\star^{\mathrm{grpd}_1},\ a:1\to G\text{ marked }P).
$$
Write $e$ for the evidence of the marked variable. In $\Gamma,g:1\to G$ the rules (S-∀) and (S-proj) give
$$
                 t(g)=\pi_w(g;\mathrm{inst}(e,g)):1\to G .
$$
In particular $e$ is an assumption of the existing syntax. Adding a primitive operation with a free point argument would give a different independence question.

Use $Y=G$, $q=1_G$ and $r=\mathrm{pr}_1:G\times G\to G$. Over $g$ take the section with second coordinate $t(g)$, composed with the unique map from $Y_g$ to $1$. If the proposed elimination works, projecting the global section and its β cell gives terms
$$
 \Gamma\vdash f:G\to G,\qquad
 \Gamma,g:1\to G\vdash b_g:f g\simeq t(g).                 \tag{1}
$$
For the second projection evaluate on the point of $Y_g$ given by $g$ and the identity comparison. This uses only pullback and product cells. The same test applies to the map formulation of the rule.

The idea of the obstruction is to vary $e$ around many loops at the same base value. Each fixed input sees just one loop. A term $f$ of the remaining kernel must be constant up to homotopy on a common tail of the loops. The comparison in (1) would detect a nonconstant loop on every tail.

## 2. Semantic input and scope

Use the coinductive interpretation D of Theorem K (K-D), with the diagram and open-body interpretation of Theorem R, rev. 4, and the natural-section reading of Theorem 9.5′. Here are the precise inputs to the argument.

* Work in the presheaves of spaces $\mathcal C$ on the cube shapes of the diagram interpretation. The shapes include the point and products of the span $\Lambda=(0\leftarrow *\to 1)$, with end restrictions and projections. Invertible interval directions can be kept as well. Take cores of the parameter spaces at each shape. Paths are invertible changes with the comparisons of evidence included.
* Ordinary objects, cells with their boundaries, and diagrams are values in these presheaves. Operations on value data are natural on these spaces, including under change of shape. A body with a bound telescope is a natural section over the telescope at all shapes. For an open positive signature the data include the sources, targets, boundaries and base terms over each preceding model telescope. The interpretation of initial models and BREP is invariant coherently under identification of these data, including the body and its boundaries. This is the value-level reading of the graph construction and (Core_J). In particular it must work for families of bodies, including paths of such families.
* For every positive prefix there is a terminal base model. A strong model map at a vertex gives a span-shaped model over the constant parameters with the two given endpoints. This is the graph lemma. Every shape has a vertex. At a constant groupoid $G$ the presheaf of points is equivalent to the constant space $G$, since the shapes are contractible.
* FULL depends on its test through the replete subpresheaf of qualifying points. At a diagram vertex $j$ the test uses the whole outgoing slice $j/J$. Scheme evidence is interpreted by towers with natural sections for universal clauses. Certified properties are subterminal over the subject. Based cylinder extension with the prescribed evidence comparisons is path induction.

These are assumptions about the ordinary interpretation. In particular I use the space-valued, coherent version of the open-body interpretation, stronger than an assignment of values on vertices. I give the additional logical relation below. I do not assume that Theorem K has already been proved for this relation. No comparison with the inductive model or syntactic gluing is needed. All constructions with presheaves can be made in a larger metatheoretic universe.

The point to audit is the second input. I require the interpretation of a fixed BREP pattern to factor through the record of semantic slots described in §4, naturally on its replete admissible part. Naturality just for substitutions into a fixed syntactic context would be weaker. The argument below is conditional on that factorization. The relevant constructions at this revision are Theorem R §§4.4–4.8 and 7, <https://github.com/AHartNtkn/CaTTExp/blob/8cb9a15ad8c70f5cd3b309023dd36371d68bb728/notes/theorem-r-proof.md>, and the natural reading in Theorem 9.5′, <https://github.com/AHartNtkn/CaTTExp/blob/8cb9a15ad8c70f5cd3b309023dd36371d68bb728/notes/mark-schemes.md>.

## 3. A relation measuring uniformity

Call a presheaf $K$ connected if $\pi_0\operatorname{colim} K$ is a singleton. Equivalently its elements are connected by paths and zigzags of shape restrictions. This deliberately counts a span as connecting its ends. Representables are connected. Every presheaf splits as the coproduct of its components by this equivalence relation.

Let $\mathcal L$ be the full category of connected tests and $\mathcal F$ the space-valued presheaves on $\mathcal L$. For $n\ge0$ let $T_n=\bigvee_{i\ge n} S^1_i$ with common basepoint. Use constant spaces for these objects in $\mathcal C$. Define
$$
 yX(K)=\operatorname{Map}(K,X),\qquad
 UX(K)=\operatorname*{colim}_{n}\operatorname{Map}(K\times T_n,X).
$$
Transitions forget the first circle. The transformation $c:y\to U$ uses constant families. Evaluation at the basepoint splits it. Both functors preserve finite limits, by filtered exactness in spaces for $U$.

Glue along $U$. A value consists of an ordinary presheaf $X$, a presheaf $X'$ of tests, and a map $X'\to UX$. A morphism is a commuting square with its homotopy. Write
$$
                        D X=(X,yX,c_X).
$$
Here $D X$ denotes the diagonal in this construction. All pullbacks and equalities of spaces below are homotopy ones. A test of $D X$ has an ordinary value over $K$ and identifies the given family with its constant extension on some tail. This identification is data. Merely asking for equality of components would lose the induction on cell boundaries.

Interpret ordinary cell and object types by this diagonal, pulled back along the displayed boundary. Thus every operation on a finite tuple of ordinary values lifts by functoriality. In contrast, interpret a universal evidence clause by the dependent product **in the gluing**. This distinction is essential.

### The dependent product calculation

Let $p:E\to A$ and $Z\to E$ be presheaf maps. Suppose that
$$
     K_a=K\times_A E\text{ is connected for every connected }K
               \text{ and every }a:K\to A.                         \tag{2}
$$
Then the canonical comparison
$$
                   D(\Pi_p Z)\longrightarrow\Pi_{D p}D Z            \tag{3}
$$
is an equivalence. The result also holds after substituting arbitrary glued parameters.

Here is the computation. Test over $a$, with a given underlying section family in $U(\Pi_p Z)(K)$ over $c(a)$. Straighten its base by the specified identification. By currying, the family lies in
$$
     \operatorname*{colim}_n \operatorname{Map}_{/E}(K_a\times T_n,Z).
$$
On the right of (3) one supplies a displayed section over the pulled-back tests, and a homotopy between its constant extension and the evaluation of this family. Indeed this is the dependent-product adjunction in the comma category, obtained by writing a map over $D E$ as a square. The pulled-back test is $yK_a$, representable **on $\mathcal L$** by (2). Yoneda therefore asks for a single section over $K_a$ and a homotopy in exactly the colimit just displayed. This is the fibre on the left. The calculation is natural in tests and respects evaluation. Base change follows from the dependent-product adjunction. Equivalently one can use this fibre formula to define the displayed part of a general dependent product, allowing any presheaf of pulled-back tests.

If $K_a$ is disconnected, $yK_a$ is the coproduct of the representables of its components. The right side then allows a different tail for each component. If $Z\to E$ is a proposition, this difference vanishes. A section at the basepoint extends constantly, and all the required identifications over the fixed input are unique when inhabited. More generally a family of predicates on ordinary data is a map to the subobject classifier $\Omega$ of $\mathcal C$. Since $\Omega$ is set-valued and every $T_n$ is connected, $y\Omega\simeq U\Omega$. The same calculation works in a slice over a fixed displayed base, with a relatively set-valued target. First use the base identification to reduce to a constant family of base maps.

## 4. Why the other rules respect the relation

The induction assertion is that the ordinary interpretation of every derivation without (G-abs) lifts to a morphism on the glued contexts. The first projection always retains the entire ordinary interpretation, even for a premise from which the displayed construction uses only a property. The rules are those at the revision above. In particular (EQ-pt), pointwise detection of arbitrary pseudo cells, and truncation from point homs are unavailable as independent heads.

### Ordinary values and properties

Context extension uses pullback and composition. The diagonal preserves these finite-limit constructions. Variables and substitution therefore lift, as do coherence operations, multimaps, slot actions, their coherences, and all fixed finite diagram operations. For a replete subobject $R\hookrightarrow X$ of ordinary values one has
$$
                   yR\simeq yX\times_{UX}UR .
$$
Indeed evaluate at the basepoint to recover membership, then use uniqueness over $X$. Thus over a displayed subject any ordinary proof of a property lifts. Projections of data from such a property lift by applying $D$ to the ordinary projection on the subobject. For example inverse data are obtained over the space of equivalences. The fact that the proof of invertibility might itself have tested arbitrarily many inputs does not affect this step.

This covers the mark conclusions of the generic globe and mixed-cell tests, relative groupoid introduction, and the built-in property data. For descent at either variance, the input is a finite diagram with fibrations, cells and property conditions on them. The operations for gluing, transport, comparison and fibrewise localization are natural operations on that data. The distinguished-family and preservation tests are properties. The fibration structure with its laws uses the property reading of the current specification. Hence these rules lift by the same argument. For a conclusion giving ordinary cells alongside a property, first use the operation on the qualifying data, then lift the property of its result. Opaque definitions use their checked bodies.

### Positive telescopes, including open signatures

Every positive model projection satisfies (2). In the pullback over $K$, any element restricts to a vertex. At a vertex $k$ the unique strong map to the base model gives a graph span over the constant extension of $k$. Its ends connect the given model to the base model. The base models form a section over $K$, so all these vertices belong to one component. This argument applies to **each prefix** of the signature. The property is stable under composition because one can pull back twice. In particular a nested positive binder may use bases depending on the outer model.

Here is how to apply this observation when the signature itself contains terms. For a fixed finite syntactic pattern, keep a parameter space of its semantic data over shapes. Start with the base objects. At a prefix with data $A$ and universal model telescope $p:E\to A$, a new ordinary term slot of type $Z$ over the prefix is recorded by $\Pi_p Z$ over $A$. Boundary conditions are pullbacks. Include the base part and the comparison required at the base model. Repeat for further slots. Predicates on admissible data can be imposed by subobjects. One can restrict this record to the replete image of the admissible codes at each step. The slots include the arrows in diagrams of limits and the terms in cell boundaries. A nested signature uses the same construction over the current prefix.

Inductively the record lifts to its diagonal. Indeed with the preceding record lifted, the context of the prefix is obtained by pulling back $D E\to D A$. Its entries are ordinary cells and the permitted property marks. The term induction over this extended context supplies a section in the gluing. Apply (3) to put this section into the diagonal of the slot. This works also for the terms specifying the next entry. This is the reason for checking prefixes, even when the final signature has an initial model.

In this description the slot is a section over the **presheaf** of models, so it includes evaluations on graphs, strings of graphs and all the path directions. An identification of such records identifies the categories of strong models. To see this, proceed along the telescope. At a sort use transport of the base. At a map or cell use transport in the space of the entry with its given boundary and base comparison. Apply the same identification at spans over the previous models to transport strong squares, and on cubes of spans for their compositions. Thus the initial object with its recursors transports by initiality. Evaluating the cone diagram there gives the BREP object. The legs use the diagram on the graphs of the recursors, and the comparison at a body uses the body on those same graphs. All these evaluations are included in the record. This spells out where the coherent open-body assumption of §2 enters. Agreement only on isolated models would not justify this argument.

Finally use (3) for the cone body, with any prescribed faces included, and apply the ordinary operations to the diagonal records. This gives the lifts, β cells and cone comparisons in every dimension. In particular no assumption that filtered colimits commute with initial-model formation has been made.

### FULL and scheme evidence

For FULL the object $L$ is ordinary. Over its fixed value the qualifying points form a subobject of its point presheaf. The space of subobjects is discrete. Consequently a family over $K\times T_n$ with $L$ fixed over $K$ classifies the pullback of its basepoint predicate. This follows also by currying into $\Omega$ as in §3. Include the whole outgoing-slice test at each shape. The FULL object, inclusion and lifting operations now use ordinary data. For the mark of a factoring point use the induction on the body at that point and the property case. FULL never has to display all the values of the tested term as one family.

For clarity, the interpretation of a proof-relevant tower above a given ordinary tower is as follows.

1. At each existential cell take a lift of that cell over the previously lifted boundary. For its clause mark continue at the indicated subtree.
2. At a universal clause take a section over the **displayed** parameter telescope, lying over evaluation of the ordinary section. This is exactly the comma-category dependent product used in §3. In particular a parameter bearing evidence comes with its lift.
3. Read these requirements coinductively. Equivalently, take the limit of the finite-depth displayed requirements over the given tower. With the ordinary tower fixed, the choices for the current cells are fixed as indices before taking the products of the requirements on children. The parameter telescopes are already interpreted by strict positivity of declarations. Products preserve limits, and summing over a fixed space of choices preserves limits of towers by taking the limit in its slice. These facts give the unfolding equivalence. This construction takes the limit on the displayed side over a fixed ordinary tower. It never interchanges $U$ and an infinite limit.

Projection and instantiation now lift by definition. Introduction and certificate recipes give the displayed clauses, iterated to every finite depth by the same recipe. The restrictions are the previous unfoldings. This also handles suspended templates and transport of members. For a certified scheme the displayed requirement is contractible over a lifted subject and actual ordinary evidence. At the root use the ordinary property subobject and its projections to lift the existential cells. The clause marks and universal conclusions are properties by the certificate conditions, so the same construction applies at the children, with a displayed substitution at a universal instance. More explicitly the lift of the existential block is determined by its projection from the contractible evidence space over the subject. For uniqueness, any other lifted block with the child marks projects at the basepoint to a qualifying block, and its comparison over the tail lies in that same replete subobject of blocks. This gives the same lift, including the comparison. The argument works simultaneously for certified cycles by fixing the ordinary tower and using the property of each full subtree. For uncertified clauses one must retain the displayed choices.

Comparisons of evidence are paths in the displayed types over the given ordinary paths. The gluing has path induction. In detail, the extension by an endpoint and a path from a fixed start is an equivalence on both sides of the square, so restriction of sections to reflexivity is an equivalence. A free comparison supplies the path on the evidence coordinate. A supplied comparison at a property has contractible choices. This proves the induction case for (CYL-ind) and its computation, including evidence-valued motives. Projections and instances commute with this transport by path induction. There is no requirement that a free path of evidence have one uniform bound on all its instances.

This completes the preservation argument under §2. The property case above uses the image of **full** evidence in the existential blocks. It requires no claim that finite truncations of a certified tower are properties.

## 5. The separating family

At the terminal test take the constant groupoid
$$
                    G=\coprod_{i\ge0}B(\mathbb Z/2)
$$
and fix $a$ in component zero. Give their ordinary data the constant displayed lifts. At the basepoint of $T_0$ take the evidence sending every $u$ to $a$. Around circle $i$ act on this output by the nonidentity automorphism of $a$ exactly when $u$ belongs to component $i$. This gives an ordinary family of evidence over $T_0$. Concretely on component $i$ it is the projection to $T_0$ followed by the pinch to $S^1_i$ and the generating loop at $a$. This is a map of spaces and yields a natural section at all diagram shapes. It ignores the automorphisms of $u$.

It has a displayed lift as $P$-evidence. Indeed at the fixed subject the parameter object of the universal clause is the constant space $G$. Its components on connected tests are the summands $B(\mathbb Z/2)$. On summand $i$ use the constant value $a$ and the constant identification after restricting to $T_{i+1}$. These choices are natural on that summand and together give precisely the displayed section in §4. This is also the disconnected case of the calculation after (3). There is no single tail on which the ordinary family of sections becomes constant.

In elementary terms the loop classes form the matrix
$$
                 m_{ij}=\begin{cases}1&i=j,\\0&i\ne j.\end{cases}
$$
Row $i$ records the action of circle $i$ on all input components $j$. Each column is eventually zero. No tail of rows is zero.

Suppose (1) were derivable. Evaluate $f$ on this displayed context. Its source and target are fixed with the specified constant identifications. The relation for an ordinary map gives a single $n$ such that the family
$$
                    T_n\longrightarrow \operatorname{Map}(G,G)
$$
is homotopic to a constant. Indeed a path in a filtered colimit of spaces between two represented points exists at some common stage. Fix $i\ge n$ and an ordinary point $g_i$ in component $i$. On circle $i$ the loop $f(g_i)$ is nullhomotopic.

Now use just the **ordinary** interpretation of $b$ at the fixed point $g_i$, along the original family of evidence. Naturality gives a homotopy of this loop to the generating loop at $a$. A free homotopy only conjugates the loop class, and no conjugate of the identity generates $\mathbb Z/2$. This is a contradiction.

Taking the ordinary comparison before discarding circles is essential. Applying the germ construction separately to each $b_{g_i}$ would lose the contradiction. The first projection of the gluing retains the interpreted term on all of $\Gamma,g$, so its restriction to each of these circles is available.

## 6. What this decides

The point rule with β would turn every such scheme hypothesis into an internal map. The remaining binders preserve a distinction between the two under the assumptions above. Thus a proof for all contexts would have to invalidate a step of this separation or change an assumption about the kernel. The example does not contradict soundness of (G-abs) in ordinary coinductive categories. There the whole family is already a map.

The fragment with only property hypotheses and the assembly of inverses for general maps over groupoids remain separate questions. The following restricted result removes one dependency without settling those questions.

## 7. A positive result for the current proof of (EQ-pt)

Both actual invocations of (G-abs) in the proof of (EQ-pt) can be removed. The following argument is independent of §§2–5. It uses the product-arrow test from §1.1 of *Deriving (EQ-pt) by lifting over the upper end of an interval* and specializes the cylinder argument of its §2 **before** the use of groupoid parameters. Reference at the tested revision, §§1.1–2 and 4, <https://github.com/AHartNtkn/CaTTExp/blob/8cb9a15ad8c70f5cd3b309023dd36371d68bb728/notes/conjectures/outbox/invertibility-cores-exactness-r6-eq-pt.md>.

**Lemma.** Suppose $m:M\to U$ is monic, $U$ is groupoidal, and a generic point of $U$ lifts through $m$ up to an invertible comparison. Then $m$ is an equivalence.

1. Write $I$ for the walking arrow. Form the pseudo pushout
   $$
                   C=(U\otimes I)\amalg_{M\otimes I} M
   $$
   with second map the projection. Write $a_0,a_1:U\to C$ for the ends. The cylinder is a product family because $U$ is groupoidal. This uses the source rule for mixed cells. At the generic point of $U$ it is invertible by the supplied lift and the collapse on $M$. Hence $a_0\simeq a_1$. For this step alone one needs point detection for a product arrow. Over the terminal base both the identity of its source and this arrow are distinguished families, by the point condition and the invertible product comparisons at positive cells. Applying (tr-cc) to both compares each by an equivalence with the same transport. This uses neither general (INV-pt) nor (EQ-pt).
2. Every map to $U$ is cocartesian by the groupoid-base lemma. Over the lax cylinder $U\otimes I$ apply descent to $m$ and $1_U$ with transition $m$ over $U$. On $M\otimes I$ its transition is the projection $M\times_U M\to M$, an equivalence by monicity. The restricted datum is equivalent to the constant one on $1_M$. Its comparisons and components are equivalences, so the restriction on morphisms in partially lax descent is met.
3. Glue the cylinder fibration and $1_M$ over the pseudo pushout. Pullback of this one fibration along the equivalent maps $a_0,a_1$ identifies $m$ with $1_U$ over $U$. This gives a section with its triangle and the inverse evidence. No assertion about detecting an arbitrary map of families on fibres has entered. $\square$

For the application, let $v:J\to W$ be fully faithful in the lax arrow sense and have the generic point lift in (EQ-pt). Full faithfulness implies monicity by lifting the universal equivalence between two images and its inverse and cancellations. Pull back along any $k:U\to W$ with $U$ groupoidal. The resulting mono has the point lift by substitution at $k u$. The lemma supplies a section, hence a lift of $k$ with its specified triangle. This replaces §1.2 of the cited proof. It also replaces the lift at the groupoidal lower end in §4. At these two places only the section and triangle are used. Thus the rest of that proof can be read without (G-abs).

In particular the full section rule **does** follow for fully faithful $r:P\to Y$ given this revised (EQ-pt). At a generic $y$ use the section over $g=q y$ at the canonical lift of $y$ to $Y_g$. This supplies the point premise, so $r$ is an equivalence. Its pullbacks are equivalences too. Both section categories are then equivalent to the terminal category, as fibres over the identity of equivalences on homs. Lift with the given boundaries and obtain the invertible comparisons by those same equivalences, in every dimension. The product projection used in §5 fails this hypothesis.
