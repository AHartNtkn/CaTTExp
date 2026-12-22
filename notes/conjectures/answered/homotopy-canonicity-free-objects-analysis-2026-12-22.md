# Homotopy canonicity for free objects

> **Read with its corrections:** [homotopy-canonicity-free-objects-corrections-2026-12-22.md](../../archive/conjectures/answered/homotopy-canonicity-free-objects-corrections-2026-12-22.md).

## Answer

**Yes for 1–6, including finite marks, and yes for 1–3.** The finite-to-saturated comparison on global cells of each free pasting object is an $\omega$-weak equivalence. This is conservativity up to invertible cells. It gives neither a decision procedure for invertibility nor reflection of the judgment `inv`.

There are two versions of the gluing answer.

* For the universal properties in an oriented category, the comma construction in Question 2 has all six and the projection preserves them.
* For the finite rules, use the same construction **over specified syntactic data**. An input downstairs comes with its actual derivation. An output downstairs is the specified term with those inputs. The construction supplies the part over it. For example, the object over a syntactic marked limit $L$ is a pullback over $GL$. One must retain this factor. A claim that the chosen marked limits downstairs are semantic limits of the coinductive presentation is unnecessary and generally untenable.

The key simplification for (1b) is that initiality of an algebra asks for a map **out of one model** into a given model. In the displayed problem the map downstairs already exists. The remaining problem takes place entirely in higher categories. There is no need to interpret the syntax at a new apex of a span.

### Scope and conventions

I use the prompt's presentation and soundness hypotheses. I use its coherent biclosed structure, including compatibility with free shapes, and its universal properties at every cell level. In the finite reading each marked input of such a property must be supplied as a marked input. I do **not** assume that closing a bare CaTT model under coinductive equivalence preserves any of those marked properties.

Here are details of the reading, important for the result.

* Use $V=\infty\mathrm{Cat}$ as in the question. Write $[A,B]$ for the lax hom, with a cell parameter on the right of $A$. Write $A\backslash B$ and $B/A$ for the two residuals. The monoidal structure is on the underlying infinity category, with ordered slots. Compatibility identifies the hom tested at a free shape $P$ with maps $X\otimes[\![ P]\!]\to Y$. It does not provide a braiding.
* In 4 use strong algebra maps, with invertible structure comparisons and their coherences. Initiality means contractible mapping **spaces**, including all higher identifications. A cell constructor can have a prescribed boundary of earlier composites. A cotensor in a target uses a fixed weight. In 6 a cell depending on a point is a family over points, so transport of the point transports the cell and its boundary. In particular the invertibility test in $V$ is a union of components. As for every parameter of a former, in a displayed instance one has the downstairs family and its compatible displayed data.
* In 5 use cocartesian functors and the higher cells of cocartesian descent, with strong comparisons along the index. Preservation of distinguished cells is required also in the iterated homs. Base-change stability refers to ordinary (pseudo) colimits. This is the reading compatible with the given soundness assumption. Taken to include stability of **lax** colimits, the statement in 5 is false even in $V$ (§7).
* These choices matter for transfer. In particular 4 does not postulate an extra abstraction operator on **arbitrary terms in a context of models**, with a specified computation cell for each such body. Verifying that stronger binder from its raw rules, or deriving coherent monoidal structure from a list of unrelated slot cells, is a different problem. The proof uses neither as a lemma about raw syntax.

## 1. A sufficient criterion and the last step of the proof

Let $E$ be the presented oriented category and $GX=E(\top,X)$. Write $P$ also for the free higher category of a pasting shape. A displayed object over $X$ is a higher category $S$ with a map $s:S\to GX$. For $A=(S,X,s)$ and $B=(T,Y,t)$ put

$$
   \mathcal H(A,B)=[S,T]\times_{[S,GY]} E(X,Y).                         \tag{1}
$$

The maps are postcomposition by $t$ and application of $G$ followed by restriction along $s$. All pullbacks of higher categories here are homotopy pullbacks. In particular the square of a map is supplied with an identification. A cell has the corresponding identification **relative to the square on its boundary**. Composition pastes the squares. More explicitly, for a string of composable homs apply the two composition maps to the ordered tensor of the projections from (1). Successive use of the square homotopies identifies their images. Restriction to any subdivision is the same pasting by associativity of the action of $E$ on $G$. This is the enriched comma construction with invertible squares. Equivalently use the ordered multimaps of §2. The terminal object is $(1,\top,*)$.

Here is a criterion for extensions. Require the free shapes to lift to $(P,[\![ P]\!],e_P)$ and each additional universal construction to admit **solutions over the specified solution** in (1), stable under substitution. Require the entire package, including comparisons, inverse laws, and relative higher cells. It suffices that after fixing the downstairs data the solution is a representing object with its representation, or a lift along an equivalence, with all its specified identifications. The spaces of such choices are contractible. For marks take the downstairs judgment together with invertibility of the displayed component. For an ordinary semantic theory one can instead check that gluing gives a model and that projection is a model map.

Here is why the criterion works. In the semantic case initiality gives $J:E\to\mathrm{Gl}$ and $\pi J\simeq 1$ as structure maps, thus compatibly with the generators. In the finite case use the interpretation over syntax in §6. Either way it gives a map on global homs into

$$
 \mathcal H((1,\top,*),(P,[\![ P]\!],e_P))
 \simeq P\times_{G[\![ P]\!]}G[\![ P]\!]
 \simeq P.
$$

Call this map $r$. Projection is $e_P$, so $e_P r\simeq 1$. On the universal diagram $r$ gives the original generators with their boundaries. Freeness of $P$ gives $r e_P\simeq 1$. This proves the equivalence on the **whole hom**. Equivalently the second identity can use the left inverse of $e_P$ supplied by soundness, since a map with a left and a right inverse is an equivalence.

By the comparison assumed in the question, $F(\Theta)$ presents $P$ and the displayed map from it is substitution by $\eta_\Theta$. Taking successive homs at the images of any prescribed parallel terms gives essential surjectivity at precisely those ends. Thus a cell with these ends is joined to a substituted CaTT term by a derivable invertible cell. At level zero this says every object is equivalent to a generator. No unconstrained change of boundary is involved.

In the strict implementation one may bypass the choice of a homotopy inverse for the projection altogether. The interpretation is a core map from $C$ to (12). Composing with its second projection gives a map to $\mathrm{Sing}(Z)$ whose projection is $u$ on the nose. Realize this triangle and restrict to the hom at the chosen terminal and free objects. Since the unit represents the identity, this is the section on that hom used above.

The criterion is selective. A new constant of $[\![ D^1]\!]$ needs a point of $D^1$ **and** a path from its image to that very constant. The two endpoint interpretations in the question rule out such a path.

## 2. Free objects and the ordered tensor

For the free object, restriction along the displayed generators gives

$$
 [P,S]\times_{[P,GX]}E([\![ P]\!],X)\simeq [P,S].
$$

The second map to $[P,GX]$ is exactly the base restriction of 1. This calculation uses no mark. It works for the free tensor shapes as well.

For clarity, the pairing needed here is

$$
              m_{X,Y}:GX\otimes GY\to G(X\otimes Y).
$$

It is the pairing of maps **out of probes**. On $a:[\![ P]\!]\to X$ and $b:[\![ Q]\!]\to Y$ use $a\otimes b$ on $[\![ P\otimes Q]\!]$. Here and below the identification of free products respects the generating diagrams. One construction of the coherence is to take the restricted Yoneda nerve on the monoidal probes (finite Gray words of shapes). Its value is $P\mapsto\operatorname{Map}(P,GX)$ by 1. The pairing is natural in both probes and all ordered substitutions by monoidal functoriality. It induces the Day convolution pairing by the coend formula. Reflecting gives $m$ since the Gray tensor is the cocontinuous extension from the probes. Equivalently, expand $GX,GY$ as the colimits of their labelled probes by density, tensor these presentations, and use the displayed formula on each pair. For any number of factors the same construction uses their ordered tensor. The coherences restrict to the given monoidal coherences on each tuple, so the colimit property gives them together with all their face relations. This uses the usual density of pasting shapes and the cocontinuous Gray tensor of the question (Campion, arXiv:2311.00205). The extension to tensor probes also follows by currying successively against free shapes. Naturality on a map of probes is precomposition, by the free universal property.

For an input list, take the space of a multimap on the $S_i$, a multimap on the $X_i$, and an identification of the two composites to $GY$ using the iterated $m$. Pasting defines substitution, and the tensor representing this space is

$$
 (S\otimes T,X\otimes Y,m(s\otimes t)).
$$

The unit is terminal since $G\top\simeq 1$. The residuals have base $X\backslash Y$ and $Y/X$, respectively, and displayed categories

$$
 (S\backslash T)\times_{S\backslash GY}G(X\backslash Y),
 \qquad
 (T/S)\times_{GY/S}G(Y/X).                                             \tag{2}
$$

For the first, transpose $S\otimes G(X\backslash Y)\to GY$ formed with $s,m$ and evaluation. A map from $(U,Z,u)$ into this pullback over $g:Z\to X\backslash Y$ is a map $S\otimes U\to T$ with composite to $GY$ identified with $G(\mathrm{ev}(1\otimes g))m(s\otimes u)$. This is exactly the tensor square. For the second transpose $G(Y/X)\otimes S\to GY$ to get the square on $U\otimes S$. Testing with further free slots gives the same pullbacks relative to their faces, in particular (1) in the rightmost time slot. The pairing takes the generating diagrams to the generating product, so the projection preserves the free product comparison too.

An unrestricted action on lax homs in **both** slots would require moving a cell slot across another input. With two walking arrows this would swap the lax square while reversing the required direction of its 2-cell. No such action enters the proof.

## 3. Limits, colimits and subobjects

For a diagram of triples write $S_i,X_i$ for its projections, including the comparisons in (1). For a marking $M$ put $L=\lim^M X_i$ downstairs. Use the displayed category

$$
        (\lim{}^M S_i)\times_{\lim{}^M GX_i} GL.                       \tag{3}
$$

The map from $GL$ comes from the actual cone. Its marked components and their marked mixed comparisons have inverse data, hence give equivalences in $V$. The other map is induced by the squares of the glued diagram. In the semantic case representability makes $GL\to\lim^M GX_i$ an equivalence. In the finite case we only use the arrow.

Indeed, fix a test $(U,W,u)$, a downstairs cone and its specified representing map $h:W\to L$ with comparison. A map above $h$ into (3) is a cone out of $U$ on the $S_i$ and an identification of its image with the cone obtained from $G(h)u$. Use the given comparison to replace that last cone by the input cone. This gives exactly the remaining data of the glued cone. For a cell with fixed faces the same calculation takes the fibre over those faces. Taking cones commutes with the pullback of the homs in (1), since it amounts to specifying the component cells, incidence identifications and their coherences, with the prescribed invertibility tests. Invertibility in a pullback is detected on the two projections. One proof is to use the space of bi-inverse data with all its laws, which is contractible for an equivalence and empty otherwise. Its formation commutes with limits. This proves the full relative universal property, including marked higher legs.

For $C=\operatorname{colim}^M X_i$ use

$$
      \operatorname{colim}{}^M S_i\longrightarrow
      \operatorname{colim}{}^M GX_i\longrightarrow GC.                \tag{4}
$$

For a map out of it over a fixed downstairs map to $Y$, the comparison is an identification in $[\operatorname{colim}^M S_i,GY]$. The colimit property identifies this with the compatible family of identifications on the cocone. This proves representation also for cells with prescribed boundary. No preservation of colimits by $G$ is asserted.

For either subobject let $i:B\to X$ be the downstairs inclusion and $S'\to S$ the restriction in $V$. For the full case test the displayed family at the point, and for the wide case keep precisely the cells whose boundaries have been retained and whose levels $\ge k$ are invertible. Use

$$
                       S'\times_{GX} GB,                \tag{5}
$$

where $S'\to GX$ is the inclusion followed by $s$. Equivalently this is the restriction of $S\times_{GX}GB$ by the displayed test. In the semantic case the base test holds there already. In the marked case the syntactic use rule supplies the base mark at a factored input. To introduce a map over a specified downstairs factorization, first factor its $V$ part using the test, then use the square and the downstairs comparison to supply the path into (5). The only extra data in lifting a higher cell are its factorization through $S'$ relative to the given faces. For the full subobject every such cell is allowed. For the wide subobject apply the level test also to the mixed cells of a transfor, equivalently factor its entire disk diagram. These are exactly the two subobject universal properties in $V$.

For a generic-point premise the test really reaches every point of $U$. A point with image in $GW$ has a representative $\top\to W$ and an identification to that image, hence is a glued point. More generally a diagram $P\to U$ gives a glued probe by the free-object calculation, with relative representatives for prescribed faces. Thus one can apply the premise at that substitution. Changing representatives transports the displayed test in $V$. None of this requires transporting a syntactic mark along an arbitrary path in $GW$.

## 4. Initial algebras with tensor sources

Fix the parameters $(P_i,A_i,p_i)$, and denote the signature on their first components by $\Delta_P$. Write $M$ for a downstairs algebra and also for its carrier. There is an induced $\Delta_P$-algebra $K M$ on $GM$. The distinction between the two directions of comparison below is essential.

### 4.1 The comparisons

For each source and target there are maps

$$
  a_M:S_P(GM)\longrightarrow G(S_A M),\qquad
  b_M:G(T_A M)\longrightarrow T_P(GM).                                \tag{6}
$$

At $X$ use the identity. For source parameters use $p_i$. For a tensor first tensor the comparisons **in order**, then apply $m$. For products use $G(U\times W)\simeq GU\times GW$, which follows from the unmarked product property even for finite marks. For colimits apply (4). For targets apply the image cone and then the comparisons on its entries. For a cotensor the comparison is the mate of evaluation with the weight sent in by its parameter map, as in (2). For a hom take the fixed-end comparison using the earlier point data. In particular a map of earlier data carries the endpoints by its specified invertible comparisons. All assertions of naturality here concern **strong maps of the part of the signature already interpreted**.

For $d:S_A M\to T_A M$ put
$$
                        d_{KM}= b_M\,G(d)\,a_M .
$$
For example with source $(A\otimes X)\otimes(X\times B)$ the source map is
$$
 (P_A\otimes GM)\otimes(GM\times P_B)
 \xrightarrow{\ m(p_A\otimes 1)\ \otimes\ (1\times p_B)\ }
 G(A\otimes M)\otimes G(M\times B)
 \xrightarrow{m}G((A\otimes M)\otimes(M\times B)),
$$
using the product identification. The two copies of $GM$ are independent inputs. There is no comparison in the opposite direction and no interchange of a time slot with $B$.

For a cell entry use the same pre- and postcomposition on the **whole hom** containing the cell. To check boundaries, insert the comparison squares of the earlier operations into a composite, paste at a cut, and tensor parallel input blocks by the ordered pairing. A pairing into a product is checked after each projection, a map out of a colimit after each leg, and a target cone or a transposed map after its projections or evaluation. These steps prove compatibility by induction on expressions. The variable cut has identity comparison. If a value is used through a projection or evaluation its square is precisely the defining square of $b$. This proves the assertion also for composites used as endpoints. Specified marks are respected because applying $G$ to their inverse data and whiskering gives equivalences. The same construction on the structure squares of a strong map, and then on their identifications, defines $K$ on the required mapping spaces. It never applies $X\mapsto X\otimes B$ to a general lax transformation.

### 4.2 What the displayed algebra data say

Over a fixed $M$, a glued algebra is equivalently a $\Delta_P$-algebra $U$ and a strong map $j:U\to KM$. To see all the data in this assertion, induct over the entries. On a displayed carrier $(U,M,j)$ the source has first component $S_P U$ with structure map $a_M S_P(j)$. The target has first component

$$
             T_P U\times_{T_P(GM)}G(T_A M).                            \tag{7}
$$

For a limit of targets this follows by taking the limit of the earlier pullbacks and then applying (3). The middle limit of the $G$-images cancels by pullback pasting. For a cotensor apply (2) and preservation of pullbacks by the residual in its result argument. The same calculation fixing the two earlier points proves the hom case. This proves (7) without assuming $b_M$ invertible.

A map of these two triples over $d$ therefore consists of an operation $d_U$ and an identification
$$
                 T_P(j)d_U\simeq b_M G(d)a_M S_P(j).
$$
Indeed its other projection and the identification with the prescribed downstairs composite together form a contractible choice. This is exactly the structure comparison for $j$. For a cell constructor take the same pullback of homs relative to the earlier boundary. This retains the comparison **between** the two boundary pastings. If the entry is marked, require that downstairs mark and the equivalence of the new $U$-entry. The other projection is then invertible by the base data. This establishes the induction. Applying the identical calculation to a morphism gives a strong map of $U$-algebras together with a commuting triangle over the induced downstairs map. Taking paths relative to prescribed faces proves the description on all higher identifications.

### 4.3 Initiality

Let $M_0=\mu_{\Delta_A}$ downstairs, $U_0=\mu_{\Delta_P}$ in $V$, and $j_0:U_0\to K M_0$ the initial map. Both initial models exist by 4 and the soundness hypothesis. For a specified downstairs recursion $f:M_0\to M$ the space of displayed recursions to $(U,M,j)$ is

$$
 \operatorname{fib}_{K(f)j_0}
 \big(\operatorname{Map}_{\Delta_P}(U_0,U)
       \xrightarrow{j\circ -}\operatorname{Map}_{\Delta_P}(U_0,KM)\big).
                                                                         \tag{8}
$$

Both spaces are contractible. Thus the fibre is contractible, with its triangle, over **that very** $f$. More generally for a family of specified $f$'s pull (8) back along the family. This gives the relative assertion for recursion comparisons and their laws. In the semantic case the downstairs mapping space is itself contractible, proving initiality in the comma category. In the finite case we needed no initiality downstairs against new models with unmarked structure.

This calculation uses the actual source grammar. For instance a variable residual $A\backslash X$ as a source would require a comparison in the wrong direction in (6). The proof makes no such extension. Nor does it infer an action on directed transformations of strong maps from contractibility in (8).

## 5. Descent

Write $\mathcal C(B)$ for the cocartesian fibrations over $B$ with the maps and higher cells used in 5. A strong map preserves the distinguished lifts at every depth. In the following, arrows between such fibrations have invertibly commuting squares when used to form the arrow category. The arrow parameter for a square of **maps** is cartesian. One must not replace this by an arbitrary lax square.

### 5.1 The category over a triple

For $A=(S,X,s)$ the data are

$$
 p:E'\to X,\qquad q:U\to S,\qquad
                 d:q\longrightarrow s^*Gp\quad\text{in }\mathcal C(S).
                                                                         \tag{9}
$$

In particular $d$ is strong. The first two entries are fibrations. Their total spaces with the composite $U\to S\times_{GX}GE'\to GE'$ give the total triple. Here $G$ carries fibrations and strong maps to such, and
$$
                    G(f^*p)\simeq (Gf)^*Gp.                             \tag{10}
$$
For semantic universal properties apply the representable to the hom pullback for a distinguished lift and to the pullback defining base change. The fixed-end hom comparison identifies the result with the corresponding square of higher categories. Iterate in the homs and use preservation of whiskering. For finite marks use the companion *Why global sections preserve the base changes needed for descent*, §§1–5. In particular (10) has a fibration on one side of the pullback.

Here is a verification of (9). A lift in the two projections, with matching input, gives a lift of the square precisely when the two resulting lifts in $GE'$ are identified over their input. For distinguished lifts the space of these identifications is contractible by the lifting universal property. This is the required compatibility when $d$ preserves lifts. The universal hom square for the combined lift follows by taking the pullback (1) of the two universal squares over the square in $GE'$. Pullbacks commute with pullbacks. The argument on the hom maps with their prescribed variance repeats at every level, and the whiskering condition holds on each projection. In the finite version the downstairs lift is prescribed and the other choices are over its image, using (10). Equivalently in the pseudo-arrow formulation, compare the two lift operations by their mate. On every input this is the comparison of the two lifts just described. Its invertibility is exactly preservation of lifts. Pasting the unit and counit gives the mate and its triangle identities, so the comparison is coherent in the input.

Conversely the internal lift operations and their laws project to the two lift operations, with exactly this invertible mate. In the semantic case the arrow, comma, and fixed-end constructions used here are computed on the projections because $G$ preserves the corresponding limits. Generalized points downstairs can be tested with empty displayed part. A point or a globular input upstairs can be tested with the free probes of §2. In the finite case the structure over specified base operations is furnished by the preceding construction. If a marked arrow or comma object is used in a lift formula, restrict the comparison to (3) for that object. The mate compares the displayed lift with the image of the specified downstairs lift **on the supplied input**. It does not assert that every pseudo square in $GE'$ came from a marked one.

For a map in (9) one has two strong maps with an identification of their composites with $d$. For a higher cell one has the corresponding relative identification, with the strong mixed comparisons at each hom depth. This follows by imposing the same lift-compatibility squares on (1), also for each hom map. Thus in the semantic case the category is the pullback of the arrow category of $\mathcal C(S)$ by target evaluation along $p\mapsto s^*Gp$. In the finite case its fibre over specified $p$ is the slice $\mathcal C(S)_{/s^*Gp}$. Formula (10) gives compatibility with change of base for this description.

### 5.2 Restriction and gluing

Write the partially lax colimit as $(S,X,s)$ with legs $a_i:S_i\to S$ and $b_i:X_i\to X$ and the full cocone comparisons from (4). For fixed $p$ there are canonical comparisons
$$
 a_i^*(s^*Gp)\simeq s_i^*G(b_i^*p).                                    \tag{11}
$$
Use the square of the leg and (10). Along an unmarked index cell the transition is induced by transport in the fibration. Compatibility on those cells follows by applying $G$ to their chosen lifts and using preservation of distinguished lifts. Along a marked cell use the given inverse data. This proves compatibility of (11) as a **descent datum**. For a string of restrictions the comparisons come from pasting base changes and composing lifts of the same input. The contractible comparison over that input supplies all higher compatibility. Merely giving equivalences at the vertices would be insufficient.

Denote the categories of compatible families by $\mathcal D_X$ and $\mathcal D_S$. In the semantic case the two restriction functors $R_X,R_S$ to these categories are equivalences by 5. Equation (11) intertwines $s^*G$ with the induced functor on data. The category of triples of data is
$$
        \mathcal D_X\times_{\mathcal D_S}
                         \operatorname{Arr}(\mathcal D_S)
$$
using target evaluation. Indeed its third entry is exactly a compatible family of the strong $d_i$ with the comparison on each index cell. Restriction from (9) is an equivalence by invariance of this pullback and of the arrow construction under equivalence.

In the finite case first take the specified downstairs solution $p$ and its specified comparison to the input. Using (11) and this comparison, the remaining datum is an object of
$$
                   (\mathcal D_S)_{/R_S(s^*Gp)}.
$$
Restriction from $\mathcal C(S)_{/s^*Gp}$ is an equivalence since $R_S$ is. This gives $q,d$ and the required comparison. Over a specified downstairs morphism $f:p\to p'$ the remaining problem is a map from $q$ to $q'$ with prescribed triangle to $s^*Gp'$ using $s^*G(f)d$. Take the fibre of the corresponding postcomposition map on homs. Restriction induces an equivalence of these fibres, including relative to all faces. This is the full higher descent calculation. In particular the use of descent for maps here is at strong $d$'s. At a pseudo index, if all over-maps are included, their comparison also follows by mapping out of the pulled-back total-space colimit below, relative to the base map.

### 5.3 Universality

Pullbacks along a fibration of triples are computed on the two projections. In (3) the extra pullback disappears by (10). The two pulled-back pseudo cocones are colimit cocones by universality in the two components. Their comparison is the canonical one by (11). Formula (4) proves universality in the gluing. Over syntax use the specified base-change comparison downstairs and the resulting colimit comparison upstairs. This finishes 5.

## 6. Finite marks, strict substitution and saturation

### 6.1 Which interpretation is being used

In the homotopical formulation of the question the model and section argument in §1 suffices. Here are details for implementing the **relative** version. They explain why the proof does not need the assertion that the syntactic model after completion has every marked universal property.

Use the strict substitution presentation of the assumed directed CaTT comparison. More explicitly, the presentation facts used here are the strict realization–singular adjunction on the directed core, its unit equivalence on computad-cofibrant models and realization of globe boundary inclusions by cofibrations between cofibrant objects. See *CaTT models, unit condition, round 5*, Known (X) and “Arbitrary sources in the model axioms”, in particular the construction of the right frame.
<https://github.com/AHartNtkn/CaTTExp/blob/8deddf828dcf860999160eea6705d10ea185dfd3/notes/conjectures/answered/catt-models-unit-condition-r5-2026-11-20.md>

A bare equivalence of localized categories alone would not prove a strictification statement.

Let $C$ be the closed syntax with only its core structure remembered. It is computad-cofibrant. Indeed take a generator for each well-typed closed cell with head other than a core operation, retaining its indices and arguments in the name. Its boundary has smaller dimension. Expand core heads recursively on their arguments, leaving those generators intact. This is inverse to evaluation by induction on expressions, since there are no conversion equations. Use the same convention on objects. In particular this assertion is about the core across objects, and does not assert that postcomposition of raw hom terms is strictly functorial.

Take the strict unit $u:C\to\mathrm{Sing}(Y)$ of a fibrant realization presenting $E$. Present the comma projection of (1) by a fibration $Z\to Y$ (represent the map and factor over $Y$). Take the **strict** pullback of core models
$$
              C\times_{\mathrm{Sing}(Y)}\mathrm{Sing}(Z).              \tag{12}
$$
This is possible even if the unit identifies two different raw terms. A substitution consists of the actual substitution downstairs and a lift of its image. Core heads and substitution act strictly. In particular the comparison map to the presented hom given by the projection of (12) is the one used in (1).

For clarity about choices in (12), first fix the syntactic inputs and compute the downstairs outputs by their rules. For a new object the displayed choice is the category and structure arrow above it, with the representing data just given. For an introduction, elimination, or comparison fix the previously chosen faces and the image of the specified output. The remaining problem is a relative solution space. In §§2–3 it is the fibre of the displayed representing equivalence over the input with its comparison. In §4 it is (8), and in §5 it is the fibre of the restriction equivalence for the indicated slice or triangle. One may replace a homotopy lift by a literal lift in (12). Indeed mapping a boundary inclusion into the chosen fibration computes the relative homotopy fibre by its strict fibre. For example take compatible right frames with $Z_\bullet\to Y_\bullet$ a Reedy fibration, with the given map in degree zero. For a realized globe $D$ with boundary $B$, the map
$$
 \mathrm{Hom}(D,Z_\bullet)\to
 \mathrm{Hom}(B,Z_\bullet)\times_{\mathrm{Hom}(B,Y_\bullet)}
 \mathrm{Hom}(D,Y_\bullet)
$$
is a Kan fibration by the boundary cofibration and the frame lifting property. Its vertices are strict maps. Lift the identifying path with the boundary fixed. For several entries use successive boundary attachments. This prescription keeps the *whole* package when a comparison alone is not unique. An equivalence of representing functors has contractible space of inverse equivalence data, by taking its fibre at the identity, including the inverse laws. The same relative calculation applies on a prescribed face by taking fibres of the diagram of representing equivalences.

Choose once at each tuple of actual inputs, including parameter substitutions for a bound diagram or signature. Derived substitutions act by evaluating at the substituted tuple. In particular a body over a point variable is evaluated on extensions of that tuple, and restriction is precomposition on those extensions. Thus evaluating at a composite substitution and successively evaluating at its two factors use the same data and the same choices. This gives the substitution law by induction, including under the finite binders. The syntactic projection of a term at a substitution $\sigma$ is literally its instance at $\sigma$. No step selects a value by looking for a raw preimage of a semantic output.

### 6.2 Marks

For a marked declaration or an input to a marked rule require the original finite judgment on the syntactic member and invertibility on the displayed member. The core closure clauses hold by the same operations in $V$, and the comparison clauses hold by the displayed equivalences. For destructors take inverse data over the recorded inverse data. With the bi-inverse convention, the left inverse with its cancellation is a fibre of composition with an equivalence over the identity, and so is the right inverse with its cancellation. Both fibres are contractible. Repeat on the witnesses. The limit of this tower of contractible packages is contractible. Equivalently use coherent adjoint equivalence data. This argument would not justify treating a single quasi-inverse with two independent homotopies and no coherence as a contractible choice.

The component test for a marked cell is sound by (1), so any *given* marked term can be used in the next construction. Conversely, in lifting a rule the downstairs premises were already present. For example an element of $\lim^M GX_i$ with merely tower-invertible comparisons does not license a call to syntactic limit introduction. Formula (3) pairs the displayed cone with a point of $GL$ or uses the supplied introduction over the given marked cone. In (8) the domain $U_0$ is initial **in $V$**. No new model is passed as argument to syntactic recursion. In §5 the only passage from a tower to a new pullback input uses the projection comparison of an actual lift, as proved in the companion. Thus no finite mark has been manufactured from a tower.

### 6.3 Conservativity on the requested objects

One can run the same argument with the saturated rule. To see directly that this rule is sound in the displayed interpretation, assume given all the interpreted cells of the tower. Projection to the displayed side gives inverse and witness data at each level. Coinduction makes the root invertible there. The base has the new rule. Induct on the well-founded derivation of a rule instance, with all the tower premises as children for this infinitary rule. Equivalently close under the finitary rules and the countably premised rule by transfinite iteration. Substitution acts on a tower level by level.

Write $i$ for the inclusion on global cells of the original free object. The maps from the same $F(\Theta)$ satisfy $i e_{\mathrm{fin}}=e_{\mathrm{sat}}$, with the canonical identifications of the diagrams. By §1 both are weak equivalences, so $i$ is one by two out of three. In particular a saturated cell between the images of **any parallel finite terms** is represented, up to an invertible cell relative to those ends, by a finite term. An invertible such cell has an invertible representative by reflection of equivalences. An equivalence between old cells in the saturation thus yields an equivalence between them in the finite theory. The latter means a cell with a tower of derivable witnesses, as asked. It does not assert a finite mark on that cell.

## 7. Two checks on the statement

**Base change.** Let $I$ be the walking arrow. The lax colimit of the constant point on $I$ is $I$. Base change along the product cocartesian fibration $I\times I\to I$ gives the constant $I$ diagram with identity transition and the product cocone. Its lax colimit is the Gray square $I\otimes I$. The comparison to $I\times I$ identifies the two paths across the square. In the extreme hom it is the walking arrow mapping to a point, which is not an equivalence. Thus if 5 is intended to include stability for every partial marking, the simultaneous soundness premise is inconsistent. The proof uses arbitrary markings for restriction of cocartesian families and the all-marked case for universality.

**Scope of (1b).** Even the simple finite context with $f:a\to b$, $g:b\to a$ and marked cancellations $gf\cong 1$, $fg\cong 1$ illustrates the logical distinction. A reversal tower exists, but the stated syntax-directed clauses do not in general mark the variable $f$. A full subobject tested by the constant family $f$ cannot be introduced by citing just that tower in the finite rules. The proof never identifies the two tests on arbitrary objects.

There is also a precise obstruction to reading Question 2 as asserting that projection preserves semantic universal properties **with the finite syntactic outputs**. Suppose $c$ in a closed object has an inverse tower but no admissible finite mark. Take the full subobject of $\top$ for the constant test $c$. A closed point of the syntactic output would give the mark by the use rule for that inclusion. The semantic full subobject is terminal. Thus even the base projection cannot have the asserted preservation. For the existence of such closed examples in the project see *C5⁺ by gluing, check of the second reading*, §§1.1–1.3, with the duality and completion precisions of *Fourth reading*, §1.
<https://github.com/AHartNtkn/CaTTExp/blob/8deddf828dcf860999160eea6705d10ea185dfd3/notes/reviews/c5plus-gluing-third-reading-2026-12-22.md>
<https://github.com/AHartNtkn/CaTTExp/blob/8deddf828dcf860999160eea6705d10ea185dfd3/notes/reviews/c5plus-gluing-fourth-reading-2026-12-22.md>

This obstruction is why the finite proof fixes the base instance first. It is independent of the positive conclusion on free objects. For 1–3 alone omit §§4–5 and the subobject part of §3. The proof of §1 and the finite interpretation in §6 are unchanged.
